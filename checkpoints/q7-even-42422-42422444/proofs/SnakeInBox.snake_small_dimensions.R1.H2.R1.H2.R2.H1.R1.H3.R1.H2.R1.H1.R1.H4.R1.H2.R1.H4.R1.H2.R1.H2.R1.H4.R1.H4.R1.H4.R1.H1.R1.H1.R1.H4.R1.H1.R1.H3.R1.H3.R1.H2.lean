import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s17446 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8855301946572114755638) (lf 548869) (lf 548869)) (node (lf 11216124835161333678124) (lf 8560145011103226118156) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 66528037642313) (lf 7084360455804573614104)) (node (node (lf 1204243) (lf 8412724209487914467392) (lf 1204243) (lf 1204243)) (node (lf 106115624206496) (lf 15570108486) (lf 106115624206496) (lf 106115624206496)) (lf 1859795) (lf 1035926877187244060)) (node (node (lf 50031738740763) (lf 137997836697608) (lf 50031738740763) (lf 50031738740763)) (lf 14295916739) (lf 3326217) (lf 1026943867054456860)) (node (node (lf 10846928735012479320070) (lf 1130531061228175402) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1576312652513886238) (lf 3375461) (lf 954862082686664756))) (node (node (node (lf 4630585349) (lf 1008911876090232890) (lf 4630585349) (lf 4630585349)) (node (lf 1387137825643986964) (lf 87970996813846) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 137454793089250) (lf 8486367048604578218008)) (node (node (lf 83417800140907063963435012) (lf 1144037459110920264) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 125908377182403) (lf 16712130743) (lf 112155286781980)) (node (node (lf 6375612447) (lf 137998642298900) (lf 6375612447) (lf 6375612447)) (lf 121510330671253) (lf 3326231) (lf 1144046255204073500)) (node (node (lf 15637815433) (lf 16443572328) (lf 15637815433) (lf 15637815433)) (lf 15772459235) (lf 3482023) (lf 9371810779537410097204))) (node (node (node (lf 188423) (lf 954875276826345530) (lf 188423) (lf 188423)) (node (lf 4228341787) (lf 10738024480) (lf 4228341787) (lf 4228341787)) (lf 69826572574827) (lf 8412670144302153367576)) (node (node (lf 84022336846697872777953286) (lf 9371954912317672259668) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 57730333745223) (lf 2089211) (lf 1053947873035026460)) (node (node (lf 15033704600) (lf 1130496975696117792) (lf 15033704600) (lf 15033704600)) (lf 66526426865737) (lf 3178801) (lf 1026915279751823404)) (node (node (lf 15704875170) (lf 138004279394398) (lf 15704875170) (lf 15704875170)) (lf 125909316706469) (lf 3506559) (lf 8043735278220454035508))) (node (node (node (lf 81000833945388945089052676) (lf 954868679756546112) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 69823350956091) (lf 118758396592166) (lf 69823350956091) (lf 69823350956091)) (lf 974947) (lf 918828887084204060)) (node (node (lf 48930482233353) (lf 9150666050922397696102) (lf 48930482233353) (lf 48930482233353)) (lf 14832738501) (lf 140204511772862) (lf 1008918473160097820)) (node (node (lf 10773132750418740527108) (lf 16443031590) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 136903762026649) (lf 3162443) (lf 8486484153190006341676)) (node (node (lf 1062946280693907596) (lf 7969876220142187741192) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 135255501365474) (lf 83567715778584) (lf 9150620987438333214772)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371900852629469298742) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132504104607917) (lf 7969714097152671875092) (lf 132504104607917) (lf 132504104607917)) (lf 16175145191) (lf 8486313005409049673752)) (node (node (lf 10134659219) (lf 9371954901322555981888) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 15570157672) (lf 5033746499) (lf 5033746499)) (lf 2040053) (lf 1144013269854748700)) (node (node (lf 85232590957989897410068490) (lf 137997836992520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1728659) (lf 3260685) (lf 1117015860944044060)) (node (node (lf 12282290339) (lf 1130507971886301232) (lf 12282290339) (lf 12282290339)) (lf 193520556818520) (lf 3506533) (lf 1053941275965210676))) (node (node (node (lf 4630814725) (lf 1080969471201902650) (lf 4630814725) (lf 4630814725)) (node (lf 1098977826827436180) (lf 127553416003606) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16175177963) (lf 9371810764144247308312)) (node (node (lf 117110136283283) (lf 1053968763756265544) (lf 117110136283283) (lf 117110136283283)) (lf 125908377182341) (lf 2023655) (lf 125351036928028)) (node (node (lf 4228112407) (lf 1130507970141470742) (lf 4228112407) (lf 4228112407)) (lf 9003002017000365523092) (lf 3178785) (lf 7527082324569524437036)) (node (node (lf 127554490237064) (lf 138001460576318) (lf 127554490237064) (lf 127554490237064)) (lf 15504007363) (lf 3408249) (lf 1008905279020531764))) (node (node (node (lf 9739988966106397196292) (lf 1035947767908483130) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 532539) (lf 8560145022098342395936) (lf 532539) (lf 532539)) (lf 69826438324327) (lf 9371900836136794882072)) (node (node (lf 12282175639) (lf 8855473103149164445786) (lf 12282175639) (lf 12282175639)) (lf 57729259970569) (lf 2056413) (lf 112155286896668)) (node (node (lf 2885984291) (lf 137999447474208) (lf 2885984291) (lf 2885984291)) (lf 53332287234073) (lf 3359031) (lf 1116987273641410604)) (node (node (lf 26941055131661) (lf 81372987424776) (lf 26941055131661) (lf 26941055131661)) (lf 9003056068993060733092) (lf 105557411463175) (lf 8855392017465150701620))) (node (node (node (lf 13691363460) (lf 1080969471201968192) (lf 13691363460) (lf 13691363460)) (node (lf 140200686117047) (lf 7231979452087373643814) (lf 140200686117047) (lf 140200686117047)) (lf 1666396739890462770) (lf 1035922479140667420)) (node (node (lf 88520954929289) (lf 9372063014101892137072) (lf 88520954929289) (lf 88520954929289)) (lf 15906480269) (lf 3219847) (lf 1144026463994478620)) (node (node (lf 125905692565667) (lf 137999849930790) (lf 125905692565667) (lf 125905692565667)) (lf 52232909840411) (lf 3473749) (lf 8634112148975479734316)) (node (node (lf 3288719399) (lf 82472767504396) (lf 3288719399) (lf 3288719399)) (lf 135255501365414) (lf 1026904284635299864) (lf 100060390441014)))) (node (node (node (node (lf 1335443) (lf 9371972910223507357750) (lf 1335443) (lf 1335443)) (node (lf 12282405043) (lf 107762072190996) (lf 12282405043) (lf 12282405043)) (lf 16712016101) (lf 7084369463003828371480)) (node (node (lf 10403111059) (lf 9371981922920320254016) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 8560262135479863541828) (lf 1613893) (lf 1613893)) (lf 8523817079) (lf 954863182198259740)) (node (node (lf 14631002258) (lf 16845471756) (lf 14631002258) (lf 14631002258)) (lf 48933972254741) (lf 3260687) (lf 1080989262411497500)) (node (node (lf 11208532105) (lf 138000521347120) (lf 11208532105) (lf 11208532105)) (lf 15101304993) (lf 3441003) (lf 864790089333997620))) (node (node (node (lf 13221568645) (lf 119852807815226) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578662) (lf 107762474844186) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16175177957) (lf 1008889885857742872)) (node (node (lf 117110136283269) (lf 1080992560946430024) (lf 117110136283269) (lf 117110136283269)) (lf 1026937276495052932) (lf 1693419988264484952) (lf 136347495383068)) (node (node (lf 53328528777241) (lf 1130491477735243802) (lf 53328528777241) (lf 53328528777241)) (lf 135254427451542) (lf 3178789) (lf 8486313016404165951532)) (node (node (lf 58827831877675) (lf 134703328313412) (lf 58827831877675) (lf 58827831877675)) (lf 8634112179769926238370) (lf 3506553) (lf 1116991671688036404))) (node (node (node (lf 10268778629) (lf 1080989262411497530) (lf 10268778629) (lf 10268778629)) (node (lf 532533) (lf 127554355527716) (lf 532533) (lf 532533)) (lf 62129856913457) (lf 9150593950447406153752)) (node (node (lf 18143619768341) (lf 9372026973210245202010) (lf 18143619768341) (lf 18143619768341)) (lf 12175256454401242972170) (lf 137455329968348) (lf 125351037042716)) (node (node (lf 12013838499) (lf 16845668388) (lf 12013838499) (lf 12013838499)) (lf 12691900403601361141784) (lf 3342661) (lf 918828887084433452)) (node (node (lf 97318390292645) (lf 90169080578056) (lf 97318390292645) (lf 97318390292645)) (lf 61029942616135) (lf 125351036682251) (lf 8412724202890844700724))) (node (node (node (lf 385031) (lf 8265096213702441074752) (lf 385031) (lf 385031)) (node (lf 139650863194294) (lf 127556100358206) (lf 139650863194294) (lf 139650863194294)) (lf 2007251) (lf 98959939239964)) (node (node (lf 119307817394325) (lf 1130496974085505032) (lf 119307817394325) (lf 119307817394325)) (lf 1974477) (lf 3449251) (lf 1035944469373550620)) (node (node (lf 12148056197) (lf 137999850258470) (lf 12148056197) (lf 12148056197)) (lf 1126020867820241050) (lf 3391835) (lf 819754092120686644)) (node (node (lf 4228243499) (lf 93467883945996) (lf 4228243499) (lf 4228243499)) (lf 66527500755045) (lf 1116976278524887064) (lf 1080963973643714614)))) (node (node (node (node (lf 1089541) (lf 105557948629050) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 9932881940) (lf 12282388627) (lf 12282388627)) (lf 61030076604459) (lf 864774696171208728)) (node (node (lf 29139004497941) (lf 1117009263874179144) (lf 29139004497941) (lf 29139004497941)) (lf 55531042086981) (lf 8523800631) (lf 1053942375476805660)) (node (node (lf 2214830101) (lf 137998105427980) (lf 2214830101) (lf 2214830101)) (lf 1531272257522401300) (lf 3162391) (lf 1144040757645852700)) (node (node (lf 15637733513) (lf 2056262) (lf 15637733513) (lf 15637733513)) (lf 6913040483) (lf 3375473) (lf 8412580087702768582708))) (node (node (node (lf 11074183301) (lf 128649974579258) (lf 11074183301) (lf 11074183301)) (node (lf 1107989974220161190) (lf 91270202834976) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15906676909) (lf 7822338305145354944536)) (node (node (lf 7822230218758660702340) (lf 9150539935839179931724) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1468229558381068294) (lf 136905775456473) (lf 954868679756480540)) (node (node (lf 87046200935750735069642768) (lf 137999044624410) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1777753) (lf 3227943) (lf 7084369473998944649260)) (node (node (lf 11544125602) (lf 16845226054) (lf 11544125602) (lf 11544125602)) (lf 1603338648727339044) (lf 3359103) (lf 8265060178308352278580))) (node (node (node (lf 352267) (lf 1117019159478976570) (lf 352267) (lf 352267)) (node (lf 434205) (lf 96768163708966) (lf 434205) (lf 434205)) (lf 16175177961) (lf 819749693805658140)) (node (node (lf 48929945346057) (lf 9150621013826612281444) (lf 48929945346057) (lf 48929945346057)) (lf 42336231399437) (lf 1720444884563640382) (lf 136347495497756)) (node (node (lf 15235113123) (lf 137999715909668) (lf 15235113123) (lf 15235113123)) (lf 16711950553) (lf 3260743) (lf 1080958476085690412)) (node (node (lf 130304007577741) (lf 9127575560) (lf 130304007577741) (lf 130304007577741)) (lf 65428391780391) (lf 810731499300290584) (lf 8486529193584326639668))) (node (node (node (lf 3288473613) (lf 9371900858127027437632) (lf 3288473613) (lf 3288473613)) (node (lf 106115691323553) (lf 127556503011396) (lf 106115691323553) (lf 106115691323553)) (lf 2023603) (lf 954862082686615580)) (node (node (lf 972865490711134344) (lf 1130507969201946632) (lf 972865490711134344) (lf 972865490711134344)) (lf 1728595) (lf 3178761) (lf 1008926169741606940)) (node (node (lf 125906229502117) (lf 138000118366250) (lf 125906229502117) (lf 125906229502117)) (lf 15101305045) (lf 3408225) (lf 9371765743541136310324)) (node (node (lf 7449600047) (lf 9396011020) (lf 7449600047) (lf 7449600047)) (lf 66527500755017) (lf 774702703623634968) (lf 8043645207327418089526))))) (node (node (node (node (node (lf 286739) (lf 9150449851752004452406) (lf 286739) (lf 286739)) (node (lf 11216124826914795126800) (lf 82473304375316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 13282196222757368004680) (lf 810731500642664472)) (node (node (lf 1543675923) (lf 8486511185782886891584) (lf 1543675923) (lf 1543675923)) (node (lf 12953452704) (lf 901190) (lf 12953452704) (lf 12953452704)) (lf 1859763) (lf 1053941275965161500)) (node (node (lf 85231410240267290920763402) (lf 1103500665089097736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 14295916691) (lf 3178765) (lf 1035951066443415580)) (node (node (lf 10847144907794593103878) (lf 138000118693930) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1576329145188302878) (lf 3391845) (lf 981883680853540916))) (node (node (node (lf 1409392645) (lf 1026926274868150330) (lf 1409392645) (lf 1409392645)) (node (lf 99517816152213) (lf 7010483406417541988374) (lf 99517816152213) (lf 99517816152213)) (lf 137454793089194) (lf 8633941001194523066392)) (node (node (lf 83418980732527781374738436) (lf 1035953265466703944) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 125908377247941) (lf 17114783975) (lf 116553870163996)) (node (node (lf 2080595991) (lf 1130488178931875862) (lf 2080595991) (lf 2080595991)) (lf 9003002018649834406084) (lf 3195163) (lf 810742494819418156)) (node (node (lf 96768164659336) (lf 2007150) (lf 96768164659336) (lf 96768164659336)) (lf 15369789635) (lf 3359091) (lf 918833285130944564))) (node (node (node (lf 319495) (lf 1008922871206674490) (lf 319495) (lf 319495)) (node (lf 3959775259) (lf 10738188320) (lf 3959775259) (lf 3959775259)) (lf 62129856929839) (lf 8486457120597125791768)) (node (node (lf 10256524826167014998022) (lf 9150611997831264501844) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 48933166964745) (lf 2056427) (lf 1080969471201902620)) (node (node (lf 123158188531864) (lf 16845635616) (lf 123158188531864) (lf 123158188531864)) (lf 48933972287513) (lf 3211569) (lf 1035922479140782124)) (node (node (lf 1417261) (lf 16845226078) (lf 1417261) (lf 1417261)) (lf 130307497435301) (lf 98959536390155) (lf 8265096207105371308084))) (node (node (node (lf 81000834017446539126980612) (lf 1008911876090298432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823350956087) (lf 11140841510) (lf 69823350956087) (lf 69823350956087)) (lf 974931) (lf 954857684640038940)) (node (node (lf 88520954929301) (lf 9372063008604333998182) (lf 88520954929301) (lf 88520954929301)) (lf 15906480325) (lf 17114808510) (lf 1026932871938015260)) (node (node (lf 11611185315) (lf 16845684774) (lf 11611185315) (lf 11611185315)) (lf 136904298930329) (lf 3195211) (lf 9150593961442522431532)) (node (node (lf 1062944631225090188) (lf 972852292208869384) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1108013067185963174) (lf 954846689523630104) (lf 9371981916323250487348)))) (node (node (node (node (lf 1204357) (lf 9371927874227233570870) (lf 1204357) (lf 1204357)) (node (lf 16174817457) (lf 90169885884436) (lf 16174817457) (lf 16174817457)) (lf 16712016103) (lf 8855247886883911794712)) (node (node (lf 10403094675) (lf 8486529200181396406336) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 8560172060188781084734) (lf 14161584323) (lf 14161584323)) (lf 2007269) (lf 100059450884124)) (node (node (lf 1269906) (lf 1130494775330652172) (lf 1269906) (lf 1269906)) (lf 14698569923) (lf 3162383) (lf 1144037459110920220)) (node (node (lf 15503646887) (lf 134701986136112) (lf 15503646887) (lf 15503646887)) (lf 1585320401457315872) (lf 3457383) (lf 1080962874132086836))) (node (node (node (lf 9463472261) (lf 1116998268757737530) (lf 9463472261) (lf 9463472261)) (node (lf 134152566636692) (lf 87971265249306) (lf 134152566636692) (lf 134152566636692)) (lf 15906726117) (lf 918817891968155672)) (node (node (lf 99516071190661) (lf 1080990361923141704) (lf 99516071190661) (lf 99516071190661)) (lf 1026937276964839618) (lf 16577781943) (lf 126450682773532)) (node (node (lf 6375596055) (lf 137998776188950) (lf 6375596055) (lf 6375596055)) (lf 9003002018649834291348) (lf 3211553) (lf 7822230229749414133804)) (node (node (lf 127555161342088) (lf 138001460740158) (lf 127555161342088) (lf 127555161342088)) (lf 15504007331) (lf 3424633) (lf 1026919677798449204))) (node (node (node (lf 79791760533807327459983364) (lf 1053962166686400570) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 483381) (lf 91270471270436) (lf 483381) (lf 483381)) (lf 61030076833839) (lf 8412724187497681911832)) (node (node (lf 12282159251) (lf 9371981937213971415130) (lf 12282159251) (lf 12282159251)) (lf 57730333745161) (lf 2007277) (lf 116553870278684)) (node (node (lf 2886000675) (lf 1130494776941264932) (lf 2886000675) (lf 2886000675)) (lf 66526963769369) (lf 3309887) (lf 1144008871808286764)) (node (node (lf 24741897609229) (lf 82472499068936) (lf 24741897609229) (lf 24741897609229)) (lf 9003074083391570215076) (lf 116553869918215) (lf 9150539922645040398388))) (node (node (node (lf 112161729912964) (lf 1116998268757803072) (lf 112161729912964) (lf 112161729912964)) (node (lf 12886466742) (lf 127554758180906) (lf 12886466742) (lf 12886466742)) (lf 2023669) (lf 1053936877918584860)) (node (node (lf 119307817394327) (lf 1130488177992351752) (lf 119307817394327) (lf 119307817394327)) (lf 121509793800333) (lf 3252619) (lf 981901273039798300)) (node (node (lf 12148121765) (lf 137999849963558) (lf 12148121765) (lf 12148121765)) (lf 50033349713947) (lf 3490133) (lf 8855473077860397006892)) (node (node (lf 4228259887) (lf 87970325725196) (lf 4228259887) (lf 4228259887)) (lf 135255434215590) (lf 1035911484024258584) (lf 954863182198292534)))) (node (node (node (node (lf 1597587) (lf 9371981917422762115126) (lf 1597587) (lf 1597587)) (node (lf 12148170915) (lf 9932685332) (lf 12148170915) (lf 12148170915)) (lf 16712081641) (lf 864774695634288664)) (node (node (lf 12013723795) (lf 9372026958916594040896) (lf 12013723795) (lf 12013723795)) (node (lf 46734412161093) (lf 1044942873072304196) (lf 46734412161093) (lf 46734412161093)) (lf 8121147495) (lf 1008906378532012060)) (node (node (lf 18143888236565) (lf 1130507969470382092) (lf 18143888236565) (lf 18143888236565)) (lf 1531272257522516036) (lf 3293455) (lf 1144039658134208540)) (node (node (lf 15637733541) (lf 16845881406) (lf 15637733541) (lf 15637733541)) (lf 15101272225) (lf 3457387) (lf 7527136372163099492404))) (node (node (node (lf 10000375941) (lf 123151745351738) (lf 10000375941) (lf 10000375941)) (node (lf 105015642742935) (lf 10335338522) (lf 105015642742935) (lf 105015642742935)) (lf 16175177933) (lf 1026904284635660312)) (node (node (lf 810731505810817156) (lf 1144042956669141064) (lf 810731505810817156) (lf 810731505810817156)) (lf 1026937276964839556) (lf 206716307161192) (lf 139646432919580)) (node (node (lf 53330676293661) (lf 1130494776270176282) (lf 53330676293661) (lf 53330676293661)) (lf 135254427451542) (lf 3195173) (lf 8855247897879028072492)) (node (node (lf 90067113590792198824411146) (lf 138001863524420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1876069) (lf 3187075) (lf 1144013269854912564))) (node (node (node (lf 10201669764) (lf 1144039658134208570) (lf 10201669764) (lf 10201669764)) (node (lf 532525) (lf 7231979450987862016036) (lf 532525) (lf 532525)) (lf 202317723713640) (lf 9371954879332323426328)) (node (node (lf 13745439023113) (lf 9150612004428334268512) (lf 13745439023113) (lf 13745439023113)) (lf 12175328511995280900106) (lf 2089087) (lf 126450682888220)) (node (node (lf 15235063971) (lf 1130507971080994852) (lf 15235063971) (lf 15235063971)) (lf 15101272277) (lf 3162439) (lf 954857684640268332)) (node (node (lf 97318390292621) (lf 91268592222216) (lf 97318390292621) (lf 97318390292621)) (lf 61029942616103) (lf 98959939239947) (lf 8486511179185817124916))) (node (node (node (lf 9961448981879765155846) (lf 8486457142587358347328) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 17047216310) (lf 13153910852) (lf 17047216310) (lf 17047216310)) (lf 2056439) (lf 864790088797028380)) (node (node (lf 119307280490633) (lf 1130500272620437512) (lf 119307280490633) (lf 119307280490633)) (lf 1974497) (lf 3482023) (lf 1080980466318344220)) (node (node (lf 15369412773) (lf 1130500274902138922) (lf 15369412773) (lf 15369412773)) (lf 15101305051) (lf 3211615) (lf 7084369478396991160372)) (node (node (lf 7449468971) (lf 107761535320076) (lf 7449468971) (lf 7449468971)) (lf 57731273498697) (lf 1143997876691763224) (lf 1116992771199549494)))) (node (node (node (node (lf 872488965) (lf 918839882200645690) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 127553281785876) (lf 1482805) (lf 1482805)) (lf 1630363545429098570) (lf 7822284261949826400280)) (node (node (lf 46731190542357) (lf 1144030862041055304) (lf 46731190542357) (lf 46731190542357)) (lf 97926090784102505085681668) (lf 17114800375) (lf 1080963973643681820)) (node (node (lf 2214846491) (lf 1130494775867523092) (lf 2214846491) (lf 2214846491)) (lf 121510599237829) (lf 3211543) (lf 1117021358502264860)) (node (node (lf 11879620745) (lf 2056266) (lf 11879620745) (lf 11879620745)) (lf 7181475939) (lf 3408241) (lf 8486367063997741006900))) (node (node (node (lf 13221666949) (lf 131948912115770) (lf 13221666949) (lf 13221666949)) (node (lf 1107989974220161174) (lf 96767761055776) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15906480301) (lf 8412634115505134338072)) (node (node (lf 954862087049461892) (lf 9150611993433217990732) (lf 954862087049461892) (lf 954862087049461892)) (lf 48933166964805) (lf 136905708437736) (lf 1008911876090232860)) (node (node (lf 87046201075363972785569808) (lf 137999044657178) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 53332287332425) (lf 3309863) (lf 864785690750566444)) (node (node (lf 128654404575394) (lf 16845094986) (lf 128654404575394) (lf 128654404575394)) (lf 1603338648727093284) (lf 3383707) (lf 8412634130898297126964))) (node (node (node (lf 614411) (lf 1144040757645852730) (lf 614411) (lf 614411)) (node (lf 368669) (lf 107763280150566) (lf 368669) (lf 368669)) (lf 16175177905) (lf 94561892663324)) (node (node (lf 18143619751945) (lf 9371999957110039068772) (lf 18143619751945) (lf 18143619751945)) (lf 182524098199620) (lf 1720444884563509310) (lf 139646433034268)) (node (node (lf 8338730055520019054755) (lf 137999716040740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15101272217) (lf 3293511) (lf 1116987273641525292)) (node (node (lf 130303739076749) (lf 127552476479496) (lf 130303739076749) (lf 130303739076749)) (lf 61029808136231) (lf 819738698689249304) (lf 8855464075059188760628))) (node (node (node (lf 2214731785) (lf 8412697187890150195264) (lf 2214731785) (lf 2214731785)) (node (lf 106115624206496) (lf 13154238532) (lf 106115624206496) (lf 106115624206496)) (lf 2056419) (lf 981883680853491740)) (node (node (lf 1269787) (lf 1103489669972656136) (lf 1269787) (lf 1269787)) (lf 6107603027) (lf 3211529) (lf 1026940568519524380)) (node (node (lf 125905692565637) (lf 138000118399018) (lf 125905692565637) (lf 125905692565637)) (lf 15101305037) (lf 3440993) (lf 864790088797077556)) (node (node (lf 1450033) (lf 127552744914956) (lf 1450033) (lf 1450033)) (lf 66528037642341) (lf 7822194189957278826520) (lf 8412580088802280210486))))) (node (node (node (node (node (lf 548883) (lf 8486457137089800208438) (lf 548883) (lf 548883)) (node (lf 12953460909) (lf 84672327663636) (lf 12953460909) (lf 12953460909)) (lf 132506789404901) (lf 8043591147639215128600)) (node (node (lf 1812111379) (lf 8855446067257749012544) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 15570108490) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 1080962874132037660)) (node (node (lf 85232590831888008332066826) (lf 137997836861448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1794259) (lf 3195149) (lf 1053965465221333020)) (node (node (lf 10847144912193109417990) (lf 16443113520) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1843297) (lf 3424613) (lf 1008905279020417076))) (node (node (node (lf 2483134469) (lf 1035933474257109050) (lf 2483134469) (lf 2483134469)) (node (lf 134152566751396) (lf 91269531746326) (lf 134152566751396) (lf 134152566751396)) (lf 1126029664987136170) (lf 8855301930079440338968)) (node (node (lf 99516071190675) (lf 1080989262411497544) (lf 99516071190675) (lf 99516071190675)) (lf 117111747289221) (lf 2089207) (lf 119852807700508)) (node (node (lf 4228112411) (lf 1130491477466808342) (lf 4228112411) (lf 4228112411)) (lf 9003002018649834406036) (lf 3244315) (lf 7084360466799689891884)) (node (node (lf 127555161342116) (lf 2056302) (lf 127555161342116) (lf 127555161342116)) (lf 15369789603) (lf 3252619) (lf 954862082686779444))) (node (node (node (lf 581639) (lf 1144030862041055290) (lf 581639) (lf 581639)) (node (lf 34638576050203) (lf 127554087092256) (lf 34638576050203) (lf 34638576050203)) (lf 69826572574823) (lf 8855392002071987912728)) (node (node (lf 10256632912558071889926) (lf 9371972926716181774420) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 57729259986953) (lf 2056411) (lf 1116998268757737500)) (node (node (lf 1335331) (lf 1130507970812559392) (lf 1335331) (lf 1335331)) (lf 66526426865689) (lf 3244337) (lf 1053936877918699564)) (node (node (lf 26941055131685) (lf 134705744560232) (lf 26941055131685) (lf 26941055131685)) (lf 9003074085041039229124) (lf 3892543495) (lf 8412670159695316156468))) (node (node (node (lf 112711552835717) (lf 1026926274868215872) (lf 112711552835717) (lf 112711552835717)) (node (lf 69823216705591) (lf 127554489745446) (lf 69823216705591) (lf 69823216705591)) (lf 811091) (lf 1008900880973791260)) (node (node (lf 84122774184073) (lf 9150666053121420951658) (lf 84122774184073) (lf 84122774184073)) (lf 13758931085) (lf 3187075) (lf 1035940071326973980)) (node (node (lf 12148056227) (lf 1130507971215212582) (lf 12148056227) (lf 12148056227)) (lf 1117015867454554264) (lf 3391821) (lf 8486529189186280128556)) (node (node (lf 1062946280693858444) (lf 8560262102494514708488) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 127558852821158) (lf 981868287690506264) (lf 9150666023434607001652)))) (node (node (node (node (lf 1335429) (lf 8486529194683838267446) (lf 1335429) (lf 1335429)) (node (lf 131954281685164) (lf 91269397528596) (lf 131954281685164) (lf 131954281685164)) (lf 136905372803301) (lf 9150395792063801491480)) (node (node (lf 12013707411) (lf 8855464081656258527296) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 972885277557702724) (lf 15235326147) (lf 15235326147)) (lf 2007253) (lf 864791188308672540)) (node (node (lf 1786011) (lf 1130496974353940492) (lf 1786011) (lf 1786011)) (lf 14698569875) (lf 3211535) (lf 1035953265466703900)) (node (node (lf 126456052375714) (lf 138000521019440) (lf 126456052375714) (lf 126456052375714)) (lf 193520556769312) (lf 3309929) (lf 1116991671687921716))) (node (node (node (lf 10000343173) (lf 112155286896698) (lf 10000343173) (lf 10000343173)) (node (lf 1499191) (lf 7010483408616565243930) (lf 1499191) (lf 1499191)) (lf 15906726093) (lf 954846689523990552)) (node (node (lf 117108257235077) (lf 1117019159478976584) (lf 117108257235077) (lf 117108257235077)) (lf 954875284410613892) (lf 2023607) (lf 128649974464540)) (node (node (lf 1318945) (lf 137998776385558) (lf 1318945) (lf 1318945)) (lf 16510550226) (lf 3244321) (lf 8264952087519248678956)) (node (node (lf 127555161325704) (lf 1130531062570352702) (lf 127555161325704) (lf 127555161325704)) (lf 15772442819) (lf 3449251) (lf 1035926877187407924))) (node (node (node (lf 9740205138888510980100) (lf 1117012562409111610) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 483373) (lf 107763145932836) (lf 483373) (lf 483373)) (lf 13503521126143666995246) (lf 8486511163792654336024)) (node (node (lf 100065759912082) (lf 8855491117547673960538) (lf 100065759912082) (lf 100065759912082)) (lf 12101532535098123534404) (lf 2007261) (lf 119852807815196)) (node (node (lf 11208532131) (lf 1130496975964553252) (lf 11208532131) (lf 11208532131)) (lf 66526426767385) (lf 3350935) (lf 864785691287486508)) (node (node (lf 26941055082509) (lf 84671522357256) (lf 26941055082509) (lf 26941055082509)) (lf 9003074085041038983332) (lf 116553869918219) (lf 9371900851529957670964))) (node (node (node (lf 253969) (lf 8412634137495366893632) (lf 253969) (lf 253969)) (node (lf 139650863194294) (lf 7231979454286396899370) (lf 139650863194294) (lf 139650863194294)) (lf 2056437) (lf 1144008871808172060)) (node (node (lf 119307280507017) (lf 1103472077786349576) (lf 119307280507017) (lf 119307280507017)) (lf 1062970472097415308) (lf 3260675) (lf 1008922871206674460)) (node (node (lf 11611185285) (lf 1130522264866586662) (lf 11611185285) (lf 11611185285)) (lf 1558297154224275482) (lf 3178841) (lf 9150638997438796218412)) (node (node (lf 7449485359) (lf 90169349013516) (lf 7449485359) (lf 7449485359)) (lf 1908841) (lf 1053925882802176024) (lf 981884780365168694)))) (node (node (node (node (lf 1597603) (lf 9372026953419035902006) (lf 1597603) (lf 1597603)) (node (lf 12148170899) (lf 9932718100) (lf 12148170899) (lf 12148170899)) (lf 1117024664621465828) (lf 83567716024344)) (node (node (lf 7748434236364146507923) (lf 9372062987713613070400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530505183301) (lf 1044953867785797702) (lf 55530505183301) (lf 55530505183301)) (lf 8121147447) (lf 1026920777309929500)) (node (node (lf 18143888236557) (lf 134699570216972) (lf 18143888236557) (lf 18143888236557)) (lf 1531272257522515988) (lf 3195157) (lf 1053968763756265500)) (node (node (lf 11879637129) (lf 16443277380) (lf 11879637129) (lf 11879637129)) (lf 123709823844512) (lf 3162479) (lf 7822284277342989189172))) (node (node (node (lf 11074117765) (lf 125351037042746) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322663) (lf 127553684439066) (lf 135802505322663) (lf 135802505322663)) (lf 16175177901) (lf 1116976278525247512)) (node (node (lf 954846693886673028) (lf 1117024657037197384) (lf 954846693886673028) (lf 954846693886673028)) (lf 1468213065706651654) (lf 206716307161176) (lf 105557948629020)) (node (node (lf 53330676293657) (lf 1130496975293464602) (lf 53330676293657) (lf 53330676293657)) (lf 16510550166) (lf 3162407) (lf 9150395803058917769260)) (node (node (lf 90068884478223274941366282) (lf 16844931142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 57731139018789) (lf 3219847) (lf 7822338320538517733428))) (node (node (node (lf 106507) (lf 1053968763756265530) (lf 106507) (lf 106507)) (node (lf 532509) (lf 8560145024297365651492) (lf 532509) (lf 532509)) (lf 1657386792662138928) (lf 9371981900930087698456)) (node (node (lf 48929945346069) (lf 9371972933313251541088) (lf 48929945346069) (lf 48929945346069)) (lf 12175328519691862294538) (lf 69826438225983) (lf 128649974579228)) (node (node (lf 11476983971) (lf 134701180829732) (lf 11476983971) (lf 11476983971)) (lf 16711885013) (lf 3211591) (lf 1008900880974020652)) (node (node (lf 95119232770189) (lf 107761266884616) (lf 95119232770189) (lf 95119232770189)) (lf 57731273252903) (lf 1053962166686400519) (lf 9150593965840568942644))) (node (node (node (lf 1140957193) (lf 8855392024062220468288) (lf 1140957193) (lf 1140957193)) (node (lf 1581121) (lf 13153943620) (lf 1581121) (lf 1581121)) (lf 2023651) (lf 98960878764060)) (node (node (lf 119307817394313) (lf 16442785800) (lf 119307817394313) (lf 119307817394313)) (lf 16175079629) (lf 3514795) (lf 1117009263874179100)) (node (node (lf 15369281669) (lf 16845717546) (lf 15369281669) (lf 15369281669)) (lf 14832853205) (lf 3277151) (lf 8486322028001467220020)) (node (node (lf 4228243495) (lf 9395814412) (lf 4228243495) (lf 4228243495)) (lf 66528037642343) (lf 6641602569237720039448) (lf 864791188845625398)))) (node (node (node (node (lf 1409359877) (lf 954868679756480570) (lf 1409359877) (lf 1409359877)) (node (lf 3557187621) (lf 5903651740395191353366) (lf 3557187621) (lf 3557187621)) (lf 1630363545429098538) (lf 8265006119719660945432)) (node (node (lf 46732801155093) (lf 1035947767908483144) (lf 46732801155093) (lf 46732801155093)) (lf 117111747289283) (lf 16712130791) (lf 105557411708956)) (node (node (lf 2214846487) (lf 1103509461987557396) (lf 2214846487) (lf 2214846487)) (lf 121510599237781) (lf 3227927) (lf 1144042956669141020)) (node (node (lf 15637815461) (lf 16443441240) (lf 15637815461) (lf 15637815461)) (lf 7181492323) (lf 3441009) (lf 8855301945472603127860))) (node (node (node (lf 13221798021) (lf 136347495497786) (lf 13221798021) (lf 13221798021)) (node (lf 1107986125593821334) (lf 107762877497376) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 8855504637150434525356) (lf 8043735262827291246616)) (node (node (lf 954862087250813060) (lf 8855446078252865290324) (lf 954862087250813060) (lf 954862087250813060)) (lf 57729259987013) (lf 136905708437720) (lf 1026926274868150300)) (node (node (lf 123708011454617) (lf 137999044821018) (lf 123708011454617) (lf 123708011454617)) (lf 66526963769429) (lf 3162411) (lf 94562832302124)) (node (node (lf 15704883371) (lf 138004279394378) (lf 15704883371) (lf 15704883371)) (lf 128108474425541) (lf 3408255) (lf 8855355988668131672116))) (node (node (node (lf 1155085) (lf 1144042956669141050) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 11140644902) (lf 1564735) (lf 1564735)) (lf 16175145137) (lf 864785690750451740)) (node (node (lf 48930482233365) (lf 9150666049822886068324) (lf 48930482233365) (lf 48930482233365)) (lf 182524098199564) (lf 17114808566) (lf 954875276826345500)) (node (node (lf 1351717) (lf 1130496976098770982) (lf 1351717) (lf 1351717)) (lf 16711884953) (lf 3342663) (lf 8265096202707324796972)) (node (node (lf 792728653582860428) (lf 9127706632) (lf 792728653582860428) (lf 792728653582860428)) (lf 108203214782563847118798886) (lf 83566776254488) (lf 9371972909123995729972))) (node (node (node (lf 3288473609) (lf 8855419045659984740416) (lf 3288473609) (lf 3288473609)) (node (lf 12953567408) (lf 606278) (lf 12953567408) (lf 12953567408)) (lf 2056403) (lf 1008905279020367900)) (node (node (lf 32437673631771) (lf 134699301781512) (lf 32437673631771) (lf 32437673631771)) (lf 1745107) (lf 3227913) (lf 1035947767908483100)) (node (node (lf 8412526040113556504708) (lf 1130522265135022122) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14832804045) (lf 3490145) (lf 98960878813236)) (node (node (lf 62125695672337) (lf 9396142092) (lf 62125695672337) (lf 62125695672337)) (lf 62129454227529) (lf 9150359763266782461976) (lf 8486367065097252634678))))) (node (node (node (node (node (lf 548899) (lf 8855392018564662329398) (lf 548899) (lf 548899)) (node (lf 16174686381) (lf 87970862596116) (lf 16174686381) (lf 16174686381)) (lf 15638257893) (lf 8412526029114077249560)) (node (node (lf 1812127763) (lf 9150593972437638709312) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 127557845188696) (lf 5033730115) (lf 5033730115)) (lf 9224480056518695862450) (lf 1116991671687872540)) (node (node (lf 85232590957989897477251082) (lf 1130531058946473992) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1728707) (lf 3244301) (lf 1080987063388209180)) (node (node (lf 88859811120685952352403462) (lf 16845766704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 53332690018337) (lf 3457381) (lf 1026919677798334516))) (node (node (node (lf 4630683653) (lf 1053947873035026490) (lf 4630683653) (lf 4630683653)) (node (lf 134152566751380) (lf 107762206408726) (lf 134152566751380) (lf 134152566751380)) (lf 137454725906602) (lf 9150449835259330035736)) (node (node (lf 117108257235091) (lf 1117018059967332424) (lf 117108257235091) (lf 117108257235091)) (lf 125907840311429) (lf 17114783927) (lf 123151745237020)) (node (node (lf 6375596059) (lf 16845553686) (lf 6375596059) (lf 6375596059)) (lf 9002984002601856041108) (lf 3293467) (lf 810742495758942252)) (node (node (lf 1044931881714614408) (lf 138001460543550) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 15772475619) (lf 3375481) (lf 981883680853655604))) (node (node (node (lf 1122313) (lf 1026940568519524410) (lf 1122313) (lf 1122313)) (node (lf 32439015923739) (lf 10738319392) (lf 32439015923739) (lf 32439015923739)) (lf 69826572574767) (lf 9150539907251877609496)) (node (node (lf 10256632915856673923078) (lf 8634112174264247173210) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 48933166948361) (lf 2056429) (lf 1144019866924613660)) (node (node (lf 2617548835) (lf 137999447277600) (lf 2617548835) (lf 2617548835)) (lf 66526963769417) (lf 3391797) (lf 1080958476085575724)) (node (node (lf 3288703019) (lf 138004279443560) (lf 3288703019) (lf 3288703019)) (lf 9003074085041039229092) (lf 3892543499) (lf 8486457135990288580660))) (node (node (node (lf 11543879812) (lf 1035933474257174592) (lf 11543879812) (lf 11543879812)) (node (lf 96111964126363120197550110) (lf 11140972582) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 811059) (lf 1026915279751708700)) (node (node (lf 119307280507029) (lf 9372063010803357253738) (lf 119307280507029) (lf 119307280507029)) (lf 14832738445) (lf 3195139) (lf 1080976068271767580)) (node (node (lf 15369281699) (lf 1130511269750145062) (lf 15369281699) (lf 15369281699)) (lf 1794139) (lf 3391829) (lf 8855464070661142249516)) (node (node (lf 3288719403) (lf 81373255860236) (lf 3288719403) (lf 3288719403)) (lf 1108013067185963174) (lf 1008889885857382424) (lf 864791188308705334)))) (node (node (node (node (lf 1597573) (lf 8855464076158700388406) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 96766955749396) (lf 3959873587) (lf 3959873587)) (lf 16175145189) (lf 9371756720948718764056)) (node (node (lf 14161191059) (lf 9371972915721065496640) (lf 14161191059) (lf 14161191059)) (node (lf 124258908405955) (lf 1044942872669372484) (lf 124258908405955) (lf 124258908405955)) (lf 2007221) (lf 100060390408220)) (node (node (lf 14631002258) (lf 16442818572) (lf 14631002258) (lf 14631002258)) (lf 1744981) (lf 3244303) (lf 1053967664244621340)) (node (node (lf 11879637157) (lf 138000521216048) (lf 11879637157) (lf 11879637157)) (lf 15101305049) (lf 3391851) (lf 1144013269854797876))) (node (node (node (lf 11074084997) (lf 116553870278714) (lf 11074084997) (lf 11074084997)) (node (lf 34638307581975) (lf 91269800181786) (lf 34638307581975) (lf 34638307581975)) (lf 15906726061) (lf 981868287690866712)) (node (node (lf 117110136316053) (lf 1144040757645852744) (lf 117110136316053) (lf 117110136316053)) (lf 1026932878448541828) (lf 2039929) (lf 131948912001052)) (node (node (lf 35736342732825) (lf 137998776516630) (lf 35736342732825) (lf 35736342732825)) (lf 14497235094) (lf 3277089) (lf 8412526040109193527340)) (node (node (lf 1400875) (lf 138001460871230) (lf 1400875) (lf 1400875)) (lf 15772442787) (lf 3473785) (lf 1080962874132201524))) (node (node (node (lf 9740205143286557491204) (lf 1144034160575987770) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 483357) (lf 11006427172) (lf 483357) (lf 483357)) (lf 1974385) (lf 8855446045267516456984)) (node (node (lf 1253401) (lf 9371999951612480929882) (lf 1253401) (lf 1253401)) (lf 58829979623499) (lf 1941725) (lf 123151745351708)) (node (node (lf 11476967587) (lf 16443015204) (lf 11476967587) (lf 11476967587)) (lf 12691792317210304249880) (lf 3195205) (lf 8412580083304722071596)) (node (node (lf 3288702989) (lf 87970057289736) (lf 3288702989) (lf 3288702989)) (lf 1892455) (lf 125351036682247) (lf 8265123228703135580212))) (node (node (node (lf 385041) (lf 8855355995265201438784) (lf 385041) (lf 385041)) (node (lf 17047224511) (lf 107763951239216) (lf 17047224511) (lf 17047224511)) (lf 2007267) (lf 819754091852234780)) (node (node (lf 88520954912905) (lf 1130494775062216712) (lf 88520954912905) (lf 88520954912905)) (lf 1843405) (lf 3318163) (lf 1026937269984591900)) (node (node (lf 15369347237) (lf 137999850127398) (lf 15369347237) (lf 15369347237)) (lf 137453719216338) (lf 3277145) (lf 9371999926323713490988)) (node (node (lf 3154468903) (lf 91268860657676) (lf 3154468903) (lf 3154468903)) (lf 62129454243941) (lf 1080947480969052184) (lf 1026920777309962294)))) (node (node (node (node (lf 106663500726404) (lf 9372062982216054931510) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388643) (lf 118757188632596) (lf 12282388643) (lf 12282388643)) (lf 1925227) (lf 954846689523875864)) (node (node (lf 1220629) (lf 1008922871206674504) (lf 1220629) (lf 1220629)) (lf 55531042054213) (lf 8523800679) (lf 1035927976698888220)) (node (node (lf 18143888187405) (lf 137998105296908) (lf 18143888187405) (lf 18143888187405)) (lf 1531270608053633044) (lf 3227925) (lf 1080990361923141660)) (node (node (lf 15637815463) (lf 2007110) (lf 15637815463) (lf 15637815463)) (lf 1859683) (lf 3285391) (lf 8265006135112823734324))) (node (node (node (lf 13221601413) (lf 126450682888250) (lf 13221601413) (lf 13221601413)) (node (lf 855784546461073558) (lf 8560145018799807512602) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906676941) (lf 1143997876692123672)) (node (node (lf 954862087250813074) (lf 1144046255204073544) (lf 954862087250813074) (lf 954862087250813074)) (lf 12027736542807803314182) (lf 206716307046488) (lf 918839882200645660)) (node (node (lf 87045020344130017658339344) (lf 16845586458) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 16510501014) (lf 3211559) (lf 9371756731943835041836)) (node (node (lf 129204227498147) (lf 16845094982) (lf 129204227498147) (lf 129204227498147)) (lf 1603338648727339076) (lf 3416479) (lf 8043699249423435006004))) (node (node (node (lf 221195) (lf 1080990361923141690) (lf 221195) (lf 221195)) (node (lf 434221) (lf 93469628776486) (lf 434221) (lf 434221)) (lf 202317723664432) (lf 810742494416699420)) (node (node (lf 18143619768329) (lf 8855473108646722584676) (lf 18143619768329) (lf 18143619768329)) (lf 1679437) (lf 1720444884563640414) (lf 131948912115740)) (node (node (lf 12013887651) (lf 1103500666968145956) (lf 12013887651) (lf 12013887651)) (lf 14564368537) (lf 3227975) (lf 1035922479140896812)) (node (node (lf 97318390243469) (lf 9127411720) (lf 97318390243469) (lf 97318390243469)) (lf 61029808365607) (lf 774702701744455704) (lf 9371954894725486215220))) (node (node (node (lf 2214731789) (lf 9150539929242110165056) (lf 2214731789) (lf 2214731789)) (node (lf 4362477601) (lf 13154107460) (lf 4362477601) (lf 4362477601)) (lf 2023635) (lf 918833285130780700)) (node (node (lf 972865490711134356) (lf 16845438984) (lf 972865490711134356) (lf 972865490711134356)) (lf 16107962572) (lf 3383707) (lf 1144030862041055260)) (node (node (lf 99517413499013) (lf 1130507971483648042) (lf 99517413499013) (lf 99517413499013)) (lf 14832853197) (lf 3318163) (lf 8855256909476329340980)) (node (node (lf 7449468967) (lf 9395847180) (lf 7449468967) (lf 7449468967)) (lf 62129454243913) (lf 7084324427007554584600) (lf 7822284278442500816950)))) (node (node (node (node (lf 2483101701) (lf 981890277923356730) (lf 2483101701) (lf 2483101701)) (node (lf 3557072917) (lf 7010456384819777716246) (lf 3557072917) (lf 3557072917)) (lf 1630361895557480490) (lf 8412580072309605793816)) (node (node (lf 46732801187861) (lf 1117015860944044104) (lf 46732801187861) (lf 46732801187861)) (lf 125907840311491) (lf 2040055) (lf 4832313372)) (node (node (lf 4228128799) (lf 1130531059751780372) (lf 4228128799) (lf 4228128799)) (lf 119311307415701) (lf 3277079) (lf 1117024657037197340)) (node (node (lf 15637717129) (lf 2056286) (lf 15637717129) (lf 15637717129)) (lf 15504023779) (lf 3457393) (lf 9150449850652492824628))) (node (node (node (lf 73735) (lf 139646433034298) (lf 73735) (lf 73735)) (node (lf 1107989974220062870) (lf 10737991712) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 62129856929895) (lf 8265096191712208519192)) (node (node (lf 1237015) (lf 9150593983432754987092) (lf 1237015) (lf 1237015)) (lf 40136939708425) (lf 136905574121688) (lf 1035933474257109020)) (node (node (lf 12886220952) (lf 1130494776672829472) (lf 12886220952) (lf 12886220952)) (lf 53332287332377) (lf 3195179) (lf 981879282807029804)) (node (node (lf 128654404575394) (lf 16845226058) (lf 128654404575394) (lf 128654404575394)) (lf 128108474425509) (lf 3473791) (lf 9371864822732938641460))) (node (node (node (lf 80999653353768227677749252) (lf 1144050653250650170) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356244535) (lf 11140677670) (lf 35738356244535) (lf 35738356244535)) (lf 132506990739632) (lf 94562832187420)) (node (node (lf 48929945329673) (lf 9150639029324633423974) (lf 48929945329673) (lf 48929945329673)) (lf 182524098150412) (lf 140204511772862) (lf 981896874993221660)) (node (node (lf 55528894341157) (lf 1130500274633703462) (lf 55528894341157) (lf 55528894341157)) (lf 123709622493337) (lf 3457353) (lf 9150539918246993887276)) (node (node (lf 1062946280693907620) (lf 7231979435594699227144) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 128108608643239) (lf 864774695634042904) (lf 8855473082258443518004))) (node (node (node (lf 3288604689) (lf 9371927879724791709760) (lf 3288604689) (lf 3288604689)) (node (lf 12953567392) (lf 770118) (lf 12953567392) (lf 12953567392)) (lf 2056371) (lf 1026919677798285340)) (node (node (lf 50031738724379) (lf 137997836664840) (lf 50031738724379) (lf 50031738724379)) (lf 14698586323) (lf 3260681) (lf 1144034160575987740)) (node (node (lf 1368103) (lf 138000118562858) (lf 1368103) (lf 1368103)) (lf 69825498701915) (lf 3514795) (lf 918833285130829876)) (node (node (lf 11215908654132681342992) (lf 7231979437793722482700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 66527500738633) (lf 810731499703140376) (lf 8633941017687197483062))))))
set_option maxRecDepth 524288 in
private def p17446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150624884b28a7b16dc2b845358b5a16aa282c5b70acd13f6260826e89df063c11c410f8116043a274c5bb0b722b7a272caaf11d511de0fd800083ab0754491811b124911362d2853887b314b41ebc5a509f9075608e81231261040658589368003244400084c108fe11cc11e8272800324440808000836b07544b54001800206d21b5c5b50a09091e57a8202836b24444b14001800206d44d281d587b626d20dacafd000224444d281b512660f6c49c41b5934a07544c38911036a2bf4592841912de07b4093836912d2131426185d505120b542b184e90a1a15cc039838100fe01f41c2893f157223ba0dac9a503aa2bf45928001130e071c0da4201953a16020dac3d307ae0f640a58043083207b426384c5098613040da853d0a7e139427485410a6e2bec116826d04ea0804222876f119e11dc0ef816f06d6091c0ae88db077211a458285808487090c42541d580022694488895d07b625e2080c4c3037a075458a84c10056014c0748aee81ff0164021814b157a06d429b85b50a7d03f649e8538800f010c55e4001930e00040e3800100b224445958afd134a261c0f680071266052c55e853709d214fc0da84191275001e2638001035e03f40ef805912222cac239847b07d626944c381ed01fe11344b5814b157a14dc274853f036a06cc00384c50982114422089bd1196067c080890100fa2c6a226c4c30832090c42a40ff898e06bc0ef81ed0986113c22f819f01fe106442a844d0b2a13942a08249040103fe4b58901157a01f456040fd80022444239847b07d62bf44d284c509861d843a18769083224ec07f866880032444595847308f60fac57e89a5130e07b407e81d512ba25e4478807d09de243400d8001058625f44bd8553121a24d459284c50986250408a85350e2a0b3c37e455381d614ee1c981408a6b046c08a807300c2142c2d9850289df03f459841d5898606f40ea8b1481fb130c26080fd038209bc006805301d20a0a07ec911165611cc23d83eb15fa26944c381ed098e2c944ae893501fa001c22f819f03be25340a381830a6a13942a081fd121a13ae03c81cd040507f6015806681fb07b426384c5098613042288981033e077c4a68147030614e4275850f09de03f438a84410e3103f607e80ff00e607f43b044ef8986130442d844110a9001e26288c910ae03fc38b400180360004026818309f2001c2728553056d000629a853b09ca13bc27c855b00012cc648881d5165626944c381ed12ba23c403e8afd126a2c942608273045a06144bf8539024e13ac597c50f00e5075626181bd03aa068a000c00100992cb62d285569657010c0228968964f05140e04abd8296060a496c2890571249e0168abc92231304488827304662c2c4964911934a2cac49384c104de09cc1198987122209d402c81c900f22c9a595c927162a2c044ba4b298a0a16d42a14b218b4a147249ec5a50a1d249e4938b1f134a1304137827304ea08cc5858b2103862ca4496c92d127a04ac491492d8246049c4964b299652261a000c001056d2ca65928b2700fa131c26281910326062c47588ff08be241c557845107a22322593c1ed15ee0104022892a964b015c02c89349643053401a84c708fe11f423d846d00d62bc4113809502fa005c0c9829f0789249e58f89a5098e130423f847d03be2c84137827304ea08cc5858af1012a2c944ba8927130e24dc0f9812300ae11f423d804115ee01f447b802b00d6005c172828e964b261c4a881c512e914662d9851896470124579c07315e613e2590c4c1031209ca58fc4c302ab05540e04b1d898208141374b1b83d2010c260807315ee143c13a84eb04da14e41168180963316cc29a4b178b6a148a58ac4c709862c4e0f081e5029e0702588c5b30aa52c3e260827904dd14a62948138961b01fc09b807315e614a2585c4c502192c26039850f09d614740614b078112033228ac5b50a292c162dd85a2960701fc57b4b01898606f257fc02b01d2014a2c7c5b70b1d144e29d807309de144a57ec4c515f12bee0a5818095f302440884af783fe2bd6039854115e716cc2854af18066019a2cfc31f017113ce279859e95df0a0c13744f18b5613c42ce845295db124426c8a9f09612bae0b98224954312445504ae9898e2b9e105845e95970d1c2008aca897b12341aa84bc95cb093c3334ae3862a13d62b584b509ea16c227bcad109ee16e2564cac909692b86064823c95bf124426d45478b6e151a56ec48f15b913de27b85a709692b76108822695b71d3c124874095b312845674ad78912104c25d4ad5892212d2569c151002d2b4624c84da8a9316ec2a44acf891212f226fc4c10936137a566c01100260ec2565c4b115930e24563c5ab0b5a15ea562c00b00260ab2561c3790281089624782249583080c29a85b30a812afe26084d0957b03bc029451f8b2e147a0a8c15102a6121a55dc47509020cc255cc0e902812ade07a8052956b03c41b24ab381c62ac604480b490bb10ec26844bf891212fa23bc4c10986217219ac33508ee0cba557c90106d22412556c48f02e60f32555c495069612d2554c15503712a9e25983b9154b16a42c1c5b70b052a8e2428477031608f2550c4b309b22a7e2d38a9d8b7616e254dc495096920a6414824904aa1aba414c6c3049e20a254cc3010606005a54bc1550319) (ReplayFast.packedGroup 6 0x2412060c01108fe11cc23e8239019a03b41964073820225d408481a100e626a44dd89bf048a13540da407380e626ac4e1824508322152039c47308f60fac1b48243024e01cc0604127898a09140c2884912e20f544e341098006131426188f912022424122841909ca212a07dc369133d01ce20c89a480072c2c001893680cf2c4427c400380ce0004033800300f607da033c00300fa216c033807301f6263a039c06710b6131423d8473098601cc08489a51352269c20c8197135a0f841e888c68213216c03384c5098609144258109030a1652084c85b00e61314236847b08e6131c0c78197078e271c1f084bb108e21241f8884c80e7019c42d84c5098601cc0a589a4818325944d284c508f611cc26183eb134e0f6c463407390b6019c12284c1098a213c261884b08f611cc1f5884908922692033c85b000601f40338973163e14744c6406790b6000c03a847b08e624340ea8067163e25fc121819713020f841e887ec80cf000c03a8267121a216c262847b08e6130426183eb03f20f6c46388cb00ce110426a82c511e203f2033c4c511390016033827d0009019e23f8473047100162ae876880070304000885b030e2c7c12181f5024e015c01f881f0182061c58f81e700e614342da856310b608bc0fa812700ae00fc40f80c1030e2c7c0f380730a1e16942ab850d0b6a14fc291885b098a130426182451096213c0848005000602140d981c30392071403384490571019e490891912b600e403341f591b6061e123818710b609020c3c247134e049c02b803f03ea01cc28885970aea216c0c3812703ea0e0c12389788707207c2618760848f049c02b803f03ea01cc28785a50a7214342da853f0a46142c2d984f9103e091c1c1824512ca1dbc4d2438388e611ec1f5885b00ae131426084c31096213c08488490006021422481b312421fe40e181c90076019c48c424788e611ec1f581f5024e207c42d8057007e131426084c3070625944bb89a507b6231c28988cb028a11040df81c3048d0e0e0938057007e07d4039838312ba167c144896a870711cc23d83eb024e015c01f81f500e614342da8563103e130c1c1876183821d840de438393060e0c1ed87ec8ec305140e18760903f03044c3476180ae00fc039850f0b4a14e442d8af7030208b42ae451d88e611ec1f584c5098226244af8991131e041e26a83db119503f626284c1098623444668449119103ee4c481851321030607e80c1024a03ec5878126818303f458f84c1020e1d845878273045a08cc02b803f12f226e40f980730a1e169428e80c08ec3041c07e8b1f10b6090e4bc82419372269c4db8185898a130412284d5109d041e08380fd098209cc119880a820f03f458f8057007e041c0c280730a1a16d42b180fd163e0e0a083c0fd163e216c02b803f030a01cc28685b50ac6041c4bb822f934a090c4d4410780ae00fc039850d0b6a14fc291885b045e0914083422f90b613142608241045d0e0e42d8057138625fc12189ba818324ac060894684870a2440f414b848626a2083c1070212000c3b04127824a049c4d540fd82962c3c1c180fd133107de587894281fb26944b184c1029609cc1168057007e07dc1ed80fd00e50e0e093811b1291052e0a589ab024e052c4b2885b00ae00fc262847b08e6130426189a9134e0fac0fa89a505120f6c03988c71196143c22085a51192155c22e82b7058a26b20a5c1f503f2049402b803f00e614442cb857510b611ec23983eb0296061e4b7838312e1052e0928057007e01cc28785a50a72216c26284c10986052c1ed88491196091413284d512fe2c9c0c3414b824a015c01f80730a1a16d429f852310b608bc122814b0ec2041a488c555121716d42b1424189aa09020fcc85b098a11ec23984c1098626dc4dc83eb09aa213c46788cb048a10fc4bc81f911a1099e4ae826712150756489826712ed03ee07d84c1023607544a2823304e524364c1826712311d8612d81b28bab058412881fe8b3f14342da84e70a1616cc29884f900ae00fc26181bd0382070c0068011028a053c4a5801f001201240b0804d010a033c10d82c3057e246c4b6859f12cd08be28785a50a72142c2d984f913062c7c4b8825d03ea00fc26185d5028e1d840e08181019e0044116822f019a24ba478c45d138121564b789c308f611cc26189b707d60f6c42a485b90b6267a3fcc03f13721fe44d948eb8036018a42dc369133506d64df847b08e613041f581b510b5236e58f8974830b06144bb81f3135d0e0e26a8382903f106416a418583e20612405c47308fa0cda3fcc021057e0132060c0d7018107ae285807283cf079c0f5897683f3081c0de41f583ea07dc0fc896483eb25c40fa89ae8483090442747ed898a13044bb897b09aa0da4465476f87b62af2289c5130305090e20c82428abb1314260855d04be098c4274769898a13043fc887f04ca207a3b0c03f0ec10f5e1eb85448ec3007c02445d59306152c4ad45b9807e2c8a0f3c1f103ce26222cac419137506160fc898281fb03f40c2455d898a130440582610fd9031e01f80d7018d152e0a785948207049402b81028a4f15342ae42678986074c0de410384ce040c2a585770a4d16ae28680728b2b130c0e881be8b030f6409b457187ae141a060c0870181159e19b80eb0659154e17d834515c5)) (q (ReplayFast.packedGroup 6 0x25ae27485408a9f0df42a7496986fa0bf411743e9873e0f1a1f2c3e908ea0f924b3c2c31501028e08b80a292cb0a24168495f890a0cda283c37509a1028e03085070145257624d81e692b710c4194495984120a0a4a9c3770b4915ae04e831887af0a142b5420387ae080a4a8c0d1139525364a680d701b6280a4a6ca0701a628824a5c31d09a1252624f81e6928f12840f3450d886614324a2c43902f21da63b4822492870a1415d82b48fe312544a1882907061fc24a1c3c9092a093c34d826910512176247885c928325044a185e9013a1bba4a1c099013e19024a0c6070cfe026c3e2493f8b52160c1db44a389460f1249ec4930961119e17e84ad090d0886233822092770a5c49cc39b076d0e0e2538269070524de14a83ff076d24d624884b092670a5c2dd49318b36115a497c4ad065924b610a80a90451106e21f839d083524ae13e81fb08a924a64ee82bf150524964e98a5b057e29722cec4e70b39248e0b581f49243127c56b449d893a079a48dc3590ec1246609e8282922f1354189491386f20d4c2d6490d84ca2a82484c39b0771241e17d8314920b04f41ca436d86fe0db2480c49f06ba2b3a47fc0c905fa0cc20abc15702b2121a15cc2890572244416a48f9815607d2035c1d300d523de24b84d883a30744479c14f037123c61ff83fb115522961fa83f907e22292274c4e90b4d23be1fd83bb11d72a9425948db952e069a2c3c5870839234622a88cf89e616ba466c36905a1232e01c80b8919315c402f450f804e143a463c311069d01060208b08913b00f400b485b875212ac24342b787a20ada42acb29040513de13284f6909f1e3c12b874a86c70d8c25f484d86f20e52425c6a304aa2072424c3990771211e1c585c189ba170240fc2050505202e0b582248ff302bc0fb47ed86f2134205ec379048102de05e800b016d1dbe22084d8856710a426842ab8556003c15947698906099a3b0c49f159d1cfe1bf838a8b7714142c183b708ca0c4a2dbc48b09a10bfe17f822e8b6b03242d9c4ad066d08ee256823a84870bf412145ad85fa0c922d2c48f09a1168e1d081f88b430ddc195459f81920d5c1984597874a005a2cac42f09a114d61058282896b15e42bd85050a6a0c5423184b48b2704d41c64591874a0e8c00b458d825a0e322c5c2ff0655107e02d805505b9016602d8059083d161e29a85908b0b081413e441f8736107a2c0c05b03d515fe01b80688afb0dac2aa457780ce01322bac11700bd15be1d381f88ad7008415f82b700ce012a2b2c02b00d1158e182832a8ac30244085455f80be14bc09c455d860a0dcc19545578116042a294c42b0a5114e600d811500c104061d7810083b30ec424341d795e200cc0ec81d700d214e42a8c37d091a13422a7c2fd0481153610882248a9701d400d80488a7f10cc2684539816a02f404682248a670a1415a452f86d614aa294c3a106e1141e27185068a470df419240098186147c004445988b2134228ec2e700d1145e00a82ae8a271224268451183d614a2287c3110145076e0ed84d08a1b0df4268450b805e014a043c123010e030a276c42d09a10a2e146828b090d08fe25283c4846f08dc23c823e830300b4029410580aa23aa026c03f0099012601f8048809f00fc027404b807e012a021c0430301018e02a806280af015c08242b7808a0ada02fc05500bd0b4e02d82d2856b011415a42b9808a0ae2061c0410185031602080c485a3016c168406180aa018216ac05b05a9139e2d6858489cb16dc2b244e38b4a145a0f5c5b303d513862d9856089bb15fc2be44d58afe15aa260c5a10b2512f62d0858a897716842af44738b42161a1e6c5bb079911b62a6855088d315dc2c644278b2e15ba212c5970a5d108e2da854e884316d429943cd8b4611a2004c4ed0011041e03d803f020d0f2e24f84bc878f122c1e34229891e08a21e4c4c109c50f1626084dc870713042704325891a0c921b8c4c308490dbe2628370865713141b7432989160f12193c48b07990c8e24583c884cf122c1e54247891a0caa121c48d064d09062468322845f1234194422b8986108a113c4c3084d07e6261842083ef123c11341f5891e08aa0f3c489097507560188ab6836b000c48041b3800623ca0c3c003120d06160708138820f160402440e381c62c1a080c3ad002d03fe21d81de81fb00ac02940fb800a130413780fb040a2c0207dc127000a041c07d8101098209bc262847b08e61304261820b033606841f189a501fe0da446780fd088a231a07fc96f12fe245c4ac89c103de072c1e980fe820f07f458e800481f704040028127098211cc13784c508f603ec10581a107c6269407e8441020d03ee1b480fa8307015403c81cd004a017a07dc0fb12fd052e009800b0561001658589371326001458f84c70296060c093819103be266c12284c5130e267c1b4873f038a25420c1c8db0009052e0028195024f000c47b4005800a24da084c03100a500164c980051335041e21f88ca81f710644e140c18086060a039c24d0d39001603980fb000901ce49b8073035e041c0ea854b12a600944b28043134a26a402b84c3038205144d3828907b6030449480870012139c2da85551259030600188f900e6130c06081c0820f202c03984c303820304239847b07d6000c26284c111de242447f84e5020e) (ReplayFast.packedGroup 6 0x1f3a4a8c1c103c5253652889fb039629aa23bc94d139e25444e441b388ee06ca497c5b5125d230604880cc90bf217c41983411085217e19e88c08e6f0934125873683e308240f2410383e20914081481790be097c40b49e386720cd23eac2bd13c50d263ea834891830d1c41748bf895a2bba450c3c7090608923a9c755067a1d4a44bc213042a005a3b1c217112d1d6e3ad876306761d7a44bc219002d200e401862d0696225a401c345067a18c2189c46306250d26415826510050cfe19f8b61069222fa43bc4ad0612086424347f78fee2302438c92f095a121411c45b58b6a0d92431c86310d621dc19d888690c721c440ec341067a218a3fbc341067a22823f9c81d04ca1fda3eac26304c21fca046c08d011e121a3b7c4b30a821f522fdc25d0edd17e62fd8341068a17e22fdc753069a17ea5c3c4a907c520561cd89368fcb124424a881487fb0ff43f24b8587e623825c1c49511d52e065bd822496ff064c11e4103810a040a1fec3fd0f61260625484870752260217cc29105f12df614e822e96f705940b8801695c312b45704aa5860e216a423c4e10a0515ee2588aa51211139e273857a89b7211c26d4b79873610725a1c00d002202e25a0cb4304a22d025a1cb430f31226601980b886930d2444c4b77860e121a5bac5150aa92dce22084d896e30b3c20d4b6f893a233c49e4405886210125b6c431064d2dae149897896d311042294b67801a00541564b0f961e06ea1b6c2fb06d92d962078175064d2d8e14f8266867f0cfc5b0489f867a0d041a286308b0f161c259433f867e0d0c44f48c191820d1c44d432f81c60cba438cb6310e11f5624987e28f131e243d887d506761f2a3c4cb650f120d1c3d24b658f520d043e14b63868e21825b0c6510c6a0cec323481389221254249881296bf0e940b3826696bb10043d64b518956062c1cf840707c50be617c8240893b11141fa84528817102c24e43ab89560eac243473196a21cc25adcaa509612cee1d28167078d245e254848691d723ac49c4725852e24ec2c4c9170b1119ce339825104b22cea333c2590ccd19ce392867296b3095c3324b57853216ea5aac09b0c1d2d4e235846f07c11cae395825b0cf12cde59b858896a3096c3404b4f84b619fa2cbc327078e0a9c2cb4b4d841609f25a5c34116930cf43674b47895608f25a2c09d0bc12d0e12b874e9683094c3974b3f87fe24ea59ec4a115ad2cee12b865c8ce7195c12986728ba7124c2e9472584aa1c92331c2570cc5199e12b86668e4b096c3924035806a01a259cc2510cf91e5e12c8796966f135418c4b35835a15940f24405873e10141e347938cee09543c94b338922174e1f884b28b8f05bc0ef45c38b86096412585c68b87170c12785d29337266c19a464b826604bc3254b31849e19d257dc3fb07fe1eba3cfcafb0f3d2cae1fd83ff0dad270e4e186bc8f231e44128824b10312c9e009800f01712c961838016963b02742a94b1b840e079226cc49904c6136258ac24f0cf52c3e0ac814f078d2c2e34082550f3524f61fa893c9613120423a832c95f7096412886c48f3f1a1c12a879e951f16a425b49c795f62a3a26bc205138d125e24b844509ad2c1607a81409603096436d4afd9202050257dc25904a21b1a455c441089222aa57ac09f013a17ca577c309090d2b8e18485b3819616ca56fc5bb0b5125ae1bf896a958f00f41584ac184b21a3227ac4f506312af619e8318955f0e3456384b68d0726bc34148b1840a0792454c8a911612a5620383c6952311045764a8f8d1209543d0417b854e05ec13348f7888a23da546c33b067a1b62453c33b067a229a502c491154d272e2d484b0938f05bc0f249ab8d3a26aa4e1c1310c3d27061278672937f1e643cac2550cfd1ae63ca825904a21ae23cac67904aa1e524dec1350bb11e2e3c5824f0d0926ee12585dc8f0b1e1412c89b984961a9a3c2c785049e19f24dbc9b3136b092c12c86a2936719e41278780935f096412586ac8d3b094412c824b0d391de624884950ef126ae4d589ad84aa0924338478986760cf43d846838f12093c34149ab8ce6093c3bd47918f2226a6124877c927f19d4127877c89ef126427b455f80ee157a47fc3f1127d061603d818485970d5c47f4063804a018a0f7c1ef0595119e246846691e30fc44784575804615d2292c0230a49269e1f78848820b01d408245a38856168a28ec0330a39269601a817c933f0a4405e499b925e038a4ccc59b08a9264e24183e693230e8421583c68c03092c12486009097212c124824f0d7110665428a89083229aa4c7c5e30bc20d042f848d986f20c92457c3fd07ee100446c48ad915222bc21f88b29153111422088a8914b0fbc1fe83fb1159228e45388a51145232600d88c8931b03b407e4989805a022407280b4930f198433382990cc5260e243828b13030eac00b48c980ea2324024497f885a0eb40fc497d829a063249fc493073224fc259497b86fa08ba4bcc2fb062511c6238846b066d07ae0f681ea92ef0474061c083018525d609580c28a4b045c03b806089c7138c292453f86f614fa051c02300ee028a4b9c329090208ba4b8c96906c9018e0e680628087051c021496f824e13424b6c36914090b2e4b68a8d05962a3a4b6c2c705922a520f7c2bf058a0b0c548400783de001a47fc4ad11fd))) (q (q (ReplayFast.packedGroup 6 0x312477c583077515b6588856c80cf019c0de48d383621c2a060c1e90181229e172857e82bf123c244848d0f12122c3ad815f1186229c46948cf8c5a1e9404c86ca8deb1bd404e8686917f0cf41a2864e9113009c5c94587873a10fc1fa8586909310fc229474783f61302394c2690b091c162dd89ca8a2f003428b46e186fa0a8c12046c7917e005a283c48d098a141a2eacb3f06822d6a2a2c91306f20d4c29bc03b0481113629b844d084215142ea4327886e0c9a349c08b011e0dba332c18b0349194e14a83b68a5f233c22b413b80ee045c292852f027517ee24687ec8be704b44898379063e0e52088c36702210a3614682ae8ba7047c50f45bf8036012a2dec24b0e8d0ea61e083a88b3b1c0c2f581350d7d166e36d86cf06fe1b3205cc02d0171158e2b188890c5204c436345638ac61c2c09786528ac704d409985f289a710c45cc443d873e2a5220ec0fd034503e606480f887cf02bc0fa420384b21ca2026c07d040601321d4c03d02f90c8e44b8017014a07da11bc3a907cd0806218817316762ab41e38229051a00ec0528016838f121423c8330838b114c2ce83b683631aec0e2820109a6071c384823703621c1a11bc20b082614d425f8b05035906c63818445046e07ec102866506461b8421b842d0e021c141f781b113310c8e381823703f61114191870508561c041cc83ef08aa166c2c18849076d0c8e16b8703046e0814332844f082e10f420881e708f22bac5cd423784fa0a0c12e88f70b7e08dc380841103ce12fc0d6847503aa0c8a0e3c4d30e06071426786bb0bf61c1c22285d3087210ac21b86650e0a1b841ce856303f609f412e88f70b7a163c0e3841c8ac70fd422284550b36163c20d82cf0ac61be22e9c4d30e0607142fd870707ea111438084f10ba517ee21a8431085219943808705089206c42d48b3289a7071410086bb09a617ec1058409169a06940c582728bf71aec2fd81c48363163c5bc81b10d4d17ee383840b0bf61c0421b82f68bf71c2424883fb0a82169c54e86930cca0814217827d0bf61c12349c24d0d4d080635d815d12521c04100870308161c2424886930e0e23bc1fd8aa707361c1421686e110930a54367469384021c0c2058709092210a4382839b172e2a9a100c2010e0e10d433286930e1221245cd4201888a0802494c4391251212629a841303ce12fc23c81f701e20502349c3f1109211cc2d78b32846f11141f78a50838b1aec0e285af0b4e13cc54e823708161c0c349870112421c1c1f7844511ee24dc22a46938822079c23c847515d61a4c1e34237846e1a9a349c67d02de2d6211bc2370e021aec49587090d262a844dc8b99129a1c1a4dcc17317451a4e11b870104ca1a4c13d89b8929b110422287050e060e8454a427b82e6153211bc23704f524de12e8ad084f71a9c1268664846f1aec49b8707125607142d38a9d0b5e08144a688b113e21c14353823711ee15bc38142378d760974132869304f613c422287030316068c57f823694a313cc22949f1888213024a6c16b137124de26989370cca25344dcc9b90cf92536105816b04fa15341394937838a16a42c18ae70d9e1c242048703073224dc370892b04ae23fc424867d052e0574376822506fa11fc2d2492b8e120fb4495870107f62b9c383492b8e1224ac5cc870692570fb41fa8703073e0f1c0b7892982e616665cd8664838b2bf4332892b129a1c1c0e285990e1215045d083fb0e060fa438045998816079c381847908ea08941e3867d0e02057c1f78a50838b253438383ed0a821c2420584110e061c043678399088a07140fd81a108aa166c2c18929076d07164a6870707da1504384840b0e061114208870115fa24ac2cc8455172a19940af81cd038a19f411281f504262bc40dc89f08b33166454e88f704ba09f24a6c94d07da104c2a08708929b24ac5cc870104162bf44a686cf07e60ffc381840b0e11253633285410e122e3c0d681fd12992e6610589a7881e117a495cafd0cca2e64381892b0e0e269c38485d3173d269e105815d0cca2e545cf492b97321c0c0ae8afd0cca11145ce870104030fbc4d382010b0609742cd892a9747092c33e4ba187ea15025cccafd0cca2e645cfc701173b05cc5cdc2570cf92e662058b990e112e56205870304fa097410087070826117a100c8f70402269a57ec205172a1c2457e8282971f102c5c74b95972a1c045ccc541172f0ffc3674b95840a05bc0ef8b950e1215041f683c7073e1c0c1fc86ce972b102c2088b8f928e254e54b81a489830e6c23984c1171e0ee2140c20905010c5e2628952843f160c28283bb043e0c5a0dec2890569015e042811b00ad05660de81b902b207e25c9c28505760c4414d4b9182de068a467c8cf09652e3e5bc815d035e077a5c6c4350412117a5b2c06903c92b460fd827c93cb055c0e0497781a225da4d6c43116c905ee21d817a8fff09444d6406380f2018a2bac0770ae905a621c8168855b00ec1564215842a07da1afc35f11b11a6634c82550ffd27861af890489d313a449a47d586fe2b420f7c1ef13c21f544f24b8b81960cca5c4c0cb047922fe3b188be96ef10c41538b6496c30e8c1508328962f10c41548b6482b706240ad4aef962e13ea0b4c3a502d20f1a44ac03b0171205e40b8894860f0c1c14749fb895a2dda3e7c7c312f2) (ReplayFast.packedGroup 6 0x1a7c418825b120e2dac39e46db907e093c36d47e996ae1fa25cbc5070cbd2d5e127868e8e4f1c9c5ab4b9596621d1a5c2c6d90bc20d2c3674b6d86aa2b625abcb850e792d1608481a8907b2db441e492b925606b23d5c09f1689180e3d582590da1027e04f809b0c0518ae14c862a935309444d44a8f90d6095436c497b85321b22382c3fb151d1196232897a8a2710ec289458985321c1423084630b120eda4e5cb5713952e4e1a28a8e971f217c41e4727849a1c9a5c2c2570ef92cc61258b3096f309643be4819903220f21f1c3e3049e2caa5b6c83507f620ea40cc24f0db11d1e3be82590d3d1ad635a881888ab13cc3a384548d6b092412786b4922f0fb45c648538852214a40cc91710312dae04b8922969f0fb40b5820503ea06b4594c92705052a3e5ab8a8e964f20d441e87e9106612543824759907609343ac4b23906e09343ab474d96460934124874c96471cf41298818890f040424344ed826618c214dc37709d90a16142829a914305e421c88a095df04f413f4a9f956a0a0a46cc8d90451194e1a2809b0ca5236624288d885ff0dd417f48d187ea124c21f88d080db01b402543ef87320fbc1db46678cce2d3c39747f986ae1fe254dc24f164d1fe63fc848508f20cb2516c1931251197e126865e94471d0412d86a892e710dc151837d12e51eee0aa81de8adb15b43e282930f750fa621b83e8943b0f1413949fb8496215a488c4ad06662aec23e848506191e4e54c822e861b27ec363430b861a0c2c00b45878926161a343c79304a22daa275c3a109d5174e127824b0d0d04a620a81ac824b09643ed411d80ae2bbc46f411b8236048c08e81291459046e2e9811b024a288a2e9c5d31439238e03e803f03da2c8a26cca9b153e13623aac341067a1d52305c94d0bde027c30548df803a01ec06d804890f3237c47147cb92ca24440de465385322cdc4bd44eb82de22920dbc3f30732194a0adc1b7075e056a031c063165213aa3c0c16f040e1bd65b688a703c908ae11588790dee02643e6467b816e151405940958196025231ec16302da005a302c67b0c7a027c30246478c8e2de42ff46478132026c3c040bd85fa02f2306c60d0dea026c04c87ca8c1b191c2f8809f0c190ff657d83fc96fb04d409786a696f32de4351809d0bb92de604f80990c2d2dae12c86b68c9f193c31281330bdd2d6e2b281a284c3223412887da84bf098412f4b59904609543544b2796561c423c5c78b04960964357450d87f6100441a83e3849e1b421b7c48308f205541f1410b82160dba056c48d0a19029e05380ad002d031e08e80c6862b123418a4adf885207e2569c43b062d0ea61be8b7c82a7054c1d445bf80ea16fa11bc4a9046d015e089805683e310d40f8458b86ea162a2a2c2fd0a89215621a89508757085c1d54817902e06aa03cc03915a5017e03c885500bd211615e88448e0b0a6419e8704916b02bc45a49e195be12da474c49b15ad239e4998a8e91a3234425948e586822daa470c37913c1171e21c82050b8d237e46f88e10892239246fc441088a237a471c8e311d210fc473444d828e073403c80250899047e090811f09d12b3e22281c4872b0df412042b1863e0ac2197c32f07291c9e1258726913b10c41e347a59472289406b89d28cbf093c32f47a3844a11e4567474984961d2232ec42b1139168618285a081bb0374287464392fa0ec4566800d016501ce039865d0492196a039c25300e50ac601d8b27056117ae008801516ce165c158456d8f561e8c14c87a4869f17ac1a7809b013e18221a7c64301321f1a15ac387056a15b41a745558aaa0ad21c0c38707012d5615f857703792b860c48ae0964b023c5924b1b827a2562283c4350a0d23762c881791149235e0198068915f09643eb48a3914622bc46e83ff07f2235a46ec8af16362372599c42d03f12c6e1d988af1709151e1fd8aa0877303cc0c042218b06151c11083b8960b10d40b68b1a8567130c1594aff912e08a24bdc299076d0a96152897a95fb153401c8adc95eb0844570424594e229ac1228a3495e305ac2a644ef84221534277827c92fb004c00780b2929b253404d809d0d09253637980990f9119ee33d86eb01321f0233dc09b013a19ea478c20904f907161f7839903890a3621485a3051a07e2370c2fd0dc122d61ab85ac87ef10fc1fb8452914b10e4133417782ee02c4114443d887205bc21e48a3914623c445288b4913f10b42b7489d8742099a15bc2c5056d214e1e2847503f1204603d80e10095200e145889c8c7f03b4084433f867e200c44f834d068e18fa2f1c5e30bce0cf42f847fb844a2b7401c80b48fdf10d4103894c84bf2044447825f10a5098613087fb04ca208a130c26304c21fba40bc97d03590d261a4881690f308ac32446018c02184c12885fe908b0a1415b4681806602ea2f5c5eb0de20274340422b95ea2d54344415982b208aa404c809108a097c43c455f822a157a48bc25504921a7a433c867049220da18ac2fd122d0bee17d809b0629135e21c84d695a304bc503499388f2264a553c2fd06a60cca2cbc4370b2d2a5623c822494a310dc1944a1f81fa07924f8cb5b127126e61ff85d48b6f10e42db499980d2078a4a6c16b03bd15c614c893883fb074c0fe41058ae2041249bc48b091224ae0c5841492530fac20a48f78106)) (q (ReplayFast.packedGroup 6 0xf86150821301610dce1b981e4873f03f40d3437381fa06b2130c261087a09841b9817307da0e7c54a83e087d305cc1f443738e4e0dcc200817486e7098421e840482170dcc085440584c210140b9836f86de0934127824b0cad0dbe1b7872304b2196a1b7c25b04ae19c2130c23f03de12bc15986c70802098454d885084c31d3c13083ed02d61fbc1b7822484c31d3c0f784af0d8e1d943b382b3080209823b3c74f07da10d4103845e8ecb07bc257891705661004092423384662b6a3a7c1ef04e61d3c0f784af041e0ffc56d81ef095e083c1ff823384a608ca3a7c1ef095e083c20083ff169a1d9c12688508e672d04363c1ef0d7f12bc1ff82b28b7b12bc1074191832208f22d9c85707f220ea269c29f14a1080618486e083df134c10081ef04f62d441e3c3c707ea2d72269c4d308020fd40f78b510d7d134e26983f90402092c41d44d384021d3c4fd43c78fbe0fe43d742ad84ae092c3a1417582ea1ccc12d8684854722fc45e834b0c8905d612b85bc82cf05d40b38016846b0a7c363420183de10c41f6878103de10c410082f5055a134c339420183de10c41518201055a08d41f681ef08622cec2578339067e2d8458b8a990dc2005a156c3ed167608440b98aad078e08a41d180b1055908d60f784d30f2212bc0f782010e9e134c1f6843116760fe411a8b61162e2a642d980168dc312b45c5423582860d9405b834f046a2824194c59d025e04cc326420183de0ca410083ed0ce616d6218878084030fb41088200865310c41f68ae683c300d40f042a3854607bc21883ed16762ddc19480cb002e164414f895a86532ddc1f684311676122c48842a38b6a12bc0f7843107da0d941518973064e0ca401c8ae30b2116d60f785b506ae1b822dac1ef019210c424583ed0b6a2aec4ad82a7167624422dac1ef095e10c41f68765053e0a9c59d8017061216d23b2c1ef086212bc1f68329090216d23a7c1ef073e12ac1f683e08d7f092c41b469f8d3e166a11ac2350d7d1d0656688768e772bc403946a984aa17a2347c24f0d79152612c86a88467093441141ef846607bc12882490f0e2bc4129874083df07bc411824b0f322bc4347423784a21f8a11ac2590f3508ce2a483ff07e2219c0f7c23705e608dc105828302821d3c1f6823704162b9c141873b15ba249c0d58235046615340b28211099615245748b8d014a03c440189e303de197e32f876510691df617e83368e7708dc1f68b8d0e751d961f883ff0da6093c41b474f969a08da39dc72707fe199a039c07304aa096c127873a8db700cc0f240b181621b6a04cc09915a102f62a280bc8a6f14dc192454987da062c1f24231892208c2286c4cf08bd0ff62a28353017b0abc05e4237895e228c256850d07fe12bc1f6818b046e152441e824b07f91cfe12c86c28e7b092c35746db8152005a2cac5950cfe092c35446d584a226fa364c2510fb11a7e12887948b37166c411468f849a1d3a30ac25b0ec91436286871108021b422cdc24b0f311436286824f10a1165612782590f0d15261088add0a92022411e454996f61532297c7d904b21c32092c1250e210c5e18b87f488fb022c05a43e383f614ba1b6c6d304b21eb2197c29911d50c561d38314862f095434742b3841e2062140ca8f041f083c35a87e907c60c5c140832f0566093c419834b0c2a1fe45bc42b3865e083c35a87e907c60c5c1408495049e0ce441a8379091a096c12c82b30e7a1df441c843509a22d3c23e899f11d50cbe10786b50fd20f8c18b82810d3e0cbc5c287f916610a0611f836d049e08fc1b68ad50b6213742d38a9d106a1524419825b0e7a141c41887d50e7e097409682808a930de456a85a90b06123412d873d056620e41cd82590efa2d3c1db853d852213de1a980bc86db1a7c27b832f172e166a197c37905fa16544894317841e1ad418b832f049e20bc5c783450c2a096c58d873c865f1b2c34f832f068a263c58d865e862f0f8c3f486b5041e1524127820f0d6a1fa41f1854915aa16c426e85a90a7a141441a882f04b21df412d873d086a1b244198b4f164e20b418b883106da1cfc08989068d932c6c30a809b05f60c64418829915a620b22a4c495047e1b2c368869f09ee197c21a8b8d0a920fb4367859b0b121b2418b8b308a932e341f682f513961b221f1c23f0db50cbe5a486ca84630dfc564420f90322e5411f86db0d6a1fa424a83e30ff20cbc32f824f041e099436b86d1165624342a084410b4e1b542a4842f046205fc0b585a5840a1074458432f87c61fe430a85a506720d2c419837905fa0cbc48945a5847e1b6c41e83e30ff218542a085b109ba1a7c12d873d12461694419874782620e322d2c37905fa16561a9832e89d3130c2ca43e387c62cc43a383e390320f8c11f86db0fd21ad4274883f049e093436586d70da2169419c833d068a1b3c4c7837312091696132849913962a4436486d506ee169241fc23f0d6a20d4417883b0d3e2bb4382825b105a2b4c39e4751888211522d2c4c5091e169414d842f0ea113a640c84e907c70f8c41e44e9847e1ad42748aed049e1b2c54683450d9e20fc4c74aed905e217c1a28615107f09cc57744e9847e1b6c3f48495107e099432f824f15da13a436586d70da211042cd89cb0daa1b242618b5786f6217241fc7e9092a12c42d48505105e) (ReplayFast.packedGroup 6 0x95412885d8881f01641a6879087bb13dc14889390da90f2612a8b3885f71e5c35d420f841e187a119c61d068e1862107c53d11d506be09781fa82ff0d94196405980b21a6402c82fb00b206bc0bf820f04c208cc3fe8801127a16bc279884885f7165c3464233896e16bc27982550c06212434d41af82fe083c02c8261081e1f9425b81af0b52160c12a869106e61a520d7c05902fe1f94107840f04c209541ee869482ff01642c38ac10ee5016602c87950d8201660398261035e01640bf823305f6083c12a8495096216bc27981730bae1d3c42486f084670bec02c817f04c212540d7820f096216bc27985a90a0a08cc4a2829116d60c6217dc05902fe05cc0bb82a9054224b444b8b80835f05fc02c820f081e01ca0bfc673035e098424a84b10b5e12f40bf805884d7182c4a6864482ff05bc21e841d04aa0944363817f0d0906be339826100b205bc21e841d092a12c42d784bd035e17ea119c875109221ca02cc059088608ca04dc26b0791016604d820f0886016411f82550e1a1364389409b88861b5402cc05904c2125422184b10b52141434f86bd0c3e026c18c82fb10f621941498ad310d914be24a89b90b79110e02c849504c212c42d4858306e72cfc2de405990960dcc039868f04c2016424a84b107bb16a42c18939052213dc3f385bc80b3098424a84b10b5e13cc10780591116110c1ee88491119110e24a84b10b62137444085890719016613084b10b52160c49c829109ee163c02c85b109ba16bc107848f0f761ad430988150d6e0df421d84431052081c29784590883000400243738ce61ae413083730daa125425885a90b0624e4148825109ee17540a1844112d216f43258181139d192e15f8a3e8883160c4d483e3902a1a1a1b9c261092a12c42d485830b3624240ae864b06e616f42208687087617ec1f180530de9192e2d485831212057449c8291095e192c4b4841d0b7a10545408181057e276a325c5a90b0624240ae841d0b7a1a1c220c5af09e616a42c18815111a114c220823f111d0dce103843508120dca20ec207086a10722fdc73f0f39103e207852e8bd32a5c0d145d783ea251404b829109e9027e04f87ab0ce916d612a82490d15165e12a82530cb1161e12882550cdd10fe12a82530bad10760ef81e5152e10721eec435073b12341bc85fb157e09b400241fb8d8604d438341af8d8e05fe1ce8587087e23440d783dd03f607740bf841c82ef24b446e88a5090605da2c4c5e90c96270c44040b1890a02c2269c40f0b69131619e85888537131414d43a98b2e0e8e1d184d286030c041d4444d83d21132335c2110ff5186e0108b548bd700342f5438182420e022e4c5c90eb517a635e85e9026a1c022eac255137a19f22e4c7530eaa0d1c3ae446388c6096c12686ac88c71d14127866a841f083c2318073095e10f40b58af107ce212c1a0828088c701cc1078261095e10f40b58af107ce1e64425868f05021754231872488ab11541a283410c31115630d834d10c1083e03986130f3210f4347820f15e205ac13086b5069a1f9c3dd87e5155612542d485af0b6227c42c784dd052a016435b843b08861d9c414444389e60d340e18acb08aa115c1c68121088601fc09885c915ed1f9e309834d04aa09245be8aaf0d4d083e39c884b041e0d14309c61304aa09242ee420f909610f43478af104c212bc25b820f0b511ce625485f785fa0d4c19645df8bbe096c2fb468d8d1a096c39c420f9266083a3f2c7e7049e1a32309c5df049e184a3ddc6bb049e20821f4c40707d11e1e35b89cb10951ade3c3881b049e1ada3ccc7950d83209c12786c08ecf10243b3479584aa0924356478784aa092435043e3887601941f181e48f0301944a8476b8a821d442d74639852e0a5431c4767886a081c50f81a68ecb2d3425182728eb308fc139464986820d343244757852e0a54420472b90121fcc13182490fd512ae10884ab031608f424780cb154a2dea058c21301620a9444b4323912e0c8a181c48506060c045c0436d86da1caa3a7c6f304aa21d23a5ca23049a2b92347cb5904921a3a191c32300222e023a1c0af1225136622484d88e6f05c447c44b5826212d41c647318aca236a391c20512311b1e3638b0a8deb049c2a8404d83d20132369c7d1067a1f12363c24b04a22092334c4950926203208ec3690239198e12887c6834f1eec0d3465f801a058c5b2465b8cb619a412787428cb7096c12686aa8c2b231419e88d48c071ff412a86968b67082c40b43f984b61d2a1fac737109d0f1e1a286ec86db096433142ad84ae175a130c4af07da0984156836d11462284130836d078e0fe41fa875887f31d5c126865a878f09841b684af11460ab41f688a106da098420083f90ed609342d9436d855a0db41f683c686db0ab41b682610c06197a1b6c261055a0db4301c1ef07da14be3f7816b040e254a1b6c3ed04c20db415683c782e622742418aea86db0fe41ff86150e190ab6130852f055a0f1c12c86c683c307840ef42ad855a10d4297826107da0db41f882070da6180a297c26108020fe429787df049616ca297c2610a5e0ab41f685b48daf096412586aa8da705bc37a42ad855a1c9a363c6d307ea1b5a32dc5b307ea20da156c26107f20ab4398452f87f20ffc29740bd922625f405e465788761542202c7f10fc9)))) (q (q (q (ReplayFast.packedGroup 6 0x5c439b83d102fd063e12f83490e56063c1ff8297063215a426a84730b6212c423083b682ff05c4039816b1016084c39b81b504660bda0bbc17702fe230a0dac073101606ce241842f03f1042e191830b0026042a0c7c34906821caa0c6c18d035105fe1498297117505de14a8297117104be098812f110d04ce32881330c4d05ce276861882e301cc4058923090a11e4583833682cb24841b2414d86521882039c02f00e5035e0dc83708153276c52280d7145100be01780a9029a1fe448c835b033607d41128989038d05362858053005a07d20a3c1dd03ca10bc4f2402f8152051c0cd802f029a07dc242847905062ae455b8332829b02a40a3819b1651051e11280a903ea00b402980f301ca071a07dc40d129102a6054847f01f60892054c14d095a02a40a3816505062464553866b06120e4c3704165923215342568211091e032c1ce82fd09ee05444014147829a12b40a3827909dd051e0a680a9028e05941ad80f882cb12b4108854d073a063c11e414d829a02a40fb875908f21214577827f042a0cda0a6c759015209fc07183930669051e1a9884c8153049c05440fb800a06d40d9818f01f502a60548901093e0f2c0f381470a9a084421f4147815224041ee849f03ce24040ce81f5044a2c1c4af40b18c2e04c435140a981622bc4058821115fa2b742a683e1091e02a429a80ad156a2acc0a640a9828e02c457e8add0a9a123c13d8165015205c43a0866b15ea03240c784ad164a2a7c19841718422123c57e854d02ca0c341d68481064604041b286e08153051c058827b082a228c2a6816504222bf456e8467015204040df841908c5051e05884ab0a9902c605881470a6a0f8c0fb848508f20fbc0bf41478162051c1f0817115d610540bb881702e208940fb8aeb114610540b9880b094a1054451815d00720acc0e883d1053a0ce41978419073505de1f080b1028e05c411281f700722bac451841502e60594592840e82e70d9419f8a8682e311e4242817f0e6e0c8c0b8816b02e61054451815d07a20cb41e28339065e21e45444171872a105420d41478eca02c41f0814702ca05c40bb81f7090608fc1118993031e09ca111c3e9095228b20bbc4a9091e088c5928981014a05fa0a3c4a903ea0894242840f02fd02c61f087f9028e05dc4b880a901622dec066877d08ea0c1a058c14702ee0bf41128483051e02c221fc39d16fd0f861f082f6881f103c19b441b844a06a4109818c865f204c197440f81ce0cb21f0c20b07c10fbe1f181f7090a11e42b343e381c62ad419a43e185060f741f08add019203c419a43e18eb209f21eec14105050536256823d029a244210ac0e3042a03321eac62f0c6e0dfc318431589860c521a1c5f90ebe0d0c2fe432f88c615ec3a5429d853a2a1a139c27304f90c0e181832e87a325fc19140d994c2036451243cd885e22c21e4c3c907a60f5454143c994ba0f44533439f80ea01ec4f541cb949627bc0e58a56872b10dc14f8768864b007400d89e6860722b41cf429d92ce276a0bbc31f053a05da0a3c37d06060e54192829d015202c45c040c1828e113406042e385c615421cfc8ab116d0e7611281f700722ac21cdc71b04b61db21b9cb3707dd0cbe45488b285f71d8c233421f886a087a167c23f0f65087e103818b08120e7c0f2405980b2087a119c06910a9087e2da87e480b301643cc420f88ca087a057c453071a0e2422b81ed02422c3202cc073015e01641198179041d08ce0578059041e08cc17d884a841f1ffc0398059015e083c167817982f202ac05288dd053e0c8a0bcc179087608a4197848316c50cbe0bc822915fe120c0bd42fb8a5e1a3a167c059015e083c167868f092a26e435a42cf909608ce1be88b4841f0e6c34e877a815f01cc057820f04660bec24a8261096616a4124855d0b4e2a742c78255047e0cbc16786e8865f2dcc35742cf8e421bfc167843d08361c6217dc4d30467125413084b30b52016405782330e86212c2c183730d1d08ce24a820f04c212cc2d480af0466160c1ee42338d721a1c24a84b30b52160c2b886d4841f083c057849504c20bec2ae884b0d6a1adc1a084b106820a4c13085a90b5e14142798233047e2da44bc887e85f70bec057831700b10bee107849504c21ae434382fb0b361e441a084b10b5e13cc26985fb16d208fc4e342fb8d721254130832e846721d4434886f11ca21f2107c0af09ee0a4402c874304c22e0c2cd8439073902be03982fb041e01640578255049208cc353833d109502be40e80af10950bee10782fb07920d1c4d442fb841e0bec1a387908737092c4e0420f80e6083c26982f6841f01cc107805904c21a3c24a80af0f0d083e24a8261041d0c5e18b847f10150c5e2478435124605ac103853f01562d9217cc39b076e0be41e6423380b202be0578922841f12c42d485830f220f8c34f411982320e320bbc0b103ed016602c84bd0c4609542f6405982ee016430882550bb5016602c834d062e05de1078177087e05dc2ef820f82ee01641a6874c82ef016425784bd02ee083c12a898e841f016422a8177881e016419c8233041e05e446c817707c20892107c233097a1254130820f096616a42c184f7052224e4354420f846612f424a8261041d08ce25e8059046609542f383470bc112f602c834d0d69103e20786008887) (ReplayFast.packedGroup 6 0x92c05881b682eb1c1437b40b1817a1a8425781790e0a02c20b5c0bd03ba001c0aa877902ea05ac3e886d30c0e19fc4a084b50f8905ae1fd82a304d61f240b587bc83cf001c05e82cc83bb06d40ee80ef817a09d412c88d3095e05e40038155096e16a428281e712821bbc3718abd052603ba0f3c4af017a09640bc84b70b5209d4469820103ce083c37b420182aa096425b85b109ba16bc25d85a909ca160c10086dd04e61b2a100c4b70b52278449980ee83bb05d40dac3ed04c210a45734175800e1de400380bd02aa12cc2d884dd02ea1f4436986070e8e19fa0bac0070491049631d8641052618ca014c639005102f6092854d017a1c8c1b740bd85e604940aa84af036a02f4092854d02aa199a05ec175024a15340aa8353017905d6179812503de15340aa84af02ea06d610281b51256068a0dac2050aca014c1e681dd001a070207cc13d06b609fc07c820100a202ea0bac36d042a239c39341618f9a1efc34481b50c1d04960038175067a0554092830702c21f6a0bac12502aa1afa0b5c29909e904960b58739024905ae19e815502d61c8c003825502e909260b8821d9366272c156416b800e05542ca821d0496096412f8281136a05ac350421d800e0ab41598b93136506de12c86f30bde2e4c3734125836e08940aa8125051e0a742c582b9096616a42c7824904b20874387870d0dc62dc437d421d84b20ae425985a90b06169c1bc833905f2087448442f98e2a14f447f4249844a0a3c14e80070d06049419e82b9096616bc279823f04910ae611f8812851f06dc1128723000e05c4140c9b5068a0c2a0b8c2b3068a26ca092c007067a055420284b30b5205c409241b7844a001c19e8155051e0a740db8669096216bc27981250502096438688490e1d0a0625885af09e61f644248682836f0cf40aa8225051e0a7400384b70b5205c411f84b70b5e13cc2d48583000e06dc12c82810b79087610e82f885030a041fb88150dc90a0638e82810e2906de25b85af09e616a42c1868316d206da124c2b9049105c62c1834904b21c5c0b886e686931f7c0b887bc851f001c0aa8595000e12dc2d485050692096412589b5051e1a821a4c9b30a0a0a3c15641f5840a22c439881de82eb05d41b686670e0a27840fa898704ae19da19ec33d08122e34112433d844a1c8c20e432984ea0ca20dbc7bf0fc606dc167432f85fa266a101c20311a50c8e12c824b0d650c661258842862f15042d884dd0b5e13cc12c87010b9e174438886ef067a02ba189c14112b1083e2c1820e861709644dd43078496152214ec48d05390bee11887b685b7160c341881516d21eba166c2ad136613143c242b996d21e2a159c5d9049e17fa156c677049e1dfa14ec4c3085e1fb2147c2990626272a139c1b704e50a06222845284e70d1c1c48295102a0dfc16d82b90599083e14c820e84db15042d4825506da24cc393424990921f8a111c2cb0515084e12c86a0831f18142f2415583b20554102818f000e084c147818f000e2384111415584e60554136818f06720924003829d05020a865618282853b063c0038919042509b6147843903be09cc136428f831e001c12a418f831e0814112418f8492063c203866485030bf42d6853705010a2e489854505fa0d4c140c6e10165063e139818f02ab10e40ef81e502aa2d6a0c7c00704920a041c1878b031e2dbc32d42818862269a13fc13d06b6032407b427384920e8413984c30cba0a8415482fa84f7129c1e2427388561974139820504f315fc0f242738856035e1d0865d16ce035a136c1c116ce2d7a000c2050001099613287d4823316c426e85a90a0a0cf408c8abc84bf0964125868a84ab1c9c1a0836c8447088c393424983b2089421c88b10aca081421e85e90b8d08f6003878a842b08541a2836c846707d433b4225800e0dba111c34d042b085412c82ac842b17d412d85d884271c9c1a385990407096c12c872c83eb096c10141e784b21ba2082c1050a95076600389aa83a3192444d83450c6d06fe1a08978836b194c1a284611395063e0c783f90d65063e126824f0cd90636261848682ff0a2c0a840ab86ae090a052c0a50156005a0a8c15103b105e62f1834b078d02c642180b10719026e54c835e80e700dc4a84007805e01cc39d800680e701cc0178af1013505de28b828b076105c60db85bc82d712544e54161880216f2097c12f02c204d438441618c4e04bc36241338266092412786c482671ac412a882a82370df417b410b826617c2077c6cb12f61b42014c62d0c5618ca012c9cf0c9628f2003c17100e6001c2d1873702d605e421c89991016084c0e0400780e605ac00387a302e20d74003c07302fe202c23f8b5702fe01cc0b8831700e6248c04b817102d60f9c017826d05560a040c7802900b205dc0038415114621e454940079016084c23c847f090a248c0b58737019e123c10d83cf004a001c529402591ae051a003c1c300d207044ff8a6d004a05240b0853108422c6427d80070a9629a40ca89de805300bc0b8807302d60f9c49180970502063c155817f070a202c109826d0e6e042c08781b50386033c20a88a3031a295451b8a8b11ae03bc07280291402292408d855e836b10bc2b7417f80e6202c23f817f10ba05c439b843b0646084c0b581b5037e071e1758950837f120c242828e836b)) (q (ReplayFast.packedGroup 6 0x1342039c0730c9d0196098814c80b307640328059082204ca032c3a5074207042e3405982de07641d283a100ca07042e380ff00b2065c0db41d982de000421c848b114a076426882eb03c9076610281d88003001400084fc83f70df43c941e790b2092c00387e08373142412b8574836b0a1c16c88cd108e01820acc31f112903e63cd8609026a1f4a06bc44b05a501460ac81b501f20e84215805106e20bbc47980d681f312b407c83a703160faa07cc0f904ba09a40ac8007036a0bcc48d80b70206079c30641598e460892081c4151146286a07cc103059603e2081c5850206120c10b81b9044d040e00381b5016e16140ac855d095a09d411d823915f22aa4294827d0316246c00381971146286c1228647020507d61308a04835f011402d8b2e8263033c2ce83290262220a039c1fb026206bc442403d807a01ca0e7c9d713b20da44e6405f839e017a0a7c14f000e05f20f4c8a31489026643586d90c6a02643d8404383d2113402141e7928208ac135817b0a8d040e1168a7114d6286c0818a34831307bc550417b84d608ac222834e80cb10e41d08591077e1e02028c1e702de10e410284d700ca05ec2d281b7034604642c8805082f7171c0c481c10916130c1d084eb02f608d20dbc4ad036d079e21c82050b8e135c32f857f09d6070204ac2190129014621b8051002e0e8c14f819f04cd07761c485c1092d06fe14f82a70ec506de10c8b8882b310a40ac415b842e056a0dac007051506c614b87b482e30864044817081f3001c07c41798ba61e3412c86b082eb05d439a824d0f1905d612b874882c7055c4cc415b82c6056a0b8c18b168d00e601c817c8233085c570409586120252057c4ad06b603245518330815b001c4d580ad07fe0ecc2de40ad800e02bc11f80ad064503be23583c4815f02b411f80b0815b001c07782250a8216bc057843b0ea21e2c08c85410b52160c0778225015e0ecc10485bd127605c422080ac82e309644d9411981de08942a085af015e10ec3a885a7153a05c40ba81190e7a1a1208cc43b0412141c2608449171a102408c41758a8203bc2d48583076616f449d89b50cf105c607782250a8216bc057843b0ea20bd43c540ef800e1a0c003817502e202bc21684c30aa215042d4850503620964125817901de217c11841b18a8216a428284af0f1206c411887cf0f520a5c3e141b18f4e24cc3e040ef8dda03bc36741798df21b343758347126505d60b580ae82e302bc261842d0aa205ac1d985bd04da1c8c2a085a902ea092c4d98171126505d6248817504b2191c4d982b30aa61e0a0bac4910ce21a943518b1d0bb905ae14d846f166502be1d980ae82331c0c34b86fd04ca1aaa057c007015d03be14b81be815f046407780ae82330ab4077c11904b226ac0b583ff07e2098457d80ef0f5905ae08c825902ea046412780ab02ba05ac25985a90b060eec14a82ce82d712543b8411982f206c40b583fb07e20ffc35a8261036a046439e41b58e3203bc390416b815605740d8825f092a05aa0d8c1790d1206c41fd81190d0906c63378495015605740b5c16b096505e635f8175815605742a0816b8b52160c1dd82950b7902ae00380ab135505862d784f3093904664298260817b0c2c15940ab847e02aa057c24b042502ae055800702aa1652055c0af015602f41a38b01023102f605780bd023f001c457870a815f02ac08f8347015e05540b082cb0b790586055811f06960c2c08c411f823202f413a825903610466055800702320d1c49f4119800e02f43c240ab81560fb413081ef07f60fc41ff823d085203bc0fa8b22815702ac19180ab000e02c6344824f0f1d02ae05e82750162092c12c88d301561a8412c8257049624d42d884dd0b5e13cc2d484e504ea08f420f838d08ae114c2e2811f03da2c0a055c0bd04ea02c412c88d304ae02bc05586610a0e08c436f40b1800e0ab405889350b6213742d784f30b52139400380bd04ea04640e182db082e08f41e6878509e201741c6838908ae111c16e82df00fe0dfc0ff828705aa242c2a14119926a16c426e85af097616a42728583023102c60578007017a02ac11980b10f7102ae10589350b6213742d784bb0b5213942c180af017a09d40b08119086a07c413c88d701550466003811882c302f418989350b6213742d784bb0b5213942c18007017a09d408cc20304e61c9a077c42908122b9a058c50705f502be0038155015e02c41f682610cce08142178b34816302bc07780b1019e001c05e827502aa046436983170c2904660578155060e02bc05e800702aa1f443ee867f0f8a24d42b68118815f03bc0bc8161017a09d40b58161017a03bc05880cf04ea092c12c88d3015e1c840ba86e8815f24d435085b109ba16bc27985a9041e1bcc2e685cb015d0586077816102f30fec11e4161800e12bc05e81610f121244003821c82c31f5c3e684c50f7d03be0aa81b501de0584183416b84b2234c5a583470d95058605e81b501de09d4125825911a626d426286a081df02f400384af0f1205540f387d10fba19fc49a825b0b621cbc26e858d12b102c6058816103de03ba0b0c007016e02f40aa84af02d6001c05881ef02c21244124416b8da625041b28a16816305540ee816b016208f41fd8306816305ac0aa8307095e02f40ee816b04b205e425b85b109ba) (ReplayFast.packedGroup 6 0x249402f4009801228940088a0d005602142b08a2e805700ac52b81f314cd00ae0048a25009629640188a5b14be0044506802d14ce2974015808714c226344f781a105b22994292857d108900ae0088a0d022e07f44f7400980e2297c0188a5b050e0044506802714c6048402d802d010625dc004851b121601744e980a113de013c015814514be066c525814914ae074c03581bb05ae105c169405d8a3e13fc044405588ba013a018c05500ba026c517803106ce2be2018ca5d006201744e980bb14ca01ec0088a0d003a036452f8a630242016c01688df0b7213e427f84e1084a259404582d714ce0bdc0f6845d14b1026e4e98011141a297c08e8a6280bb2974531810901da29841c3803101b2297c090805b005a01141608a650342296403f8511009707b453340318062298402a804b0c7e274a025ca5f00222834016801d00f6012c27c8b11017d015605a8054806303645318121005a0e1c018813900ee0152018c52b06d6229c0088a0d14c6048406c838701be274c4f785750a4a0b5c084803100221b3c02e809b033e10440aa86d881bf007440883d9030903660088a0d022e0152051c011141a2984188812d14be00b451280f7010603f44f782d90145023e16b82d9011d004e01f82c700f62bcc009406792ea1484293853280bf019c025405d94ca01744e9805f035101761c281c300ba0044506802d0062042406c81cb034a037c1068275027a28e42f9813b0bd60b5c0dd89910135037e17a845b01362644587409b8556145c04d40d982120d8c003803114ca070c0cd815314b2072452b814f0786117c0a783c314ce11440fc82610e3d017e02f80bb858a297202fc011141a008c05d89d30336296453381ed08a2017a05fc1bd14b902ee01685bf09f22c445338a5f14ba0a2415b40b5944a02860088a0d0106045c011802d12ee146c28f851503720282052c9771449023e2b289ee811700b41c281390242298a044c01111be2832043c94316ea143a03ec035015500460088a5c8077001c059401380422042008c011002601f427b4013810e27bc01d8013144900ee01d80bf0669021e01d8335010e004403e805d05ea0dec01d8a6114b60aec016898913a60bb403a842d07ae08fc1e7814c810f00ec530802d11ae27bc52f8087144a2624070408794be235c4f7807d14b60b6401d8a61057600b429987cb0ab20d9c28f8087021e28ba03ec03b14c200b452e88a713de297c070803b01be0cd202ac8a713dd00ee008805514b60d6c45389ef063e00ec0088a63072628e41c7802d08fa02d4517869314be04541b485e480ab00441c98a390772274c03d8a5d005a0afc010808b0095013e53381ed14b1004e04480070d010046027801300fa28e4078801114b60ee44e9802114ba0154045c4f9162214ca02ac02d12c60152027c0130772013a03ec013077200444928013005a01f4017808f06ba022a047c1730bc101f6009808b00fa0d7405b408b8026004452d807d06ca2ad40798a3913a6022c009807d06ca03cc027408b804201ec016804b09f22c442998a5c809f004449240138022296c03e802d14c21d8419f801313a60084163808b000e013c3c484f90a32096404785bd0db1023e01680c90aae0362045c07d0ec2004c53080070f12094412b88630b9208145c8401394c201f43b0833f01ca278c5304011807601f405d8a5d00fa00b40088013011e02240458ac5144a28bc09180871642147c296816714c20ccc24f833f014a1e2407189d3124e28e417289ef022a01dc128813681c713fc01682c30b7e038a0b3c089144a022c517802d010e146c1b5807d158a0b5c0a5816706ca2ad40798a3913a601ec172853913dd059e4b0896306ba127c0c0808d077a0f040d4414d8606299a071c2e513dd036606c8a2480fb00b403e8a5b14be0a1c531858b01c60ee44928357047e0f52071ca6314ba0c3c0168a6105760ad41978a3880fb01f418f8321007625844b182f7051a116453284bf07ca0f2413081e681c303544e940df81ca042206cc087145d01f603e896305c6153a06ac2c3013f019c2df407d85ae0c3c016896307720c7c4e98a5b00420d5c52e8925050a11b428080558b7e012c4f7807d03ae2962016c0cf00aa28e401689d3013e298406c80df141a038c25680d515b2038419f40d580aa28e404f802d13a6036453080df141a033c04480d481c30bf419640d5827e00bc33d409f80aa28e4067853a805b015451c80cf0a76033c0848055147203541c8809f048e00b400380e0813f035453080cf03022834003809f069a246c30640d5819e03540b340e1816e02cc047824081ab298402a8a3901aa2ae451240d18112056202ac0cf01c2274c02a8a2501a2059a02ac14d14ca03844e980cf033e060407e81a1149628344f78a5900aa01dc08b81830a0629745318a67008a04840f5414d819e053446080e113a607bc0848a5d14b60af4299855b0a1611a452583b50792100a0b3c1811419053607089d3019e05345318a0d0212296c0138a2f022603f44f78077036a297a0a6c0e113a6033c0c040e1808e04b40708a6114ba036c50687a5011201ec067800702b2296c49280210aee14ca05dc007017504ce59681bc8263247c48e84d081ff0e8c0b383a8813f027c4674059891610e4000816f00b20c9c4c88169038e))) (q (q (ReplayFast.packedGroup 6 0x29ca01dc195032e00e447a89a1058a265a01cc007172900461a08010806f269401c89e6800b0014016c02d044900160028007070602b43334005800e1ca4002403582c200ce019823f03de1504003800107e900ce13d803280230d1c0084033806a011424981ef0a8200cc4488251006d00ce0f784b70a8200cc05781d0806f07bc003876e806b07bc2a08383096e07440f784b70672032419a403383de12dc2a087f6805f11bc2458928804b00944714027852a06c2011c0db022e008c09088c904a6041a012c0070b85005e0258534801f10d410481e0801b1e7c056869e800b02b42ca4001801e0b2c002800116da010400b84ad05fa1234017800d08ce05fc1cb84f7000e190c117850b0286057425681c30066064c20a819d0012113c01283c5006900960128a3d139e281c51d8027009900ce0a180371146081c0194037948a276c5408a8500ba29e2019c50d114500be165802f0446050440f400f800a05b4007865705fa0104246800f10b612b40028001055e00cc117817100f100d602a858903ea158a019c017000a133c0198041031612b411c84a304dd00ce10280351625003e00282cb001b142c093400585960bf4006800f0066001411784cf03161692002c005001e062c5a2403396da01040068229006610ec02d4033801e0034489803306fa087c17b4033891a00cc07e896e80670014007848d09a2078c23d8b1f170d0016019803709fa001201bc4c7040a079407e81268067003c0068001008212b417e848d10b600cc267843b045e0abc01b803b040a051a01dc00d008208a45b6805a8067003c020800d04522db401981df040a016c020846707be12b417e848d12d20a940db89828067003c17e848d0756005c0e0400f808200340008b6d002e00cc20a8435040e077c0f280fd024e12b417e848d08ce055c1d8800f060201a2019c03d0cae003417e803d054a00045b68017007600ca01ec041001a000400b84ad05fa123402b8435007a08bc264846700b2003c4f28998807b015c21a800d00022db402080170a2e017c019803d0075017e256848d02ee119a02bc00d12260bda019c2fd0992061c084822e801b003421d843500020bf402084c7091a00cc42d83fd05ed00ce00b8001008200342638467000e190a006c017001a00cc256805705fa12344a5833280bb01ec30d405780a6049a01dc057114500ce00b803b001b0034019895080b702ac3cf403b819600ea000c0010b6e016c15489ad0a8a046a02dc43902de01040008467074a005c02d837d0382266202dc0010b6d01661d88151001a058a02bc435040e014c0d340418082207c10889aa808312b42fb82cb0281005e0d9801700ae130c233804106ea043404a816d0201010624684e8802f005c02b84ad05fa1234020818d012a016c17f810c8083005c1aa80590082015c48984c308ce0e8418a8007085e0bf4152805d028602ac02a805f01fa07940d0820703d1017e0558055004a026202ec48d00b70c6c274401780ae244c2618467075a0ebc17e82430a46016c0658017006e2c1417b405b89862aec23340598986119c06483571575010625682fd0b3e0c5426184670742015c5b680590082244c10283cd01fa06b418984148083032c2568191036e064c5c688a3020628a44ed80d3008101662618467075a18f402b84ad05fa12340c68205079a00dc150822e80af001c4d584ad000e130c23383af075a016410282fd091a029c02b40598986119c0658abb091a0c742744057885e130c4be80790db602ca02ac12f0215013e24581bf07820c32025c2f3028101160f784b28083001c05e402d82de01640aa402b800e1e1200ac0e701a1004e00a800f02f9004600383190f8500260098a5d001228e452f8011141a00b4015838507260e445308a630082011407489d301aa0b0c4f781bd114e156452d8427118d011652f8011141a00b406688c10b5a15740498a2f03ee0da40c74041801228e40158041027e0e0c0088add07262b641c88a0d161216b443884ad0456183412e82f303120fac0bd40418192004a015c0091472004c52f8a5d05120044506802d157205044e980eb14c2035416189ef037a155445385590846296c213888906220b5c03e83508027004c52f8a5d0056146c485896506ce298c1b4810d145d00c61b3810c805728940088a0d010600b44ba8a62802700445068a2514be297401682d70026296c16c89ef0aca274c49280270a661564293851f0a0201b40614013944a0b5c52e80091472229c4f7801313a6075419a401394be00b400980d514c1004e03a8011141a020c52f80091472016c016839305ee298c04f812b058a010402a8a64801300c452d8a5f0022283400489ef05b214941b5804514b9002600980090062298c0908a5f0022283452e802b035e013c590804b1249013e0048a630242297c0158133035d01160048a5f14c6048402d8045005616aa025c98d014900ae009803114b6298c0088a0d005a01dc03d807f13de274c52c898d034228945328083057a019a009c00914be00c452d8a630242016c0088a0d14c2004c4e9802b145e012c1b38af90145012e5308a5f14c600c452d805b0242002400989d3050e0e042b9890b011e0b42015c08502260da406e84e300ad00260378011141a00c452d802714be00b400489d314ba) (ReplayFast.packedGroup 6 0x26c023809900ae001c01180b70071003e53980030046036c0158011001d00ce0168a3f0136026402b800705620aac1728a13004627d2016c09b013214ea015c9f3008a27d2014c003008a00444f94017833e0292008c2e705d200ea005c00103320292002c091000e0d3c00b400180a2026c00280010132230404b8057001603340a582f7009600ca005c001013603b4029800b00d50006000800580e201ba000c09b0132015c01380050126028c00080690022020c0478067011900460038443000b01540158029000a000404980a300ae01a404d8339000e04d4008838b0af2141403281dd100a2034016877480cb026c19c8007100e1ddc407802d802615aa014c0050002026c19c849904c600a409a801109b500a602a802a800b01540158057004e01540008093014601a4002809d0022026c19c80070062024405b81dd002f0194503401181260dfc0088336800b026c19c800701120bdc043800503b9000603b807304a2000403980550136001c3ee801701320aca00bc02d0732047c04d8339000e015c3e68013076e139c2c9400180e601a402a807d0052000404f83ed04a2026c19c800700561f7c3ec82b300f21f1c00985bb0af2005c1c6402980e601a4014407d80e601a4003823700ae001c039806900aa198c00386c9013e0fb400380cf01360ce400982510056029c1c685bb0af101ce03480070126028c0508057004e026c04c8339000e022c11f808500fa01fc04e8072811708fc04540318136001c02b8099006102b653c8a73007a275200bc017002616ec13b893080d701ac066405b80e203fa017c02f00b50146490805080cb00bc03240ab81f60142053c02f01f102964a3805081472b5c02840a1805e1b1a04fc95d00a1026e3b0805081330d74028409786b2014204ac4a100a1024e24f8050812300bc0a1408f805e187a046c02f0c49022e0178628811300bc3cd4087805e1e72042c02f0f41020e017862080ff00bc449407d805e223a03cc36100a1019e0098ace801b0564158805109720ef4006405d947e273c0228a3c806300bc1358066805f014403c8761072600c40a080f5000e049c017836e8063014402b876102ca03d402e402f80a21d8403c839305ee144c170802f0062012a03cc007103e0dba03bc0510936287426f4075949e293402289d080e7004c1b9407188220142037c94900a101b6088830901220cda035c90100a101a6205805080bb014459e80510816104c2d9404b80ba012a033c007028601cc05b8a0680c719541bf864c80bf014402f82aa80bb073c022805c80bf03ec17b405d94fe28cc1b48a7c80b70bdc16b820d0386041202cc03914210146003805080af001c1e5805080ab001c48d8050809b29ec0228a82801f003c092403993920114509403580220152014c007046d005e19d803880230c14008400f876600a2002c37f006500064748007000a015c179801700021d642c2400185e200040078035009a2b7a000c0010eb223c2002c0050f3d015e002817480a300140bc402d87e600e2002c02d000e00142ca404d890224ba019c5a100210016056800500020892002c0050159009e00389b6800b00e401985a903de001400380ab02ba23bc013824b0ead00160268005135e0142026c05104b202b401985a9044a160c01c8b3f009a0004351404d8496014201ac11903810016002822502da02b40ad815d007202b40f780330b52014447782970522088404b81fb13690016028869d0986089400281f105ce0132002c005113e02b4028821b0f161b5c01a832280a3001c4d58007044a02b40f780050b0a097402b868300a205ac015801112d602c202bc0ad044a001c0f782f10f16001421d876b016101561958010809b10cc01d404b94ee29d41b48a30801b00340464041801a076a01dc00d09a100be1bb801080270a5c01c4011800e00441258b1480231a9412c8782801b00e4017800d0026122c24689a3130a07b44cb82c1057626844ca8011033e0aac227894f05ae018c01d402f801a004c26584710082117c0cf899d01da06644d18009005e0f6c4cb404188e200342458489008210540cc819f079e00bc076899c808311c400684cd0916122424684cb091e2674076823f16a6228c4e283b902f604c2017c00d002603f44a78985001203044874011801a11ac2448199005d003647a800d0072122c2468997057e265417882aa801b010401c800d0096240c00888fb057623f2008c8ed1206004c245848d09960aac17281e505de0042025c041001a00e4025804d1339003602080130916122409480ef001a0154020801316a60a0c0d1893704e10156244848d072611c40758364801b00340208013035900360208013034624dc009827d0912122c006404d8072004c2458489091a132c16382c31362262c15582e505ae079448a81cd020a033c1a1404b91da25541618956802300e4246801102bd0036247800c808323d4025819300822682025c0130356122c237846b091228b2022c2bf007100ee4ca82e5121d004e01d80128083265c01ec2c50071004e009846f08d60faa009c48b0912004c20a80130916122445189a08027004c0d082070916123c105803d0e66268201ec03b0912079c00489a107a6268a009c45d0076081c01c848b091a123c0d489a111ea004c16482c5158e)) (q (ReplayFast.packedGroup 4 0x34002400f800208b450789e70086282a006c0510062026c04c8057000e25040bd81c50026009a001c00d00020254051801b0042007c00e80190006026c04c8057000e0bdc00782e5064a27b45a1804f0561003e00180470136026402b8007015a016403a802b00e22d0c28e8041006d0036023809b0132015c003800f007a004401180db001a02dc02c400d805a026c02b8001000e017c170800d0196005401a8a15143204444b6400d8006011c04d8099000e11dc00680a8804700b402380570002025402e805f05c22904521803506d201b451540118136003c016803d008a000c023809900ae000404a800701460bdc011804909f213ec28c836b002200cc012805d148e00540bd8a06804b00040078045012a028c17b8039009a29dc0908029004a00bc53740398002026c007802d012a026405182f70046012427d836b09f20b5c00382b3007e00e412c80608073026c17b82e1006a0b9427082d7013227e44fb89fd0242018c14480d70b0100ce16b809b0132001c5108a29144e00341728a030a4a27a2011c047073e01ec172805c8023011c04d809900ae0004116800711ee031c062805d140e020444a400f801e000457180ab00b60bda007c00115c629fc023809b0132015c003802d147e00cc53980110056226400780588023) (ReplayFast.packedGroup 2 0x23f00aa01a40008005002e0144001809b0132015c003800b00122722005c09b013200040028057000e2b8c46540058002029404d809900ae001c05b8004801305ec4ee4005800600244e480710136026402b800480130004052809b0132015c0038001001606dc05c800901fa0684038800f000b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17446 : (runProg 6 (evenMask 217) (s17446,get4 s17446 0) p17446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h92 h93 h100 h103 h104 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s17446 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5440,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1204 u20 20),Z7007,(R Z1204 u20 20),(R Z1204 u20 20)⟩,Z2683,Z4786⟩,⟨⟨Z387,Z5632,Z387,Z387⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z7752 u28 28) u92 92) u99 99),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2961 121),(R Z4947 u78 78)⟩,⟨⟨Z615,(R Z6008 u101 101),Z615,Z615⟩,(R u121 Z2117 121),Z3359,(R Z5036 u78 78)⟩,⟨⟨(R Z938 u20 20),Z6488,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2423 u39 39) u43 43),Z3775,(R Z5330 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5514 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z7192 u28 28) u92 92),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2766 u101 101) u119 119),Z4833⟩,⟨⟨Z461,(R Z5692 u100 100),Z461,Z461⟩,Z1746,(R u121 Z3048 121),(R (R Z4968 u78 78) u93 93)⟩,⟨⟨(R u7 Z714 7),(R Z6168 u119 119),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2180,Z3430,(R Z5055 u78 78)⟩,⟨⟨(R u84 Z1015 84),(R (R Z6562 u28 28) u92 92),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u121 Z2538 121),Z3830,Z5351⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5532 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1450 30),(R (R (R Z7447 u28 28) u92 92) u101 101),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2827,Z4862⟩,⟨⟨Z514,Z5773,Z514,Z514⟩,Z1826,(R u126 (R u121 Z3151 121) 126),(R Z4987 u78 78)⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),Z6304,(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,Z2256,Z3545,(R Z5229 u93 93)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z6704 u111 111),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,Z2596,Z3885,Z5374⟩⟩,⟨⟨⟨Z269,(R Z5588 u100 100),Z269,Z269⟩,⟨Z1557,(R (R Z7593 u28 28) u92 92),Z1557,Z1557⟩,(R u57 Z2939 57),(R Z4926 u78 78)⟩,⟨⟨Z564,Z5866,Z564,Z564⟩,(R u104 Z1961 104),(R (R Z3260 u111 111) u128 128),(R Z5005 u78 78)⟩,⟨⟨(R Z885 u20 20),(R (R Z6410 u28 28) u92 92),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2284,Z3661,Z5287⟩,⟨⟨(R Z1126 u94 94),Z6859,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2660 u99 99) u119 119),(R (R Z4739 u78 78) u100 100),Z5410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5472,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1223,Z7078,Z1223,Z1223⟩,(R u84 Z2699 84),Z4794⟩,⟨⟨(R u65 Z415 65),Z5637,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z7768 u28 28) u92 92) u119 119),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4951 u78 78)⟩,⟨⟨Z625,(R Z6028 u119 119),Z625,Z625⟩,(R u121 (R u107 Z2125 107) 121),Z3376,(R Z5040 u78 78)⟩,⟨⟨(R u84 Z945 84),Z6500,(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3782,(R Z5336 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5518 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1339 u94 94),(R (R Z7255 u28 28) u92 92),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 Z2800 126),Z4837⟩,⟨⟨Z476,(R Z5698 u100 100),Z476,Z476⟩,Z1758,(R u121 (R u107 Z3058 107) 121),(R (R Z4973 u78 78) u93 93)⟩,⟨⟨(R u7 Z722 7),Z6200,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2187,Z3469,Z5197⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z6580 u101 101),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u121 Z2547 121),Z3859,(R Z5356 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5561 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z7459,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2836,Z4867⟩,⟨⟨(R u107 Z529 107),Z5829,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1834,(R u126 Z3198 126),(R (R Z4991 u78 78) u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z6340 u111 111),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2260,Z3572,(R Z5233 u93 93)⟩,⟨⟨Z1079,(R (R Z6738 u28 28) u92 92),Z1079,Z1079⟩,Z2610,(R Z4069 u78 78),Z5379⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z5595 u100 100),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1586,Z7597,Z1586,Z1586⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4932 u78 78)⟩,⟨⟨Z577,Z5872,Z577,Z577⟩,(R u104 Z1966 104),Z3320,(R Z5011 u78 78)⟩,⟨⟨Z897,(R Z6424 u99 99),Z897,Z897⟩,Z2310,Z3712,Z5303⟩,⟨⟨(R u7 Z1135 7),(R (R Z6907 u28 28) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2664 u99 99) u119 119),(R Z4745 u78 78),(R (R Z5419 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1265 121),(R (R Z7129 u28 28) u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u84 Z2707 84),Z4800⟩,⟨⟨(R u65 Z424 65),Z5646,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,Z7813,Z1712,Z1712⟩,(R u57 Z3019 57),(R Z4956 u78 78)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z6064 u28 28) u92 92),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,Z2151,Z3386,(R Z5044 u78 78)⟩,⟨⟨(R u84 Z999 84),(R Z6532 u119 119),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u104 Z2495 104),Z3805,(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5524 u93 93) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1363 u28 28),(R (R Z7354 u28 28) u92 92),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2809 126),(R Z4842 u100 100)⟩,⟨⟨Z486,(R Z5702 u100 100),Z486,Z486⟩,(R Z1762 u100 100),(R (R Z3092 u58 58) u64 64),(R (R Z4977 u78 78) u93 93)⟩,⟨⟨Z771,Z6236,Z771,Z771⟩,(R (R u107 Z2238 107) u111 111),Z3488,Z5203⟩,⟨⟨Z1032,(R Z6602 u99 99),Z1032,Z1032⟩,Z2556,Z3863,(R Z5361 u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5574 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z7529 u28 28) u92 92),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2885,Z4887⟩,⟨⟨Z547,Z5836,Z547,Z547⟩,(R Z1893 u39 39),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4996 u78 78) u100 100)⟩,⟨⟨(R u65 Z845 65),(R (R Z6364 u28 28) u92 92),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2266 u43 43),Z3641,(R Z5247 u100 100)⟩,⟨⟨Z1103,(R (R Z6796 u28 28) u92 92),Z1103,Z1103⟩,Z2619,(R Z4099 u78 78),Z5397⟩⟩,⟨⟨⟨(R u7 Z312 7),Z5610,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1604 u79 79) u87 87),(R (R Z7739 u28 28) u92 92),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,(R u121 Z2952 121),(R (R Z4938 u78 78) u93 93)⟩,⟨⟨Z585,Z5984,Z585,Z585⟩,(R u104 (R u103 Z2059 103) 104),Z3333,(R Z5016 u78 78)⟩,⟨⟨(R u84 Z904 84),(R Z6448 u119 119),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z2346 u101 101),Z3735,(R Z5313 u93 93)⟩,⟨⟨(R u7 Z1143 7),(R (R Z6972 u28 28) u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2668,(R Z4749 u78 78),(R Z5428 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5509 u93 93) u100 100),Z35,Z35⟩,⟨(R u121 Z1277 121),(R (R (R Z7134 u28 28) u92 92) u111 111),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2735,(R Z4826 u100 100)⟩,⟨⟨Z452,(R Z5670 u100 100),Z452,Z452⟩,Z1729,(R u57 Z3031 57),(R Z4962 u78 78)⟩,⟨⟨(R u30 Z664 30),(R Z6100 u119 119),(R u30 Z664 30),(R u30 Z664 30)⟩,(R (R Z2162 u46 46) u58 58),Z3422,(R Z5050 u78 78)⟩,⟨⟨(R u84 Z1006 84),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u57 Z2509 57),Z3826,Z5346⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5528 u93 93) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1389 u92 92),(R (R Z7413 u28 28) u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2816 126),Z4849⟩,⟨⟨Z490,Z5715,Z490,Z490⟩,(R (R Z1791 u39 39) u43 43),Z3105,(R Z4981 u78 78)⟩,⟨⟨Z780,(R Z6268 u99 99),Z780,Z780⟩,Z2242,Z3501,Z5209⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z6652 u99 99) u119 119),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,(R (R Z2582 u54 54) u58 58),Z3880,Z5366⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5579 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z7578 u28 28) u92 92),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u104 Z2916 104),(R Z4922 u78 78)⟩,⟨⟨Z555,Z5855,Z555,Z555⟩,Z1931,(R (R Z3233 u61 61) u64 64),(R (R Z5000 u78 78) u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z6392 u111 111),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u107 Z2274 107),Z3647,(R Z5255 u100 100)⟩,⟨⟨Z1118,(R (R (R Z6845 u28 28) u92 92) u111 111),Z1118,Z1118⟩,Z2631,(R Z4735 u78 78),Z5403⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5616,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1640,(R (R Z7746 u28 28) u92 92),Z1640,Z1640⟩,(R u121 Z2957 121),(R Z4942 u78 78)⟩,⟨⟨(R Z597 u92 92),Z5996,(R Z597 u92 92),(R Z597 u92 92)⟩,Z2083,Z3351,(R Z5029 u78 78)⟩,⟨⟨Z908,(R Z6468 u99 99),Z908,Z908⟩,(R u126 Z2386 126),Z3759,Z5326⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z6998 u28 28) u92 92) u111 111),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2674,(R Z4772 u100 100),Z5435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1205 u20 20),(R (R Z7043 u28 28) u92 92),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2690 u20 20),(R Z4787 u100 100)⟩,⟨⟨(R u1 Z389 1),Z5633,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R (R Z7753 u28 28) u92 92) u99 99) u119 119),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u121 Z2962 121),(R Z4948 u78 78)⟩,⟨⟨Z620,Z6014,Z620,Z620⟩,(R u121 Z2119 121),Z3372,(R Z5037 u78 78)⟩,⟨⟨(R Z940 u20 20),(R Z6492 u119 119),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2427 u39 39) u43 43),Z3776,(R Z5332 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5515 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1322,Z7193,Z1322,Z1322⟩,(R (R Z2769 u101 101) u119 119),Z4834⟩,⟨⟨Z462,(R Z5693 u100 100),Z462,Z462⟩,Z1755,(R u121 Z3055 121),(R (R Z4969 u78 78) u93 93)⟩,⟨⟨(R u7 Z716 7),Z6172,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2183,Z3443,(R Z5194 u93 93)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z6566 u28 28) u92 92) u119 119),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u121 Z2541 121),Z3833,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5544 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1455 30),(R (R (R Z7450 u28 28) u92 92) u111 111),(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2829,Z4863⟩,⟨⟨(R Z515 u43 43),Z5777,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1827,(R u126 (R u121 Z3155 121) 126),(R Z4988 u78 78)⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R Z6312 u28 28) u92 92),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,Z2257,Z3546,(R Z5230 u93 93)⟩,⟨⟨Z1076,(R (R Z6708 u111 111) u119 119),Z1076,Z1076⟩,Z2605,(R Z4059 u78 78),Z5375⟩⟩,⟨⟨⟨Z270,(R Z5591 u100 100),Z270,Z270⟩,⟨Z1560,(R (R (R Z7594 u28 28) u92 92) u111 111),Z1560,Z1560⟩,(R u57 Z2940 57),(R Z4927 u78 78)⟩,⟨⟨Z573,Z5868,Z573,Z573⟩,(R u104 Z1962 104),(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z5006 u78 78)⟩,⟨⟨(R u84 Z891 84),(R (R Z6412 u28 28) u92 92),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2287,Z3663,Z5296⟩,⟨⟨(R Z1127 u94 94),(R Z6865 u99 99),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2661 u119 119),(R Z4741 u78 78),Z5411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5487,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1226 84),(R (R Z7085 u28 28) u92 92),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u84 Z2701 84),Z4796⟩,⟨⟨(R u65 Z418 65),Z5638,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),Z7774,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4952 u78 78) u93 93)⟩,⟨⟨(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93),Z6052,(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93),(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93)⟩,(R u121 Z2126 121),Z3382,(R Z5041 u78 78)⟩,⟨⟨(R u84 Z952 84),(R Z6506 u99 99),(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z2477 u46 46) u64 64),Z3789,(R Z5337 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5519 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z7297 u28 28) u92 92),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u126 Z2803 126),(R Z4838 u100 100)⟩,⟨⟨Z480,(R Z5699 u100 100),Z480,Z480⟩,(R Z1759 u100 100),(R u121 Z3059 121),(R (R Z4974 u78 78) u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z6208 u99 99),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2188,Z3470,Z5198⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z6592 u111 111),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u121 Z2548 121),Z3860,(R Z5357 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z5562 u93 93),Z163,Z163⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z7491 u28 28) u92 92),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2838,Z4883⟩,⟨⟨(R u107 Z535 107),Z5831,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1838,(R u126 Z3204 126),(R (R Z4992 u78 78) u100 100)⟩,⟨⟨(R u1 Z823 1),Z6352,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2261,Z3611,(R Z5234 u93 93)⟩,⟨⟨Z1082,(R (R Z6754 u28 28) u92 92),Z1082,Z1082⟩,Z2611,(R Z4081 u78 78),Z5380⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5596 u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R Z7650 u28 28) u92 92),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,(R u121 Z2949 121),(R Z4933 u78 78)⟩,⟨⟨Z579,Z5968,Z579,Z579⟩,Z1968,Z3322,(R Z5013 u78 78)⟩,⟨⟨(R u84 Z901 84),(R Z6428 u101 101),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2313,Z3713,Z5304⟩,⟨⟨(R u7 Z1137 7),(R (R Z6936 u28 28) u92 92),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2665 u99 99) u119 119),(R Z4746 u78 78),(R Z5421 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5502,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z7130 u28 28) u92 92) u99 99),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u84 Z2710 84),(R Z4813 u93 93)⟩,⟨⟨(R u65 Z427 65),Z5651,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1723,(R Z7817 u119 119),Z1723,Z1723⟩,(R u57 Z3020 57),(R Z4959 u78 78)⟩,⟨⟨Z653,Z6068,Z653,Z653⟩,(R (R Z2157 u46 46) u58 58),Z3388,(R Z5046 u78 78)⟩,⟨⟨(R u84 Z1000 84),(R (R Z6536 u28 28) u92 92),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u104 Z2498 104),Z3806,Z5341⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5525 u93 93) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1384,(R (R (R Z7355 u28 28) u92 92) u99 99),Z1384,Z1384⟩,(R u126 Z2812 126),(R Z4843 u100 100)⟩,⟨⟨(R Z487 u78 78),(R Z5704 u100 100),(R Z487 u78 78),(R Z487 u78 78)⟩,(R Z1764 u100 100),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4978 u78 78) u93 93)⟩,⟨⟨Z774,Z6244,Z774,Z774⟩,(R u107 (R Z2239 u99 99) 107),Z3489,Z5205⟩,⟨⟨Z1044,(R Z6628 u119 119),Z1044,Z1044⟩,Z2560,Z3866,(R Z5362 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5576 u93 93),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z7531,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4888⟩,⟨⟨Z548,Z5841,Z548,Z548⟩,(R Z1894 u39 39),Z3211,(R (R Z4997 u78 78) u100 100)⟩,⟨⟨(R u65 Z847 65),Z6368,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u107 Z2269 107),Z3642,(R Z5248 u100 100)⟩,⟨⟨Z1105,(R (R Z6808 u28 28) u92 92),Z1105,Z1105⟩,Z2620,(R Z4259 u93 93),Z5398⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5612,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z7741 u28 28) u92 92) u99 99),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,(R u121 Z2954 121),(R Z4939 u78 78)⟩,⟨⟨Z587,Z5988,Z587,Z587⟩,(R u104 (R u103 Z2064 103) 104),Z3335,(R Z5018 u78 78)⟩,⟨⟨(R u84 Z905 84),Z6452,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u126 Z2377 126),Z3752,Z5314⟩,⟨⟨(R u7 Z1145 7),(R (R Z6993 u28 28) u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2669,(R Z4750 u78 78),(R Z5429 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5510 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1288,(R (R Z7135 u28 28) u92 92),Z1288,Z1288⟩,(R (R Z2740 u54 54) u61 61),Z4828⟩,⟨⟨Z453,(R Z5671 u100 100),Z453,Z453⟩,Z1734,(R u121 Z3045 121),(R Z4963 u78 78)⟩,⟨⟨(R u7 Z707 7),Z6120,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2173,Z3424,(R Z5052 u78 78)⟩,⟨⟨(R u84 Z1008 84),(R (R (R Z6548 u28 28) u92 92) u101 101),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2512 57),Z3827,Z5347⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5529 u93 93) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1390 u92 92),(R (R Z7434 u28 28) u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 Z2818 126),Z4853⟩,⟨⟨(R Z491 u78 78),Z5741,(R Z491 u78 78),(R Z491 u78 78)⟩,Z1820,(R (R Z3119 u92 92) u128 128),(R Z4984 u78 78)⟩,⟨⟨Z784,(R Z6272 u101 101),Z784,Z784⟩,Z2253,Z3505,(R Z5222 u93 93)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z6664 u101 101) u111 111),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R (R Z2586 u54 54) u58 58),Z3881,Z5367⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5580 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z7589 u28 28) u92 92),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u104 Z2920 104),(R (R Z4923 u78 78) u93 93)⟩,⟨⟨Z557,Z5859,Z557,Z557⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z3234 u61 61) u64 64),(R (R Z5001 u78 78) u100 100)⟩,⟨⟨Z859,(R Z6400 u119 119),Z859,Z859⟩,(R u107 Z2275 107),Z3649,(R Z5256 u100 100)⟩,⟨⟨Z1121,(R (R Z6846 u28 28) u92 92),Z1121,Z1121⟩,Z2632,(R Z4736 u78 78),Z5405⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5626,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R (R Z7747 u28 28) u92 92) u119 119),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u121 Z2958 121),(R Z4944 u78 78)⟩,⟨⟨Z599,Z5998,Z599,Z599⟩,(R u57 Z2089 57),Z3352,(R Z5030 u78 78)⟩,⟨⟨Z909,(R Z6472 u101 101),Z909,Z909⟩,(R u126 Z2388 126),Z3760,(R Z5327 u93 93)⟩,⟨⟨Z1182,(R (R Z6999 u28 28) u92 92),Z1182,Z1182⟩,Z2677,Z4774,Z5437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5468,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1219 84),(R (R Z7058 u28 28) u92 92),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2693,Z4791⟩,⟨⟨(R u1 Z392 1),Z5635,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z7757 u28 28) u92 92) u101 101),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2963 121),(R Z4949 u78 78)⟩,⟨⟨Z621,(R Z6020 u111 111),Z621,Z621⟩,(R u121 (R u107 Z2121 107) 121),Z3373,(R Z5038 u78 78)⟩,⟨⟨(R Z942 u20 20),(R (R Z6494 u28 28) u92 92),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2454,Z3778,(R Z5333 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5516 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z7217 u28 28) u92 92),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2770 u101 101),Z4835⟩,⟨⟨Z469,(R Z5695 u100 100),Z469,Z469⟩,Z1756,(R u121 (R u107 Z3056 107) 121),(R (R Z4971 u78 78) u93 93)⟩,⟨⟨(R u7 Z719 7),Z6176,(R u7 Z719 7),(R u7 Z719 7)⟩,Z2185,Z3445,Z5195⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R (R (R Z6568 u28 28) u92 92) u119 119),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u121 Z2542 121),Z3854,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5550 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1461,(R (R Z7451 u28 28) u92 92),Z1461,Z1461⟩,Z2830,Z4865⟩,⟨⟨(R Z517 u43 43),Z5778,(R Z517 u43 43),(R Z517 u43 43)⟩,Z1828,(R u126 (R u121 Z3156 121) 126),(R Z4989 u78 78)⟩,⟨⟨Z811,Z6316,Z811,Z811⟩,Z2258,Z3547,(R Z5231 u93 93)⟩,⟨⟨Z1077,(R Z6710 u119 119),Z1077,Z1077⟩,Z2607,(R (R Z4065 u78 78) u93 93),Z5376⟩⟩,⟨⟨⟨Z292,(R Z5592 u100 100),Z292,Z292⟩,⟨Z1566,(R (R Z7595 u28 28) u92 92),Z1566,Z1566⟩,(R u57 Z2945 57),(R Z4930 u78 78)⟩,⟨⟨Z574,Z5869,Z574,Z574⟩,(R u104 Z1963 104),Z3318,(R Z5007 u78 78)⟩,⟨⟨(R u84 Z892 84),Z6416,(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z2294 u100 100),Z3672,Z5298⟩,⟨⟨(R Z1128 u94 94),Z6879,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2662 u99 99) u119 119),(R Z4743 u78 78),Z5415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5494,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z7097 u28 28) u92 92),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,Z2703,Z4797⟩,⟨⟨(R u65 Z421 65),Z5640,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),(R Z7799 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4953 u78 78)⟩,⟨⟨(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93),Z6056,(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93),(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93)⟩,(R u121 Z2128 121),Z3384,(R Z5042 u78 78)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z6508 u99 99),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3799,(R Z5338 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5521 u93 93) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,Z7298,Z1341,Z1341⟩,(R u126 Z2806 126),(R Z4839 u100 100)⟩,⟨⟨Z481,(R Z5700 u100 100),Z481,Z481⟩,(R Z1760 u100 100),(R u121 (R u107 Z3060 107) 121),(R (R Z4975 u78 78) u93 93)⟩,⟨⟨Z758,(R Z6224 u111 111),Z758,Z758⟩,(R (R u107 (R Z2236 u99 99) 107) u111 111),Z3471,Z5201⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z6596,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u121 Z2550 121),Z3861,(R Z5358 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5564 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z7523 u28 28) u92 92),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R Z2848 u39 39),Z4884⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5832,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,(R Z1839 u40 40),(R u126 Z3205 126),(R (R Z4994 u78 78) u100 100)⟩,⟨⟨(R u65 Z840 65),Z6356,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2262,Z3613,(R Z5235 u100 100)⟩,⟨⟨Z1088,(R (R Z6769 u28 28) u92 92),Z1088,Z1088⟩,Z2612,(R Z4083 u78 78),Z5381⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5602,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1602 u79 79) u93 93),Z7652,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,(R u121 Z2950 121),(R Z4936 u78 78)⟩,⟨⟨Z581,Z5974,Z581,Z581⟩,(R Z1975 u101 101),Z3323,(R Z5014 u78 78)⟩,⟨⟨(R u84 Z902 84),Z6436,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z2318 u46 46) u61 61),Z3725,Z5308⟩,⟨⟨(R u7 Z1139 7),(R (R Z6949 u28 28) u92 92),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2666,(R Z4747 u78 78),(R Z5423 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5507,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z7131 u28 28) u92 92) u101 101),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2713 u100 100),(R (R Z4814 u93 93) u100 100)⟩,⟨⟨Z436,Z5652,Z436,Z436⟩,⟨Z1724,(R Z7828 u99 99),Z1724,Z1724⟩,(R u57 Z3022 57),(R Z4960 u78 78)⟩,⟨⟨Z654,(R Z6074 u99 99),Z654,Z654⟩,(R (R Z2159 u46 46) u58 58),Z3413,(R Z5047 u78 78)⟩,⟨⟨(R u84 Z1002 84),(R (R Z6538 u28 28) u92 92),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2503 u111 111) u128 128),Z3818,Z5342⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5526 u93 93) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1385,(R (R Z7360 u28 28) u92 92),Z1385,Z1385⟩,(R u126 Z2813 126),(R Z4847 u100 100)⟩,⟨⟨(R Z488 u78 78),(R Z5705 u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,(R (R Z1787 u39 39) u43 43),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4979 u78 78) u100 100)⟩,⟨⟨Z777,Z6248,Z777,Z777⟩,(R (R u107 (R Z2240 u99 99) 107) u111 111),Z3498,Z5206⟩,⟨⟨Z1046,(R (R Z6632 u99 99) u101 101),Z1046,Z1046⟩,Z2576,Z3868,Z5363⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5577 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z7537,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2900 u54 54) u64 64),Z4897⟩,⟨⟨Z550,Z5842,Z550,Z550⟩,(R Z1897 u39 39),Z3231,(R (R Z4998 u78 78) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z6374 u99 99),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u107 Z2271 107),Z3644,(R Z5251 u100 100)⟩,⟨⟨Z1108,(R (R Z6840 u28 28) u92 92),Z1108,Z1108⟩,Z2623,Z4633,Z5401⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5614,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1606,(R (R (R Z7742 u28 28) u92 92) u101 101),Z1606,Z1606⟩,(R u121 Z2955 121),(R (R Z4940 u78 78) u100 100)⟩,⟨⟨Z590,(R (R Z5990 u28 28) u92 92),Z590,Z590⟩,(R u104 Z2070 104),Z3337,(R Z5019 u78 78)⟩,⟨⟨(R u84 Z906 84),(R (R Z6456 u28 28) u92 92),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u126 Z2380 126),Z3754,Z5322⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2671,Z4768,(R Z5431 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5511 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1293 30),Z7173,(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R (R Z2741 u54 54) u61 61),Z4831⟩,⟨⟨Z456,(R Z5682 u100 100),Z456,Z456⟩,Z1743,(R u121 Z3046 121),(R (R Z4966 u78 78) u93 93)⟩,⟨⟨(R u7 Z710 7),Z6162,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2175,Z3425,(R Z5053 u78 78)⟩,⟨⟨(R u84 Z1009 84),(R (R Z6554 u28 28) u92 92),(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u57 Z2518 57),Z3828,Z5349⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5530 u93 93) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1391 u92 92),(R (R Z7445 u28 28) u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2821,Z4860⟩,⟨⟨(R Z492 u78 78),Z5771,(R Z492 u78 78),(R Z492 u78 78)⟩,Z1821,(R (R Z3120 u92 92) u128 128),(R Z4985 u78 78)⟩,⟨⟨Z803,(R Z6284 u111 111),Z803,Z803⟩,Z2254,Z3517,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z6668 u101 101),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,Z2589,Z3882,Z5370⟩⟩,⟨⟨⟨Z247,(R Z5583 u93 93),Z247,Z247⟩,⟨Z1553,(R (R (R Z7590 u28 28) u92 92) u99 99),Z1553,Z1553⟩,(R u104 Z2923 104),(R Z4924 u78 78)⟩,⟨⟨Z559,Z5860,Z559,Z559⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z3258 u111 111) u119 119) u128 128),(R Z5002 u78 78)⟩,⟨⟨Z864,Z6404,Z864,Z864⟩,(R u107 Z2278 107),Z3651,Z5270⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z6847 u28 28) u92 92) u119 119),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2635,(R (R Z4737 u78 78) u93 93),Z5407⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5629,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R (R Z7748 u28 28) u92 92) u99 99) u101 101),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u121 Z2959 121),(R Z4945 u78 78)⟩,⟨⟨Z602,(R Z6002 u99 99),Z602,Z602⟩,(R u121 (R u107 Z2112 107) 121),Z3353,(R Z5031 u78 78)⟩,⟨⟨Z915,Z6480,Z915,Z915⟩,(R u126 Z2391 126),Z3762,(R (R Z5328 u93 93) u100 100)⟩,⟨⟨Z1198,(R (R (R Z7000 u28 28) u92 92) u119 119),Z1198,Z1198⟩,Z2678,Z4782,Z5438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5470,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1221 84),(R (R Z7072 u28 28) u92 92),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u84 Z2696 84),Z4793⟩,⟨⟨(R u1 Z398 1),Z5636,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R (R Z7764 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2964 121),(R Z4950 u78 78)⟩,⟨⟨Z623,Z6024,Z623,Z623⟩,(R u121 (R u107 Z2123 107) 121),Z3375,(R Z5039 u78 78)⟩,⟨⟨Z943,(R (R Z6496 u28 28) u92 92),Z943,Z943⟩,Z2461,Z3780,(R Z5334 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5517 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z7249 u28 28) u92 92),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R Z2771 u101 101) u119 119),Z4836⟩,⟨⟨Z470,(R Z5696 u100 100),Z470,Z470⟩,Z1757,(R u121 Z3057 121),(R (R Z4972 u78 78) u93 93)⟩,⟨⟨(R u7 Z720 7),(R (R Z6196 u28 28) u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2186,Z3447,(R Z5196 u100 100)⟩,⟨⟨(R u84 Z1019 84),(R Z6576 u99 99),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u121 Z2544 121),Z3858,(R Z5355 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5560 u93 93),Z141,Z141⟩,⟨Z1464,(R (R (R Z7452 u28 28) u92 92) u119 119),Z1464,Z1464⟩,Z2834,Z4866⟩,⟨⟨(R Z518 u43 43),Z5828,(R Z518 u43 43),(R Z518 u43 43)⟩,Z1833,(R u126 Z3197 126),(R Z4990 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z6324 u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2259,Z3564,(R Z5232 u93 93)⟩,⟨⟨(R u30 Z1078 30),(R Z6712 u119 119),(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2608,(R (R Z4067 u78 78) u93 93),Z5377⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z5593 u100 100),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1574,(R (R (R Z7596 u28 28) u92 92) u119 119),Z1574,Z1574⟩,(R u57 Z2946 57),(R Z4931 u78 78)⟩,⟨⟨Z576,Z5871,Z576,Z576⟩,(R u104 Z1965 104),Z3319,(R Z5009 u78 78)⟩,⟨⟨(R u84 Z894 84),Z6420,(R u84 Z894 84),(R u84 Z894 84)⟩,Z2295,Z3708,Z5300⟩,⟨⟨(R u7 Z1132 7),(R (R Z6891 u28 28) u92 92),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2663 u99 99),(R Z4744 u78 78),(R Z5418 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),(R (R Z7118 u28 28) u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u84 Z2705 84),Z4798⟩,⟨⟨(R u65 Z422 65),Z5642,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z7801 u99 99),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4954 u78 78) u100 100)⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R (R Z6062 u28 28) u92 92),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,Z2136,Z3385,(R Z5043 u78 78)⟩,⟨⟨(R u84 Z997 84),(R Z6524 u111 111),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u104 Z2491 104),Z3803,(R Z5339 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5522 u93 93) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,(R (R Z7322 u28 28) u92 92),Z1358,Z1358⟩,(R u126 Z2807 126),(R Z4841 u100 100)⟩,⟨⟨Z482,(R Z5701 u100 100),Z482,Z482⟩,(R Z1761 u100 100),Z3071,(R (R Z4976 u78 78) u93 93)⟩,⟨⟨Z770,(R Z6232 u119 119),Z770,Z770⟩,(R (R u107 (R Z2237 u99 99) 107) u111 111),Z3472,Z5202⟩,⟨⟨Z1023,(R Z6600 u119 119),Z1023,Z1023⟩,(R u121 Z2551 121),Z3862,(R Z5360 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5565 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z7524 u28 28) u92 92) u99 99),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2878,Z4886⟩,⟨⟨Z546,Z5834,Z546,Z546⟩,Z1879,(R u126 Z3207 126),(R (R Z4995 u78 78) u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R Z6362 u28 28) u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2264 u43 43),Z3633,Z5241⟩,⟨⟨(R u30 Z1090 30),(R (R Z6783 u28 28) u92 92),(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2613,(R Z4097 u78 78),Z5390⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5605,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R Z7689 u28 28) u92 92),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,(R u121 Z2951 121),(R Z4937 u78 78)⟩,⟨⟨Z583,Z5980,Z583,Z583⟩,(R u104 (R u103 Z2058 103) 104),Z3326,(R Z5015 u78 78)⟩,⟨⟨(R u84 Z903 84),(R Z6440 u111 111),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z2342 u101 101) u111 111),Z3729,Z5309⟩,⟨⟨(R u7 Z1141 7),(R (R Z6961 u28 28) u92 92),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2667,(R Z4748 u78 78),(R Z5425 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5508,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1276 121),(R (R Z7133 u28 28) u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2719,(R Z4816 u93 93)⟩,⟨⟨Z440,(R Z5665 u100 100),Z440,Z440⟩,Z1726,(R u57 Z3029 57),(R Z4961 u78 78)⟩,⟨⟨Z663,(R Z6092 u111 111),Z663,Z663⟩,(R (R Z2161 u46 46) u58 58),Z3415,(R Z5048 u78 78)⟩,⟨⟨(R u84 Z1003 84),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2507,Z3823,Z5345⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5527 u93 93) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1388 u92 92),Z7368,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2815 126),(R Z4848 u100 100)⟩,⟨⟨(R Z489 u78 78),(R Z5706 u100 100),(R Z489 u78 78),(R Z489 u78 78)⟩,(R Z1788 u39 39),(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4980 u78 78)⟩,⟨⟨Z779,(R (R Z6256 u28 28) u92 92),Z779,Z779⟩,(R (R u107 (R Z2241 u99 99) 107) u111 111),Z3500,Z5207⟩,⟨⟨Z1056,(R (R Z6644 u99 99) u111 111),Z1056,Z1056⟩,(R (R Z2581 u54 54) u58 58),Z3875,Z5365⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5578 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z7568 u28 28) u92 92),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z4921 u78 78)⟩,⟨⟨Z551,Z5854,Z551,Z551⟩,Z1924,(R (R Z3232 u61 61) u64 64),(R (R Z4999 u78 78) u100 100)⟩,⟨⟨(R u65 Z854 65),Z6386,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u107 Z2272 107),Z3645,(R Z5253 u100 100)⟩,⟨⟨Z1114,(R (R (R Z6842 u28 28) u92 92) u101 101),Z1114,Z1114⟩,Z2626,(R Z4734 u78 78),Z5402⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5615,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1620 30),(R (R (R Z7745 u28 28) u92 92) u111 111),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u121 Z2956 121),(R Z4941 u78 78)⟩,⟨⟨(R Z595 u92 92),(R (R Z5992 u28 28) u92 92),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u104 (R (R Z2082 u72 72) u100 100) 104),Z3341,(R Z5020 u78 78)⟩,⟨⟨Z907,Z6460,Z907,Z907⟩,(R u126 Z2382 126),Z3756,Z5324⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z6995 u28 28) u92 92) u101 101),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2672,Z4771,Z5433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5513 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1305 30),Z7179,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2744 u54 54) u61 61),Z4832⟩,⟨⟨Z459,(R Z5691 u100 100),Z459,Z459⟩,Z1744,(R u121 (R u107 Z3047 107) 121),(R (R (R Z4967 u78 78) u93 93) u100 100)⟩,⟨⟨(R u7 Z713 7),Z6164,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2177,Z3427,(R Z5054 u78 78)⟩,⟨⟨(R u84 Z1012 84),(R (R (R Z6560 u28 28) u92 92) u111 111),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u121 Z2535 121),Z3829,Z5350⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5531 u93 93) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1392 u92 92),(R (R (R Z7446 u28 28) u92 92) u99 99),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2826,Z4861⟩,⟨⟨Z493,Z5772,Z493,Z493⟩,Z1822,(R (R Z3123 u92 92) u128 128),(R Z4986 u78 78)⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),Z6300,(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,Z2255,Z3519,(R Z5227 u93 93)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z6672 u101 101) u119 119),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,Z2590,Z3884,Z5372⟩⟩,⟨⟨⟨Z268,(R Z5586 u93 93),Z268,Z268⟩,⟨Z1554,(R (R (R Z7591 u28 28) u92 92) u101 101),Z1554,Z1554⟩,(R (R Z2926 u119 119) u128 128),(R (R Z4925 u78 78) u100 100)⟩,⟨⟨Z561,Z5864,Z561,Z561⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z3259 u119 119) u128 128),(R Z5004 u78 78)⟩,⟨⟨Z882,Z6408,Z882,Z882⟩,Z2281,Z3656,Z5275⟩,⟨⟨(R Z1124 u94 94),Z6848,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2643,(R Z4738 u78 78),Z5409⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5631,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R (R Z7751 u28 28) u92 92) u99 99) u111 111),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u121 Z2960 121),(R Z4946 u78 78)⟩,⟨⟨Z609,(R Z6004 u99 99),Z609,Z609⟩,(R u121 Z2115 121),Z3355,(R Z5035 u78 78)⟩,⟨⟨Z917,(R Z6484 u111 111),Z917,Z917⟩,Z2404,Z3763,(R Z5329 u93 93)⟩,⟨⟨(R Z1203 u20 20),Z7001,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2680,(R Z4785 u93 93),Z5439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17446 ok17446)
