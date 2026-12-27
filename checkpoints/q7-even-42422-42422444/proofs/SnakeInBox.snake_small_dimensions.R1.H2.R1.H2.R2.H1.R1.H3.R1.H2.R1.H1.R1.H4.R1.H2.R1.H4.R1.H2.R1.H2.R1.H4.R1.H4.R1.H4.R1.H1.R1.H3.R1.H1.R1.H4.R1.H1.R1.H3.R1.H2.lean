import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s17286 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7114129448) (lf 155653) (lf 155653)) (node (lf 102266125508746) (lf 6124985639985762959368) (lf 102266125508746) (lf 102266125508746)) (node (lf 57731139264581) (lf 7969822193439333613606) (lf 57731139264581) (lf 57731139264581)) (lf 136347495235595)) (node (node (lf 1269899) (lf 1116991671688036404) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 7453376393276635529224) (lf 31339772813337) (lf 31339772813337)) (lf 16376365244) (lf 9328967752)) (node (node (lf 963870386419851398) (lf 9150548933142830039098) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55531042054213) (lf 675621314274443284) (lf 55531042054213) (lf 55531042054213)) (lf 3473723) (lf 954862082686615576)) (node (node (lf 1319071) (lf 7114375240) (lf 1319071) (lf 1319071)) (node (lf 119311307530389) (lf 882787997316579350) (lf 119311307530389) (lf 119311307530389)) (lf 3219847) (lf 810733699665920028))) (node (node (node (lf 1597579) (lf 810742495222071340) (lf 1597579) (lf 1597579)) (node (lf 846771849111306380) (lf 7305586267904576503816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57731273498697) (lf 891813885987192880) (lf 57731273498697) (lf 57731273498697)) (lf 954862086109429812)) (node (node (lf 10604331142) (lf 9150422830154240180278) (lf 10604331142) (lf 10604331142)) (node (lf 66524816023577) (lf 6789068428839538032652) (lf 66524816023577) (lf 66524816023577)) (lf 3178765) (lf 1117010364392734806)) (node (node (lf 48932092846089) (lf 119852807848000) (lf 48932092846089) (lf 48932092846089)) (node (lf 117661100425350) (lf 720657310548230164) (lf 117661100425350) (lf 117661100425350)) (lf 3490133) (lf 5100797976)) (node (node (lf 11476983971) (lf 1026937270118940756) (lf 11476983971) (lf 11476983971)) (node (lf 119311441649815) (lf 7305739400187512029210) (lf 119311441649815) (lf 119311441649815)) (lf 102258473893899) (lf 85769021030428))) (node (node (node (lf 11074117765) (lf 1116987273641459756) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 720650713478463496) (lf 12282388627) (lf 12282388627)) (node (lf 974947) (lf 7969903268128231079992) (lf 974947) (lf 974947)) (lf 1116992772206690358)) (node (node (lf 12013756563) (lf 1116992771199664182) (lf 12013756563) (lf 12013756563)) (node (lf 12550824107) (lf 6272613637970259607564) (lf 12550824107) (lf 12550824107)) (lf 3244315) (lf 85764591550488)) (node (node (lf 8043618172539944263818) (lf 119853613269056) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1663051) (lf 7305793440084505690132) (lf 1663051) (lf 1663051)) (lf 3391845) (lf 6845726744)) (node (node (lf 1026919682161262724) (lf 1117018059967381604) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 66526426767385) (lf 828750299346173984) (lf 66526426767385) (lf 66526426767385)) (lf 136347495104523) (lf 1116978477548781596))) (node (node (node (lf 40134926016521) (lf 837768493582991412) (lf 40134926016521) (lf 40134926016521)) (node (lf 9002857885867424759956) (lf 6789167505832317108232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2007253) (lf 111057654497354) (lf 2007253) (lf 2007253)) (lf 119856096297024)) (node (node (lf 117110136283269) (lf 954865381221597242) (lf 117110136283269) (lf 117110136283269)) (node (lf 1597507) (lf 765688909446594572) (lf 1597507) (lf 1597507)) (lf 3162411) (lf 5100601368)) (node (node (lf 103914654638221) (lf 963886874261880904) (lf 103914654638221) (lf 103914654638221)) (node (lf 14430150867) (lf 720658410730946582) (lf 14430150867) (lf 14430150867)) (lf 3285391) (lf 136347495743512)) (node (node (lf 57727649128487) (lf 1103500669249847366) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832803997) (lf 765702103586127908) (lf 14832803997) (lf 14832803997)) (lf 85771235934236) (lf 981886979388424232)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495530536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 7305577260705321746440) (lf 26941055131685) (lf 26941055131685)) (node (lf 13134550210374361710628) (lf 882796793409601574) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 94567328710700)) (node (node (lf 42334217805837) (lf 954862083894837300) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023607) (lf 7969903241739952013320) (lf 66524816023607) (lf 66524816023607)) (lf 3195139) (lf 125353386082380)) (node (node (lf 48929945346069) (lf 1116994970223165498) (lf 48929945346069) (lf 48929945346069)) (node (lf 125358554259650) (lf 6272586620770541846548) (lf 125358554259650) (lf 125358554259650)) (lf 3547567) (lf 98962892029976)) (node (node (lf 1318945) (lf 1117009263874179148) (lf 1318945) (lf 1318945)) (node (lf 9003002018649834406084) (lf 891795196571336726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9060319243) (lf 819740898383806492))) (node (node (node (lf 7158066364012550996100) (lf 837764093523214380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11215841098488869093392) (lf 675614717875765256) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 57731273269289) (lf 909835981346619440) (lf 57731273269289) (lf 57731273269289)) (lf 963869285632622644)) (node (node (lf 3288473609) (lf 963870381587300406) (lf 3288473609) (lf 3288473609)) (node (lf 136351858475188) (lf 666609716973174796) (lf 136351858475188) (lf 136351858475188)) (lf 3244303) (lf 119853613269003)) (node (node (lf 1269787) (lf 963886874261880896) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 747678905225494548) (lf 57729259987013) (lf 57729259987013)) (lf 3359067) (lf 125351036977176)) (node (node (lf 15235113123) (lf 8412697199984778100822) (lf 15235113123) (lf 15235113123)) (node (lf 118761685827734) (lf 891797395594592282) (lf 118761685827734) (lf 118761685827734)) (lf 9060286488) (lf 963856087936204828))) (node (node (node (lf 13221798021) (lf 1116987273641558060) (lf 13221798021) (lf 13221798021)) (node (lf 1387139475112869908) (lf 738665108900970504) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 811059) (lf 7969885260326791331908) (lf 811059) (lf 811059)) (lf 954865381221548043)) (node (node (lf 29139004497941) (lf 9150539923744552026166) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 7305631306099873546252) (lf 12685107381) (lf 12685107381)) (lf 3440925) (lf 85766202163224)) (node (node (lf 18143888236565) (lf 125351439925312) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624688778) (lf 7969885233938512265236) (lf 13624688778) (lf 13624688778)) (lf 3539301) (lf 116555078336536)) (node (node (lf 56628540203047) (lf 1103490769484300296) (lf 56628540203047) (lf 56628540203047)) (node (lf 136354006221012) (lf 7453376406470775062560) (lf 136354006221012) (lf 136354006221012)) (lf 810733698323546123) (lf 819754091852234792))) (node (node (node (lf 79791760605864921497911300) (lf 954862082686713908) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 891787497708060680) (lf 1499191) (lf 1499191)) (lf 8121147447) (lf 7114063883)) (node (node (lf 954862087049461892) (lf 102261695447098) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 13624713411) (lf 828739304229896204) (lf 13624713411) (lf 13624713411)) (lf 3309873) (lf 125351036780568)) (node (node (lf 8117414157133615939732) (lf 116555346772040) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14698602707) (lf 747680004737122326) (lf 14698602707) (lf 14698602707)) (lf 3424627) (lf 85766202261532)) (node (node (lf 26940786647049) (lf 5682227753418909384712) (lf 26940786647049) (lf 26940786647049)) (node (lf 1810649) (lf 7305739405685070168100) (lf 1810649) (lf 1810649)) (lf 98965375057960) (lf 116553870213160)))) (node (node (node (node (lf 1335429) (lf 981902372551442472) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458404) (lf 666607518621007880) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 134155788370116) (lf 891803992664358950) (lf 134155788370116) (lf 134155788370116)) (lf 1026915282100977708)) (node (node (lf 774704907278172292) (lf 963869283418030132) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953542185) (lf 74773770780680) (lf 35737953542185) (lf 35737953542185)) (lf 3514795) (lf 116555078336523)) (node (node (lf 48929945346057) (lf 117653516124224) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026937276495052932) (lf 6125039689778361270292) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3293511) (lf 100062672109592)) (node (node (lf 10805829789) (lf 125351171489868) (lf 10805829789) (lf 10805829789)) (node (lf 1761367) (lf 6125039693076896153626) (lf 1761367) (lf 1761367)) (lf 85763786211339) (lf 9150422815860589019164))) (node (node (node (lf 2483101701) (lf 94562832351276) (lf 2483101701) (lf 2483101701)) (node (lf 3557187619) (lf 7969687068957837836296) (lf 3557187619) (lf 3557187619)) (node (lf 66527500509225) (lf 7305793459875714990136) (lf 66527500509225) (lf 66527500509225)) (lf 98965375467572)) (node (node (lf 1812127763) (lf 100062672191542) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 7305586270103599759372) (lf 1531963) (lf 1531963)) (lf 3162391) (lf 125353654534244)) (node (node (lf 85232590831888008332066826) (lf 116555346772032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 57729259986953) (lf 891794094777827348) (lf 57729259986953) (lf 57729259986953)) (lf 3490139) (lf 5100863512)) (node (node (lf 55528894308389) (lf 117654858547286) (lf 55528894308389) (lf 55528894308389)) (node (lf 66526426882133) (lf 7305658338692754096160) (lf 66526426882133) (lf 66526426882133)) (lf 116553869885451) (lf 8043735265026314502172))) (node (node (node (lf 319495) (lf 9150566939844758159404) (lf 319495) (lf 319495)) (node (lf 101716973740197) (lf 747672308155727880) (lf 101716973740197) (lf 101716973740197)) (node (lf 2007251) (lf 972885277960503364) (lf 2007251) (lf 2007251)) (lf 9060286528)) (node (node (lf 83417800140907063963435012) (lf 981884781439172662) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685058205) (lf 7305649320498383061004) (lf 12685058205) (lf 12685058205)) (lf 3178785) (lf 85769020735512)) (node (node (lf 1279039888305635348) (lf 136347495776320) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1495237412451287052) (lf 972858889681436692) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3309929) (lf 117654858416152)) (node (node (lf 11208507526) (lf 1103490771363348516) (lf 11208507526) (lf 11208507526)) (node (lf 120960977617098) (lf 972865487422292000) (lf 120960977617098) (lf 120960977617098)) (lf 85766202163211) (lf 98963160465448))) (node (node (node (lf 9195012228) (lf 98962892128308) (lf 9195012228) (lf 9195012228)) (node (lf 12416639155) (lf 7453313342881852227592) (lf 12416639155) (lf 12416639155)) (lf 2039929) (lf 136348770959424)) (node (node (lf 47832447000599) (lf 963872580610621498) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161600707) (lf 909804097522712588) (lf 14161600707) (lf 14161600707)) (lf 3473717) (lf 94562295316504)) (node (node (lf 1302559) (lf 1117010363385823304) (lf 1302559) (lf 1302559)) (node (lf 14698569875) (lf 82470351798294) (lf 14698569875) (lf 14698569875)) (lf 3375481) (lf 981870486713860124)) (node (node (lf 57728186064937) (lf 6272523563778688778248) (lf 57728186064937) (lf 57728186064937)) (node (lf 1859683) (lf 90166933569572) (lf 1859683) (lf 1859683)) (lf 9060286504) (lf 6845628456)))) (node (node (node (node (lf 1335431) (lf 125351171489832) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 6124994647185017716744) (lf 103915460010125) (lf 103915460010125)) (node (lf 57731273252903) (lf 93465468076074) (lf 57731273252903) (lf 57731273252903)) (lf 98960341893131)) (node (node (lf 647199) (lf 98963160875060) (lf 647199) (lf 647199)) (node (lf 66524279119913) (lf 6051198665889813790732) (lf 66524279119913) (lf 66524279119913)) (lf 3227913) (lf 981902375571374166)) (node (node (lf 48929945329673) (lf 7114129472) (lf 48929945329673) (lf 48929945329673)) (node (lf 47834058006599) (lf 7231844334202947633172) (lf 47834058006599) (lf 47834058006599)) (lf 3375445) (lf 963872580610506776)) (node (node (lf 11208532131) (lf 8043744303011894837332) (lf 11208532131) (lf 11208532131)) (node (lf 52232641372183) (lf 7231844337501482516506) (lf 52232641372183) (lf 52232641372183)) (lf 94567060045848) (lf 963856087936139292))) (node (node (node (lf 10000343173) (lf 981879282807078956) (lf 10000343173) (lf 10000343173)) (node (lf 12550840499) (lf 7231844327605877866504) (lf 12550840499) (lf 12550840499)) (node (lf 199018786078762) (lf 7453376419664914595896) (lf 199018786078762) (lf 199018786078762)) (lf 981884780365135883)) (node (node (lf 14161191059) (lf 963870381587365942) (lf 14161191059) (lf 14161191059)) (node (lf 172627285327898) (lf 6789095450437302304780) (lf 172627285327898) (lf 172627285327898)) (lf 3490073) (lf 136348770959462)) (node (node (lf 120407060603027) (lf 117654589980736) (lf 120407060603027) (lf 120407060603027)) (node (lf 57730333745161) (lf 7453313349478921994260) (lf 57730333745161) (lf 57730333745161)) (lf 3318163) (lf 125351037042712)) (node (node (lf 125906229436549) (lf 9150612001129799385178) (lf 125906229436549) (lf 125906229436549)) (node (lf 66526426882073) (lf 87967909937184) (lf 66526426882073) (lf 66526426882073)) (lf 125351036649483) (lf 8412697168098940895260))) (node (node (node (lf 1368199) (lf 819754092523339828) (lf 1368199) (lf 1368199)) (node (lf 103916265447573) (lf 7453232278088559411208) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728691) (lf 909835983359918150) (lf 1728691) (lf 1728691)) (lf 116553870213131)) (node (node (lf 117110136283283) (lf 1116992771199909942) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532063) (lf 747674510937079820) (lf 1532063) (lf 1532063)) (lf 3162407) (lf 100059182333976)) (node (node (lf 103914654638235) (lf 125351037075528) (lf 103914654638235) (lf 103914654638235)) (node (lf 1728595) (lf 6051252714582900473878) (lf 1728595) (lf 1728595)) (lf 3441003) (lf 1117012562409111576)) (node (node (lf 22542605918217) (lf 1103490772705525816) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832853205) (lf 7305658340891777351716) (lf 14832853205) (lf 14832853205)) (lf 954848891969896476) (lf 100062672109608))) (node (node (node (lf 221195) (lf 954862082686779444) (lf 221195) (lf 221195)) (node (lf 828762948696850582) (lf 7305793433487435923464) (lf 828762948696850582) (lf 828762948696850582)) (lf 136905573990584) (lf 117657073008712)) (node (node (lf 118209782145171) (lf 102261695512634) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 675621311187435540) (lf 1613893) (lf 1613893)) (lf 3408183) (lf 837768490630152216)) (node (node (lf 2080595991) (lf 1117012562409111624) (lf 2080595991) (lf 2080595991)) (node (lf 1531272257522515988) (lf 828744801116946454) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3473785) (lf 774704902110019612)) (node (node (lf 1400875) (lf 630578721601978376) (lf 1400875) (lf 1400875)) (node (lf 15369789635) (lf 909818389160394790) (lf 15369789635) (lf 15369789635)) (lf 125353654517800) (lf 116553870278696))))) (node (node (node (node (node (lf 286725) (lf 136347495497768) (lf 286725) (lf 286725)) (node (lf 837764100167843978) (lf 666607514862911496) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57731139018789) (lf 828753597209968678) (lf 57731139018789) (lf 57731139018789)) (lf 136348770959400)) (node (node (lf 1400971) (lf 98963160662068) (lf 1400971) (lf 1400971)) (node (lf 66524279136309) (lf 7969885227341442498568) (lf 66524279136309) (lf 66524279136309)) (lf 991297) (lf 9329000520)) (node (node (lf 18143619768341) (lf 8412697184591615311930) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042086981) (lf 675621314945531924) (lf 55531042086981) (lf 55531042086981)) (lf 3506491) (lf 963869282075574296)) (node (node (lf 10671579287) (lf 136347495743560) (lf 10671579287) (lf 10671579287)) (node (lf 121510330785941) (lf 7453376400973216923670) (lf 121510330785941) (lf 121510330785941)) (lf 3416479) (lf 8043591149838238384156))) (node (node (node (lf 1335443) (lf 7896017206044386557996) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 7453160220494521352200) (lf 3288719399) (lf 3288719399)) (node (lf 57731273498665) (lf 972878680487821360) (lf 57731273498665) (lf 57731273498665)) (lf 954862082686615563)) (node (node (lf 1140957193) (lf 100060390490166) (lf 1140957193) (lf 1140957193)) (node (lf 66524279021593) (lf 7231790286609372577804) (lf 66524279021593) (lf 66524279021593)) (lf 3195149) (lf 1117010363385823243)) (node (node (lf 84628054252200188107210772) (lf 125351037075520) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 13356253318) (lf 720657311219318804) (lf 13356253318) (lf 13356253318)) (lf 3539285) (lf 116553870213144)) (node (node (lf 12013854883) (lf 9150611997831264501844) (lf 12013854883) (lf 12013854883)) (node (lf 118761685926086) (lf 7453313352777456877594) (lf 118761685926086) (lf 118761685926086)) (lf 102263909990424) (lf 1116978477548437532))) (node (node (node (lf 13221601413) (lf 94563100852268) (lf 13221601413) (lf 13221601413)) (node (lf 6863008549520194945170) (lf 720650714149552136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974931) (lf 909828286778523704) (lf 974931) (lf 974931)) (lf 102258876825611)) (node (node (lf 14161240211) (lf 100062672289846) (lf 14161240211) (lf 14161240211)) (node (lf 12550824091) (lf 720652909414711308) (lf 12550824091) (lf 12550824091)) (lf 3326235) (lf 774704900767711256)) (node (node (lf 8043618171440365453450) (lf 119853881704512) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829040083011) (lf 7969876226739257507860) (lf 58829040083011) (lf 58829040083011)) (lf 3424613) (lf 136347495530520)) (node (node (lf 1026919682631049348) (lf 136347495776358) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564384981) (lf 7305793446681575456800) (lf 14564384981) (lf 14564384981)) (lf 136348770959384) (lf 810742494416699432))) (node (node (node (lf 40134926082057) (lf 9150422829054728552500) (lf 40134926082057) (lf 40134926082057)) (node (lf 9002839869819446395028) (lf 7305676339897124077576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2007221) (lf 118754235891800) (lf 2007221) (lf 2007221)) (lf 125351036977163)) (node (node (lf 810733704834072708) (lf 981886979388473402) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5033746499) (lf 76972793659404) (lf 5033746499) (lf 5033746499)) (lf 3375405) (lf 116553870016536)) (node (node (lf 103914386137229) (lf 981901273039798344) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698586323) (lf 6125057705276382412822) (lf 14698586323) (lf 14698586323)) (lf 3482023) (lf 136347495776280)) (node (node (lf 31338833174537) (lf 134703462809670) (lf 31338833174537) (lf 31338833174537)) (node (lf 12913148743045081579550) (lf 828752495148138532) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 1116978477548142603) (lf 1116994970222805032)))) (node (node (node (node (lf 1106053) (lf 981901273039798312) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 7453151213295266594824) (lf 26941055131661) (lf 26941055131661)) (node (lf 1603336999258325028) (lf 7453376409769309945894) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 954857688062918700)) (node (node (lf 80999653353768227677749252) (lf 954862084163272756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339772715033) (lf 909801897828368392) (lf 31339772715033) (lf 31339772715033)) (lf 3227907) (lf 9060532300)) (node (node (lf 18143619768329) (lf 1116994970223198266) (lf 18143619768329) (lf 18143619768329)) (node (lf 116561454579844) (lf 6789095454835348815892) (lf 116561454579844) (lf 116561454579844)) (lf 3359043) (lf 98963160465432)) (node (node (lf 18144022470681) (lf 117654589980748) (lf 18144022470681) (lf 18144022470681)) (node (lf 9003002018649834406036) (lf 909809595080851478) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 117656804573195) (lf 9150404801462079504412))) (node (node (node (lf 1089541) (lf 7896044227642150830124) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 5903651732698609958920) (lf 1466419) (lf 1466419)) (node (lf 66527500738633) (lf 972886377069330480) (lf 66527500738633) (lf 66527500738633)) (lf 981883680853491723)) (node (node (lf 3288604689) (lf 981884780365217846) (lf 3288604689) (lf 3288604689)) (node (lf 136351858475188) (lf 666609717644263436) (lf 136351858475188) (lf 136351858475188)) (lf 3293455) (lf 1117012563415990362)) (node (node (lf 32437673631771) (lf 981901273039798336) (lf 32437673631771) (lf 32437673631771)) (node (lf 40136939708425) (lf 747678908983590932) (lf 40136939708425) (lf 40136939708425)) (lf 3391835) (lf 6845628440)) (node (node (lf 1351717) (lf 981902373356781654) (lf 1351717) (lf 1351717)) (node (lf 118211594469526) (lf 7305649331493499338784) (lf 118211594469526) (lf 118211594469526)) (lf 9328721944) (lf 1026906483658915868))) (node (node (node (lf 1105927) (lf 9150539918246993887276) (lf 1105927) (lf 1105927)) (node (lf 11363446580124630417428) (lf 6789140484234552836104) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 679987) (lf 891820484667686980) (lf 679987) (lf 679987)) (lf 981886979388424203)) (node (node (lf 46731190542357) (lf 963870382929657910) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 7453205258689818394636) (lf 12685107373) (lf 12685107373)) (lf 3473693) (lf 85766739034136)) (node (node (lf 18143888236557) (lf 1117018059967332416) (lf 18143888236557) (lf 18143888236557)) (node (lf 14631395466) (lf 891794096388620308) (lf 14631395466) (lf 14631395466)) (lf 3359079) (lf 1117009263874179096)) (node (node (lf 88859811084653856798556166) (lf 1103500665089097736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232909840411) (lf 891800693458386976) (lf 52232909840411) (lf 52232909840411)) (lf 810733704162213916) (lf 837768490630152232))) (node (node (node (lf 79791760605869320014209030) (lf 963869282075672628) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11437512781245968695334) (lf 74773770403848) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 7986798679) (lf 9329000512)) (node (node (lf 954862087519248516) (lf 1116994970222854202) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 14161584323) (lf 882782499758440460) (lf 14161584323) (lf 14161584323)) (lf 3375413) (lf 7113867288)) (node (node (lf 8117414157133615939724) (lf 1117009263874179144) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430134467) (lf 7305658333195195957270) (lf 14430134467) (lf 14430134467)) (lf 3506547) (lf 85766739132444)) (node (node (lf 57727649128485) (lf 5903588682303826657288) (lf 57727649128485) (lf 57727649128485)) (node (lf 1810593) (lf 828752498369429540) (lf 1810593) (lf 1810593)) (lf 102263909990440) (lf 117653516058664)))) (node (node (node (node (lf 1597573) (lf 1117010363385823272) (lf 1597573) (lf 1597573)) (node (lf 1351104630041640972) (lf 5682272789415183171592) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 134155788370084) (lf 972868785957175334) (lf 134155788370084) (lf 134155788370084)) (lf 1116987273641295883)) (node (node (lf 85771370446980) (lf 8412697181293080428596) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737953542169) (lf 5534689831825006821388) (lf 35737953542169) (lf 35737953542169)) (lf 3383707) (lf 116555346771979)) (node (node (lf 18143619751945) (lf 119852807815232) (lf 18143619751945) (lf 18143619751945)) (node (lf 125358554259588) (lf 6272613642368306118676) (lf 125358554259588) (lf 125358554259588)) (lf 3457353) (lf 1116992771199516696)) (node (node (lf 10805821596) (lf 1117018059967332428) (lf 10805821596) (lf 10805821596)) (node (lf 52232775721031) (lf 6272613645666841002010) (lf 52232775721031) (lf 52232775721031)) (lf 85771235328024) (lf 85766739329052))) (node (node (node (lf 4630585349) (lf 94563100786732) (lf 4630585349) (lf 4630585349)) (node (lf 3557187603) (lf 6125039683181291503624) (lf 3557187603) (lf 3557187603)) (node (lf 13282196222757368004648) (lf 7453367412465659838520) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 1116991672695062580)) (node (node (lf 10134659219) (lf 1116992771199598646) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 675616916899020812) (lf 32439015923739) (lf 32439015923739)) (lf 3211543) (lf 1117018059967332363)) (node (node (lf 85232590957989897410068490) (lf 1117009263874179136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57730333745221) (lf 81370840170516) (lf 57730333745221) (lf 57730333745221)) (lf 3539291) (lf 116553870278680)) (node (node (lf 55528894341157) (lf 1117010363385954390) (lf 55528894341157) (lf 55528894341157)) (node (lf 48934106603545) (lf 747685506053357600) (lf 48934106603545) (lf 48934106603545)) (lf 116557561364504) (lf 954848889755303964))) (node (node (node (lf 581639) (lf 9150611975841031946284) (lf 581639) (lf 581639)) (node (lf 101716973740181) (lf 6789149491433807593480) (lf 101716973740181) (lf 101716973740181)) (node (lf 2007219) (lf 972885278631592004) (lf 2007219) (lf 2007219)) (lf 9328721984)) (node (node (lf 83418980732527781374738436) (lf 9150566945342316298294) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992669) (lf 738667311682322444) (lf 12684992669) (lf 12684992669)) (lf 3211553) (lf 1116978477548142616)) (node (node (lf 1279039888305635340) (lf 116553870311496) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5302214727) (lf 972858890352525332) (lf 5302214727) (lf 5302214727)) (lf 3342697) (lf 1117010363385823256)) (node (node (lf 100066766635142) (lf 1103490771497566246) (lf 100066766635142) (lf 100066766635142)) (node (lf 120960977617050) (lf 87967910314016) (lf 120960977617050) (lf 120960977617050)) (lf 85771235622940) (lf 1116991671687872552))) (node (node (node (lf 1122438) (lf 98963160563764) (lf 1122438) (lf 1122438)) (node (lf 12416639143) (lf 7969822176946659196936) (lf 12416639143) (lf 12416639143)) (lf 13872496543862660726840) (lf 9060319304)) (node (node (lf 84022336846697872777953286) (lf 981886979388538938) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235342531) (lf 76972794036236) (lf 15235342531) (lf 15235342531)) (lf 3506485) (lf 1026915279751708696)) (node (node (lf 2214846491) (lf 1026940568519524424) (lf 2214846491) (lf 2214846491)) (node (lf 8043744303020015894674) (lf 7305739397988488773654) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3408249) (lf 1026906483658653724)) (node (node (lf 57727649128457) (lf 630578717843881992) (lf 57727649128457) (lf 57727649128457)) (node (lf 6913040483) (lf 765703199339659302) (lf 6913040483) (lf 6913040483)) (lf 9328721960) (lf 7114063912)))) (node (node (node (node (lf 1597575) (lf 1117018059967332392) (lf 1597575) (lf 1597575)) (node (lf 103365704237220) (lf 675614714117668872) (lf 103365704237220) (lf 103365704237220)) (node (lf 13208400238713586335814) (lf 7453313361573549899818) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 98965375156276)) (node (node (lf 81605370723245044590002182) (lf 1116991671688282164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 66524279119897) (lf 6124985642184786214924) (lf 66524279119897) (lf 66524279119897)) (lf 3260681) (lf 1026938371845161046)) (node (node (lf 48932092846101) (lf 136347495497792) (lf 48932092846101) (lf 48932092846101)) (node (lf 56630687899719) (lf 7305631310497920057364) (lf 56630687899719) (lf 56630687899719)) (lf 3391829) (lf 1026922976333217816)) (node (node (lf 11476967587) (lf 9150548947436481200212) (lf 11476967587) (lf 11476967587)) (node (lf 103367511432038939215151174) (lf 7305631313796454940698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 94560952975371) (lf 981870486714056732))) (node (node (node (lf 11074084997) (lf 1026915279751872556) (lf 11074084997) (lf 11074084997)) (node (lf 12148170915) (lf 7305631303900850290696) (lf 12148170915) (lf 12148170915)) (node (lf 199018785882154) (lf 7969885253729721565240) (lf 199018785882154) (lf 199018785882154)) (lf 1026920779927552054)) (node (node (lf 10403111059) (lf 981884780365283382) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 7231817308207136849932) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 3522841) (lf 136348502524010)) (node (node (lf 120409073885339) (lf 117654858416192) (lf 120409073885339) (lf 120409073885339)) (node (lf 12101532535098123534404) (lf 7969822183543728963604) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 3342687) (lf 7114129432)) (node (node (lf 810742502000967812) (lf 1117012562409209946) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 66526426865737) (lf 7453313356075991760928) (lf 66526426865737) (lf 66526426865737)) (lf 9060532248) (lf 9150566931048665137180))) (node (node (node (lf 1630343) (lf 7896026217641687826484) (lf 1630343) (lf 1630343)) (node (lf 101716973625493) (lf 747672311242735624) (lf 101716973625493) (lf 101716973625493)) (node (lf 134155586912434) (lf 972886377472131142) (lf 134155586912434) (lf 134155586912434)) (lf 116557561364544)) (node (node (lf 99516339626117) (lf 1116992771199942710) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499295) (lf 765688905688498188) (lf 1499295) (lf 1499295)) (lf 3227943) (lf 102258474024984)) (node (node (lf 103914386186389) (lf 6845726792) (lf 103914386186389) (lf 103914386186389)) (node (lf 5839167571) (lf 6125039690877872898070) (lf 5839167571) (lf 5839167571)) (lf 3457387) (lf 125351171489816)) (node (node (lf 57727112241189) (lf 1103492971728814136) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832853149) (lf 7453232293481722200100) (lf 14832853149) (lf 14832853149)) (lf 954848888546885643) (lf 1116992771199516712))) (node (node (node (lf 352267) (lf 963869282075738164) (lf 352267) (lf 352267)) (node (lf 1515577) (lf 7969876220142187741192) (lf 1515577) (lf 1515577)) (lf 2007261) (lf 119856096297032)) (node (node (lf 819742003734659206) (lf 1116994970222919738) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734143692867) (lf 6789077440436839301140) (lf 46734143692867) (lf 46734143692867)) (lf 3359035) (lf 98960341893144)) (node (node (lf 6375596055) (lf 125351171489864) (lf 6375596055) (lf 6375596055)) (node (lf 1531270608053633044) (lf 828744801788035094) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3506553) (lf 774704904660156444)) (node (node (lf 58827831877675) (lf 5534689829625983565832) (lf 58827831877675) (lf 58827831877675)) (node (lf 15369789603) (lf 91266444820518) (lf 15369789603) (lf 15369789603)) (lf 9328967720) (lf 117653516124200))))) (node (node (node (node (node (lf 548869) (lf 116553870311464) (lf 548869) (lf 548869)) (node (lf 102266058326154) (lf 6789068426640514777096) (lf 102266058326154) (lf 102266058326154)) (node (lf 1603338648727339076) (lf 828753597881057318) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 94562295316491)) (node (node (lf 1663115) (lf 1116991671688069172) (lf 1663115) (lf 1663115)) (node (lf 35737953558569) (lf 891787499318853640) (lf 35737953558569) (lf 35737953558569)) (lf 3162371) (lf 136348502523976)) (node (node (lf 13745439023113) (lf 9150566947541339553850) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182403) (lf 5903651739295679725588) (lf 125908377182403) (lf 125908377182403)) (lf 3522875) (lf 981883680853491736)) (node (node (lf 1302683) (lf 136347495776328) (lf 1302683) (lf 1302683)) (node (lf 119311307415701) (lf 7969885235038023893014) (lf 119311307415701) (lf 119311307415701)) (lf 3383707) (lf 810733701679185948))) (node (node (node (lf 1597587) (lf 819749694476828716) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 7969669054559328321544) (lf 3154468903) (lf 3154468903)) (node (lf 66527500755017) (lf 101162049536048) (lf 66527500755017) (lf 66527500755017)) (lf 954862086377865268)) (node (node (lf 2214731789) (lf 100060658925622) (lf 2214731789) (lf 2214731789)) (node (lf 136901614297269) (lf 7305577262904345001996) (lf 136901614297269) (lf 136901614297269)) (lf 3260685) (lf 1117010364661170262)) (node (node (lf 84628054252200188107210760) (lf 7114162240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14362927238) (lf 6125057704176870785044) (lf 14362927238) (lf 14362927238)) (lf 3359063) (lf 117653516058648)) (node (node (lf 15235080355) (lf 1117009263874326612) (lf 15235080355) (lf 15235080355)) (node (lf 118761685926038) (lf 7969822186842263846938) (lf 118761685926038) (lf 118761685926038)) (lf 9060220952) (lf 85767007830044))) (node (node (node (lf 11074183301) (lf 1026915279751938092) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 6125057697579801018376) (lf 1482805) (lf 1482805)) (node (lf 974899) (lf 972878680890736696) (lf 974899) (lf 974899)) (lf 102263910039610)) (node (node (lf 7748434236364146507923) (lf 1116992771199696950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550758555) (lf 6789122472035066576908) (lf 12550758555) (lf 12550758555)) (lf 3375389) (lf 810733698323546136)) (node (node (lf 8043618172539877081226) (lf 1117012562409111616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 58829979623499) (lf 882786897133862932) (lf 58829979623499) (lf 58829979623499)) (lf 3457381) (lf 963886874261880856)) (node (node (lf 56628540153895) (lf 1103463281693196296) (lf 56628540153895) (lf 56628540153895)) (node (lf 16711885015) (lf 882793494203629600) (lf 16711885015) (lf 16711885015)) (lf 85771235426332) (lf 94562295316520))) (node (node (node (lf 79790579942186610048679940) (lf 98960878862388) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 9002857884217955877012) (lf 765686710423339016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8121147495) (lf 125353654517824)) (node (node (lf 954848892909928580) (lf 1026922976333267002) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97322144410151951708749891) (lf 7305739392490930634764) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 3457325) (lf 117653515862040)) (node (node (lf 6936696433977169445004) (lf 1026937269984591944) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14295916739) (lf 7305649325995941199894) (lf 14295916739) (lf 14295916739)) (lf 3359091) (lf 819740897712603164)) (node (node (lf 57728185999399) (lf 5460866824533992112136) (lf 57728185999399) (lf 57728185999399)) (node (lf 1576312102422429726) (lf 891802890870849572) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 1116978478823964700) (lf 4832362536)))) (node (node (node (node (lf 1138821) (lf 1026937269984591912) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 7969660047360073564168) (lf 24741897609229) (lf 24741897609229)) (node (lf 1603338648727093284) (lf 7969885243834116915238) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 954857684640038923)) (node (node (lf 81000833945388945089052676) (lf 9150539922645040398388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524279136297) (lf 972852292611670024) (lf 66524279136297) (lf 66524279136297)) (lf 3252619) (lf 136348770959436)) (node (node (lf 31338296188951) (lf 5100863552) (lf 31338296188951) (lf 31338296188951)) (node (lf 125357547602052) (lf 7231817312605183361044) (lf 125357547602052) (lf 125357547602052)) (lf 3162439) (lf 1116991671687872536)) (node (node (lf 35736342732825) (lf 1117010363385823308) (lf 35736342732825) (lf 35736342732825)) (node (lf 9003002017000365523092) (lf 972859989864153110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9060532235) (lf 837755296893321244))) (node (node (node (lf 872488965) (lf 837764095536480300) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 6125012661583527231496) (lf 3691421747) (lf 3691421747)) (node (lf 66527500738601) (lf 108858631045168) (lf 66527500738601) (lf 66527500738601)) (lf 1026919677798285323)) (node (node (lf 1543675923) (lf 1026920777310011446) (lf 1543675923) (lf 1543675923)) (node (lf 16644513974) (lf 5903633720499123699724) (lf 16644513974) (lf 16644513974)) (lf 3195157) (lf 1117012562409111563)) (node (node (lf 50031738724379) (lf 1026937269984591936) (lf 50031738724379) (lf 50031738724379)) (node (lf 57730333745223) (lf 765693303735009300) (lf 57730333745223) (lf 57730333745223)) (lf 3440987) (lf 7114063896)) (node (node (lf 29140078370853) (lf 9150566962934502342742) (lf 29140078370853) (lf 29140078370853)) (node (lf 1777753) (lf 738678306127511584) (lf 1777753) (lf 1777753)) (lf 9060319256) (lf 1116978477548503068))) (node (node (node (lf 73735) (lf 963864885103083564) (lf 73735) (lf 73735)) (node (lf 1387137825643986964) (lf 7305649318299359805448) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1666396739890462770) (lf 891820485338775620) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 102263910383674)) (node (node (lf 46732801155093) (lf 9150548930943806783542) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107357) (lf 720652912501719052) (lf 12685107357) (lf 12685107357)) (lf 3490077) (lf 1026906483658555416)) (node (node (lf 15944730714125) (lf 7114375232) (lf 15944730714125) (lf 15944730714125)) (node (lf 42336231399437) (lf 891794097059708948) (lf 42336231399437) (lf 42336231399437)) (lf 3424615) (lf 981902372551442456)) (node (node (lf 88859811120685952419553286) (lf 1103490769752735756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1558297154224275530) (lf 891800694129475616) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 819740897712504843) (lf 98960341893160))) (node (node (node (lf 9195012228) (lf 981883680853590068) (lf 9195012228) (lf 9195012228)) (node (lf 11437512781245968695318) (lf 7231952413996934955016) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7986798647) (lf 136348502523968)) (node (node (lf 47830433718291) (lf 102259682246714) (lf 47830433718291) (lf 47830433718291)) (node (lf 15235326147) (lf 7453376395475658784780) (lf 15235326147) (lf 15235326147)) (lf 3391797) (lf 136347495235608)) (node (node (lf 8117414155484147122316) (lf 981902372551442504) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430134419) (lf 747680008495218710) (lf 14430134419) (lf 14430134419)) (lf 3539315) (lf 954848888546983964)) (node (node (lf 57727112224777) (lf 6051162634893771505672) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777825) (lf 891802892481642532) (lf 1777825) (lf 1777825)) (lf 9060220968) (lf 119852807749672)))) (node (node (node (node (lf 1138823) (lf 1026940568519524392) (lf 1138823) (lf 1138823)) (node (lf 1351106279510409228) (lf 5903633718300100444168) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1099004218327990436) (lf 91266445197350) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1116987274916986924)) (node (node (lf 94567463469188) (lf 9150566944242804670516) (lf 94567463469188) (lf 94567463469188)) (node (lf 66524816023605) (lf 5682263784414951669772) (lf 66524816023605) (lf 66524816023605)) (lf 3178761) (lf 1117009264881107028)) (node (node (lf 31338296188949) (lf 125351037042752) (lf 31338296188949) (lf 31338296188949)) (node (lf 1630279) (lf 720657307461222420) (lf 1630279) (lf 1630279)) (lf 3375437) (lf 102258876825624)) (node (node (lf 2617548835) (lf 136347495743564) (lf 2617548835) (lf 2617548835)) (node (lf 52232775720983) (lf 720660605996105754) (lf 52232775720983) (lf 52232775720983)) (lf 9060024344) (lf 85767007764508))) (node (node (node (lf 1409392645) (lf 954857684640202796) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 720650710391455752) (lf 3959873587) (lf 3959873587)) (node (lf 13282196222757233557544) (lf 7969876246530466807864) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 1116991672963498036)) (node (node (lf 10403094675) (lf 100060658991158) (lf 10403094675) (lf 10403094675)) (node (lf 172627285393450) (lf 6125012663782550487052) (lf 172627285393450) (lf 172627285393450)) (lf 3227927) (lf 1117018061242564708)) (node (node (lf 102815008792731) (lf 981902372551442496) (lf 102815008792731) (lf 102815008792731)) (node (lf 48933166948361) (lf 7231952420594004721684) (lf 48933166948361) (lf 48933166948361)) (lf 3162463) (lf 117653516124184)) (node (node (lf 125906229436579) (lf 1117010363385987158) (lf 125906229436579) (lf 125906229436579)) (node (lf 66526426882121) (lf 7305676353091263610912) (lf 66526426882121) (lf 66526426882121)) (lf 117656804573208) (lf 9150539909450900865052))) (node (node (node (lf 1122439) (lf 1116987273641771052) (lf 1122439) (lf 1122439)) (node (lf 99517816152213) (lf 7231871349203642138632) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859795) (lf 107759119614020) (lf 1859795) (lf 1859795)) (lf 9328754752)) (node (node (lf 99516339626131) (lf 9150611981338590085174) (lf 99516339626131) (lf 99516339626131)) (node (lf 851282596235411612) (lf 747674507178983436) (lf 851282596235411612) (lf 851282596235411612)) (lf 3244321) (lf 94560953106456)) (node (node (lf 1279038238836817932) (lf 117653516157000) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6375989323) (lf 81370840547348) (lf 6375989323) (lf 6375989323)) (lf 3359083) (lf 1026940568519524376)) (node (node (lf 12215181446) (lf 134703462531120) (lf 12215181446) (lf 12215181446)) (node (lf 120960977551514) (lf 747687701318516772) (lf 120960977551514) (lf 120960977551514)) (lf 85770967253020) (lf 100059853537320))) (node (node (node (lf 1138699) (lf 1116991671687970868) (lf 1138699) (lf 1138699)) (node (lf 12416639127) (lf 828737104535552008) (lf 12416639127) (lf 12416639127)) (lf 16712106200) (lf 9328754760)) (node (node (lf 84023517438318590189256710) (lf 1026922976333332538) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161633475) (lf 5903633724897170210836) (lf 14161633475) (lf 14161633475)) (lf 3522869) (lf 94564845453336)) (node (node (lf 2214846487) (lf 119853613269064) (lf 2214846487) (lf 2214846487)) (node (lf 1744981) (lf 7453313350578433622038) (lf 1744981) (lf 1744981)) (lf 3424633) (lf 85768752398364)) (node (node (lf 57728185999369) (lf 7305541231908302716936) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181475939) (lf 828753594659766310) (lf 7181475939) (lf 7181475939)) (lf 116553870016523) (lf 136347495432232)))) (node (node (node (node (lf 1204363) (lf 136347495743528) (lf 1204363) (lf 1204363)) (node (lf 95119165653132) (lf 6789077433839769534472) (lf 95119165653132) (lf 95119165653132)) (node (lf 108203214755541699262988326) (lf 828755796233224234) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 98960878764043)) (node (node (lf 1302667) (lf 1116991671688314932) (lf 1302667) (lf 1302667)) (node (lf 35737953443865) (lf 6272559594774731063308) (lf 35737953443865) (lf 35737953443865)) (lf 3293449) (lf 117656804704342)) (node (node (lf 31338296188937) (lf 116553870311488) (lf 31338296188937) (lf 31338296188937)) (node (lf 98530627489893313900199942) (lf 7453205263087864905748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3424597) (lf 1116994970222805016)) (node (node (lf 12013838499) (lf 8412697198885266473044) (lf 12013838499) (lf 12013838499)) (node (lf 103367511405016791359471638) (lf 765696602269892634) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 94567328481304) (lf 1026906483658850332))) (node (node (node (lf 13221568645) (lf 94564845617196) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 7453205256490795139080) (lf 12148170899) (lf 12148170899)) (node (lf 1630361895557480490) (lf 891813887597920312) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064618692662)) (node (node (lf 12013723795) (lf 1026920777310076982) (lf 12013723795) (lf 12013723795)) (node (lf 12685107355) (lf 7305604284502109274124) (lf 12685107355) (lf 12685107355)) (lf 3162395) (lf 136347495776267)) (node (node (lf 6862900449933387776138) (lf 1117010363385823296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 99135754527523827993837576) (lf 828743701605318676) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 3514795) (lf 136347495497752)) (node (node (lf 1026919682631049378) (lf 1117012562409242714) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933972287513) (lf 7969822190140798730272) (lf 48933972287513) (lf 48933972287513)) (lf 9328967704) (lf 9150611967044938924060))) (node (node (node (lf 1122313) (lf 837768491032854580) (lf 1122313) (lf 1122313)) (node (lf 103915996881045) (lf 747672311913824264) (lf 103915996881045) (lf 103915996881045)) (node (lf 2040053) (lf 972886378143219782) (lf 2040053) (lf 2040053)) (lf 119855827861568)) (node (node (lf 117108525670533) (lf 102259413745722) (lf 117108525670533) (lf 117108525670533)) (node (lf 12483739806) (lf 6789167508031340363788) (lf 12483739806) (lf 12483739806)) (lf 3309863) (lf 4295295000)) (node (node (lf 103914386186381) (lf 7114162248) (lf 103914386186381) (lf 103914386186381)) (node (lf 6107603027) (lf 6789122477532624715798) (lf 6107603027) (lf 6107603027)) (lf 3506539) (lf 1117018059967332376)) (node (node (lf 31339370061863) (lf 134702523285560) (lf 31339370061863) (lf 31339370061863)) (node (lf 1810645) (lf 747687705076613156) (lf 1810645) (lf 1810645)) (lf 954848892238331932) (lf 102258876825640))) (node (node (node (lf 614411) (lf 981883680853655604) (lf 614411) (lf 614411)) (node (lf 35737953558581) (lf 882780300064096264) (lf 35737953558581) (lf 35737953558581)) (lf 2007229) (lf 125353386082376)) (node (node (lf 963857191810515078) (lf 1116994970222952506) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 46734412161093) (lf 7231799298206673846292) (lf 46734412161093) (lf 46734412161093)) (lf 3391803) (lf 98960878764056)) (node (node (lf 10805829787) (lf 125351439925320) (lf 10805829787) (lf 10805829787)) (node (lf 1531272257522401300) (lf 7305793441184017317910) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3539321) (lf 9150359765465805717532)) (node (node (lf 90067113590792198824411146) (lf 5682263782215928414216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125359560868002) (lf 7305739406784581795878) (lf 125359560868002) (lf 125359560868002)) (lf 9329000488) (lf 119852807815208))))) (node (node (node (node (node (lf 548899) (lf 125351037075496) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 7231790284410349322248) (lf 1417261) (lf 1417261)) (node (lf 1603338648727339044) (lf 7305793449980110340134) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 94567328645164)) (node (node (lf 1155085) (lf 8043735278220454035508) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 891787499989942280) (lf 35737953558553) (lf 35737953558553)) (lf 3187075) (lf 136348770959432)) (node (node (lf 31337759301653) (lf 9150611983537613340730) (lf 31337759301653) (lf 31337759301653)) (node (lf 125908377182341) (lf 6125012668180596998164) (lf 125908377182341) (lf 125908377182341)) (lf 3350935) (lf 1026919677798285336)) (node (node (lf 1302679) (lf 116555078336588) (lf 1302679) (lf 1302679)) (node (lf 121510330671253) (lf 891795195900248086) (lf 121510330671253) (lf 121510330671253)) (lf 9059893259) (lf 9150395794262824747036))) (node (node (node (lf 1597603) (lf 9150404810258172526636) (lf 1597603) (lf 1597603)) (node (lf 35737416605737) (lf 675614717204676616) (lf 35737416605737) (lf 35737416605737)) (node (lf 66527500754985) (lf 107759119401008) (lf 66527500754985) (lf 66527500754985)) (lf 963869285364187188)) (node (node (lf 2214731785) (lf 954863182198341686) (lf 2214731785) (lf 2214731785)) (node (lf 12416630964) (lf 7453151215494289850380) (lf 12416630964) (lf 12416630964)) (lf 3162383) (lf 1026940571136852058)) (node (node (lf 84628054252200188107194376) (lf 136347495530560) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 48933166964805) (lf 7305649324896429572116) (lf 48933166964805) (lf 48933166964805)) (lf 3408215) (lf 119852807749656)) (node (node (lf 12013887651) (lf 1117009263874359380) (lf 12013887651) (lf 12013887651)) (node (lf 972895731106496662) (lf 882790196339834906) (lf 972895731106496662) (lf 972895731106496662)) (lf 9328656408) (lf 954848888547246108))) (node (node (node (lf 13221666949) (lf 1116987273641525292) (lf 13221666949) (lf 13221666949)) (node (lf 1387139475112869924) (lf 6272631650169745866760) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 811091) (lf 972878681561825336) (lf 811091) (lf 811091)) (lf 102263910105146)) (node (node (lf 1220629) (lf 954863183674900534) (lf 1220629) (lf 1220629)) (node (lf 846779546229620890) (lf 7231844329804901122060) (lf 846779546229620890) (lf 846779546229620890)) (lf 3391773) (lf 837755296490422296)) (node (node (lf 1286173) (lf 125351171489856) (lf 1286173) (lf 1286173)) (node (lf 119860392116362) (lf 7453376399873705295892) (lf 119860392116362) (lf 119860392116362)) (lf 3506533) (lf 981901273039798296)) (node (node (lf 30239724199971) (lf 1103464381204840456) (lf 30239724199971) (lf 30239724199971)) (node (lf 16711885013) (lf 882793494874718240) (lf 16711885013) (lf 16711885013)) (lf 810733703893778460) (lf 1116987273641295912))) (node (node (node (lf 79791760533807327459983364) (lf 98961147297844) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9002857885867424645268) (lf 828737101985349640) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8121147479) (lf 9328967744)) (node (node (lf 954862087519248530) (lf 102261427011642) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 13356277955) (lf 7969822179145682452492) (lf 13356277955) (lf 13356277955)) (lf 3522861) (lf 119852807553048)) (node (node (lf 8117288054694580748428) (lf 116555078336584) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14295916691) (lf 738672809240461334) (lf 14295916691) (lf 14295916691)) (lf 3391859) (lf 837755296490520604)) (node (node (lf 57727112241161) (lf 5534653800828964536328) (lf 57727112241161) (lf 57727112241161)) (node (lf 12913148743045081579550) (lf 90166933192740) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 94567328481320) (lf 5100797992)))) (node (node (node (node (lf 1204357) (lf 1117009263874179112) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 666607517949919240) (lf 26941055082509) (lf 26941055082509)) (node (lf 125909316706469) (lf 891803991993270310) (lf 125909316706469) (lf 125909316706469)) (lf 963864887317676076)) (node (node (lf 81000834017446539126980612) (lf 8043744285419708792884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279136281) (lf 972852293282758664) (lf 66524279136281) (lf 66524279136281)) (lf 3318163) (lf 981901273039798283)) (node (node (lf 31337759301641) (lf 116553870278720) (lf 31337759301641) (lf 31337759301641)) (node (lf 1026937276495052932) (lf 7305604288900155785236) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3227975) (lf 100059853537304)) (node (node (lf 10625473221738958618640) (lf 1117012562409111628) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 9003002018649834291348) (lf 82470352175126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 85770966892568) (lf 7822257242551085383708))) (node (node (node (lf 1409359877) (lf 9150422824656682041388) (lf 1409359877) (lf 1409359877)) (node (lf 3959857203) (lf 7305604282303086018568) (lf 3959857203) (lf 3959857203)) (node (lf 57731139051561) (lf 118754235842608) (lf 57731139051561) (lf 57731139051561)) (lf 1026919680415924276)) (node (node (lf 1812111379) (lf 100062403756086) (lf 1812111379) (lf 1812111379)) (node (lf 16644513972) (lf 6789077436038792790028) (lf 16644513972) (lf 16644513972)) (lf 3227925) (lf 1117012563684425818)) (node (node (lf 85231410240267290920763402) (lf 116555078336576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166964745) (lf 7453250299084138692628) (lf 48933166964745) (lf 48933166964745)) (lf 3473755) (lf 136347495432216)) (node (node (lf 55528357437477) (lf 9150611998930776129622) (lf 55528357437477) (lf 55528357437477)) (node (lf 48934106603593) (lf 747685502295261216) (lf 48934106603593) (lf 48934106603593)) (lf 116557292929048) (lf 1116978477548535836))) (node (node (node (lf 188423) (lf 8412697176895033917484) (lf 188423) (lf 188423)) (node (lf 1387139475112755220) (lf 738665112659066888) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 2007267) (lf 909834883848290372) (lf 2007267) (lf 2007267)) (lf 1116994971498381370)) (node (node (lf 46732801187861) (lf 8412697182392592056374) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 720652913172807692) (lf 12685058221) (lf 12685058221)) (lf 3522845) (lf 85768752300056)) (node (node (lf 18143888187405) (lf 136347495743552) (lf 18143888187405) (lf 18143888187405)) (node (lf 182524098199620) (lf 909808495569223700) (lf 182524098199620) (lf 182524098199620)) (lf 3457383) (lf 1026938369496236056)) (node (node (lf 100066766635142) (lf 1103489670912180246) (lf 100066766635142) (lf 100066766635142)) (node (lf 1558295504352788506) (lf 909815092638990368) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 837755296490422283) (lf 981883680853491752))) (node (node (node (lf 9195012228) (lf 1026919677798383668) (lf 9195012228) (lf 9195012228)) (node (lf 93696104703966975552176150) (lf 7305739390291907379208) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7986667575) (lf 136347495432203)) (node (node (lf 47830836387863) (lf 954865381221662778) (lf 47830836387863) (lf 47830836387863)) (node (lf 13624729795) (lf 891789699013197836) (lf 13624729795) (lf 13624729795)) (lf 3424565) (lf 810742494416699416)) (node (node (lf 8117414157133615890572) (lf 1026938369496236104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14698569923) (lf 891795194289455126) (lf 14698569923) (lf 14698569923)) (lf 3252619) (lf 963856087935942684)) (node (node (lf 31339370061833) (lf 6124949611188743929864) (lf 31339370061833) (lf 31339370061833)) (node (lf 14765719712) (lf 891802893152731172) (lf 14765719712) (lf 14765719712)) (lf 9328656424) (lf 125351036977192)))) (node (node (node (node (lf 1204359) (lf 1117012562409111592) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 6051207670890045292552) (lf 95119232770189) (lf 95119232770189)) (node (lf 134155788124324) (lf 828755793683021866) (lf 134155788124324) (lf 134155788124324)) (lf 98965106720820)) (node (node (lf 94568470126730) (lf 9150611980239078457396) (lf 94568470126730) (lf 94568470126730)) (node (lf 31339638497305) (lf 5903624713299868942348) (lf 31339638497305) (lf 31339638497305)) (lf 3211529) (lf 1117009263874179083)) (node (node (lf 31337759285257) (lf 6845694016) (lf 31337759285257) (lf 31337759285257)) (node (lf 47833655337027) (lf 6789122476433113088020) (lf 47833655337027) (lf 47833655337027)) (lf 3457357) (lf 954865381221548056)) (node (node (lf 2886000675) (lf 136347495776332) (lf 2886000675) (lf 2886000675)) (node (lf 48934106488855) (lf 6789122479731647971354) (lf 48934106488855) (lf 48934106488855)) (lf 9328459800) (lf 954848888547180572))) (node (node (node (lf 2483200005) (lf 963864884029161516) (lf 2483200005) (lf 2483200005)) (node (lf 12282405043) (lf 6789122469836043321352) (lf 12282405043) (lf 12282405043)) (node (lf 199018786078794) (lf 882806689014251576) (lf 199018786078794) (lf 199018786078794)) (lf 100064618348598)) (node (node (lf 12013707411) (lf 954863182198407222) (lf 12013707411) (lf 12013707411)) (node (lf 172627285393434) (lf 6272586616372495335436) (lf 172627285393434) (lf 172627285393434)) (lf 3408153) (lf 7114375179)) (node (node (lf 120407194837147) (lf 1026938369496236096) (lf 120407194837147) (lf 120407194837147)) (node (lf 57729259970569) (lf 7305739396888977145876) (lf 57729259970569) (lf 57729259970569)) (lf 3244383) (lf 119852807815192)) (node (node (lf 125906229502117) (lf 1026940568922259546) (lf 125906229502117) (lf 125906229502117)) (node (lf 48934106505241) (lf 891800691847594016) (lf 48934106505241) (lf 48934106505241)) (lf 117657073008664) (lf 9150548916650155622428))) (node (node (node (lf 1237127) (lf 1116987273641803820) (lf 1237127) (lf 1237127)) (node (lf 103916265447589) (lf 7305658325498614562824) (lf 103916265447589) (lf 103916265447589)) (node (lf 1859763) (lf 7969903275824812474438) (lf 1859763) (lf 1859763)) (lf 116557292929088)) (node (node (lf 117108525670547) (lf 100062672502838) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532087) (lf 7305658327697637818380) (lf 1532087) (lf 1532087)) (lf 3277089) (lf 98959536488472)) (node (node (lf 1279039888305586188) (lf 119852807848008) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6375989319) (lf 6789095455934860443670) (lf 6375989319) (lf 6375989319)) (lf 3391851) (lf 119853613269016)) (node (node (lf 26940786663461) (lf 1103489673193881656) (lf 26940786663461) (lf 26940786663461)) (node (lf 1810651) (lf 6789149506826970382372) (lf 1810651) (lf 1810651)) (lf 85771235688476) (lf 1026920777309929512))) (node (node (node (lf 106507) (lf 98961147363380) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 828737105206640648) (lf 101717107859607) (lf 101717107859607)) (lf 16712106168) (lf 116557561364552)) (node (node (lf 84023517546408279781031942) (lf 102261427077178) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235375299) (lf 6124994653782087483412) (lf 15235375299) (lf 15235375299)) (lf 3359031) (lf 1116987273641295896)) (node (node (lf 6375612447) (lf 119853881704520) (lf 6375612447) (lf 6375612447)) (node (lf 1531272257522516036) (lf 7969822184643240591382) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3449251) (lf 1116978477548240924)) (node (node (lf 89464347826477860678582308) (lf 7453115184498247565320) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7181492323) (lf 891803990382477350) (lf 7181492323) (lf 7181492323)) (lf 117656804573224) (lf 5100863528)))) (node (node (node (node (lf 1335435) (lf 136347495776296) (lf 1335435) (lf 1335435)) (node (lf 103365704237196) (lf 7231799291609604079624) (lf 103365704237196) (lf 103365704237196)) (node (lf 66527500755045) (lf 891806191687614506) (lf 66527500755045) (lf 66527500755045)) (lf 98965375221812)) (node (node (lf 1302663) (lf 837769590544482358) (lf 1302663) (lf 1302663)) (node (lf 66524816023593) (lf 666609713886167052) (lf 66524816023593) (lf 66524816023593)) (lf 3326217) (lf 117654589980683)) (node (node (lf 48930482233353) (lf 117653516156992) (lf 48930482233353) (lf 48930482233353)) (node (lf 98531217785703672605851654) (lf 7969714097152671875092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3473749) (lf 4832362520)) (node (node (lf 15235063971) (lf 9150566961834990714964) (lf 15235063971) (lf 15235063971)) (node (lf 119311441748119) (lf 6789167515727921758234) (lf 119311441748119) (lf 119311441748119)) (lf 98965375057944) (lf 85768752594972))) (node (node (node (lf 10000375941) (lf 94565114052652) (lf 10000375941) (lf 10000375941)) (node (lf 12550856883) (lf 7969714090555602108424) (lf 12550856883) (lf 12550856883)) (node (lf 1630361895557480490) (lf 891813888269008952) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064887128118)) (node (node (lf 14161207443) (lf 100062672257078) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 6125039685380314759180) (lf 103916399583387) (lf 103916399583387)) (lf 3195163) (lf 136348770959466)) (node (node (lf 8043492070650799079562) (lf 1026940568519524416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12101532535098123517960) (lf 828743702276407316) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 3375461) (lf 117653516156952)) (node (node (lf 1026915284114751620) (lf 1117018059967348836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 66526426865689) (lf 828750298675085344) (lf 66526426865689) (lf 66526426865689)) (lf 136348502523928) (lf 1116978477548748828))) (node (node (node (lf 40133852209157) (lf 7896044232040197341236) (lf 40133852209157) (lf 40133852209157)) (node (lf 9002857885867424759972) (lf 765686706665242632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2007269) (lf 108858631241798) (lf 2007269) (lf 2007269)) (lf 119852807749643)) (node (node (lf 117110136348821) (lf 102259682181178) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477601) (lf 7453250294686092181516) (lf 4362477601) (lf 4362477601)) (lf 3457321) (lf 4832165912)) (node (node (lf 103914654638229) (lf 136347495530568) (lf 103914654638229) (lf 103914654638229)) (node (lf 6107619411) (lf 7305631311597431685142) (lf 6107619411) (lf 6107619411)) (lf 3539307) (lf 7114375192)) (node (node (lf 26940786663433) (lf 1103500669115629636) (lf 26940786663433) (lf 26940786663433)) (node (lf 1810589) (lf 765702099828031524) (lf 1810589) (lf 1810589)) (lf 981870486713761803) (lf 102259413696552))) (node (node (node (lf 1155211) (lf 98963160629300) (lf 1155211) (lf 1155211)) (node (lf 31339772813353) (lf 882780300735184904) (lf 31339772813353) (lf 31339772813353)) (lf 1810621) (lf 125353654517832)) (node (node (lf 963870385950048390) (lf 9150539925943575281722) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55530505183301) (lf 7305586274501646270484) (lf 55530505183301) (lf 55530505183301)) (lf 3440955) (lf 98961147199512)) (node (node (lf 10805829783) (lf 1117018059967332424) (lf 10805829783) (lf 10805829783)) (node (lf 119311307530437) (lf 882787996645490710) (lf 119311307530437) (lf 119311307530437)) (lf 3187075) (lf 810733699129049116)) (node (node (lf 94569476931722) (lf 5903624711100845686792) (lf 94569476931722) (lf 94569476931722)) (node (lf 1876069) (lf 7453313359374526644262) (lf 1876069) (lf 1876069)) (lf 136348502523944) (lf 125351037042728))))))
set_option maxRecDepth 524288 in
private def p17286 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x98a662cc970a21147628e84fe99870f6c65ec13b07a51ade03c807d19660d74296851d06f11aa61fd83f9005116361b183d08877163429785510d6e01f403d843a8d230b2c240458d80f201f434883590b1a0f3c354458d8d2232f42c6807506de330c1a483d4998706140504691997a163403a80a1030a0f4c34886a8832306440504cc1819e055234fc4e704251a4665e807900fa32cc1e7869106b20d7c34f83c3197f0e8c6378388997b01e403e83d707ba1aa46598690997712a42624cb9845e0aea65bc07d00f632d22bac5750ab132d61fa843c99670d741e7431f801e06ea173c2e70641073618f81cd00d132c601a804f014a022c18884b109412dbe5b8833116dd022e0a7808a8adf118c22f81c082df0f7c0b74037806e15ba565ccb1147a028c5654cb1814e02944fb4cad830602ec09e40fb830603ea652c36907ae0f42633c1bd05a206f40df823b04c1161609e814101860f422c1c3fd08b50bce1f0848085e30bcc178845a8b030b4412f457f85da0c2a0b5c0e907c205aa2bbc23704bd15be0d680d08adb007407d4499893232aa2b5c00d00dd15a607280eb016e097a2a9c49900c9019e26d84af096a154c0334565845e0ad22b1c0270619158622e84808ab714142264555891213aa246c27509190586020821902c20242252c08b194a12922a9c0d3075e03d2176c2ed05d6116a246c4ab017a0b1c16e41c380a2070a04dc0510135014e111848c800b014c002431182ea0c422a6c1751959023e03b808e89c301142704069809a01a2032c04d00c9019e026806680d70134035413180f204c2099c07902650c7e029831e811701dc045431d80a60c720e5c051039503de02780f681eb013c07a40f3809e03ca046c0770119150e2bb85688a7b15dc2a645098aee150a263c583098d00262b78008895f15bc25744a78afe129a0b9c57f02e51416284850489eb142427a44e78a12139a267c509099d12ee28484ba8a6314f429845218a7a1482266c53d099915462b1855a8a9f158c2a745178ac6145a289c5630a2515162b185448913161424442e58b0a0b922a5c5850aa914ee2c2854a8a0f141c2a945398a0e14ea285c5390aa1135e2b084d6890b1604242444d8ada1132245c56b089912262b2844c85cb142c172400989160022242c489001105ce2428008825f05cc097409580fe0252209c45f0825098e231826284cb118c1324349810a0d220e9c05903a5074602c81d083ab01640ea4205810608120ffc08303fd080e0418202871711841c5432380b60c8a07dc05701f5040602b810080e70154039409380fe024a048c07f0121025e03f809681ff015c07f40fd80ae03f2208c45f0821105e22f8416882b117c20a438f88c20e3a1c4c46107110e36230838c84c3118c130426788c6099a12fc46304bd14360408c66827f020409f413d810204f20a1c08102850c9602d8324833f118c0cf4499893215bc26a818e825f01e40578149025d139627884a38ac613920b3c0a9094505960b3847f02c912f62bf84bc862302b408180f280e30094188403b80aa00ec038406d8032004403641cd8a1a125204dc1cd013532be04180a0869702141a54ca78136329c07a408f805a023a246c0a906ae10642464cad809a042c07a448d83e60cc4026848c894f129c04d41c38386072a2b3c5830ace1132655c04d03b200c40324ca58ac2135c0c74487809a00cc19b8066839b121c0e64c9b993613ea10bc041042e066c0dd41cf8332073a0fec07b03f913f62c184fc8073015401c44df8ac6137a295c5830a5515d62bb85748a37160c28d4511845e0922287c22f056d13ee117824689b304b426c44ab80ae061c25544e184b606ea26cc22f09b113762bf84e089b715bc24c44a380a2077c25144d9848e325c15b44a98b0a13ea251c02f00c9123e2c084a2890f329426d400589b21374243848f092a1444002448d8136129c2548487091a12542878005800a01a2654c56f0a1d00e601c806c896b15bc25a4ca7896a32962b784a889d3123c2744005800a0c7a258c57f0961073e02c8273039d134626884b0897f160425f450d8afe14320a0c0810281134624384d1031d328e258857f092912b62c084ac8403020c10045578b06155a255c27501f5070e26e809b091e12aa0dec1bd0022070a650c0590332073a64fc0590332074201ec03d00dd05160408144992f325c27d41a38346069422d4c9d825a054264dc57309db160c2764c9988c608dc13044f78b0a13da64bc58509d532561ae8378992703c413645698ad21132294c4c90a3b15dc28e44b98a521614262447788ba11da248c4910971124e0318a6e879b124c29483cc8a0714c429e850299231464647c5850a5111d622e84748a4b16142924c8d9912116a645c4c909df15dc2774c89804600941fe4c87889e0f1c23a4c85875e320e1ad83769903003c012830a98ff0b1c041819b03fd31f616582c6833f0b2411c825e833b06740cf845a8643016c1904c7b81720dca63cc455074914d62bf853498ef02cc0724c7590820b2c475447988ba11e21a3c085068d31ce1f5848098e30214174834698df016c173832280df01540374c6d837206d40144c6b868a10ea2a0c5830a8131a61a283ce98cf030c09f436786ca0d9c0144c65846a0ad20fbc1c5050a07da19dc31b0675) (q (ReplayFast.packedGroup 6 0x30bc0af858b18e6042c5e84b3180b2304a4eacc3d00b601644ea8c0d067230424eacc3d00b6015c4ea89e1970a0ce45c449d58d8a016c4f08b3113aa31424f0cc3d03be0e1c3628ceb188a016c5a489e118a1162e1ab804b02f60e642c580018152077c11184a7194e125400080648d8b30f402d838719d6016402b86c518762ddc6008c230732077c2fb46c580b60e1c675805900ae0cbc5b98bfd0d8a31161ca85f6987b016c02a8c4500aa30f44e58c4918a3057c2404c3d9892057c61e8bc509010cce196833314f1312602d8055141234d4506415f82be0fba622ca6f14e60cb453b4b7f96fe312419c8c4c96ff0cd46a34a8f86560cc41978c52870f350c5478b7f1aa60cac197838718892fb600b800b059e2fb21c3c38718a131166a18a8f16fe354c6ab832f07de057c6224d59962610326abc32b065e12044efcbc513bd354e5478d5316fd35560ef8bf69aa7016c62d833918bd057e00b800b04b2057c07143878036002c1c3830a96ff2a3c5bf4d51945e353e165813c9a9b2a1c1938a7e9a97002c679848082c7002c0b14c4b94f62a0a61ec05b00aa30f453c8333150d30f602a8327065a29fa0e1c1d70385303e00b800b01c52fb616980e2978b006c005846108be0c3a5bfc05500b62a14546832d15212a3e6a1805b00aa006c0058a8f150a2a441948b7f14f92a3e547832b066e016c62f4a8f9a86006c0058a8f16fe0fb45e24a8f951e016c02c8057002e002c0538d4b189630f46078b87070a05d407480e504b6051c24c8bec9a970cc46a5838518a9352e62a8d498036002c1854a8f8036002c5478b7f870a0c2a547c05707da2dfc0858bc494db29dc1948a6c94f729ec1948a8e9a8f0cdc62e4d439a86351a6a2c05b161e2c6c0b28d451549351e02d8b4a9a87350c1988b549a8b052c2c74d4380aa283a69ac32d1421297669a8a5c9a8313b41274d3f966e0cc459f4c3198620ce41978c3e986330ec1988c4697372e6c19b832b187d2e6e6188331186d058e0b180908397016c02c81cb17f92af655e8b9b029a2b2255ec14f02922af2515c05b00ae2d7c0828b1a93fb06c427d41cd800e27fc4f2814b13f9001e00389eb029a28aa003c14f029227a2001c0070006073269dc3f3080934de02b80551a6d072665584950392129a5fbc05b00b2015452b8bd903d22fda69bc1171a6e34ec5028d3d821a27ea69dc05700aa045469cc103143934de02b811700aa28544ff8107146d2bee00b800b01ca0b440744117822e0474085811315f5045e08b8b17021e2bd208bc105022e2d72520c05700aa289c5208103141d34d60eb8a6a9a6710645004d3183c2292251aca3303c228d25d7c1e703e62eba697c0cd0a2213cc2908cfe96672ccc50181e7165134b667b851099a716ec2d4831b0b6930860ef81d917c52fa60db8cd304bd2ee602c8057046e09e25d9c05b00aa29bc0ec8be88d8b016c02a8a6f0397077c61041c38446070a002c005039504c65dc81df176503de36986c9052a1b12057c0af029a04c2058c179016203da695c2f708b5056e14e82930fa503ae0ad80ea9a530bdc1a44cbf87860d8465f46218aa214ba2ecc54b09d5100627584f5091215f420084728b8f18842e380cd0bb1188606580c90c41349e02c81d1003e028225cc4b902a5345e0448d169a4b0d8422d424b86020df428f85230a8a13d420584490495348e1808d2187ea101268fc443088a33ea68ec36907a20bbc1d54d1b85fe10ac202431387ea0c4c21b4d1987ea14fc2a584369a2f055c294837a80e3003c0384d15835e089c10a4d1380860242688c3f5080e335666a85489a1f01fc04181b7044134360658cfe9a1704b468086ae9a1306bc2064d07803e074a682c4550825340e181848b89163326290837696172c5c585814b15412cb62038b138a8a13c2584c22d0192092256dc22d04912b061ee83c319912a7603f808315b60534596462f8c5e06b40d985f88c5f17a40d7862e8c4b0fd420345dd81062c242ee814b029a2c4a2eecb0900fe020c54e8149158116ce2ee86250b3e033c2d946258196032431245dd8b26172c06685dc992711bc6494d01810a02041eb83d499ff0d6c1d9837899fb0fd40fd8345087933ee1bc8cf9849233de27a852282d701fc00e800d010205ac0b2456d813a15b267ac5510a012e962a28404972706bc66f4b0980fe020c0408ab71726053c5844b3b89fa13e2573c4830c89201659d8ba5029a2b9a0d0c1a103a106a6406880505fe1fe20d3c1a70352116a679c09505a6024a0b9c051032a05ca678c07d06aa129a162c185058a04f2677cc7107d20f4a0f7c19b040507760ee8a6b03c62fea0eec1f103ba07bc52e4ceb80ae33aa65ec369197932be1fa840a8d1332bc0508081058d19f633e867306021a2233ec30305fa19f2676c3c508e933ae02d83a899d301140744ce7878a0e92672c0ad01622a52653c04f194d07f6105819703f9338e152847899c30f0c1854cdf87e6101a66ec3dd09010e261ee838899b70da41e940eb816a04f2073c0eb001e039a66cc52902a9335e1b1838885df0bbc1914313880a14242ac43098612004c1894cd589ea091a669c457082933461ec83630715333e11c82c6999b146c2a08405088e0dda665c1b704c90bae22a841308220124175830a99930d841c54cc7846e) (ReplayFast.packedGroup 6 0x5644f489f1057e080c169813c82b3002c679410982ea02b408484b509aa063c0a78aea825f05d4053800b00c2042425a84d5031e051c0494109825e3152030cbc500c1034e1b9845a811b019c0468001020a33ac2da839900ce0cc41978c62811b0004046806702120e5c02d8057064d0236069806700aa33ac0468a8c81a701540338a7b00ce00040638055020628fc02a89cb013e058c544821918e633ac54683990326056419a8a308097000402a804b01a60574082810914e50576069806700ae015450e832f16ed034e0258001018e0fb469b404b80aa012c0338a6d0002031c00d800b06162b0402a80570096287403385b5073229d2030c00b19e60864240404b809601842ca404b8096019c198800100b230140b38c248097016c5cd8c3107da012a046c3990b69012e24a84b1092e00040178067065e031c02c80570096161c0698bbd16ee30040b1831102ea02b4620835305c6023424240d3978a126c26b800100ae0fa424080d316ba2de40bb818f029e0524557815d16ad034e0008587092a12c403380ad01a62efc097c17b01e70e6407a40d3800202b424a84b1092e00bc0338059009615341888175062e0e6418c8485180602360e384a680cf04bc02d8067011a30ac19c8c2c811b019c0468001025e034c08280a9018e016c02c804b02c605bc19c8c1118b2088c0b3849501e6317a0b7c1050152016c02c804b181a315c1118167092a03cc62d41638036002c6388cd1061503ce0bd8cf081a7016c02b89e080cf0fb403340d182f603ca046c067025e016c1f68b7e80cf016c0338bb70002016c03380591762031c0978a2b013e005c0b38223092a1374046814701a22b2455e82c5027a2ed415881fc81a30004097806700b602340a380c7145601645d88167093a13a411181df0152002c04882070451023602d805716be02b40638a2b00b22ec40b38495092e12b424780a9005e012c06980d106ea09146a48bc305fa0bec046819715922ed410b8bab0b1205ca0aec09f002e002c0ae8d4f0121019e02d805700ce05d40bb8b8680cf04bc000800b057a13540b78cf302c6136c08980a7005e016c02c805703962dac4e980ad00ce0e1c60641cb82c6044c0538cab0396163c1ef8d4a870f0fa424041cb80b6002c00c856f13a105be09780010226031c0e5816f070e163a0e5c12f0002044c053802f09aa136c03284d3091e016c1ca808b040e072c25f8d5517ee32ac5f244bf8016006412b81ba872b016c02c8ad703ce2bba15ec12f0002044c053809f00b6005c0c7814702c62af409e82bd070f027c0a3801700b600040b18abd027e0f5c0a7805b139a12020b1c1470016024a097c05b00aa00040b1838715060e5451d812f015629a2097c3e900aa016c02b8a21020627240978480832f01ec0cb8484872b015402d838707da2a0a1c3c05500b6015c5108109075a0c9e1d485b48433006c00583dd061504be02a805b00ae28840ba809f009608640c784d509a612d425f831104d20b7415882bd025e28ba10cc05b00aa053c4fa809f00b6015400b800b028e05246a8809082c7015402d80571442000410c8a3b0206058c19385bf078e16bc02d80550036002c2d6830b05fa29e2193c05b00aa2a1c21285ba82c7015402d805702c6288210cc05500b6015c51083ed02c72a141ca8a8282bf11541c640eb81d60fb451c40eb80aa0ca4019c3ed14850006000832700b601540198a6d14dd00ce000815f00b6015407583e90066277c504403382be0fa41c3815f064e0004019848101d7015400b800b08c6118407489c48067015c02a80eb006628a2075c0550652275450340338732015400c803304ae03ac50889f9181e2bec5f682cd078629ac101860f04162992075c2570016006410c81ba80670e6402a8a1114fe293c20b825915f62fb41e180330c4e06cc34d40338c1e16641e184150c160c04308400180b6016400085f7066e30442fb8033066e00040af8387013e016c02b83e907da1a84053817713c62cdc5b989d909022834607825d033e0b3c5d980eb02c6154c5d0814b15c9283602b805b16e6029c0058019028e0b4c168855303762eca4f1c3e900b6278c5a689df8902275612c8afb078e0aba350c05b1799154e08585528bef016c193800102be0164603805716fa0fb45e1810b0bee079c2ca45f7864e000402d8c4c80030cc419583270bee057c195832706620fb4000810b178d00061c3832706560cc42fb839902f60d5c2c38059009630240008c268bef015c5c0432782be0e1c02b801b00160c9c18583850bee0cc4581839919c20fb42da810b164517de02a801b00160c2c1c2805713f628441cc8ce1078e1a8421885f68d8b015c02a817702f6285234cc1fb18c9166602d805708aa0eaa193c32702be16641c28d488b330fa402d8055178a12041f6809f00ae006c00b800b14122bfc58d810b19e60c2c55283c71a8a16b434c858f027a022416585988d330b4415743278036002c193830a8b17148c27a824e866b0f541e58698864f01540af805b070a34fc502415f82be006c00b800b07be0f74185832701ca162a193c0170016039402d8055064e282419a8b40864f0cbc1938a068b17016c02a8a0d16920cac5a1415f80ae30f44ea8331065e2e341c38c3d0d8a27541958331065e2cc44ef8ceb16a6))) (q (q (ReplayFast.packedGroup 6 0x19f6498891d114e11a4535867d0ae611cc21687e88cfb0fd42a08d1b121d114e1ae835b126904d622981348ce70c0c33e445387be114c16684808c4f003407488a884970334125419588b2330a09ac2cd139a04d467681950d7616ba0cac673026a33b40ca82cd139a0b64345835d058e189a345c6ab014119ce09a8ced059a273434a85ae874728bc0b941a7943e085209ac2cd14fa19cc53c8135034e0b5c345885712a2265c46d8303074609f2345c3f5058e249c424898d0aaa23120d3c99b1096269c49983f50aaa0b5c464413594fa19cc16683df026a069c23184808cfb0c044af41a7910a0b1c24d413582760b344e68695111a118c09a81a68ce704ec4de899f10a226b44c783f506b60c0c1bb851f0a8a102c0d788168c4f028434586730cfa189a53ec2cd14f70f7c2b0455588de155413e4135826a0282313c4210c4d29e61ae835f13351946000865082770f7c09d46218c4231a2518ca31048d100e234840294eb01241868027037d29be16b82ac94db2514148881685ef0c0c07582f702e5110622084068f931f2429f4a6b85120a3c3914403845a0a0c244848b080215c4123840308e528962a0851b0c4a28941bc4a4186ba2902532ccf706f5290606683bd19f528fe290817294632c4c6574a2f85ee32ba1e6c3cd0a7d15561168554945703341244a27854a11da512c0c70356099250fc4e70a9128760d786d6872f0e5c2b34a1783663442509c4ed096d28360d985888b5b031c1be42c7868a0c0c0b983270a3e04a42a885ad058d069e36282c70046069a503c2f10641069e0138373034d27a617b840c93cf0c0c31349e3855a09824f0c2a708ed2756235835b09150dae1b58c6c8f93323c3e4427f845a06b413f416d93aa010c0b64587819a161a4efc2fd19092766066873c93ab02540b649d3868a0c9a3e4c35d18d1163e3e482890b1d1f263e4829f10b1023604688810e7a0a4c48d49d1852a0a6436e49cf85221bb22d4c0010b512736040801f0d89272e44e8885068a2252454c08100fe05b23a8c46908ce22a239fc751068a1cfa23cc2a708f1272622f8480938f0ba41a4439786b2112c1cb838c812300fc048418383060d224e2c3f7137d2066012801301c51b160ff82c68d4308cc004469f965a093a34ec3ad07151a6e241888c8c4f189c69046338602348c313ccc90a8d18461ad89ac8c1f06cc0d887c48c170c0c19345f7819a0de213fc27f048d171e1818ccc8b7702240ab45b5954a0e6455445af85b202822d6c1f91969169667c837c897b12f42a34599875a11d22cac3f7045a11b42444315862a106a2c7c28f0df51626116824689bb0334365413b859a04ec26e458799f2042213ec22d04fa06cc12345178a2e0d3a2a9c27b08ed153602080908a070a0c66a80ea89d30d6c1bc42f585ea34aa26ec3d308a2120200dc2d9003509362a3854909ea1484269824c84270a54109401b810a0d2400d80a0866b0cd43cf44d78436087c020809289a7112c1bd44bd8a420df2256c3031905129e2418632827f061409f44a58862109440c44a18a060aea24dc89d092f120c43944858aa232d21d1ccf706ed0e5e0638248872b0f141d142f78a42151a0c1c2f705d2104205dc183017604fa1b6c57309da146c124844b06f10ce605983aa866b0714137432f98f6116a196c36d08b50c9e1ae8cb319220dda18cc0cf019a1b22188c291052a207a162c4ef0a590afe65c8c9709f50af61fb846b091108a62a18559087908661808c84842f09f456d4213850622c2101c28305360a6436c41fd8a5205420e5c0a70aa5029605284a482632ebc09841c783c630820e1ca8f16fd056e150815a832f1184692419587b632f207dc0bb01f5023e051808e82df0b3c687416786960d241b182e90719057603c807b197105660d98212825f32dc0d9869f0abd04260668cfe800b108c5c9400380060012075c303195d02be1ee838a811b0234432829b0e3d023614a82a10df9022e52189f9145232c4508406786060c043fb4061934a0c0c4ca404b87ae0d8c1e94035817612aa019c2cf17d1005e1ef82d30901000602b80670066000400b832f06622e3200bc05700aa28941968a28800300cc02580670002005c1958035070e015c5e289ce806b0cc41f68057006a01840bb8b8e80c3015c5b0403586620fb402b8b6106620cac02b80351702015c0308ab2806b044c053802f00ae01640a7818f094a135410384db00ca12fc01a81df03d22d8a01ac05b00ae2dba00bc05700aa00cc4e3838702b205744f3805700aa00cc4e38067070e0fb451386c5142a000404f8017006a02940a78a290652287c046820705a60b2c167808b094a171c09e84a106fe284c25e8cef015e0f2c511408d80aa00cc02b80591432019c20c8357011a285c0b38a1a811b12fc0254033811a0fb400080eb020a019c198832b006602b45e380a7025e0422075c033011a0004033805502de040c075416f80660234033805502de16fc1e285b5073229f41948a9082e70d741bb4033811a019c00080c700b201540ca8173020a00cc6a483ed14661064560869d07322902019c055006505ce0468173032e019a0cac001020602340338195032f0f1466941958002040c0b9c5bf02df120c2d24167832a070a0b1c1ab0819057603c807700f6027c02a80170032) (ReplayFast.packedGroup 6 0x1a042fc8423084217ca2fcc477001a007c2fc81d114ae076c0e28a4d0c760a940e046818d6a108c30145bf8d6217ec21786808487009c01282428ac7156421b447b860634821d3c4830df50bce224824682370e9c179811b08ba118c15789dc874f11741d387530ac60eb422e85bf08f50e9e1d384830e490e9e1d683a70ac611ee23d83ef014211440bf83a48dbf1c340d9875c8b671ed406687868ac7031c23d847d08c2118c2b143a788a2015c02d83a685e70bcc2d987d307760efc36f47d38b660bcc22e84630fa6033437645b385e616cc216842f1019276622e84630ec2033444d480d88ba118c4ec88808b670bcc22f845d0b660ef41dd875c8b670bcc22f845d08c616cc44b80cd0eb916ce179845f077e1ce22b1c8a90b650bce22f845d08c2158c40689a308620bca406c45d08c2108c21689a48ac7117c22e8461101a203c21587f885e7117c230896483d3118416982f283b300442b14095812a29745274095812a077c0ec8be6812b2f740f48bfa8083010404a43cd86ba0fd41818405068a0f3255acab5157205345cb43d3816a02e41e94b5587c20e3255ac14f157105260a7814915692d4e051806884d711b40e2826a961f07740e34ac785fe10121cec44b07392aee55d814d02922b1a55dcabb029e2e62583cb0715492b165628a9a960f2c6c0a58b0e958b2c1c0a58b1095732b140a48ab8969b341c0504b4383be2b6259bc1a303a12c0e0858b02965b2cb45814b3187960f92596cb5507322d3250dc3dd07dd062611a82b6822b04540c44a039462286c50141898312045c69e8a3695f70f5c1e94101830e040257cc0cf15b52bde1e38474951f0b2413248499092120c419429788aa0f4a02ec05d0d560a5a0bec17d02792906041807f043a179a518c11302162be2517c1b11461235e645815087370d6c1cd48d1883e337a465c1050206290a244c22f0911231e02c805700aa28645b68b5b03da044c5b1825b15ed09ae11a826a82bf057c20a471182061c42461c3d719b504e61ed813891630b2452047d987b2335a0e4c3dd197d014602881c8891b061c2464499814e1262388c175145d18f60238c8101c914a60c685288677230c19d88b119da2a3a19dc711119622fc1db88d7064a0c6c31e8475078e231c17e89df0a3e144c19d84290fb118f638888cb117e0edc31e88db15f6317462f8bcd0792234407d8b890216040c43980391699234662f8ba9009623441a583cb18b12bee21288d695d7033c2884ae5859e120256bc047061518fe64e8c8b0a2118f631f863d155f06040504a8f8906236a294c35d01960de42948c9c951b120c4584a898086011c0b24a858386312a541c5c30ce20a4c31a4a7f87f20c142084a25944a105a50dc1130206286a0cac483032919e61dc83c10cf129f61ae837a943f06040b2474587f6104a389c2050441056e0ad8a1f0e8a1c4a06ac1b901a929b614786dc94d729b444a421183f60842533c427122d28de08b8a371a722812529c5d90871292e27a86bb8afa11ca1b2c30506ca0e3209cc1390d75290611c8260828b06140a2431f80460c7a174c34707f20ba420a4a3f845e2902517c0ad01e9289618583f90825285e13c836b830e03f2196c45f142e117c196836a81ab0b4406a4a1f8e8a1bec15187cc942f08dc22d41f7844e07da308ca790c22267a4e8c13707a50a0e166869481ab31b449a80d504c1071e1418a4b038e2f5a4e7c1ad09f5273613c80bf817e116a49ac23b047a00a23fac04301290a0e3fa828290e728a41cc8a868be300042f8483984ce099411b82ac8feb07a40eb8a528d17037c133465d8cba1a2a397ca77052f30940ef8c0485072fd40e38a6682b70a0c14b815b139d0a5e3fa82970e5d1c4e0ad829f0dad07c60f8828b85160a1414386ec85171c4c14e87da83e322cc3fa828b0e5d07961508289053e1b620eec1dd03ea07c40f28a50816f02dc05c845a8d571aac5fa81e714cd1d1614d89d08d770dc41e946ab83c207cc529469587be12022c7c35f079d080e101858e8d171a2c499465d8cba0ec432e83bf0e49195e1b783488a07195c28183bd076625c2345c93d07661cba342c3bb07821d1233ec4831221189e00e86268cbb243c1da89288cb70ebc1de87028caf266c3a583b712d5140e39e83af0ea5100e6ac8246880322c439680f112750bde21684830fc90b1e1fa8d1a850721d40ad870c826b04d41ef82cd08c21202109c3f5086d06560008684827715cc2394135826a04ec22c8239047e065424189311986084a0cac13b047e08e4115813507ea0a0c2418195058e10041ae8403104a22940d982f6880320e445589210366140a163c86d10b2219c1ae84691a050a0e09a84830cb60b6432b413b826a04ec16382d70cba0a0c241821390e6250c41f88b10366084c116835d08d2091c2798401147d0a0e163848305ae04ec1418821107220941ae840285070b5c16c813b059a2734141835d0cfa100c31b80a088070fd4201467d8c2e0282141c86d11561a2c141822d142d197609a82cd139a0b6424186578cae0282163c48305ae04ec33e82c712862494458830308d205cc290857b0cba11cc21687f28cbb0a3c39642c7859a0b5c16c813b139a19741ae82c7114a11a434a8a250ae611cc14787208d2b10b43f3465d8cba0282345c42d0fd9)) (q (ReplayFast.packedGroup 6 0x3a2202cb3704f1100e096818d193a32ec0c44357868a188421b432d825a0622179c23706590bbe11a8566824b06cc2a084ed05e6101a027c04f009a0492111c51d0a1d083e06480cd0f2d082e27d824f019203343c741a9845e100a033c0670352201a011c2d114f50046008802301c9072e0ba81ca835306a403382fd0ffd019e03381a883bb077410580cb019e1c22105c74901922222104c43919ea0ad2049c03f012507d606482810246284c56d41df836210b434f41cf8aea11ca07ac1b101ea093a007c023001e06fa0d3c1a7080d06660dc805282e30c0c51741638606101207acb13081103ce1678cca817f11942418940815702ac3d880c9110d02ae06580cd0f0501ae0358ae315a6082457040a9819e34b41be409988c62b92036c2f902c501ae0358c19041a2f9a035c20f04162f8202dc185143d014e11c8a8e8007000c552805b00d5000e001809900a5000e03689e5153e02a40558a9b0446077c27280031555014e54f80ab153601b44f28aab083210ec0298aa881570164035caab00d6001c05040038662000a036caab000e0154050806b80d601cc4f2406b955601ac05380f480d701b454d81e701562a9419880bf01e6328c03540ab815602fe0c08187152e042c54940ab85de2a9c55480ab017e121c6378aa2817f05c424a8535030a2cc454a40ab95520d5c1aa8aa505de2a9a054c0ab01522a5c05f89e481e705c40c38185152633940798aa880db061c0e8801100de03d40368a9281eb060454b406d93ca01b4053810b03a2066454c803100ca12542588171030a15ac67280f480db01b455589e503da07d454c81cf1541167e1ee838c8ad70e4401383210b69141e1678c98817f01bc02a8181001a028205ec0bd017d139620c8aaa80db01b40e8449f998a143a1bcc379093e0a6c1498926893f219c150888482332ad458541118222046408f8af487cf0f6c4e843798e861bfc14a872086a7117423182af02b6276a18ec4830fe1088603f814d044107ce36b86e3019e1b020f5c915090625fa0eec6cf0f6603343c2412b825607744f981e113dd07760f381f315a904ae5718b4313f104560ee86ab0e5d022e04a813103d6022c08a81df0255045608a8ad883d707ac0f381f316d232c456a41eb83d6078450c8cb113dd07ae501863b13e6053c3674131826228d452141db8662026a04acb33012a28440ef8b2a82572b8c6588b70822b32c45b640c1818204f204ac12b03c2280202ec095022a017418e41178f9a183c3f74115812a07ac0f681db14a1041e08b8a37022a27fc0838a148553037c1544225844a181a154c2d107c222a213bc35b07620de211fc35d01960de2112c5d30cd6198432a8645010b07ec042807f010602040448adf156e0d14096864c843f120c3354007800e087c21884250bf5087e003821f084e17ca10fc0070383120c333416b82d6167c0b582a10c3505ae14a829b0b4d0536006801f038104ae0f381f31651001e00380210645026e016843516a60056283849e800f001c00a812b043e026c1f38a2703ea07b40f9800d003e06ec154823e8257026c1f38477054a04ac23b82a503e6079c04e807f003a003404082d301c6064c112816b0b3e172c0c68b15158605345ca416b83e605ac006801d01c601fc04085f9066216ac0c680c91629089604e8193001a0074071807f0102186c2e985a701922b1458a8277146105ae2c980630bad04ae139823e81370f9c04d82d70bd5026e22e83e708ee0a941398475070e165c2f485ef04d20274042807f00ea00740068081056205ac16985c501c6064c0c680c90bf217745828a97163a2c441a9812b01461064112809a82d709ec006801f0bce06ec16a84e507da05aa272c5e90bd608bc317824709d612a42fe856487cf027416e84770d620a9a11fc00d003e06ec02ec1e703e607b45ea4015813a017416e80070c0607d400a805d80ba001c30181e703e607d435f82d70c9e08fc169821f80fe020c10f423f810618540fd8bf304e6305a02ec0070c0607d40f681f303ce003400f83e70c9e1ac402e823f03762f54154c27317c50176003860303ea0f9c32780158d62027400a8b4d055201721f3c5e50c061afc00381f503da07cc3e983e702de18d427d84eb0952342c28743e78106007c040861503f62f7c60b8b9d09c22a72171c9cf09ca0842003c2e307ce001c35c860308521a1a003c01d001a15ac513847708ea0fb4003816b80fe0074006801f010205940b584e101d20e1420b400781c6001c2f086310cce16f40648680800f003400e80e3003e074400385be82d70b4c0b5423f8106020411f8c7c800f01fc04080071a6617e2406c14d157d1a060c689fe87cf15ac1f345f9957a2c1a1f3c30d07ce1ac42fc43e780fe020c1f345f9801a007c0dd85f913c2185231dca69083229422fcc07f010618ec2fc89ed041227ca2fcc20b041a29222dfc5c50bc210a42eb43e78596087a186c09d05b90b8e2b5830d0bf216fc3408419003e11dc0e8827505c6286218ecd3114890c362fc830d083216fa186c01f03a60c342b68a18861b007c0e982e394b602045168179010a29641718353004200341cc83cb07ce14dc654831d06520c3452a47d38d6a180c21786868d63020c04082c9199d17f62fe8a4103f617aa31dc9f1148e083c52f45f98b7e) (ReplayFast.packedGroup 6 0x1eac28280170142211416d81fb18ca22f21d2c3a5121a120c4af4427884e1ffa1d2c3a512f2120c48943a583d615bc18183a51236246448b841f06250e9629d858c85670fd41a2835d06060e94256848b0a3e0acc242458d86060c4c24189848adf25ac241890e8a77120c25e44e789062372270c345060611d41d681730a3e15441094313868a0c4a25fc08902a909ee184827a87b311ac1f9855a84f7315462783cb174d0856241879283ef0bac1e841e1884e07da0cac96b0ce625fa0b1c3d9078e04760008d01017d043e1e48cdb01f6347205ec0bd01f90436514811d16c1027e087810d148501661eb89c880af0efc065816280ab022410a4019884634ea005c3b31905000629d8195013e016402a800b0032000402e81bf097e015c0c9813187be272202bc0550a76000402c8019032a01742708095001606ec2c680570262280c08185a903c2231a000c58d0a76065413d800109ce016402a800b003201742b785cb0262063400b85d48b97027c0c982d318e516a602b80550206044c514412b8262053c095458d832a09ec2d4453b832a09ec2f844d3819a134a0b4c16919e60592269c4d304911456169821a894f05dc0c74295819a085a142c0df05a22d5422c8260832b139c23b8195052a2ee4273848308ee139c32082850bfd0a562738477094e139c23b8291052a17fa1d8c3030761139e28a86510a76194428a84e71772185c14c85ec8a7718dc14685ec8a2b139c23b866c89cf09ec32844bd897a139c4df842f1305139e214842312fd12f6401881b0842207213bc0cb04ed08462738210892714ec20e43a5868a182a1c6c35f12550d461a888d50fae0a7c45643518512206c142894a85130a3414487ee82ff0f5c1b4817f07490b0e18d85f880d30e14073402f90e62a42016c069005a00bc00140c1830a0b0c060434f92b6261c1808990857b326c239421d82ee05ec5b041d7805e029c0898064834f029c0518ac88343089c0d781a682c70c0c25e816281ef0d7c0968356810f0b4c1658791059e1e1c04787b7010e1ed43d18777052234bc3694087859e0b4c3c382cb0f2208bc047847f010e06841c6845506c603dc3d787bb0f5a1edc3e082bd068a13ac28a8247035610543de82ff069d068616982cf0f0e0b2c3c8822f011e1edc06380f70a2213ac3e082bd0b1a1eea043c2d30f820b4c3d782cf011e0b2c3c884930f7631c43d687870f461ddc14882f9045e1edc1a282bd09d61454294824706a21ef40d58087060a087419087bf03420c6c60581d718510af61af82bd0f7d124e3c384930b1a13aa249c7ad0f0e1e8c3bb82910f6e14a43de830506421efc18d86d3055e00f424945c588420fcc563458d89520d8c287812915f514a614889fc8967235c288449f90da1dfc096885c892f06241d5cb3b04d5030e0a180bb0186009419183aa8923292c28843898f26032438f40f988ae115407c80c482ff0fbc0bf848e8447243c1e08722811f023c1d68222815702ac3a380cf0e090d861b0838884470b4c23f8222891f064c1f7408f85a611fc047822387de06060c08192817f2abc1f7408f817e0f0c1e285c5059e0b2c24f85290b1a033c241808f0eb2088c38e408f819e120c2e2839105960a4c0c6808f12f2082e482851109e612440938063102d023e0c68293019e120c16982cb040e125c64a851f0a46154425d84cf09ea049c091843b02ae082c10b80b1010e06ac259821d091e07e44858c6b011d16362c684830e951636149818d0192120c47f863f133d14a634d85290906218a294c483112a14a4386449f817e0f1416982cf093e120c3c3449f859e0f1416980f7017e0f0c2e282cb093e120c3da449f893e15ee24187ba893f127c2418790893f125c24185b2892f34b464a40bf87860f142e282d3059e0b2c10380bf0f3603dc3cb878d0efe1b2451f8792817f0f0c1e280bf10da21a443a885d0df60d74096823f0a32323c24b83cf068a219a05fc3c30b9602fc495872311c20a6c06482b7825a127a05fc0cf056e244c4718727017e0a6c288894109ea109435d42b7819e0f0c64a85190a46148425484f50af60adc46e87150536347c23984250b190ade117812d056d172e1e183c5128a24cc2d98c750447325409682228b8b0b4c165847c8b6717142d980cb019222322e2c74b0da6033c38645bf9646232c5b045bd8182323409e458d91ce24bc575879e81ef03dc2c6878705421dfa2c6c0f705360a4c3d14535860202a214bc47f052e105223ec36908fe11f42c685348b6b061416e458d9a520f4229ac36919b6116c0c280c08a0734746568cda89370f6424d426b850a09aa09ac3ff0269113e2278534805b00b45a9448d87b21632120c241139900d601a848c82d705ac541428b8812140a0f2c1e50515129621584a48a6b115c50343b187e6107c1d885348b4f0a1c2b545358a6a320a2bac2d30ac115ae11a8c9289371f644e3858c867b0cf424b847511390cf619e849b11150cf638583ad1132220c43f82fd092e22741e2889113be0c6c28f85130fa2018c214833c89370f1c24d456788c2337229acba50a3d14761f9842108351396181835b0196345a243c0cf06f910ee0678150885b0b3c0db8838881310241da8684881310241dc83bf12c1102639983b10e6909be0e280f104dd03a602383851902)))) (q (q (q (ReplayFast.packedGroup 6 0xd222c5c4830cb9161622f80168b030cf442f88230d32216a0a4cac5029220345c845478336047229dc35d0b5d1376168858104ce036c2af44b9825a274a08ec23b023907ae11a81ea894302242504371819e16921a7c2fd069d0c761b88431084a0c72259c2cf0acd00a6182823b0051129641d894903f62392250c0cb000504de0a2813705b912060738002889b0b4c4e4443d88ce11942418938884f1da43ee812d0fd90f9e00383b086e3120c1b8436b88ae115422f840501660daa1d2c47102b50e56168869486df02cc071804506dd0dc653387e486df001c20b8413060e158a1b0c03b007a105a1a0c36707f20bca05bcc89016d0bde1eb848085430a8c15087ee804f009c00981be839f129417b84a5039d00fe01f871285730dbc1b8834902fa0f52014c0e101b200a2120c241142d0a1e05a80e484fb0d74532851084530f0c1b040318062072a0fac235015f07ec0574101831a07d2046c10115ee02320f5c1fb045105b6096835f02d9073e213897a815f0d141af812d09420f3a046c08d0e7a0234241871e811b04040e483dd015e11840f581cf011a09f434882871236211c2c28881031a032412784f3099a055c044895e850f120c488883110ca0ee423381b30192093c27a857d050d09f60e7808d015e040413e891b110223ec0c680c90b9612ca13ec1cf011a07ac08081c9015e120c48888dd10ca0ee423380c904fa12420e7c10107ba02640e782c90acd085625c83ce839f07ac0e78101015e051c23082b9020202bc47d85cb039225c4423897906be26140b6895e839f07ac0578147020207242308547039e0a8448888dd042a0ae61b183e715f5085648c8913025a0d7c0b6890c839f04040e481eb0a8e120c48888dd0772119c10a8919091a0fd40fd89170682107c0e7843c842b04040e480af03d6120c4888467077223742a38913025a24640fd82150ae60a1e239827d883e245a10ac4fd057105b63108cfc815f113405782150202072423081eb02da118400b82870392163411685a90772246c423827d051f13ac27b8c9282db005c143855b072a16a41d28547141a14ec27540af889a085408083dd01320a1c134846101be0b4426e81eb16aa02bc0b683ad0252156c2c54287851e0a1c48d458b820207242d4858b072911362de82150202072423081eb089a156c16b88c1077222e2226c1eb0202118400b8395011a151c1d2822f036613ec27584a9056a07ec22645bd842a040415483b10b7a228a2e5c129025a012c4bc45bd890623022d7c12d18d116a633e89708b1b220437e83b910f5162e0c48b3b0ad516162c2888089bb0b4406f84dc8b0b06cc42344dd88b2278a0d0c36909b904760088264820304040d0811c817f0fcc05f41a18cee140a05fc0890341000600080be8adf0004557456380021aa206ac00101a90bce00082f28abf000449a44e780021a220c8c00103210d9e0008c6c814300040504029800200a2155c00106cd0406080855f02390406155811d09ce1614273858b06d20474155856301ce15bc18481010e6221dc4aa845103621fda080c30305ae0da423c83ad06fa148c27a8325020221ec10b88b8820304045a08b4507322bf22c5c4e70ade047415585630b0a1ea43c086cb019a11440d8876a8adf04742b782aa8b0b0f1416b84788adf158c3d587ff0e720a74065818d0ade33b44b7456f876633fc29184bb024603c416b88bc8ac711742b185990ab5158e000867f0b5d0aae08e82ab0abf194c281455b802e04d2155c4e70ab6039c24185b3011a04741848195166a0b5c155455b89ce047416683df0c4e140e00085ae89cf0474242c0010d6216ba228c1090526162a1b4c0cf01961bf20b8c001078a02fa08ec17107ae0da40b8811d08ba0d5c1f3c185027a0dc42de435786ae2bea1b4c17100020f6c68080a1030a0f9c1abc65707a904762b7835702e20f5c28183d7079204721abc4e702e234040f58451002e0da41ab83b1800212121b4c0011a020da41d844518002340422883b187ce02821abc54706ae243448d89110762245a1abc48311820d5c4c245479062120c423453d84ea040229dc4f70ad514a62c283d48277171c09d450587ae0472273c8f5072a05c447688ef07ae04741d683c511ee23e4478835b13ce108c3ef44d38ab6062224bc12d092d122e11f80cb19b111364c284831231085610a87ac874b22042418864872b139c47d4211842218921abc23507ea0c560fd820882e30e940b8895711da254c4ac831512b9001600281af044e08461088548862b0fd41ae845d12b60c5445a800105b619d40504315846a11b422682090a0a07ec0c48843002e04b43d24171874a05c44b1896512d2259c477835706be25842218359068a1fe421183f50426156429e831507290d5e4b383f5068a0d5c45b80010cee121616d80a086af08d423685430ac505c61d28357090a134c4ba848509a6244c4bb848b06b2112c1ad896d0a521ff439b829d02e221f41e28ce28a530b740c38ce689170c0c24588bb0ffa108c4f38d21075a152467184f50a5221f2269c30309c224644c0835d091622fc400873b08460a7469d85470a92148427a817309a60eb4671833c89170fcc11a846d0b32122a242c8f309c223e21abc8f512e60d744bd897d07ee00041a2867f08ba0d5c21b812d0abe) (ReplayFast.packedGroup 6 0xb2411c8c7f016a03940d5883f0ae213dc2a089491a12101c17c844904520166200826c80af120c024831d01be11a423985730a3613b40148471055a1e84140833d00ae24c4065837d05f200cc02c894880af0c7423484730ae613b43d0828109660cf2024c483063a037c23484730ae613b401487f3009220fc13f83950679012601487f3063a037c23484730af2144c2b9851b09da11c4156804900ae0cf4033842d006616b449840578baa2b6c2c48931018e06ac1f0815f05f2035448c40498fe60c7423484730ae613b42a0894900ae0cf4024893100b3171c492405783621622024c06d0b7900a602c802909061c3a014c483063a016401480490f1203743ea82a3104a11c41568057115a00fc44f81fb115e11941fb84730ae6155c21c4057835e18942a2857900ad03763ea82a3104a216406481ad049e13d42be8057915e119423940498906015c014805908e20ab43ea82a305a20c741ef89c9114a012445688a70276110c4f34057805201641018483063a015c22f87d5104a21640d688af0506119415e889e80af120c3ea885901ba22b2014c48300b20c74087816f10b20b3c3c48471055a00a445683f50ace229c02b88a482df1f5415180dd115a117c3c480c902de229c68f8473092215cc44f86910a360f5c11f88aa82df1f5415180dd115a117c3c480c907ba159c348808f113e1d44248410f890601643ea82a3063a043c2c288ac821f1f5416980dd10b2118c34a40dd836218942a4854509ea15e4123844508e50356031833e80cf0a14154830501a901662418058807f0b242b3803e80b30c7403380dd00b211c41568029021e07540398114821f11c4156846901be11cc0b785730a3613f436e85ef0f8a061c3f4823f0fda0f5c0878000830f159c16487dd046a07ec15d81290096109a0b7c7930ed21b240318186807f16a411c819f11621b140dc828680530b3c0b781b7085a00cc0cf825f005200fa08bc3050abd016606e8067063a120c02c846901be11cc2b984ed08e20ab408b811d0efe1bec432806303c208ec0738869019601cc502423b95820f0c01c8a7283c311a423985790a9e15cc27684dd10e20fdc0f0405981be120c02c418786c229da02cc46908e615c427b85790a9e15cc28d84ed030e1dfc37d823b072e21a4435823f011e0164436423b8df6045c22f846907ba159c348808f10ba09bc26e4187822e08ec0c3856684772b6c107c319041e1c8a0c3c4f7011e2b6c26e8389030e1654395844703c3071418d841c830f08b414080f10669047613f85e6822f1b743e682810ed103761ca80dc81bf11c40f2811681bb019c22f846908e20ab418e820308e615cc2bc857109da13f426f854f09ee0a0c2c280dd03560c7c2c480df19d2172c01d830d05ba06440c3810681bf06ac22f828308d20c7406f823b03920a2434c81e110c1037e0f7820308e20ab43e686fb10ba20840fd803b10ca018c53040dd890603742388067063a0ab4101846908e615cc276811d03aa037a144c2890dea20b42d3884c85130fdc0e2826b083a20a418d882a81bb019c22f82830b0a072424180dc84771f0c34c87ca81bb0c74234820308e615c427b857309fa13b406e823b0df621742c0826f90e208d4137423b845a09fc41b86f104de20f206ec46908e615c429284f70dba1fc43f287eb06360e7206bc0dd01ae158a08ec7e90dba17543e640df882e00f4587406788d211c4156831d00ce08ec1a884730ae613f4144811d058e120c06f42c7863a11a42398573098e0b2411c819f116231fc063812909061e7441d84bf12450476144831d0476019c24182c6807f0b3c41c811d007e15a2163c2cf08d211c41a884730ae6146c3ce87290ace24b411f893f051b0f5c04c40df91ca129463240498b7a037c142804918cd08ee241823b063a11a408b84730ae61504312808d0be60b1c0d788328477120c03382cf051211a423882ad063a045c23985730a8218940d5883904be067c11d80930e250a261ca8066822f0a34536406789060c74234820308e615cc276854108e20ab403385dd0c4a0a2408b80e70ad61dfc37d886901962cfa08bc31d08d211cc2b9854109da045c04785668bbb17743944289863a11a410184730ae613b403384dd0a3615043128289072e15ae0d88adb041e1b721cbc77f0df609dc4344289863a11a410184730ae6150469082f907ea13b403384dd022e15c427b846107ba1a4414486fb0ad62172144c4ed045a0e5a033c31d0406019c144892d040611a423985730a8213b40f4811680cf11a423985730a8213b408b82d30c4a34842b380670362023469188688be71f9c16387e4822f045c3f7883b04fe21ba08bc6250c1e045c0d78820816f02dc07245f1808e33822f6c91d068a24aa2d6c2f90b5917a647081fb10690a2618e8469051211cc2b984ed0e52175443745e795b61bc406487788bc300e41958a768bbb21bc140879c83430da40d087808bab08b451545958e56165437d439588c60e5226ec72510d60a043cc44bd8636307a0e7c1cf097905fe1e2817e85030a0458441df8532077a06ac0d509b9172e37786990df10eee02385688447088c1df83bb0e3d11661e085ca818311640608afa8b970ed4392406d80da0a122dec2d10d150e76078839d19250e361c689288b5306d408e458d804a)) (q (ReplayFast.packedGroup 6 0x7aa00cc0c1004a00a404a828d017e18440708091006602bc00c88d911421e2c46288d3084604b43e4847a80330fd404a80ff003208d408b854309fe0aea00cc30307ea24244808905038a108c00c89e7079a14fc1c98492822f08d41fb82ef0a8613e4296826b128a14ec3d140ff91fa1ebc4ca8927092e263a070c029103e20743ed87e30eee205c1fb8235025a134a019c2ad006503062598024815f02bc48340bf81fe24ca057c9b910361ef44df88d5092e252a04ac095119a11ac46c409588da11bc4d94025812a0094060802904fe0cd40dc81670122089c0fa81af042202fa04ac025047a03040a180af04a209542a68029010a06e419a8367029229fc0f2809505160f2440240af804a030422b8029010a06e419a8149082a045c0578094812300a446d8951036e1f02012c0e1055a00940488505005201b41c2832503e202340e7833281230ab401280c7012205ba07fc0ff0f6905260a4884081c30ab401280c708c602440b783d700da0bdc1e9850501c20974130829682df00a40f88285066a06e4197834b0676089c0ea8201048e07ec0b7424795ba306c1a28220817f24243c888fd017e23aa110c7bb042b02244c741b983721f1a0fac423065906e640b881f0eee204c3ed87e303ea20220dbc1b7121502be3a282e903a602ba04ac7bb0f5e1edc3c887bf0f161f0453c834508d60252057c167044e03fc0b781b9046a06dc34c83ab015d06e646088c5119a234c46d82fd075e12e20dbc9bd092e270a0b7c9091142241447e890b038a0d145fc41678f8e05264138855105e1df424b885081ff267c46489a5101e125c47f402581fe009408ac16700d903fe040801f001a01fc04e856d03a6064c03782ad020e165c0a48592804b00944f1409587ee07aa012c2ad04c611fc04a8025004e050c1b2802903e215341e4828b04be311c4028246812b0ab4131809501fe00a413b816d0a9a085415987c081ff00a40f882ad04c606e41e4828b00760c842a6830b02de097a04ac2ad04c6328423f8095001e03fc01481f119420ab404681cf00760c840db8a77180a29d41104095805207c41568263036a06e4155806f0a9a0e2c1f6809501f6046408a8776812b041c37680950da50d3e2da88c28677242c19d87630f82100c4de4285850a1d0a161c6cd0eb60b0c3a7431f8026004418f4333987e178461b41958512065214bc297082a02042b140af815e2422196c9090f7e26cc4dd88d9132a07d442a42bb92121efc4dd832d11b10ae615d89c084ff264c4e089070f7a23544dc885303ea26ba057c7bf136626ec4ca80af10a9021635f85e50c9e185434680850d5d00ce167803284ef23244cf899b134a268c47f827714f208d41ec42779192269c425869911fd05f6192812a80db05f41e4806c82fb0f5c15c835707a216340be42158666063413f8277133e212c4c488ff14f20d14096808904290ace13f878b0f7e1ebc3de87b70f221eec23683b3056509fe0658003065e022413f4349800627ac0828aac867f0f741f6838e866b21043d188b3124e24f4475894503ea25420b3c3dd02cd07362fc833103990cce42087a3124e1284499416782ce1232197c841105e1bdc413877d08062142195c1850281034e17680d2863f0ff4197431985b6123a187c92d077e1ca2186c18d02a10c160fd876285931dec361841f03850b1e2418222857b26144af834512f108ee1e483210255070e0e1823b14210a8e14482a3084a0d3a114c0130451045e18381168577241c0fd885285530c2409542a3884a10ac4d042898512268c17e830113250a2617f830113110a1e30a81fb0c9d0a163d7827f91fa23144c78403124d05b63b186d30ea61d6438e875d0e8605b437b427790ae1f044e089b5134e13944cb4121823e04845e0426f8426271421b409f813e29dc5e0810b16f5078e1e18a1a829304640e681e3029109b61ef8000848f09b4218824684db1dd4212877684cf02242454261870a18f212fc7ad12be25ac39e84a1108d07860cf881e838716fc0898b0282572a140e1833303c102560958094848f10a43df414b8bf207341958abb0006091c0a58b0c848f2c641958b1a8477232c5144229808e0c3a110c1e703c630fc1958c36821b1a0c33a86470c12175c042867a813f027c0864219864a2a12009c02500260392101cd190c4907860e18d4c836f1bb440987db036e03c45c441b790260c6c40e419f90120d1440b416f82de30d20c4c3d706ad061e12f8261008a31da0b7ca73065630ea0afc30113d20862019c033036e0eec133413b8cf216dc1da85aa823b247c1dc8720821f0b6c1eb82d70a520d241ab80250279037e23284671271037616889c881ab04dc1ab40b58ae20fdc244406d87ae0fba033c44706f50166041822080af24740b98920809311fc0af403f88a60e32014c483007e088c014403f8906072401f802908b21c7a01fc48300520f041dc81c9122100a60148a8d005200fc241872c807f120c0248029063a037c23484730ae6146c27e87a1007e23a402b893104ee08fc49d8943118604a40c44057805200fc4748235063a037c23484730ae213dc0e48058807f00a406f87f30092015c18e846908e615cc276811d067a11c4156803f0052037c3f9804900ae0c7423484730ae613b408e833d08e20ab4458819f008a) (ReplayFast.packedGroup 6 0x147c2a7851c809306cc50e403588e200142418049003621bc014806d07ce00d400d8049126e1e7439480bd05ae239201ac483039211c4002801b00921e74437831d006a01b614c87ee806b24b4067830f00690126024806c81570c0c1bd406d804e01b423080b700520f9c1ee84830f2a219c0e48721023a247c05580c908ce20cc248869111bd01b605b802907ce11c42418795123a0014433806d077e1c8205bc471000a02dc16b8028816f120c05c80b7005202fc1fa83e700360f740e480c5045e34440d8876901a6348429f85490a8a13d42bc8511018e032406b84670e49035e244847306b21a72069c2ff011903161fa878d0e2a03240ef87dc817f0f9c3d088e903921cb449d80bd81920ee423384908173120c05b802907ce02e411780bd1a2206c43b480bf1a42152427a8aeb0fd102fe18187e8817b24c43d0810f0606033c13e8942817323a43c688e107ea0c0c06780f50fb902de24180290c360ec205ac089068a2bc2055c1b305360324092824f0ae613c42398545088102760668450812b0dbc073403f828e02aa008c00d002100f616084e6803f090c17a401b809202540e4802905b6006c09d80a08037006c0148471004e02540e4831d010a15cc27e81c9026200fc22f8283007a0abc1d8801f003a074450b81c7045617ac2fe82b4812b02f40144085887a11ca035cd010141015e0828b5e8037006c024c0270749006e01380290036012422f847105b6043c66e803f060e0b5c19582af007a0ec400e807f0326038c07e8119020e164a024c1c9003500fe15780488037009c1d2801b081200a416b802700ae006c18e8483021e037c49888e1125e21a401f80b508e5015e00d8409004e006c18e805708ce11cc2b9851b00d6320a02bc48310d601b43cc401b8036023c3a2802905ae081410d401b804e11c40ad801b08e2162c18e801b0052120c06f810f08e600fc2b9841705f20b5c02b401b804e11c40ad845f004e006c174874500520c7416380e709060b5c0ff8085041e00d449885ed0bd22cba042c6fb10d21dfc410886710da127c133401b85ee329400d82d480df115406b8b54809310541b5804880db033c01a406b85f2105a01acd1f06da11ca013c471000900964c4808910950066374829f0e51001600c8005004a0b4423183df05b6005c4e4802701b606fc00f83b0804f0f7c45480a0802302740084025800a0b4400c823704ca036c16d801107620062008c0831a4e0042002c01905ae0012008c06f000e01fc04a4005804a327c0028025004e00440e84027803200941398cc6800b00940028019046e065c0d281d0804b001400c8237004a009c00c82db08c600940368035016e00340504035804a01b400c8011040a004c002806b0aee00d420984170be231e2035c019018a098420b402784ba096c13c81c9030d00960128019046e141c002846304ea02641f483a905e20c8a012c06b004a02140138019000a07bc0628c99006a0c8c1d4402580d600140428027003208dc2318025073e0e1c12b8278810b0014231808508fa0bda042c06b000a006404280b880d7006441c80c5017e006466382db040209d40e7807307da070c04b80a100d6167205fc01900da02f616d80a1001a289202bc51b0a560ddc02b892b11c21e5c2d7893081730d0417980f905b60502036c1c9000b006416b8005003208dc231806d04ba011412d80bd01ca061c05c8404817b096c11b80d9193e285a036c019017a118c002823700da0c7c00c80bd000a0b6c05f80e5003a028205fc047082d02f60028463003202f40e881a307020e0c18c40bd800a036400c8237142e09642b34085844a120c042409580d60174520408b803e00841fe400580320b5c0024071803a00841b9400f8386022c2cb4005800a02fc22a8019046e118c282800f012a01c4145808d00e6086204ac0bf05d6003e00c82db000a0f742474005800a12cc1e4400580320b6c04a80d3001e04f40138463017e115405e82370a9a043c1b9837f039e281c01d808d067e052c0e186c10d9e1b1c16186c30d92001436840d3803202fc04a81b501a6095c2b383c881a7115411b846303a2090204ac01908c602fc22a82db017a20e41678095046e0454503850d01c20f22038c07101a50386682811506fe02340e78073067e070c04b82c302da01ac0a582c8818b11fc18c40bf817e118c00c823705b6031401280210141031606283c90b3e0064231823705da02fc22d81d907f902fe05f8463003208dc22d80190a0a0b6c11b80f308c60314207803b140e04ac08680a0818b006416d883908fe123a05fc463003208dc22d83fb03a200640878463003208dc22d80bf081e167c1e440bf8792006411b80f3082e0b6c689803d012a0c1c05f801d000e03f40c981c300ba030603586d4817f0064231823708b6331c16d81410ac609d406240af8eb20d143a1409580320b5c04a8019046e0b3c132819b0409025600c82d7040102464c989b9068a270200cc485003100ce4938951068a2512012c19d0b0500661ca8019069e0d2c01481f1055a00cc0ea8095004a0b3c26b854704090096014832b0402025c0128091029207ec60d8b9f15ba30741e58220812b23f448487e31142241448581c5068a2ffa019c1c90031009640e87db0fc6207c407881703c21f1c23683f706ba))) (q (q (ReplayFast.packedGroup 6 0xe41ff8acb0956003c5a78c61179e316457881c317160874006400f959600740108015028e003c1988bc9168e053c576402183ce07b40e88bda802b0084198802d002a10d2010cbc903962e0a00ecacb147a2a2c5058a8113ee288c0bb8103001b0e640254007803633b41b08039082e104419283fb190e11dc04c8477193e27841d88081001a007403f81bb19d205941038006801f039c06b80030136282a003c269076209d4003800e8037006c00280bd06c200e422f81830042001c01183df0506272416983b107de08041578033183602fc5388bbb004a042c0748b75082e104405980450ac500ce4e482d301560af401280e9082e1044022845507f201bc2b1823b06460ce2012c10701f605a40b28a890082105a011c01b000a02240558093004603244e540238036022415e8021004a0f7401c81e314fe0c841f7800506c200cc03089ff00d2008a030c0890036024c04f80aa8067006c15e803907ba0fbc055800506c200cc04a80e9066e0cc4011810b16f900ce01c801b012602ac00280bd006606341578b16804b006c04480930156001401c80e70b6602bc05a80250792027c58f40258072006c04480ab000a039c2d980af016a024c01080bd08be0e44012818b0216025c4bc80d1011e0cc45a28b51160201845a54097812e0d144af8063033d025e4c28063103d023e1aa804d00fa263c4de889512f203444cf83e30686017c1b8853704621a82012c5b301ce2c8458f8387011e025c06d802501b20f2c0fe823e816b0304088811f01762c841e58b04815f006c00285b301ce022404980ab06c200e44ff809f831a00ca044c3610306027c05e808914e1027e01081830036001405e803901122eec04f873d066e0cc46198c6f1871027e089810b167202545ba402181120082049c7c10f760d143d7402186c2060c00d8005017a00e422f8a771782310c055809f0242044c6238b3f07d203a404980b3082e1044141844d19d201bc0e48020815702bc3b14093817a2064073809307ba2ba41f783c301d20c8461b8333069a257a00dc01b03560c7400280bd007200a416b83b10102003400e81c108ca02ac1ef816907de33a407483ad0786104423983f10ae615e4276854f016a106c30f831b0c5103063ac899f077a25e205ac4fb15cd02ae24180f280730fb4072845f07d6060c07080e30ade02ac14180dd05a600e40e0821f07ee120c30386450c3608bc18a403980721afc1fb80de8157117c055816101ca06ac05a82cf0d2205ac0798483010e030432740f38c8a174c33084d90c3502d605a802909060b5c11240b5800e18542f286bf0d1a02d435740e189360382055c0ab01cb0fb423a40e1830607da06fc1910c6a1afc32780e101bd038e22f8c728157006c00280bd08be06041ef82830322113432786350c2a1afc338805b0c05012602480aa81b716cc24040d3874e1c32036c65b00d902ae3798707035a1ba2044c005055d01861d082e680ab1cfc3a6404b829e1344388400b801600e43df800511360394002889b10aa038c4a780051136215401c87bf01a6093c27884f3094613344ca808900aa0b7c0ab4039800a226c0258909059a0f7c4e489bf001621540d980d3037a073c01c404b80162154002889b01a6253c40e805b1385002e35c85030096242406d83df002e0e54226889b137e2694069876113b2144427584f3095214842b281f90a2a06ac4ca8061001602aa06dc04b134a1efc07980db1211012e069846107ba1a4448484b31136005c3df804b09d60394288404b8952143c094812d009626ea06dc0cf06ea034c57584eb09e612a4290850f025204b44dd88c31366036c27440d381a62072033c52100cd02ae27884f30a8a148420584470156046c1bb40f3800a226a072c0c90ec1038e0d6881c81af035c3c0836910f1035e0d087a701921cca068c99f131e0bf44bc40c7819e031a060c6af09b218d2009c2a519da004a02ec4ed0a36017205bc3df02e10266152801280bb092422585f680b7089c0d682e280a70f1c23c4047815a034201cc2af17d5008e0118329066e28ea011cbc3066228e2009c01304ae008c23183868047004c0238023061212cc53a4023802600ec023817d0119004e02d801300460ab2009c0730072004c02980b7008e026419281d5075a0c241f6809705ba061402e814b01ae1db43b7806d0ee9026605b8047064a0aa201cc0b700e60264023830907d205f2009c25908c60e1c05b80470452004c1908039025502de023808c80b70ab41e384750559011e15681d508ea0ab4023841704ae0fa42b0404780b60e14023405b855a0d8429e8463078e0fa41f680e301320b7402d8257070d016e0c287f500b60be4192805d138e08041ea841307e2039405b81c3018103963ef87f70ff620043b580f70ff902de0e6876d0ece1dbc3ba8765046a02da023c46304a6011c2bf40e388c6066411c857e81071b7c37b402180420c8400380830d721a9434384bd01c30a1c35f40198032206c3ae829d12950066150801881bf08bc10440db93060ebc4d240d9842a214206bc7ff02961dca05ec0bd0aa6001205fc0bf0ded034e4a7829d0ec1031e126840c818b1f0406789a6817f0c1438e40bd8aa6056a05cc6e106061b8a024c0490daa06c4377406d860201b205bc3af13a901b618d846b1906) (ReplayFast.packedGroup 6 0x2f422f845d08c200544ee83090546275a01bc45d08c60aba019c037001a000c01480130af2154401d848300660b5c10f86450cca181c32a8cfd0cc100ee16d8003000a0b4c02c80a0806f00140018033029a00d2019c3b1005100c61f983f71381007e002801f068d00be3f48003125a00bc0d8800510d100be01789330062229c00985730a82000c49688d1125d00c6017893304d200a2017c00519da1fa4001892d10d206c44948723000624b44978423121e0c94031831b17de00ec543401d845a02f41478ada80270f9c05e801d0026021200ec00309060f9c05e81c9011a088c239844308ca25344a38633125d002600e800880570adc064800680470ffc57b847700460b6c1388ced08ba0284038802a805b00144f04027817a092a012c0cd00b9008e00282a68003000c0ca8001026a268c4c98091137205cc28b851e80030b341d683df000a189c0004007801a02ac01382ad000e1b4c3ac80bd069600b416c8185004a008a016c5c30141009e2e183b0800f0014001802701061bdc3ae800d0eb2001c05e85c30e861d8c0168503004500b627d85d919f9009e00b800d01560d2c1a9401d803a120c00286190006198c01385d100f201f43348031196e18142ae81e90a621964659802c804f009c00e8147005202f401a81ab00f201ec15f82d70c85009e0028618803b00cc03a801d00f201f403d80270992132c26284ef0aa2323c254802f19660f3c223843f0d2500be002800d006e177c32f862b0d1e0574067864b042e0b5c31c4027800a003401b807900ee00bc01385df0c563304347402f806e01e403b85d10c32330432c4027800a00dc03c8077005e054c013818d0b6100be00285c90bb6164405e8041019a173401782d70b9d00ce019866f006e178c03c8077008614cc2678153031a170201bc037008a138c2a580030d6632dc35e4045806e0114309866f00ee000c3598d150c01011600680370d5a011429785510d7a00dc0a38087196e04c43594045806e010e03c807d19661a5c0e4858f0d45010603c807d19660b1414a4037806e00e61698a7a806f001401b83df00ea000201bc3ad078e29ec1668039006e188a01cc07900fa00e430e80030c5a0c04193800d0c5500e601c80bd019a1adc017800d0c9500e603b807b0b3616840ae85010946056400185b8806f01e403d86590b6218343248293057e06b42fa402780f201dc660802680670034356403180ee01ec097402f998a0572013c02702a900b6006865e8057022c22d40278196001a012c12d1745004e20483dd075a04ec000400580260012011c0250026000c38d8015004210bc2d18007004e02f40d887170046057c05b8718804f2bdc012c71d09061c52011c7170d8e0c0406781b1049e03d403384f28043008c2cc8023004a1b8401080030dd2009c37286eb15ee1b8c0f984ad09c2147c373854507b603ac2ba8048804f33b40114025817a000c374802501721b8c1be852309ea0084003851115b61b6c16b86d8804b2bdc011c6ed09061b72010c0210027004c23b4021804e1bb200ec3c707ba000200dc29100b50056001808c801f06cc1fa81fb14a613ea006cd01014206140c4400780061c1c38486fd01a6108437f82ff000e1c14189833c800f1174282800d0312001c1d681390ab604da006c17f02c61c0c0368700800f0b6c003806b067a1c1438380d315ee1c0427086fe8007060c00183d707a20d8c1754007800604e422f828307ae34041d880d48007000c22f801b15ee0bac003845b04e2006c676800701322782003c4770035000e003801b190e11dc64084ab001a001c00d8c8708be115c2bf8043005632041fc8ad719da113c20783fb08e20d8401c800f002a000c00e8021141e27ec1cc80250832008a012c9b113560d144c5402383a22802010c3ff0662026c0f681e703a22c9200eca0916362bfc593810b03da0094010401580720d8400d8ced07f6001c207844f07f2321c56b845f08ae15fc0158043001a003c640847107fe005400e80231476040c51040238226015a00ec3ff00720d8400d847119da0fec003840f190e113c1fc8ad71902117c22b857f0056010c006800f002a0074089810506620d245ac81ed0135007600683ff00720d8400d847119da0fec003840f190e113c1fc8ad71902117c22b857f0056010c0078015003a1064011810303a228ca011c1d11431007600d8ced08ee02640038c8708be115c2bf8c810072077414181451511005602a8021002a007418d875f0eae0d143a0401d93ea28ec5108a4d029e05d40528207041a07fc5314015803a00541988023005a2b440a781cb03ce07445ec402d83da00960188147027e0732011cab116ca053c0f681d709b62e1c26a84a680431cdc39d83450e61005600e8015004a00845ac802316bd00965d68bcb004707b40ed402180fa0d541cc817b175607b40328495093a12c42858047086609a402881d3176100565668015159100760d380a701462b3400ac3991559003e0e18055005e2cb400780a701462b3a007c00f17a62bcc5c78bf1029e05d424c81d11829003e10e800f073202b45778bcd17de053c0c78031014a13542578036801f2acc5b08b67029e12640e88b6c801b006c67684770132001c643845f08ae15fc021802b19020fe456b844f081e0fec638847106c2)) (q (ReplayFast.packedGroup 5 0x660018033132e00cc00c890b000a0cf405e801710ae00240d984fb09e21514005801d8b8a005200cc0330d7e140a004c009000e001444b801d0f7a03244a5818d00320034000863f05ae241a004c007000a225c00e87bd1296235400489af01e204041db80148013001444b801d0f7a001c46a828109e6133427885510192252c0c6800d039200040a88009079609bc4e0401d803a007c483401d802e003435a83b10562006415682010572024400e8c1a803f1ad42814011805a0b6c002800301420534008401d806e007a00bc037002d006e01b8282802700dc348400981ce16cc05e82ad1679000600180010012008c49f4009800a002400980031125004e011800080130004011801b0026000c00482450002008c00d80530001002600080230d4e0084004899d016e033400e89a88043000401180248037000c00d884f000200e4004401b800620544db801b05ae010a000c033006e000400b80088003001444a8001120a000c4dc88510366263c00a82ff004206a4210800a8043001453540018012000401b8009000626e40e48015135a001c1db855a80130024010802580061d52010c0090042008c00340218012120c39340138006233a004c015006e02f4010802700120f7401280c9002625140c68029039226b41db8691041500a60108013000626e40138945031a009406480bd10a206cc12784f3099a16ec4c74013804e009406480bd0052004c2b98d41035600d2012c021000a0092004c021000a0024012c86d09062252004c033005e0be40138005007e039c01080bd128a03044cf818d0b4a00940548487045a08cc25b85230246133c18681790266130425a80b107220f24004402f804200cc0178003137100be01380210066001405e803f0182267c07383010a6a2cd45378904804f00842bd879a8043008423a4009877a009425b80c9024e017c091804f1a1a34bc2c380ed01de148c11884cf087604cc260800905c20c5c1908b48804301041d683c7004200ec0c6802f0fda009c001893e80770f1c1d680410ee21ec401380030f71008602083c700760f141d680bd0042266401284b7024e018c4084021878a0f1c02083ad008a0134031805f007602f43f687710042202c15881090b0e009468f835b0a32148c2248231046612dc29384cf02460c3407781330982130c0048539062e0bec172839b06aa0f92022c005078e039c020803b00e60fb44ff4041800a1e0c436818d19da223c23a83c7110e343429184bb008202f4443803f077a049a021c0031205010603187ce8077032406687b08043001401088110f9e202c69787e0804f06c40134037806e) (ReplayFast.packedGroup 4 0xe004400180090026002c00280251092000400c80bd001d000600680010022002c00a81c900460d7c0038849000a0094001800900260fd4010855505ae009a00ac00b002200840088003001200140058025000e21240d98011000a00a401280150056008a003c017001a0044005801f000a0de401280010036006415b80c9000d002e00680010022000c004800b00260d1410985590a120072015c09d000d0056018801507fe001400681c90002004c005802d08420c4c101802b005200941d180c7075a09b40174031802600541ff8005001a0724000800b084200c40168313004a06cc4244031802a002c210800d000207241ff80170036030c1a5802d04f5006e16c801b059600f426b400980660022003c033000d00be0198092801700cc005402d80660a22015c0330d1900a60198988804f00cc462402580662212011c033131900860198926803f00cc3d74019806623f2009c03312a2001419e8311003e0b5c0198005067a0c4400c87c111b6004c4d380c515f213cc290800d000229f4019800300120c0c4cb40138066001419e88db0622007c00681c907ba00044da835f0006004c00488570aaa00c4005401f8066001419e890b00321f04006802b0001)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17286 : (runProg 6 (evenMask 217) (s17286,get4 s17286 0) p17286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h84 h96 h104 h111 h112 h116 h120 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u118 := (R u120 (R u119 (R u104 Z2907 104) 119) 120)
  have u88 := (R u120 (R u119 (R u104 Z2914 104) 119) 120)
  have good : Claims4 f s17286 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1073 u87 87) u117 117),Z6735,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2563,Z7593,Z2563,Z2563⟩,(R Z4183 u84 84)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5361 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1397,Z6863,Z1397,Z1397⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z4496 u100 100) u115 115)⟩,⟨⟨(R Z544 u76 76),Z5557,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1726,(R Z7050 u111 111),Z1726,Z1726⟩,Z3594,(R Z4789 u76 76)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z5698 u100 100) u115 115) u117 117),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z2166,(R Z7270 u116 116),Z2166,Z2166⟩,Z3868,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5195 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u118 118),Z6757,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2669,(R Z7690 u88 88),Z2669,Z2669⟩,Z4274⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),Z5429,(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103)⟩,⟨Z1413,Z6891,Z1413,Z1413⟩,Z3372,Z4614⟩,⟨⟨Z566,(R (R Z5600 u96 96) u102 102),Z566,Z566⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7079 u111 111),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3713,(R (R (R Z4827 u76 76) u96 96) u102 102)⟩,⟨⟨(R u65 Z849 65),(R Z5774 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2224,Z7355,Z2224,Z2224⟩,(R Z3995 u76 76),(R (R Z4987 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5245 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1277 121),(R Z6790 u111 111),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2939 57),Z7755,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4362⟩,⟨⟨(R u65 Z430 65),(R Z5452 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1484 95),Z6934,(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z3445,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z649,(R (R Z5627 u96 96) u115 115),Z649,Z649⟩,⟨Z1871,Z7145,Z1871,Z1871⟩,Z3776,(R (R (R Z4854 u76 76) u102 102) u115 115)⟩,⟨⟨(R Z914 u84 84),(R Z5858 u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2262,(R Z7451 u116 116),Z2262,Z2262⟩,(R Z4043 u76 76),(R Z5052 u117 117)⟩⟩,⟨⟨⟨Z160,(R Z5335 u115 115),Z160,Z160⟩,⟨Z1337,Z6819,Z1337,Z1337⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7840 u111 111) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4440 u96 96)⟩,⟨⟨Z486,(R Z5511 u96 96),Z486,Z486⟩,⟨Z1659,(R Z6980 u116 116),Z1659,Z1659⟩,Z3517,(R (R (R Z4757 u76 76) u84 84) u102 102)⟩,⟨⟨Z692,(R Z5663 u100 100),Z692,Z692⟩,⟨(R u121 Z2112 121),(R Z7200 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3823,(R (R Z4896 u76 76) u115 115)⟩,⟨⟨Z977,Z6638,Z977,Z977⟩,⟨(R u126 Z2393 126),(R Z7510 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z4104 u115 115),(R Z5107 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5146 u84 84) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z6741,Z1077,Z1077⟩,⟨(R Z2584 u58 58),(R Z7610 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R Z4208 u100 100)⟩,⟨⟨Z267,(R Z5377 u115 115),Z267,Z267⟩,⟨Z1401,Z6870,Z1401,Z1401⟩,Z3319,(R Z4530 u102 102)⟩,⟨⟨Z550,(R Z5579 u115 115),Z550,Z550⟩,⟨(R (R Z1759 u100 100) u102 102),Z7056,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z3620,(R (R Z4794 u76 76) u115 115)⟩,⟨⟨Z758,(R Z5715 u102 102),Z758,Z758⟩,⟨Z2183,(R Z7276 u116 116),Z2183,Z2183⟩,(R Z3931 u102 102),(R Z4953 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5223 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1205 u56 56),(R Z6762 u116 116),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2676,(R Z7712 u88 88),Z2676,Z2676⟩,Z4280⟩,⟨⟨(R u7 Z340 7),(R Z5434 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z6898 u111 111),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,Z3385,(R Z4631 u115 115)⟩,⟨⟨Z599,(R Z5608 u96 96),Z599,Z599⟩,⟨Z1821,(R Z7096 u88 88),Z1821,Z1821⟩,Z3733,(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R u65 Z856 65),Z5790,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z7381 u116 116),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R (R Z4002 u76 76) u100 100),(R Z4993 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5266 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6795 u88 88),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2946 57),Z7799,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4383⟩,⟨⟨Z452,Z5471,Z452,Z452⟩,⟨(R u126 Z1533 126),Z6939,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z3454,(R (R Z4738 u76 76) u96 96)⟩,⟨⟨Z653,(R (R Z5639 u96 96) u117 117),Z653,Z653⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),Z7154,(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,Z3783,(R (R Z4863 u76 76) u115 115)⟩,⟨⟨Z935,Z6002,Z935,Z935⟩,⟨(R (R Z2292 u76 76) u100 100),Z7468,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z4059,(R Z5073 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5342 u96 96),Z164,Z164⟩,⟨Z1341,(R Z6832 u88 88),Z1341,Z1341⟩,(R u57 Z3022 57),(R (R Z4455 u96 96) u117 117)⟩,⟨⟨(R Z490 u76 76),(R (R Z5517 u96 96) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u65 Z1692 65),(R Z6999 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3550,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z701,(R (R Z5668 u100 100) u117 117),Z701,Z701⟩,⟨(R u121 Z2121 121),(R Z7216 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3837,(R (R Z4908 u84 84) u96 96)⟩,⟨⟨Z982,Z6715,Z982,Z982⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7524,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,(R Z4128 u84 84),(R (R Z5117 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5157 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6746 u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7616 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z4230⟩,⟨⟨(R Z294 u72 72),(R Z5386 u117 117),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1405,(R (R Z6881 u111 111) u116 116),Z1405,Z1405⟩,Z3337,(R Z4571 u115 115)⟩,⟨⟨Z555,(R (R Z5589 u96 96) u100 100),Z555,Z555⟩,⟨(R Z1763 u102 102),Z7069,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3649,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u112 Z788 112),(R (R Z5738 u102 102) u115 115),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z2189,Z7294,Z2189,Z2189⟩,(R Z3975 u76 76),Z4977⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5235 u96 96) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1244 57),Z6775,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2686,Z7741,Z2686,Z2686⟩,(R Z4296 u115 115)⟩,⟨⟨(R u1 Z398 1),(R (R Z5439 u96 96) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z6910,Z1447,Z1447⟩,Z3422,(R Z4676 u115 115)⟩,⟨⟨Z621,(R (R Z5613 u96 96) u117 117),Z621,Z621⟩,⟨Z1828,(R Z7121 u88 88),Z1828,Z1828⟩,Z3739,(R (R (R Z4838 u76 76) u100 100) u102 102)⟩,⟨⟨Z879,(R (R Z5807 u115 115) u117 117),Z879,Z879⟩,⟨Z2245,Z7416,Z2245,Z2245⟩,(R Z4011 u76 76),Z5013⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5290,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1316,(R Z6807 u88 88),Z1316,Z1316⟩,⟨(R u121 Z2952 121),(R Z7812 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4422 u96 96) u100 100)⟩,⟨⟨Z461,(R Z5484 u117 117),Z461,Z461⟩,⟨(R u126 Z1545 126),Z6952,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z3469,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5648 u96 96) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7167 u111 111),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3799,(R (R Z4872 u76 76) u117 117)⟩,⟨⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z6374,(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7484 u116 116),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,(R Z4071 u96 96),(R (R Z5084 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5347 u96 96) u115 115),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u95 Z1368 95),Z6842,(R u95 Z1368 95),(R u95 Z1368 95)⟩,Z3071,(R Z4464 u96 96)⟩,⟨⟨Z503,(R Z5523 u100 100),Z503,Z503⟩,⟨(R u65 Z1700 65),(R Z7025 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3568,(R (R Z4771 u76 76) u96 96)⟩,⟨⟨Z705,(R Z5678 u100 100),Z705,Z705⟩,⟨(R u121 Z2128 121),(R (R Z7246 u88 88) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3858,(R Z4913 u84 84)⟩,⟨⟨Z988,Z6719,Z988,Z988⟩,⟨Z2507,(R (R Z7564 u111 111) u116 116),Z2507,Z2507⟩,(R (R Z4142 u84 84) u100 100),(R (R (R Z5122 u84 84) u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5178 u84 84) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,Z6751,Z1119,Z1119⟩,⟨Z2623,(R (R Z7641 u88 88) u116 116),Z2623,Z2623⟩,(R Z4263 u96 96)⟩,⟨⟨(R u7 Z315 7),(R (R Z5408 u115 115) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1409,Z6887,Z1409,Z1409⟩,Z3353,Z4590⟩,⟨⟨Z561,(R (R (R Z5594 u96 96) u100 100) u117 117),Z561,Z561⟩,⟨Z1770,Z7074,Z1770,Z1770⟩,Z3707,(R Z4817 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5753,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2207,Z7299,Z2207,Z2207⟩,(R Z3982 u76 76),(R Z4982 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5239 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1268 121),Z6785,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7748,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z4339⟩,⟨⟨(R u65 Z422 65),(R Z5445 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z6922,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,Z3437,(R Z4704 u115 115)⟩,⟨⟨Z632,(R (R Z5620 u96 96) u115 115),Z632,Z632⟩,⟨Z1838,Z7131,Z1838,Z1838⟩,Z3756,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨Z910,Z5826,Z910,Z910⟩,⟨Z2252,(R (R Z7442 u88 88) u116 116),Z2252,Z2252⟩,(R Z4027 u76 76),Z5030⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5314 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1326,Z6812,Z1326,Z1326⟩,⟨(R u121 Z2963 121),(R Z7821 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4431 u96 96)⟩,⟨⟨Z476,(R Z5501 u115 115),Z476,Z476⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z6969 u116 116),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,Z3498,(R (R Z4753 u76 76) u84 84)⟩,⟨⟨Z681,(R (R Z5657 u100 100) u102 102),Z681,Z681⟩,⟨Z2083,Z7188,Z2083,Z2083⟩,Z3805,(R Z4881 u76 76)⟩,⟨⟨Z973,Z6542,Z973,Z973⟩,⟨(R u126 Z2380 126),Z7494,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z4082,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5353 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1391 u123 123),Z6856,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R (R Z3120 u123 123) u128 128),(R Z4480 u100 100)⟩,⟨⟨Z535,(R (R Z5528 u100 100) u117 117),Z535,Z535⟩,⟨Z1712,(R Z7042 u88 88),Z1712,Z1712⟩,Z3574,(R Z4785 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5685 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7254 u111 111),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3862,(R Z4924 u96 96)⟩,⟨⟨Z1023,(R Z6729 u116 116),Z1023,Z1023⟩,⟨(R u121 Z2541 121),(R Z7582 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4168 u84 84),(R (R Z5128 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5136 u84 84) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u117 117),(R Z6737 u88 88),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2576,(R Z7594 u111 111),Z2576,Z2576⟩,(R Z4184 u84 84)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5369 u102 102) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1398,Z6865,Z1398,Z1398⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4500 u100 100) u117 117)⟩,⟨⟨Z547,Z5560,Z547,Z547⟩,⟨Z1729,(R Z7051 u116 116),Z1729,Z1729⟩,Z3595,(R Z4790 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5700 u100 100) u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2169,Z7272,Z2169,Z2169⟩,Z3875,Z4944⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z6758,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2670,(R Z7693 u88 88),Z2670,Z2670⟩,Z4275⟩,⟨⟨(R u7 Z335 7),(R (R Z5431 u96 96) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1414,Z6893,Z1414,Z1414⟩,Z3373,Z4615⟩,⟨⟨Z569,(R (R Z5602 u96 96) u102 102),Z569,Z569⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R Z7080 u116 116),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,Z3715,(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R u65 Z851 65),Z5777,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2236 u111 111) u123 123),Z7356,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,(R Z3996 u76 76),(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5247 u100 100) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1282,(R Z6791 u116 116),Z1282,Z1282⟩,⟨(R u57 Z2940 57),(R Z7757 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4371 u96 96)⟩,⟨⟨(R u65 Z431 65),(R (R Z5460 u102 102) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1485 95),(R Z6935 u88 88),(R u95 Z1485 95),(R u95 Z1485 95)⟩,Z3449,(R Z4734 u76 76)⟩,⟨⟨Z650,(R (R Z5628 u96 96) u117 117),Z650,Z650⟩,⟨Z1877,Z7148,Z1877,Z1877⟩,Z3778,(R (R Z4857 u76 76) u102 102)⟩,⟨⟨(R Z916 u84 84),(R (R Z5864 u115 115) u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u112 Z2269 112),Z7461,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z4044 u76 76),(R Z5057 u84 84)⟩⟩,⟨⟨⟨Z161,Z5338,Z161,Z161⟩,⟨Z1338,Z6822,Z1338,Z1338⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7849 u111 111) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4447 u96 96)⟩,⟨⟨(R Z487 u76 76),(R Z5513 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u1 Z1672 1),(R (R Z6990 u88 88) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3527,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨Z695,(R Z5664 u100 100),Z695,Z695⟩,⟨(R u121 Z2115 121),Z7202,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3830,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨Z978,(R Z6646 u116 116),Z978,Z978⟩,⟨(R Z2423 u48 48),(R Z7512 u88 88),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z4115,(R Z5113 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5149 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,Z6742,Z1079,Z1079⟩,⟨(R (R Z2585 u54 54) u58 58),Z7612,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4214⟩,⟨⟨Z268,(R Z5378 u117 117),Z268,Z268⟩,⟨Z1402,(R Z6871 u111 111),Z1402,Z1402⟩,Z3321,(R (R Z4534 u102 102) u115 115)⟩,⟨⟨Z551,(R Z5582 u117 117),Z551,Z551⟩,⟨(R (R Z1760 u100 100) u102 102),Z7058,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z3621,(R (R Z4795 u76 76) u117 117)⟩,⟨⟨Z759,(R (R Z5720 u102 102) u115 115),Z759,Z759⟩,⟨Z2185,(R Z7281 u116 116),Z2185,Z2185⟩,Z3939,Z4964⟩⟩,⟨⟨⟨Z35,Z5226,Z35,Z35⟩,⟨Z1235,Z6764,Z1235,Z1235⟩,⟨Z2680,(R Z7714 u88 88),Z2680,Z2680⟩,Z4283⟩,⟨⟨(R u7 Z342 7),(R Z5435 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6899 u116 116),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,Z3388,Z4642⟩,⟨⟨Z602,(R Z5609 u96 96),Z602,Z602⟩,⟨Z1822,(R Z7105 u116 116),Z1822,Z1822⟩,Z3735,(R (R (R Z4833 u76 76) u96 96) u115 115)⟩,⟨⟨Z864,(R Z5791 u115 115),Z864,Z864⟩,⟨(R (R Z2241 u111 111) u123 123),Z7404,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,(R (R Z4004 u76 76) u100 100),(R Z4996 u100 100)⟩⟩,⟨⟨⟨Z88,Z5275,Z88,Z88⟩,⟨(R Z1312 u58 58),Z6796,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2947 57),(R Z7800 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4391⟩,⟨⟨Z453,(R Z5477 u117 117),Z453,Z453⟩,⟨(R u126 Z1535 126),Z6940,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z3455,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨Z654,(R Z5641 u96 96),Z654,Z654⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),(R Z7155 u111 111),(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,Z3784,(R Z4866 u76 76)⟩,⟨⟨Z940,Z6014,Z940,Z940⟩,⟨Z2310,(R Z7471 u111 111),Z2310,Z2310⟩,Z4060,(R Z5074 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z5343 u96 96),Z166,Z166⟩,⟨(R Z1363 u31 31),(R (R Z6837 u88 88) u116 116),(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u57 Z3032 57),(R (R Z4456 u96 96) u117 117)⟩,⟨⟨(R Z492 u76 76),(R Z5519 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1694 65),(R Z7014 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3563,(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨Z702,(R Z5670 u100 100),Z702,Z702⟩,⟨(R u121 Z2123 121),Z7220,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3840,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨Z983,Z6716,Z983,Z983⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7529 u116 116),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,(R Z4136 u84 84),(R (R Z5118 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5163 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6748,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7628 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4247⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5391,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1406,Z6884,Z1406,Z1406⟩,Z3341,(R Z4575 u117 117)⟩,⟨⟨Z557,(R (R Z5590 u96 96) u100 100),Z557,Z557⟩,⟨(R (R Z1764 u100 100) u102 102),Z7070,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,Z3656,(R Z4811 u76 76)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u96 96),(R Z5741 u102 102),(R (R (R Z805 u72 72) u76 76) u96 96),(R (R (R Z805 u72 72) u76 76) u96 96)⟩,⟨Z2194,Z7295,Z2194,Z2194⟩,(R Z3976 u76 76),(R (R Z4979 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5236 u96 96) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1245 57),Z6780,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2688 u56 56),Z7742,(R Z2688 u56 56),(R Z2688 u56 56)⟩,Z4306⟩,⟨⟨(R u65 Z415 65),(R Z5441 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,(R Z6915 u116 116),Z1464,Z1464⟩,Z3424,Z4687⟩,⟨⟨Z625,(R Z5615 u96 96),Z625,Z625⟩,⟨Z1832,(R (R Z7126 u88 88) u116 116),Z1832,Z1832⟩,Z3741,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨Z882,(R Z5809 u115 115),Z882,Z882⟩,⟨Z2246,(R Z7421 u116 116),Z2246,Z2246⟩,(R Z4012 u76 76),(R Z5016 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5301,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1317,Z6808,Z1317,Z1317⟩,⟨(R u121 Z2953 121),(R Z7813 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4424 u96 96) u100 100)⟩,⟨⟨Z462,Z5486,Z462,Z462⟩,⟨(R u126 Z1546 126),(R Z6957 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z3470,(R Z4749 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5653 u100 100) u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u7 Z1990 7),(R Z7168 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3800,(R Z4874 u76 76)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6422,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R (R Z2344 u111 111) u125 125),(R (R Z7486 u111 111) u116 116),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,(R Z4072 u96 96),(R Z5086 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z5348 u96 96) u117 117),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u95 Z1372 95),Z6844,(R u95 Z1372 95),(R u95 Z1372 95)⟩,(R Z3095 u58 58),(R (R Z4470 u100 100) u102 102)⟩,⟨⟨Z514,(R Z5524 u100 100),Z514,Z514⟩,⟨(R u65 Z1701 65),(R (R Z7034 u111 111) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3569,(R Z4778 u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5681 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2131,Z7250,Z2131,Z2131⟩,Z3859,(R Z4915 u84 84)⟩,⟨⟨Z989,(R Z6720 u88 88),Z989,Z989⟩,⟨(R u57 Z2509 57),(R Z7567 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4144 u84 84) u100 100),(R (R (R Z5123 u84 84) u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5181 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z6753 u88 88),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2634 u55 55),Z7646,(R Z2634 u55 55),(R Z2634 u55 55)⟩,(R Z4264 u96 96)⟩,⟨⟨(R u7 Z317 7),(R Z5410 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1410,Z6888,Z1410,Z1410⟩,Z3355,Z4598⟩,⟨⟨Z562,(R (R Z5596 u96 96) u100 100),Z562,Z562⟩,⟨Z1773,Z7075,Z1773,Z1773⟩,Z3708,(R Z4820 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5759,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2210,Z7300,Z2210,Z2210⟩,(R Z3983 u76 76),(R Z4983 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5241 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1270 121),Z6786,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7750,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z4348⟩,⟨⟨(R u65 Z424 65),(R Z5446 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6924,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z3439,(R Z4714 u117 117)⟩,⟨⟨Z635,(R (R Z5621 u96 96) u117 117),Z635,Z635⟩,⟨(R Z1839 u40 40),Z7133,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z3757,(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨(R Z911 u84 84),(R Z5830 u115 115),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2256,Z7447,Z2256,Z2256⟩,(R (R Z4030 u76 76) u115 115),Z5034⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1328,(R Z6815 u111 111),Z1328,Z1328⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7827 u111 111),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R Z4432 u96 96)⟩,⟨⟨Z483,(R Z5504 u117 117),Z483,Z483⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z6971 u88 88),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,Z3501,(R (R Z4754 u76 76) u84 84)⟩,⟨⟨Z684,(R (R (R Z5658 u100 100) u102 102) u115 115),Z684,Z684⟩,⟨(R u57 Z2086 57),Z7189,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3806,(R (R Z4889 u76 76) u115 115)⟩,⟨⟨Z974,Z6546,Z974,Z974⟩,⟨(R u126 Z2384 126),Z7495,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z4083,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5354 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1394,Z6859,Z1394,Z1394⟩,(R u126 Z3205 126),(R Z4484 u100 100)⟩,⟨⟨(R Z540 u76 76),(R Z5530 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1714,Z7043,Z1714,Z1714⟩,Z3589,(R (R Z4786 u76 76) u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R Z5693 u100 100) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7255 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3863,(R Z4932 u115 115)⟩,⟨⟨Z1032,Z6731,Z1032,Z1032⟩,⟨(R u121 Z2542 121),(R (R Z7586 u88 88) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4172 u84 84) u115 115),(R (R Z5129 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5138 u84 84) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1075 u87 87) u117 117),Z6738,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7595 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,(R Z4203 u96 96)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5371 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1399,(R Z6866 u111 111),Z1399,Z1399⟩,Z3317,(R Z4506 u100 100)⟩,⟨⟨Z548,Z5564,Z548,Z548⟩,⟨Z1746,Z7053,Z1746,Z1746⟩,Z3596,(R Z4791 u76 76)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5703 u100 100) u117 117),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z2177,Z7274,Z2177,Z2177⟩,Z3881,(R Z4947 u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5209 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),Z6760,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2674,(R (R Z7695 u88 88) u116 116),Z2674,Z2674⟩,Z4276⟩,⟨⟨(R u7 Z336 7),(R (R Z5432 u96 96) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1424,Z6894,Z1424,Z1424⟩,Z3376,Z4616⟩,⟨⟨Z571,(R (R (R Z5604 u96 96) u102 102) u117 117),Z571,Z571⟩,⟨(R (R (R Z1816 u100 100) u103 103) u115 115),Z7082,(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115)⟩,Z3716,(R (R Z4829 u76 76) u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z5781 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2238 u111 111) u123 123),Z7358,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R (R Z3998 u76 76) u96 96),(R (R Z4991 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5252 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1288,Z6793,Z1288,Z1288⟩,⟨(R u57 Z2941 57),(R Z7763 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4372 u96 96)⟩,⟨⟨Z436,(R Z5462 u102 102),Z436,Z436⟩,⟨(R u95 Z1487 95),Z6936,(R u95 Z1487 95),(R u95 Z1487 95)⟩,Z3451,(R Z4735 u76 76)⟩,⟨⟨Z651,(R Z5630 u96 96),Z651,Z651⟩,⟨Z1879,(R Z7149 u111 111),Z1879,Z1879⟩,Z3780,(R Z4859 u76 76)⟩,⟨⟨Z926,Z5958,Z926,Z926⟩,⟨(R u112 Z2274 112),(R Z7465 u111 111),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z4052 u84 84),(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R Z5340 u96 96) u100 100),Z162,Z162⟩,⟨Z1339,(R Z6827 u116 116),Z1339,Z1339⟩,(R u57 Z3020 57),(R Z4448 u96 96)⟩,⟨⟨(R Z488 u76 76),(R Z5515 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1680,Z6994,Z1680,Z1680⟩,Z3531,(R (R Z4759 u76 76) u84 84)⟩,⟨⟨Z699,(R Z5666 u100 100),Z699,Z699⟩,⟨(R u121 Z2117 121),Z7208,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3833,(R Z4906 u84 84)⟩,⟨⟨Z979,Z6713,Z979,Z979⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7515 u88 88),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z4116,(R (R (R Z5115 u84 84) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5151 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z6744,Z1082,Z1082⟩,⟨(R (R Z2586 u54 54) u58 58),Z7614,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4215⟩,⟨⟨Z269,Z5380,Z269,Z269⟩,⟨Z1403,(R Z6878 u111 111),Z1403,Z1403⟩,Z3322,(R Z4548 u102 102)⟩,⟨⟨Z552,(R (R (R Z5587 u96 96) u100 100) u102 102),Z552,Z552⟩,⟨(R (R Z1761 u100 100) u102 102),Z7060,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3642,(R Z4797 u76 76)⟩,⟨⟨Z770,(R Z5723 u102 102),Z770,Z770⟩,⟨Z2187,(R Z7288 u116 116),Z2187,Z2187⟩,(R Z3955 u115 115),(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5230 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1239 57),Z6766,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2681,(R (R Z7716 u88 88) u116 116),Z2681,Z2681⟩,Z4291⟩,⟨⟨(R u1 Z389 1),(R Z5437 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6902,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,Z3413,Z4643⟩,⟨⟨Z609,(R Z5611 u96 96),Z609,Z609⟩,⟨Z1826,(R Z7107 u88 88),Z1826,Z1826⟩,Z3737,(R (R (R Z4834 u76 76) u96 96) u117 117)⟩,⟨⟨Z875,Z5794,Z875,Z875⟩,⟨Z2242,(R Z7408 u111 111),Z2242,Z2242⟩,(R (R Z4006 u76 76) u102 102),(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5280 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6799,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7801 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4408 u117 117)⟩,⟨⟨Z456,Z5479,Z456,Z456⟩,⟨(R u126 Z1536 126),(R Z6943 u111 111),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z3456,(R Z4745 u76 76)⟩,⟨⟨Z657,(R (R (R Z5643 u96 96) u115 115) u117 117),Z657,Z657⟩,⟨Z1931,(R Z7156 u116 116),Z1931,Z1931⟩,Z3787,(R Z4868 u76 76)⟩,⟨⟨Z942,Z6074,Z942,Z942⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7472 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z4063,(R (R Z5075 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5344 u96 96),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1364 u31 31),Z6840,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u57 Z3033 57),(R Z4462 u96 96)⟩,⟨⟨Z497,(R (R Z5521 u100 100) u102 102),Z497,Z497⟩,⟨(R u65 Z1695 65),Z7016,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3564,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z703,(R Z5672 u100 100),Z703,Z703⟩,⟨(R u121 Z2125 121),(R Z7225 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3841,(R Z4911 u84 84)⟩,⟨⟨Z986,Z6717,Z986,Z986⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z7549 u111 111),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,(R (R Z4138 u84 84) u96 96),(R (R Z5119 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5166 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6749,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2611 u118 118),(R (R Z7630 u111 111) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4248⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5395,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1407,Z6885,Z1407,Z1407⟩,Z3351,Z4582⟩,⟨⟨Z558,(R (R Z5592 u96 96) u100 100),Z558,Z558⟩,⟨Z1765,(R Z7071 u88 88),Z1765,Z1765⟩,Z3671,(R (R Z4813 u76 76) u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z5745 u102 102) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2196,(R Z7296 u88 88),Z2196,Z2196⟩,(R (R Z3978 u76 76) u84 84),(R (R Z4980 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5237 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),(R Z6782 u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2692 u56 56),Z7744,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z4308⟩,⟨⟨(R u65 Z418 65),(R (R Z5443 u100 100) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6919,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,Z3425,Z4688⟩,⟨⟨Z628,(R Z5617 u96 96),Z628,Z628⟩,⟨Z1833,Z7129,Z1833,Z1833⟩,Z3750,(R (R Z4840 u76 76) u100 100)⟩,⟨⟨Z899,(R Z5812 u117 117),Z899,Z899⟩,⟨Z2250,Z7427,Z2250,Z2250⟩,(R Z4014 u76 76),Z5019⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5305 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1322,Z6810,Z1322,Z1322⟩,⟨(R u121 Z2961 121),(R (R Z7815 u111 111) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4428 u96 96) u102 102)⟩,⟨⟨Z472,Z5497,Z472,Z472⟩,⟨(R Z1547 u96 96),(R Z6960 u88 88),(R Z1547 u96 96),(R Z1547 u96 96)⟩,Z3471,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5654 u100 100) u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u7 Z1992 7),(R (R Z7170 u111 111) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3801,(R Z4877 u76 76)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z6506 u88 88),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7490 u88 88),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,(R Z4074 u100 100),(R (R Z5089 u84 84) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5350 u96 96),Z194,Z194⟩,⟨(R u95 Z1373 95),(R Z6845 u111 111),(R u95 Z1373 95),(R u95 Z1373 95)⟩,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R Z4472 u100 100) u102 102)⟩,⟨⟨Z515,(R Z5526 u100 100),Z515,Z515⟩,⟨(R u65 Z1703 65),Z7038,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3570,(R (R Z4779 u76 76) u115 115)⟩,⟨⟨(R u7 Z710 7),(R (R Z5682 u100 100) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2136,Z7251,Z2136,Z2136⟩,Z3860,(R (R Z4916 u84 84) u115 115)⟩,⟨⟨Z990,Z6724,Z990,Z990⟩,⟨(R u57 Z2512 57),(R Z7578 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4151 u84 84),(R (R Z5125 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5185 u84 84) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z6754,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2637,(R Z7649 u111 111),Z2637,Z2637⟩,(R Z4267 u100 100)⟩,⟨⟨(R u71 Z324 71),(R Z5413 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1411,Z6889,Z1411,Z1411⟩,Z3357,(R Z4602 u115 115)⟩,⟨⟨Z563,(R (R Z5598 u96 96) u102 102),Z563,Z563⟩,⟨Z1787,Z7076,Z1787,Z1787⟩,Z3710,(R Z4824 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5762,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2213,(R Z7332 u88 88),Z2213,Z2213⟩,(R Z3984 u76 76),(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5242 u96 96) u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1271 121),Z6787,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7751 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4354 u117 117)⟩,⟨⟨(R u65 Z427 65),(R Z5448 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1476 95),Z6925,(R u95 Z1476 95),(R u95 Z1476 95)⟩,Z3441,(R Z4715 u117 117)⟩,⟨⟨Z646,(R Z5623 u96 96),Z646,Z646⟩,⟨Z1842,(R Z7134 u111 111),Z1842,Z1842⟩,Z3763,(R (R Z4847 u76 76) u100 100)⟩,⟨⟨(R Z912 u84 84),(R Z5833 u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2257,Z7449,Z2257,Z2257⟩,(R (R Z4032 u76 76) u115 115),Z5045⟩⟩,⟨⟨⟨Z141,(R Z5327 u96 96),Z141,Z141⟩,⟨Z1331,(R Z6816 u116 116),Z1331,Z1331⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7828 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4438 u96 96)⟩,⟨⟨Z484,(R (R Z5509 u96 96) u100 100),Z484,Z484⟩,⟨(R (R u95 (R Z1600 u87 87) 95) u96 96),Z6972,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R u95 (R Z1600 u87 87) 95) u96 96)⟩,Z3505,(R (R (R Z4755 u76 76) u84 84) u96 96)⟩,⟨⟨Z686,(R (R (R Z5659 u100 100) u102 102) u117 117),Z686,Z686⟩,⟨(R u57 Z2089 57),Z7192,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3808,(R Z4892 u76 76)⟩,⟨⟨Z975,(R Z6562 u116 116),Z975,Z975⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7499 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z4084,(R (R Z5102 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5355 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1395,(R Z6860 u111 111),Z1395,Z1395⟩,(R u126 Z3206 126),(R Z4490 u100 100)⟩,⟨⟨(R Z541 u76 76),(R Z5540 u102 102),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1723,Z7045,Z1723,Z1723⟩,Z3591,(R (R Z4787 u76 76) u100 100)⟩,⟨⟨(R u71 Z733 71),(R (R Z5694 u100 100) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7265,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3864,Z4935⟩,⟨⟨Z1044,Z6732,Z1044,Z1044⟩,⟨(R (R Z2556 u115 115) u117 117),Z7590,(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,(R (R Z4176 u84 84) u117 117),(R (R Z5130 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5142 u84 84) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,Z6740,Z1076,Z1076⟩,⟨(R (R Z2582 u54 54) u58 58),Z7605,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R Z4204 u96 96)⟩,⟨⟨Z247,Z5374,Z247,Z247⟩,⟨Z1400,(R Z6867 u116 116),Z1400,Z1400⟩,Z3318,(R Z4508 u100 100)⟩,⟨⟨Z549,Z5575,Z549,Z549⟩,⟨Z1758,Z7055,Z1758,Z1758⟩,Z3613,(R Z4793 u76 76)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5712 u102 102) u115 115),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z2180,(R Z7275 u111 111),Z2180,Z2180⟩,(R Z3895 u76 76),Z4950⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1193,(R Z6761 u111 111),Z1193,Z1193⟩,⟨Z2675,(R (R Z7710 u88 88) u116 116),Z2675,Z2675⟩,Z4278⟩,⟨⟨(R u7 Z339 7),(R Z5433 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6895,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,Z3382,Z4628⟩,⟨⟨Z572,(R (R Z5606 u96 96) u102 102),Z572,Z572⟩,⟨Z1820,Z7088,Z1820,Z1820⟩,Z3718,(R (R Z4830 u76 76) u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z5784 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2239 u123 123),(R Z7375 u116 116),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R (R Z4000 u76 76) u96 96),(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5256 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6794,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2945 57),(R Z7764 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4376 u100 100)⟩,⟨⟨Z440,(R Z5469 u117 117),Z440,Z440⟩,⟨(R Z1498 u125 125),Z6938,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z3452,(R Z4737 u76 76)⟩,⟨⟨Z652,(R (R Z5638 u96 96) u115 115),Z652,Z652⟩,⟨(R (R Z1919 u102 102) u103 103),Z7152,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3782,(R Z4860 u76 76)⟩,⟨⟨Z928,Z5962,Z928,Z928⟩,⟨(R u112 Z2280 112),(R Z7466 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z4058,(R Z5071 u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z5341 u96 96) u102 102),Z163,Z163⟩,⟨Z1340,(R Z6829 u88 88),Z1340,Z1340⟩,(R u57 Z3021 57),(R (R Z4452 u96 96) u115 115)⟩,⟨⟨(R Z489 u76 76),(R (R Z5516 u96 96) u115 115),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u65 Z1689 65),Z6997,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3534,(R (R Z4760 u76 76) u84 84)⟩,⟨⟨Z700,(R (R Z5667 u100 100) u115 115),Z700,Z700⟩,⟨(R u121 Z2119 121),(R Z7213 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3835,(R Z4907 u84 84)⟩,⟨⟨Z980,Z6714,Z980,Z980⟩,⟨(R Z2427 u63 63),(R (R Z7520 u88 88) u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,(R Z4124 u84 84),(R (R (R Z5116 u84 84) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5155 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z6745 u111 111),Z1088,Z1088⟩,⟨Z2596,(R Z7615 u111 111),Z2596,Z2596⟩,Z4218⟩,⟨⟨Z270,Z5382,Z270,Z270⟩,⟨Z1404,(R Z6879 u116 116),Z1404,Z1404⟩,Z3326,Z4559⟩,⟨⟨Z554,(R (R Z5588 u96 96) u100 100),Z554,Z554⟩,⟨(R Z1762 u100 100),Z7061,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3645,(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R Z780 u48 48),(R Z5730 u102 102),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z2188,(R (R Z7290 u111 111) u116 116),Z2188,Z2188⟩,(R Z3974 u76 76),Z4969⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5233,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1242 57),Z6772,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2682,(R (R Z7728 u88 88) u116 116),Z2682,Z2682⟩,Z4292⟩,⟨⟨(R u1 Z392 1),(R (R Z5438 u96 96) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6907,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,Z3415,Z4644⟩,⟨⟨Z620,(R (R Z5612 u96 96) u115 115),Z620,Z620⟩,⟨Z1827,Z7112,Z1827,Z1827⟩,Z3738,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨Z877,Z5805,Z877,Z877⟩,⟨Z2244,(R Z7412 u88 88),Z2244,Z2244⟩,(R Z4010 u76 76),(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5286,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6804 u116 116),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2951 121),(R Z7806 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4416⟩,⟨⟨Z459,Z5482,Z459,Z459⟩,⟨(R u126 Z1544 126),(R Z6944 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z3458,(R (R Z4746 u76 76) u115 115)⟩,⟨⟨Z663,(R (R Z5645 u96 96) u115 115),Z663,Z663⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z7161 u116 116),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3789,(R Z4870 u76 76)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z6202,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7477 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z4067,(R Z5080 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z5346 u96 96),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1365,Z6841,Z1365,Z1365⟩,(R u57 Z3034 57),(R Z4463 u96 96)⟩,⟨⟨Z500,(R Z5522 u100 100),Z500,Z500⟩,⟨(R u65 Z1698 65),(R Z7020 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3566,(R Z4768 u76 76)⟩,⟨⟨Z704,(R Z5674 u100 100),Z704,Z704⟩,⟨(R u121 Z2126 121),(R Z7241 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3854,(R Z4912 u84 84)⟩,⟨⟨Z987,Z6718,Z987,Z987⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z7550 u116 116),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,(R (R Z4140 u84 84) u96 96),(R (R Z5121 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5170 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z6750,Z1108,Z1108⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7633 u88 88),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4262 u96 96)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5406,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1408,Z6886,Z1408,Z1408⟩,Z3352,Z4583⟩,⟨⟨Z560,(R (R (R Z5593 u96 96) u100 100) u115 115),Z560,Z560⟩,⟨Z1767,Z7072,Z1767,Z1767⟩,Z3675,(R Z4816 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5748 u102 102) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2198,Z7297,Z2198,Z2198⟩,(R (R Z3980 u76 76) u84 84),(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5238 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1265 121),Z6783,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z7746 u116 116),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,(R Z4318 u96 96)⟩,⟨⟨(R u65 Z421 65),(R Z5444 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6920,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,Z3433,(R (R Z4695 u115 115) u117 117)⟩,⟨⟨Z629,(R Z5619 u96 96),Z629,Z629⟩,⟨Z1834,Z7130,Z1834,Z1834⟩,Z3753,(R (R Z4841 u76 76) u100 100)⟩,⟨⟨Z908,(R Z5824 u117 117),Z908,Z908⟩,⟨Z2251,(R Z7437 u88 88),Z2251,Z2251⟩,(R Z4016 u76 76),Z5027⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5308 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1325,Z6811,Z1325,Z1325⟩,⟨(R u121 Z2962 121),Z7819,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4430 u96 96)⟩,⟨⟨Z473,(R (R Z5499 u115 115) u117 117),Z473,Z473⟩,⟨(R u127 (R u95 Z1592 95) 127),Z6964,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,Z3472,(R (R Z4752 u76 76) u84 84)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5655 u100 100) u102 102),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u7 Z1995 7),Z7178,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3803,(R (R Z4878 u76 76) u115 115)⟩,⟨⟨Z971,Z6538,Z971,Z971⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7491,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,(R Z4076 u100 100),(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5352 u100 100) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,(R Z6846 u116 116),Z1375,Z1375⟩,(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z4476 u100 100)⟩,⟨⟨Z519,(R (R Z5527 u100 100) u115 115),Z519,Z519⟩,⟨(R u65 Z1704 65),Z7040,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3572,(R Z4782 u76 76)⟩,⟨⟨(R u7 Z714 7),(R (R Z5683 u100 100) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7253,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3861,(R Z4919 u84 84)⟩,⟨⟨Z992,Z6725,Z992,Z992⟩,⟨(R u57 Z2518 57),(R Z7581 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4154 u84 84),(R (R (R Z5127 u84 84) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5188 u84 84) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6756,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2668,(R Z7671 u116 116),Z2668,Z2668⟩,(R Z4268 u100 100)⟩,⟨⟨(R u71 Z327 71),(R Z5418 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1412,(R Z6890 u88 88),Z1412,Z1412⟩,Z3359,(R Z4603 u115 115)⟩,⟨⟨Z564,(R (R Z5599 u96 96) u102 102),Z564,Z564⟩,⟨Z1788,Z7078,Z1788,Z1788⟩,Z3712,(R (R (R Z4826 u76 76) u96 96) u100 100)⟩,⟨⟨(R u65 Z847 65),Z5766,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2219,Z7333,Z2219,Z2219⟩,(R Z3988 u76 76),(R (R Z4986 u96 96) u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5243 u96 96) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1274 121),Z6789,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z7752 u116 116),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z5450 u100 100) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1481,Z6933,Z1481,Z1481⟩,Z3443,(R Z4716 u117 117)⟩,⟨⟨Z647,(R Z5626 u96 96),Z647,Z647⟩,⟨(R Z1844 u40 40),(R Z7135 u116 116),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3775,(R (R Z4850 u76 76) u102 102)⟩,⟨⟨(R Z913 u84 84),(R Z5855 u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2258,(R Z7450 u111 111),Z2258,Z2258⟩,(R Z4042 u76 76),(R Z5049 u115 115)⟩⟩,⟨⟨⟨Z156,Z5331,Z156,Z156⟩,⟨Z1336,(R Z6818 u88 88),Z1336,Z1336⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7830 u111 111) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4439 u96 96)⟩,⟨⟨Z485,(R (R Z5510 u96 96) u102 102),Z485,Z485⟩,⟨(R u64 Z1626 64),Z6976,(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z3512,(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨Z690,(R (R Z5661 u100 100) u102 102),Z690,Z690⟩,⟨(R u57 Z2095 57),Z7195,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3809,(R (R (R Z4894 u76 76) u115 115) u117 117)⟩,⟨⟨Z976,Z6614,Z976,Z976⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7501 u88 88),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z4091,(R (R Z5103 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5359 u100 100) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1396,(R Z6861 u116 116),Z1396,Z1396⟩,(R u126 Z3209 126),(R Z4492 u100 100)⟩,⟨⟨(R Z543 u76 76),Z5549,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1724,Z7046,Z1724,Z1724⟩,Z3593,(R (R Z4788 u76 76) u102 102)⟩,⟨⟨(R u71 Z736 71),(R Z5696 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2164,(R Z7269 u111 111),Z2164,Z2164⟩,Z3866,(R Z4939 u96 96)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z6733,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2560,Z7591,Z2560,Z2560⟩,(R Z4182 u84 84),(R (R Z5132 u84 84) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17286 ok17286)
