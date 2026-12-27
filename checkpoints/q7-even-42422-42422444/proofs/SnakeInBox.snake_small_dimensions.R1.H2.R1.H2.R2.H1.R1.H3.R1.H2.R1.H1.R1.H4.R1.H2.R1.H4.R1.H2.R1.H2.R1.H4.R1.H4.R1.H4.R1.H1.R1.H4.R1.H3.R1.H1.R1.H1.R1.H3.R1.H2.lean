import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s30924 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117656804573208) (lf 155653) (lf 155653)) (node (lf 1908873) (lf 8633913996089433210934) (lf 1908873) (lf 1908873)) (node (lf 8634058124478226456714) (lf 1103483074513403936) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584211047) (lf 7674701299961603538964) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 981902375571374166) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363446580124630417428) (lf 1026926276613275712) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6107603027) (lf 1130525566220091472) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 747685503771656224) (lf 2056429) (lf 2056429))) (node (node (lf 1252030384833749010) (lf 1008918473160097816) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 105015911276699) (lf 1035945570093285462) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 765686708141637640) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 936849882932101176) (lf 3440925) (lf 3440925))) (node (node (lf 1297089473536073756) (lf 8633895976193365557292) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 97926681115941660810297348) (lf 1130484879725854732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 8560009903114404757516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424597))) (node (node (node (lf 1335435) (lf 954848891969896476) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 8634103147273783115830) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 137999849930790) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792662138960) (lf 7231844335302459260950) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10805715085) (lf 126453166309478) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930775) (lf 1008916275747618888) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531270608053633044) (lf 5903624711100845686792) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040481) (lf 999887084515278880) (lf 1040481) (lf 1040481))) (node (node (lf 31337759285257) (lf 1053962166686400536) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 119854821408858) (lf 12684992669) (lf 12684992669)) (node (lf 123160269373654) (lf 8560172030501967134728) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440941) (lf 7674755369545411149892) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 8634112148975479734316) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1103473178103300116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108013067185963174) (lf 936825693676290060) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 963864887586111532) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 8486421110491804434490) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 1130507972423172152) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 8781478923887937257494) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 837764092583575576) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 981896877006602316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134423) (lf 7010438362724686807048) (lf 14430134423) (lf 14430134423)) (node (lf 3416479) (lf 7010591501604692099110) (lf 3416479) (lf 3416479))) (node (node (lf 981886983751221386) (lf 8456699928) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356228129) (lf 125352782200932) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101206689) (lf 6124985642184786214924) (lf 15101206689) (lf 15101206689)) (lf 3440955)) (node (node (lf 125906229436579) (lf 864790092957876276) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 1130494776001740822) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 693635711173345300) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3285391))) (node (node (node (lf 1188989885655097348) (lf 954865384912748602) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3959857203) (lf 1053944575842664506) (lf 3959857203) (lf 3959857203)) (node (lf 12396716473473078755400) (lf 1103509464806129726) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8523800679) (lf 720660607472500762) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339626131) (lf 100063611633688) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511308769138242404376) (lf 1053958869091172436) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1794139) (lf 7453205256490795139080) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 8781478934883053535274) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 954848890963263516) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1130493675550572552) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 7674521151578461880332) (lf 57731139264581) (lf 57731139264581)) (lf 3342663)) (node (node (lf 1035927981061849222) (lf 1008905280631341108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 1130493676758532122) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234498250) (lf 7010501419716539875348) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 125353654517784) (lf 548899) (lf 548899)) (node (lf 3959791659) (lf 864791191529979958) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921925) (lf 1130514567882424352) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735147) (lf 936830091722801172) (lf 8523735147) (lf 8523735147))) (node (node (lf 6346382602072256233604) (lf 117656804851798) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 99517816152213) (lf 1053947873974894656) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916739) (lf 5460866824533992112136) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 828750297064472608) (lf 2007261) (lf 2007261))) (node (node (lf 100065692762246) (lf 1035944469373550616) (lf 100065692762246) (lf 100065692762246)) (node (lf 9224227824150619963546) (lf 117656200806486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 828737102924939272) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 7674755362948341383224) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454621) (lf 8633913990591875072044) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 1130493675819008012) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 7010528436916257636364) (lf 57731273252903) (lf 57731273252903)) (lf 3359063))) (node (node (node (lf 1597603) (lf 1035913685262712860) (lf 1597603) (lf 1597603)) (node (lf 164929764360204) (lf 1035927978309894198) (lf 164929764360204) (lf 164929764360204)) (node (lf 130306155323589) (lf 1130525563401519142) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 8191075027137100775446) (lf 811091) (lf 811091))) (node (node (lf 1187977) (lf 9329115248) (lf 1187977) (lf 1187977)) (node (lf 93696104703966975552176150) (lf 1026930674659786824) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 7231790284410349322248) (lf 117112149942421) (lf 117112149942421)) (node (lf 991297) (lf 6789149506826970382372) (lf 991297) (lf 991297))) (node (node (lf 50031738724379) (lf 123153758814232) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 1026943868396666976) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1044909887320539144) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 8560289157077627813956) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 1053936879261270060) (lf 15235113123) (lf 15235113123)) (node (lf 47833655337027) (lf 1103486372243030036) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129454243941) (lf 5682272796012252938260) (lf 62129454243941) (lf 62129454243941)) (lf 3424613))) (node (node (node (lf 13221568645) (lf 94567329103916) (lf 13221568645) (lf 13221568645)) (node (lf 516139) (lf 8043744288718243676218) (lf 516139) (lf 516139)) (node (lf 16040714443) (lf 1103492971728814136) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 7674728322658879438870) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 94566456066072) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 112158642733132) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 7674521149379438624776) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 7674674288259443916838) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 8486313007608072929308) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421857) (lf 126451891175526) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181492323) (lf 7231790286609372577804) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 15369412773) (lf 918833288083767348) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874249) (lf 1130504671606538262) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 8781343814799604269076) (lf 128108541542600) (lf 128108541542600)) (lf 3359091))) (node (node (node (lf 13490004101) (lf 102263910432826) (lf 13490004101) (lf 13490004101)) (node (lf 12550840499) (lf 900825486107148352) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556937) (lf 1103509465208782916) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798647) (lf 6789149501329412243482) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670533) (lf 981886979388424216) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 116556689244244) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 6789140484234552836104) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 936842186350706730) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682637) (lf 8486484144393913319452) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 1103483072902791176) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 6125012663782550487052) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260747)) (node (node (lf 1515687) (lf 1026919679140855860) (lf 1515687) (lf 1515687)) (node (lf 113813212455107) (lf 1103483074110750746) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224444022773874507946) (lf 7674593213570546450452) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 85770966892568)))) (node (node (node (node (lf 1204357) (lf 9060679704) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 918834387058524214) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104516) (lf 1103473179177041956) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407344877774) (lf 8191291198819703324692) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7527046286980775231620) (lf 1035951068658057312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915996881045) (lf 105561572966464) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 6789032397843495747592) (lf 14430134419) (lf 14430134419)) (node (lf 1810621) (lf 8781478929385495396384) (lf 1810621) (lf 1810621))) (node (node (lf 18143619768341) (lf 981902372551442456) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685107381) (lf 1008926170815397978) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 8560117987306438590472) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326241) (lf 8560226100085774745656) (lf 3326241) (lf 3326241))) (node (node (lf 1008911880453062800) (lf 918828890037256236) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 117111478853765) (lf 1130504670935449612) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777123) (lf 828739301948194828) (lf 131407277777123) (lf 131407277777123)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 85770967646236) (lf 1409359877) (lf 1409359877)) (node (lf 15906218155) (lf 100063612108854) (lf 15906218155) (lf 15906218155)) (node (lf 121509793800333) (lf 1130507971483648042) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 8191102048734865047574) (lf 2023669) (lf 2023669))) (node (node (lf 1712273) (lf 9329164408) (lf 1712273) (lf 1712273)) (node (lf 105015642841255) (lf 1035937873914544200) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 8191020976244990836744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 8560118002699601379364) (lf 3162371) (lf 3162371))) (node (node (lf 1270064576834265106) (lf 125352782102552) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11732696719620923932726) (lf 123153759010912) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6510223393) (lf 8560226073697495678984) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 1044949469739221062) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 8412535051706494795828) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229559387750471) (lf 1130531059751780372) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 62129454243913) (lf 675621312663830548) (lf 62129454243913) (lf 62129454243913)) (lf 3228009))) (node (node (node (lf 11074183301) (lf 963869285364187188) (lf 11074183301) (lf 11074183301)) (node (lf 909375) (lf 8265123232001670463546) (lf 909375) (lf 909375)) (node (lf 53331750395977) (lf 1103509464403476536) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 999881586957139990) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 98963563118616) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 1026937270790029396) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430150857) (lf 6789095448238279049224) (lf 14430150857) (lf 14430150857)) (node (lf 3293449) (lf 8191210143922015158310) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305586188) (lf 837755300114546716) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559225) (lf 128651317084266) (lf 12953559225) (lf 12953559225)) (node (lf 15369789603) (lf 8191020978444014092300) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 8412526040113556504708) (lf 954862084565925940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 1103492969447112726) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545429098538) (lf 7010483405318030360596) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506547))) (node (node (node (lf 1269899) (lf 109960223457352) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 954868682172563520) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322191048) (lf 134705073340486) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577650871) (lf 8781415875692177211418) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 102263037575192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 981902374027870294) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 8560027915313891016712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326231) (lf 8191210153817619808312) (lf 3326231) (lf 3326231))) (node (node (lf 8117288054694580748428) (lf 1035913684256079900) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55530236715075) (lf 137997836664840) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307766132933) (lf 693631313126834188) (lf 130307766132933) (lf 130307766132933)) (lf 3457357)) (node (node (lf 1515685) (lf 1035926878395613236) (lf 1515685) (lf 1515685)) (node (lf 129206375243971) (lf 1130514567479771162) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676941) (lf 7010591491709087449108) (lf 15906676941) (lf 15906676941)) (lf 98965106622488)))) (node (node (node (node (lf 1204359) (lf 810733703893778460) (lf 1204359) (lf 1204359)) (node (lf 1053936882281627786) (lf 963870383869182006) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082885) (lf 1130496976098770982) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211049) (lf 6272586621870053474326) (lf 7584211049) (lf 7584211049))) (node (node (lf 1695883) (lf 1035953267681312868) (lf 1695883) (lf 1695883)) (node (lf 9002857884217955877012) (lf 918844283602698312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 7674476113383164837896) (lf 1744981) (lf 1744981)) (node (lf 8523604031) (lf 7674728328156437577760) (lf 8523604031) (lf 8523604031))) (node (node (lf 31338296188951) (lf 117655261069336) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953559213) (lf 1035947769519194202) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 882780298453483528) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326245) (lf 909834881834991684) (lf 3326245) (lf 3326245))) (node (node (lf 2885984291) (lf 981879284820557868) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 1103464382010146836) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 8781478918390379118604) (lf 135805726941351) (lf 135805726941351)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 819749699509993516) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 864793391090106426) (lf 11611185293) (lf 11611185293)) (node (lf 8707800064226900869260) (lf 1130517867088445482) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 828744799506333718) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1035913683047514136) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 109959619412040) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856248672326) (lf 5903633718300100444168) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260675) (lf 936838887815823396) (lf 3260675) (lf 3260675))) (node (node (lf 837755303000948874) (lf 128650914381848) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12886466746) (lf 1035953267077333092) (lf 12886466746) (lf 12886466746)) (node (lf 123710025113761) (lf 5534689831825006821388) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227961) (lf 8781695128555888640080) (lf 3227961) (lf 3227961))) (node (node (lf 11611185315) (lf 8633913994989921583156) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 1103469879702585366) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 8559964871516177481748) (lf 66527500738633) (lf 66527500738633)) (lf 3441003))) (node (node (node (lf 1237127) (lf 1008906381149601846) (lf 1237127) (lf 1237127)) (node (lf 1581201) (lf 1035930176393625658) (lf 1581201) (lf 1581201)) (node (lf 1513262256791060552) (lf 138001460543550) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8523817079) (lf 8781695096670051434518) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 864791188308672536) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119897) (lf 1035944470044786772) (lf 66524279119897) (lf 66524279119897)) (node (lf 15034138836) (lf 6789122469836043321352) (lf 15034138836) (lf 15034138836)) (node (lf 3244301) (lf 1044926379994955814) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682651) (lf 918820093407363100) (lf 121506840682651) (lf 121506840682651)) (node (lf 869299194305118368) (lf 1130484879457419272) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15772442819) (lf 6272568601973985820684) (lf 15772442819) (lf 15772442819)) (lf 3211591)) (node (node (lf 12282290339) (lf 963869284357554228) (lf 12282290339) (lf 12282290339)) (node (lf 15638012041) (lf 1130525562327777302) (lf 15638012041) (lf 15638012041)) (node (lf 131407411962059) (lf 8191075026037589147668) (lf 131407411962059) (lf 131407411962059)) (lf 3408249))) (node (node (node (lf 42334217805837) (lf 1035940073541779532) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 981890280339488832) (lf 1482805) (lf 1482805)) (node (lf 1008921229322158224) (lf 1130517869235929162) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264484920) (lf 8560172040397571784730) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 954862087519248516) (lf 1008916274136809496) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414162721943142426) (lf 8486529212276024311894) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 7674593206973476683784) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 7674728341350577111096) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615890572) (lf 85770363600924) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042086981) (lf 1103509461182251016) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 6789122472035066576908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244369)) (node (node (lf 15637880997) (lf 98964100481076) (lf 15637880997) (lf 15637880997)) (node (lf 129207314800843) (lf 1130534358689366042) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 7674674278363839266836) (lf 1957999) (lf 1957999)) (lf 105562176487448))))) (node (node (node (node (node (lf 286725) (lf 119855827861528) (lf 286725) (lf 286725)) (node (lf 15637880969) (lf 837769593765707830) (lf 15637880969) (lf 15637880969)) (node (lf 8634058123378647646346) (lf 1130507970812559392) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523751535) (lf 8560145015501272629268) (lf 8523751535) (lf 8523751535))) (node (node (lf 112710479126669) (lf 1026938371845161046) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387137825643986964) (lf 8634112159970596012096) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107619411) (lf 1103509466014089296) (lf 6107619411) (lf 6107619411)) (node (lf 2056413) (lf 765699902281170976) (lf 2056413) (lf 2056413))) (node (node (lf 1252047977019793426) (lf 112157702848536) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 105015911211163) (lf 1035945570495938646) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 8560054936911655288840) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 999900278654812216) (lf 3473693) (lf 3473693))) (node (node (lf 1297089473536073752) (lf 819749697698054188) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 97926681115943859833552900) (lf 1103464381473275916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 6789140486433576091660) (lf 1892455) (lf 1892455)) (lf 3473749))) (node (node (node (lf 1597579) (lf 954848892238331932) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 1026920778115612726) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1130514568285077542) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 720658408449245206) (lf 974947) (lf 974947))) (node (node (lf 1187981) (lf 128652189565034) (lf 1187981) (lf 1187981)) (node (lf 31339772698647) (lf 8486529204579442917448) (lf 31339772698647) (lf 31339772698647)) (node (lf 186922681532436) (lf 6124985639985762959368) (lf 186922681532436) (lf 186922681532436)) (node (lf 1040449) (lf 1044923081460072480) (lf 1040449) (lf 1040449))) (node (node (lf 31338296188937) (lf 119854821228568) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564735) (lf 119855224062042) (lf 1564735) (lf 1564735)) (node (lf 123160269373646) (lf 8781532959386884407304) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457325) (lf 8560199085085080240196) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 1035922480349102124) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 1130496974890811412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365787996326) (lf 1044912086343794700) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 981879286095626284) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 8633995063081749282874) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1103489673193881656) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 8191210135125922136086) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1053936877918584856) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1053954471044661324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716439) (lf 7231799291609604079624) (lf 16577716439) (lf 16577716439)) (node (lf 3449251) (lf 7231952430489609371686) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 774704905331245084) (lf 1286173) (lf 1286173)) (node (lf 1441187619047669792) (lf 125352782266468) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1013431976714698912) (lf 6272559594774731063308) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473723)) (node (node (lf 12148121765) (lf 900818889037381684) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 1103475377260806166) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257893) (lf 7674539170375017906196) (lf 15638257893) (lf 15638257893)) (lf 3408241))) (node (node (node (lf 145140366778372) (lf 963872584167505978) (lf 145140366778372) (lf 145140366778372)) (node (lf 3557187619) (lf 102262635364410) (lf 3557187619) (lf 3557187619)) (node (lf 114912858317001) (lf 1130531062570352702) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800663) (lf 7674566195271317061658) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108525670547) (lf 100064014286872) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511308769138242387992) (lf 1053958869493825620) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 52232909840411) (lf 7674566185375712411656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 8781505956480817807402) (lf 3227925) (lf 3227925))) (node (node (lf 103914654638229) (lf 954848891365916700) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624713411) (lf 1103473177297993736) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 8559964867118130970636) (lf 57731139018789) (lf 57731139018789)) (lf 3162443)) (node (node (lf 1368229) (lf 1008905281033994292) (lf 1368229) (lf 1368229)) (node (lf 1486237360156401730) (lf 1130494776270176282) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 9224444023324234498218) (lf 8191093040436098662420) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3219847)))) (node (node (node (node (lf 1161964990027153412) (lf 126452897726488) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7181017131) (lf 864791192066850870) (lf 7181017131) (lf 7181017131)) (node (lf 44535388921869) (lf 1130525562998865952) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584177088541573222) (lf 999880487445512212) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7526974222789667537028) (lf 117657073287254) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916265447589) (lf 1053947874377547840) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 5534653800828964536328) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 7674674284960909033504) (lf 2007229) (lf 2007229))) (node (node (lf 117657878806662) (lf 116555749425176) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224218816401005428890) (lf 117656200872022) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 7453313342881852227592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 8560199078488010473528) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454609) (lf 8633941012189639344172) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 1130494775330652172) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 7231889365801174908940) (lf 56631493189671) (lf 56631493189671)) (lf 3408215))) (node (node (node (lf 7158066364012550996100) (lf 1035913685531148316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 1053942375879884854) (lf 11611234469) (lf 11611234469)) (node (lf 114912724033677) (lf 1103509463195516966) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 8560009908611962896406) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 9060728944) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 8634112164368642523208) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804037) (lf 666607516339306504) (lf 14832804037) (lf 14832804037)) (node (lf 925793) (lf 765702101304426532) (lf 925793) (lf 925793))) (node (node (lf 50031738707987) (lf 1035953265466703896) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341815) (lf 1026943868799320160) (lf 4228341815) (lf 4228341815)) (node (lf 6510338129) (lf 7674755336560062316552) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 8781695121958818873412) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 94566053969964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1130507970007253012) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 5903633724897170210836) (lf 66527500755045) (lf 66527500755045)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 837768496066019380) (lf 10000375941) (lf 10000375941)) (node (lf 909355) (lf 8265105217603160948794) (lf 909355) (lf 909355)) (node (lf 16040845519) (lf 1130514569493037112) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 8191237156723686408214) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 900818886352863256) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 963886876543598676) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068439) (lf 8191029983444245594120) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 8191183122324250886182) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 810733702350274588) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575609) (lf 126452293828710) (lf 12953575609) (lf 12953575609)) (node (lf 15504023779) (lf 666609715362562060) (lf 15504023779) (lf 15504023779)) (lf 3522881)) (node (node (lf 15369281669) (lf 918833288486420532) (lf 15369281669) (lf 15369281669)) (node (lf 14027399365) (lf 1130507970141470742) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 6051252713483388846100) (lf 1925227) (lf 1925227)) (lf 3391859))) (node (node (node (lf 13490069641) (lf 102263910498362) (lf 13490069641) (lf 13490069641)) (node (lf 12148170915) (lf 900825486644019264) (lf 12148170915) (lf 12148170915)) (node (lf 114912724066449) (lf 138002265882694) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986667575) (lf 6789167515727921758234) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136348821) (lf 1008908577555300376) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 8265123247394833252438) (lf 12953526453) (lf 12953526453)) (node (lf 122610245001371) (lf 7231862342004387381256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 1044928579018211370) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 1026906484464451612) (lf 103914386137229) (lf 103914386137229)) (node (lf 1017928978064244931) (lf 1130504670667014152) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603338648727093284) (lf 6272586616372495335436) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342667)) (node (node (lf 1368201) (lf 1026919679543509044) (lf 1368201) (lf 1368201)) (node (lf 120410416455883) (lf 1130504671874973722) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726117) (lf 8560036929110215540756) (lf 15906726117) (lf 15906726117)) (lf 85771235328024)))) (node (node (node (node (lf 1335429) (lf 9329115160) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 918834387595395126) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104460) (lf 1103483074781839396) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040935630) (lf 8560226080294565445652) (lf 16040935630) (lf 16040935630))) (node (node (lf 1187979) (lf 123154362925152) (lf 1187979) (lf 1187979)) (node (lf 9002857885867424759972) (lf 7896125307828606435400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569923) (lf 7231754255613330292744) (lf 14698569923) (lf 14698569923)) (node (lf 1126034063100707004) (lf 855771894828744736) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 13745439023113) (lf 1008923970718318616) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 1008926171754922074) (lf 12685107373) (lf 12685107373)) (node (lf 1576312652513886294) (lf 8781478916191355863048) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3195173) (lf 8781587028970692018232) (lf 3195173) (lf 3195173))) (node (node (lf 123158188531856) (lf 954857687056285740) (lf 123158188531856) (lf 123158188531856)) (node (lf 125907571875973) (lf 1130507969470382092) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726957799) (lf 7453313345080875483148) (lf 135805726957799) (lf 135805726957799)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 85771236081692) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 100064014762038) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 1130511270018580522) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 6789167513528898502678) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 900805692213133336) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 1053952271484534856) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 8559955857719852957704) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 8781478931584518651940) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 126451354222616) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 8634112179761805312100) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321437) (lf 8781587002582412951560) (lf 15101321437) (lf 15101321437)) (node (lf 3359031) (lf 1044957166320730182) (lf 3359031) (lf 3359031))) (node (node (lf 10773132750418740527108) (lf 8633895980591412068404) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468229559387742274) (lf 1130534358286712852) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 66527500755017) (lf 7453160227091591118868) (lf 66527500755017) (lf 66527500755017)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 1035926879402246196) (lf 13221666949) (lf 13221666949)) (node (lf 1581229) (lf 981886981804605498) (lf 1581229) (lf 1581229)) (node (lf 62127843418185) (lf 1130531062167699512) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007253) (lf 1044917583901933590) (lf 2007253) (lf 2007253))) (node (node (lf 29139004497941) (lf 98964099989528) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 1026937271326900308) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101255881) (lf 693629114103578632) (lf 15101255881) (lf 15101255881)) (node (lf 3326217) (lf 882796791127900198) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397525) (lf 900805694897848348) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171361) (lf 128651317149802) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772475619) (lf 8559955859918876213260) (lf 15772475619) (lf 15772475619)) (lf 3227973)) (node (node (lf 1368103) (lf 954862085102796852) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1130514567211335702) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630361895557480490) (lf 7231844334202947633172) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539315))) (node (node (node (lf 1400971) (lf 109960491892808) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 954868682575216704) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 138003608223814) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 135805122822326) (lf 7231952423892539605018) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 954862087519248530) (lf 105560632983576) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414164371814629418) (lf 981902374564741206) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224362949183415074970) (lf 6789149491433807593480) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 8560145035292481929272) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615939732) (lf 1053928082228723740) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 1130514566271811592) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 7674539165976971395084) (lf 130307766132901) (lf 130307766132901)) (lf 3490125)) (node (node (lf 1351817) (lf 1053941276368257076) (lf 1351817) (lf 1351817)) (node (lf 129207314784459) (lf 1130517866014703642) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676909) (lf 7231952420594004721684) (lf 15906676909) (lf 15906676909)) (lf 98965375057944)))) (node (node (node (node (lf 1335431) (lf 810733704162213916) (lf 1335431) (lf 1335431)) (node (lf 1053944578930204810) (lf 963870384271835190) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 130306155323595) (lf 1103483074916057126) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856913489) (lf 6789095455934860443670) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695879) (lf 125353654681700) (lf 1695879) (lf 1695879)) (node (lf 9002857885867424645268) (lf 954873080219074632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 8559919828922833928200) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438225983) (lf 8191237162221244547104) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 31337759301641) (lf 117655797940248) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 1053962167089184858) (lf 12953559197) (lf 12953559197)) (node (lf 123710025162959) (lf 7453367386077380771848) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 936856480001867844) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 1008900882584829996) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1130485979774369812) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787996386) (lf 7231979437793722482700) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3162463))) (node (node (node (lf 4630618117) (lf 954857688062918700) (lf 4630618117) (lf 4630618117)) (node (lf 15906218149) (lf 7527172404258653405242) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898132620) (lf 1130525563669954602) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 7674674279463350894614) (lf 2056439) (lf 2056439))) (node (node (lf 82814444134824463330082835) (lf 85769423388696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 109959619477576) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672278) (lf 6124994647185017716744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 999889283538534436) (lf 3293443) (lf 3293443))) (node (node (lf 981870491076804746) (lf 128651317035032) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12886466742) (lf 1053967664647323748) (lf 12886466742) (lf 12886466742)) (node (lf 15101305041) (lf 5682263784414951669772) (lf 15101305041) (lf 15101305041)) (lf 3277113)) (node (node (lf 12148056227) (lf 837768494254080052) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 1130491477466808342) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 6051225691885624573972) (lf 66528037642313) (lf 66528037642313)) (lf 3457387))) (node (node (node (lf 1368199) (lf 1035927978913873974) (lf 1368199) (lf 1368199)) (node (lf 12886311056) (lf 1035930177333149754) (lf 12886311056) (lf 12886311056)) (node (lf 1513271052884082760) (lf 1130514569895690302) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8121147495) (lf 6051252716781923729434) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 1026920777309929496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 1035944470581657684) (lf 66524816023577) (lf 66524816023577)) (node (lf 14363033800) (lf 7010483398720960593928) (lf 14363033800) (lf 14363033800)) (node (lf 3260685) (lf 828755794622611498) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 8412670146501176623132) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1103464381204840456) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 6789077436038792790028) (lf 15772442787) (lf 15772442787)) (lf 3227975)) (node (node (lf 15503515811) (lf 981883682330198068) (lf 15503515811) (lf 15503515811)) (node (lf 1044949476249731208) (lf 1103509462121775126) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411962027) (lf 8560009907512451268628) (lf 131407411962027) (lf 131407411962027)) (lf 3449251))) (node (node (node (lf 1206988891270258692) (lf 112159515148364) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 31339638579237) (lf 1008911877164236864) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229187940496) (lf 1130525565817438282) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056427) (lf 1044919782925189146) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 109958679560216) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 1026938370301657174) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853149) (lf 8560036922513145774088) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 8191237175415384080440) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 85770363666460) (lf 1318945) (lf 1318945)) (node (lf 46734412128261) (lf 1130531058946473992) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041039229092) (lf 7010483400919983849484) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342673)) (node (node (lf 15637717129) (lf 98964503134260) (lf 15637717129) (lf 15637717129)) (node (lf 129207314768067) (lf 1103473178908606496) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 8191183112428646236180) (lf 62129856929895) (lf 62129856929895)) (lf 112159246352408))))) (node (node (node (node (node (lf 548869) (lf 123154362794008) (lf 548869) (lf 548869)) (node (lf 1044936279761125512) (lf 837769594302578742) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8634058124478159274122) (lf 134700912394272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 882786895523250196) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112710479093893) (lf 1035945571099918422) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387139475112755220) (lf 1035933474928508992) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430150867) (lf 1130534363252768862) (lf 14430150867) (lf 14430150867)) (node (lf 2056381) (lf 7010591498306157215776) (lf 2056381) (lf 2056381))) (node (node (lf 1252047979033059346) (lf 112158239719448) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9224227824150620029098) (lf 1053959968602800214) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832803997) (lf 7010591485112017682440) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 1044936275599605816) (lf 3490077) (lf 3490077))) (node (node (lf 106113677893777) (lf 819749698234925100) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713432342723) (lf 1130488178260787212) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616135) (lf 6789149493632830849036) (lf 61029942616135) (lf 61029942616135)) (lf 3490133))) (node (node (node (lf 1335443) (lf 963856091224653852) (lf 1335443) (lf 1335443)) (node (lf 1351104630041640972) (lf 1026920778652483638) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871693) (lf 1103496269055787046) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 7453205264187376533526) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 128652189614186) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 1026930673720262728) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916741) (lf 6789068426640514777096) (lf 14295916741) (lf 14295916741)) (node (lf 991345) (lf 8560226086891635212320) (lf 991345) (lf 991345))) (node (node (lf 10330428896601853558792) (lf 119855223881752) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356244535) (lf 119855224127578) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340878) (lf 936823494653034504) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506477) (lf 8191291225207982391364) (lf 3506477) (lf 3506477))) (node (node (lf 11476983971) (lf 1053936878321745964) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 1103483073708097556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 1071933684510670860) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375461))) (node (node (node (lf 10000343173) (lf 1008900883859898412) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 918836587021303866) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 134702523007032) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 882787995034877974) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 94565516541976) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 112158240014412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038103) (lf 675614715594063880) (lf 14967038103) (lf 14967038103)) (node (lf 3482023) (lf 828753595599355942) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 7379508363183486566428) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421881) (lf 1053968764695822438) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 6789068428839538032652) (lf 6913040483) (lf 6913040483)) (lf 3506491)) (node (node (lf 15369347237) (lf 900818889574252596) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 1130496975025029142) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 8191048004439824875540) (lf 15638257865) (lf 15638257865)) (lf 3457393))) (node (node (node (lf 1188989885655097348) (lf 981886982677020730) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3959873587) (lf 102263038017594) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 1130534361105285182) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 8560027925209495666714) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 864793387331960856) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 116556286525524) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275530) (lf 8191075019440519381000) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277077) (lf 7674728333653995716650) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682645) (lf 963856089681149980) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 1130494775062216712) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 5903651734897633214476) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3195211)) (node (node (lf 12416508069) (lf 8486529193584326639668) (lf 12416508069) (lf 12416508069)) (node (lf 1486246156249423938) (lf 1103475377529241626) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 9224444023324234301610) (lf 6789149498030877360148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 128652189450264) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 7527172402059630149686) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1103509462792863776) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 1044916484390305812) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7527046280383705464964) (lf 1053962168901124186) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916265447573) (lf 105561170247744) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 5682227753418909384712) (lf 14698602707) (lf 14698602707)) (node (lf 1941725) (lf 8191183119025716002848) (lf 1941725) (lf 1941725))) (node (node (lf 963870385950048390) (lf 116556286296088) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 8486511200076538052698) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 7674674271766769500168) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 8781560007372927746104) (lf 3244321) (lf 3244321))) (node (node (lf 105563922071696) (lf 900814491527741484) (lf 105563922071696) (lf 105563922071696)) (node (lf 125907840344261) (lf 1130496974353940492) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 7674611223571009454092) (lf 61029808136231) (lf 61029808136231)) (lf 3424599))) (node (node (node (lf 1089541) (lf 85770967580700) (lf 1089541) (lf 1089541)) (node (lf 12684992683) (lf 1053942376416755766) (lf 12684992683) (lf 12684992683)) (node (lf 121510062301325) (lf 1130534359494672422) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 6789140491931134230550) (lf 679987) (lf 679987))) (node (node (lf 1319057) (lf 9329164400) (lf 1319057) (lf 1319057)) (node (lf 105015777091735) (lf 1035937872975020104) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803989) (lf 7453151213295266594824) (lf 14832803989) (lf 14832803989)) (node (lf 925761) (lf 828752496087728164) (lf 925761) (lf 925761))) (node (node (lf 1270046982634954770) (lf 125351842578456) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 69823216705591) (lf 123153356292192) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 8560199052099731406856) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 1044946171204288582) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 94566456623148) (lf 1351717) (lf 1351717)) (node (lf 1468220762355195970) (lf 1103489670777962516) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 57731273498697) (lf 6272568606372032331796) (lf 57731273498697) (lf 57731273498697)) (lf 3506533))) (node (node (node (lf 11074117765) (lf 954862086109429812) (lf 11074117765) (lf 11074117765)) (node (lf 516135) (lf 8634040099078023069754) (lf 516135) (lf 516135)) (node (lf 1071978771065200842) (lf 1103496270263746616) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1728691) (lf 8560172038198548529174) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1026919677798285336) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 981901275053113428) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951382) (lf 8559964864919107715080) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 8560118003799113007142) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635348) (lf 810733702887145500) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691389089) (lf 126452293894246) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 7453151215494289850380) (lf 15772459235) (lf 15772459235)) (lf 3547567)) (node (node (lf 125905692565637) (lf 8412670159695316156468) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 1103489670912180246) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 6272613642368306118676) (lf 61030076604459) (lf 61030076604459)) (lf 3424627))) (node (node (node (lf 900799099506311300) (lf 900825487650652224) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170899) (lf 918839885153534016) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 134704133701702) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 7010528444612839030810) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283269) (lf 102262098051096) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532897460) (lf 8486484176279750525014) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675210) (lf 738665110377365512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 1071950177185087530) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 1026906485403975708) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1130507969201946632) (lf 1613893) (lf 1613893)) (node (lf 128108474425541) (lf 6789095450437302304780) (lf 128108474425541) (lf 128108474425541)) (lf 3375437)) (node (node (lf 1908903) (lf 8634112153373526245428) (lf 1908903) (lf 1908903)) (node (lf 129206509478091) (lf 1130507970409906202) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 6789167512429386874900) (lf 15906726093) (lf 15906726093)) (lf 94567060045848)))) (node (node (node (node (lf 1597573) (lf 9060728856) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 954863184614424630) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 134701180829732) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040902862) (lf 8560289130689348747284) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187975) (lf 123154362990688) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759956) (lf 8043699260418551283784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569875) (lf 630578719320277000) (lf 14698569875) (lf 14698569875)) (node (lf 8523735135) (lf 882793492593016864) (lf 8523735135) (lf 8523735135))) (node (node (lf 31337759301653) (lf 1026938369496236056) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107357) (lf 8634112174264247173210) (lf 12685107357) (lf 12685107357)) (node (lf 1576329145255452762) (lf 855758700689211400) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3260709) (lf 8560289150480558047288) (lf 3260709) (lf 3260709))) (node (node (lf 1335331) (lf 963864886311043116) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1103509461450686476) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 7674674273965792755724) (lf 131407277777063) (lf 131407277777063)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 85771236130844) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 100064014827574) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 138000118366250) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007267) (lf 7010591492808599076886) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 981870486713761816) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 1053952272424058952) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 8781316786604770230280) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 882795691616272420) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 126451891093528) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935583414) (lf 1035953266137808996) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101321425) (lf 8560289124092278980616) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 1071984262045827142) (lf 3408183) (lf 3408183))) (node (node (lf 10773348923200854310916) (lf 819754095744565300) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 1103466581167652886) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 7674521155976508391444) (lf 66528037642341) (lf 66528037642341)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 98965375615028) (lf 13221798021) (lf 13221798021)) (node (lf 1417361) (lf 8634103149472806371386) (lf 1417361) (lf 1417361)) (node (lf 62128917192781) (lf 1103512762938409016) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 7674755344256643710998) (lf 2007221) (lf 2007221))) (node (node (lf 46731190542357) (lf 98964502642712) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 1026937271729553492) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101239497) (lf 8559982879317617229832) (lf 15101239497) (lf 15101239497)) (node (lf 3178765) (lf 7674728331454972461094) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 900805695837372444) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559201) (lf 8456700016) (lf 12953559201) (lf 12953559201)) (node (lf 15504007363) (lf 8781316788803793485836) (lf 15504007363) (lf 15504007363)) (lf 3342661)) (node (node (lf 3691307043) (lf 954862085505450036) (lf 3691307043) (lf 3691307043)) (node (lf 15638077641) (lf 1103496267982045206) (lf 15638077641) (lf 15638077641)) (node (lf 131407546245323) (lf 720657308937617428) (lf 131407546245323) (lf 131407546245323)) (lf 3252619))) (node (node (node (lf 1663115) (lf 963882479503720524) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 8486466149786613104704) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 134705744511046) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147497) (lf 828746998529589274) (lf 8121147497) (lf 8121147497))) (node (node (lf 954862087049461892) (lf 105561572507672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629402) (lf 981902374967394390) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305051) (lf 7231871349203642138632) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 882806686732550200) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615939724) (lf 1053928083168247836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55530505183301) (lf 1130517864806744072) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 6051252709085342334988) (lf 128108474179749) (lf 128108474179749)) (lf 3178833)) (node (node (lf 1908901) (lf 1053941276905127988) (lf 1908901) (lf 1908901)) (node (lf 120410416439491) (lf 1130525562596212762) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 828743699994705940) (lf 15906480301) (lf 15906480301)) (lf 100064618266648)))) (node (node (node (node (lf 1597575) (lf 819740903148535836) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 981884782378696758) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 1130504672680280102) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211025) (lf 6789122477532624715798) (lf 7584211025) (lf 7584211025))) (node (node (lf 113259362467974) (lf 126452897808486) (lf 113259362467974) (lf 113259362467974)) (node (lf 1499191) (lf 963880278936961096) (lf 1499191) (lf 1499191)) (node (lf 186922681647172) (lf 5534689829625983565832) (lf 186922681647172) (lf 186922681647172)) (node (lf 1040505) (lf 8560172043696106668064) (lf 1040505) (lf 1040505))) (node (node (lf 18143619751945) (lf 117656200593432) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058221) (lf 1053962167626055770) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099727) (lf 7674728314962298044424) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309863) (lf 999906875724578884) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 8634103141776224976940) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 1103469879568367636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266394278) (lf 7674728317161321299980) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244383))) (node (node (node (lf 2483200005) (lf 954857688331354156) (lf 2483200005) (lf 2483200005)) (node (lf 12684992653) (lf 900822188109135930) (lf 12684992653) (lf 12684992653)) (node (lf 8707854107422429315212) (lf 1130534359763107882) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 8191183113528157863958) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 85769960259608) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 954875279242330188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419007622332438) (lf 6272568599774962565128) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 1044925280483328036) (lf 3318163) (lf 3318163))) (node (node (lf 981886983818403978) (lf 8053981208) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819316918) (lf 1053967665586847844) (lf 12819316918) (lf 12819316918)) (node (lf 15101304993) (lf 5903624713299868942348) (lf 15101304993) (lf 15101304993)) (lf 3359035)) (node (node (lf 15369281699) (lf 8633941016587685855284) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874311) (lf 1103472078725873686) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 6272586620770541846548) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162479))) (node (node (node (lf 1122313) (lf 100064618807350) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1053944574903140410) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756684) (lf 1130517868430622782) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 8121147479) (lf 6272613645666841002010) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 1053942375476805656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11511056563710617616408) (lf 1035944470984310868) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15034138824) (lf 7231844327605877866504) (lf 15034138824) (lf 15034138824)) (node (lf 3326221) (lf 7674674290458467172394) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 8486457122796149047324) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 1130485978969063432) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 7231799293808627335180) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260743)) (node (node (lf 15503646887) (lf 981883682867068980) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1130534358420930582) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 6272631656766815633428) (lf 131407411765419) (lf 131407411765419)) (lf 3473785))) (node (node (node (lf 1207006483456303108) (lf 1035944471588290644) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1387139475112869924) (lf 1008911878103760960) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1728595) (lf 1103509465611436106) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 738678304516898848) (lf 2056411) (lf 2056411))) (node (node (lf 47832447000599) (lf 109959619084312) (lf 47832447000599) (lf 47832447000599)) (node (lf 105016045559963) (lf 8634112172065223917654) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 6789167505832317108232) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 8560172056890246201400) (lf 3326235) (lf 3326235))) (node (node (lf 1297071879269613592) (lf 810742498443296812) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 97926090784102505085681668) (lf 1130534357481406472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 720652910891106316) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375445)) (node (node (lf 1515657) (lf 98964503199796) (lf 1515657) (lf 1515657)) (node (lf 8043708269824413548682) (lf 1130494776672829472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574827) (lf 8560117993903508357140) (lf 69826572574827) (lf 69826572574827)) (lf 116557292929048))))) (node (node (node (node (node (lf 548883) (lf 125353386082328) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 8633941017687197483062) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 137999447277600) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 8191237155624174780436) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552966797) (lf 117656804786262) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916265447603) (lf 1053947873438023744) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698586323) (lf 1103512766159634536) (lf 14698586323) (lf 14698586323)) (node (lf 2007277) (lf 7231952427191074488352) (lf 2007277) (lf 2007277))) (node (node (lf 118209782145171) (lf 1026937269984591896) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150620029082) (lf 117655798153302) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832738461) (lf 7231952413996934955016) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 1071957873766481976) (lf 3522845) (lf 3522845))) (node (node (lf 123705863938193) (lf 819749698637578284) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571876035) (lf 1130491476795719692) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 6789167508031340363788) (lf 61029942616103) (lf 61029942616103)) (lf 3539285))) (node (node (node (lf 1597587) (lf 1008892087498440732) (lf 1597587) (lf 1597587)) (node (lf 164929764409380) (lf 1035927977370370102) (lf 164929764409380) (lf 164929764409380)) (node (lf 121510062301381) (lf 1130517866820010022) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 7674566193072293806102) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 9060679792) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 1026930674257133640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916693) (lf 7010429355525432049672) (lf 14295916693) (lf 14295916693)) (node (lf 991329) (lf 8781695102167609573408) (lf 991329) (lf 991329))) (node (node (lf 1269787) (lf 123152819290136) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 1026943867859796064) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610177982670) (lf 999873890375745544) (lf 122610177982670) (lf 122610177982670)) (node (lf 3375413) (lf 8560226106682844512324) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 1053936878858616876) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 1130504671472320532) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908841) (lf 8781695091172493295628) (lf 1908841) (lf 1908841)) (lf 3391845))) (node (node (node (lf 11074084997) (lf 1026915282100977708) (lf 11074084997) (lf 11074084997)) (node (lf 352295) (lf 954865383637680186) (lf 352295) (lf 352295)) (node (lf 14966972619) (lf 138001057890360) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 7453367393773962166294) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 94566053412888) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 112158642667596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650839) (lf 7453160220494521352200) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 7453313359374526644262) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 8412526031313100505116) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575613) (lf 1053968765098475622) (lf 12953575613) (lf 12953575613)) (node (lf 7181475939) (lf 7010429357724455305228) (lf 7181475939) (lf 7181475939)) (lf 3162431)) (node (node (lf 12148056197) (lf 918833287546896436) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 1103483073842315286) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 8559982885914686996500) (lf 15638241481) (lf 15638241481)) (lf 3482023))) (node (node (node (lf 145140366901257) (lf 1008908580441292858) (lf 145140366901257) (lf 145140366901257)) (node (lf 12282405043) (lf 102263038083130) (lf 12282405043) (lf 12282405043)) (node (lf 123709085573321) (lf 134703328313412) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798679) (lf 6272640667264605274138) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626117) (lf 918836583665713176) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 116556689178708) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 8560009900915381501960) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 8560172049193664806954) (lf 3162391) (lf 3162391))) (node (node (lf 103914654638221) (lf 963856090218020892) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235326147) (lf 1130496974085505032) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339044) (lf 6051225687487578062860) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3244363)) (node (node (lf 15637733541) (lf 1026919678603984948) (lf 15637733541) (lf 15637733541)) (node (lf 1486246157188948034) (lf 1130496975293464602) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 9224435015574619766954) (lf 747678906701889556) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 9060614168) (lf 1138821) (lf 1138821)) (node (lf 7181131819) (lf 900819989085880374) (lf 7181131819) (lf 7181131819)) (node (lf 44535388872717) (lf 1130534359092019232) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040935654) (lf 8191264177221939052564) (lf 16040935654) (lf 16040935654))) (node (node (lf 7527046286980976582794) (lf 119856096542810) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973625493) (lf 105561572900928) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 5903588682303826657288) (lf 14430134467) (lf 14430134467)) (node (lf 1941693) (lf 8560118000500578123808) (lf 1941693) (lf 1941693))) (node (node (lf 117659959222406) (lf 116556688949272) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953559227) (lf 8634085152666482901082) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701911) (lf 8191183105831576469512) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 8191291218610912624696) (lf 3277089) (lf 3277089))) (node (node (lf 123156108116112) (lf 8265060173910305767468) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377215173) (lf 1103483073171226636) (lf 125908377215173) (lf 125908377215173)) (node (lf 65427854647335) (lf 7231952416195958210572) (lf 65427854647335) (lf 65427854647335)) (lf 3490135))) (node (node (node (lf 872488965) (lf 85771236016156) (lf 872488965) (lf 872488965)) (node (lf 11611234445) (lf 1053942376819408950) (lf 11611234445) (lf 11611234445)) (node (lf 130306155323533) (lf 1130504672948715562) (lf 130306155323533) (lf 130306155323533)) (node (lf 1666396739890462770) (lf 6789149499130388987926) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14027071633) (lf 9060728952) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 1035937873511891016) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 7674512142180183867400) (lf 14295802005) (lf 14295802005)) (node (lf 794689) (lf 7674674287159932289060) (lf 794689) (lf 794689))) (node (node (lf 1270064574820999186) (lf 125352379449368) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 8523341883) (lf 123153758945376) (lf 8523341883) (lf 8523341883)) (node (lf 6510338081) (lf 8191291192222633558024) (lf 6510338081) (lf 6510338081)) (node (lf 3506485) (lf 999913472794427462) (lf 3506485) (lf 3506485))) (node (node (lf 55528894275619) (lf 94566456688684) (lf 55528894275619) (lf 55528894275619)) (node (lf 1468229558448218178) (lf 1103509461987557396) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 66528037642343) (lf 6789077440436839301140) (lf 66528037642343) (lf 66528037642343)) (lf 3539301))) (node (node (node (lf 13221601413) (lf 954862086377865268) (lf 13221601413) (lf 13221601413)) (node (lf 909351) (lf 963872583295090746) (lf 909351) (lf 909351)) (node (lf 1712209) (lf 1103503966845255736) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 936831191234428950) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 1035926877187244056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 8486529211176512684116) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101255893) (lf 5903651732698609958920) (lf 15101255893) (lf 15101255893)) (node (lf 3260681) (lf 8781478932684030279718) (lf 3260681) (lf 3260681))) (node (node (lf 1279038238836817932) (lf 810733703289798684) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575585) (lf 128650914431082) (lf 12953575585) (lf 12953575585)) (node (lf 15369789635) (lf 7674512144379207122956) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 125906229436549) (lf 8486457135990288580660) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012101) (lf 137998776188950) (lf 15638012101) (lf 15638012101)) (node (lf 1630363545429098570) (lf 6789122476433113088020) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473779))) (node (node (node (lf 1155211) (lf 109960491827272) (lf 1155211) (lf 1155211)) (node (lf 12550856883) (lf 918839885556187200) (lf 12550856883) (lf 12550856883)) (node (lf 123709085524113) (lf 138002668585030) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 8560054946807259938842) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 102262634922008) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 8634058128869695373398) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 7674584199774221926408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293463) (lf 855785088968278072) (lf 3293463) (lf 3293463))) (node (node (lf 6936696433977169445004) (lf 8634112140179386712092) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 42336097181763) (lf 134699301781512) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108474425509) (lf 7010456379322219577356) (lf 128108474425509) (lf 128108474425509)) (lf 3440973)) (node (node (lf 15637880999) (lf 1035926877858742324) (lf 15637880999) (lf 15637880999)) (node (lf 120410282221763) (lf 137999044624410) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726061) (lf 765693305211404308) (lf 15906726061) (lf 15906726061)) (lf 94567328481304)))) (node (node (node (node (lf 1138823) (lf 774704907143184412) (lf 1138823) (lf 1138823)) (node (lf 837764100167843978) (lf 8412679167994082541622) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495239061920055308) (lf 1103509463061299236) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407344877774) (lf 8781695095570539806740) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1695889) (lf 123154631426144) (lf 1695889) (lf 1695889)) (node (lf 9002839869819446395028) (lf 918844283200045128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8043744303020015894674) (lf 7453115184498247565320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523735103) (lf 7453367399271520305184) (lf 8523735103) (lf 8523735103))) (node (node (lf 18143619768329) (lf 1053959967663112216) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559221) (lf 1035947768579670106) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195735) (lf 7674701293364533772296) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309861) (lf 8781695115361749106744) (lf 3309861) (lf 3309861))) (node (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1130534357749841932) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 8560117989505461846028) (lf 131407143526567) (lf 131407143526567)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 810742500255236140) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 8633941019886220738618) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 1130514568553513002) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007251) (lf 7231952421693516349462) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1026906483658555416) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 109959216758856) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 5682272789415183171592) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 7674728330355460833316) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 128650377510936) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583414) (lf 1035953266674679908) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101321377) (lf 8781695088973470040072) (lf 15101321377) (lf 15101321377)) (node (lf 3178809) (lf 8560289163674697580624) (lf 3178809) (lf 3178809))) (node (node (lf 10773348927598900822020) (lf 819754096281436212) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 1130488178931875862) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 8191029990041315360788) (lf 62129454227529) (lf 62129454227529)) (lf 3391851))) (node (node (node (lf 1122439) (lf 837769595577647158) (lf 1122439) (lf 1122439)) (node (lf 12953428113) (lf 8634112156672061128762) (lf 12953428113) (lf 12953428113)) (node (lf 62128917192777) (lf 1130534360702631992) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 8560226081394077073430) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 837769590141796376) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 8634112170965712289876) (lf 66524816023605) (lf 66524816023605)) (node (lf 123159665344712) (lf 6125039683181291503624) (lf 123159665344712) (lf 123159665344712)) (node (lf 3195149) (lf 936839987327451174) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638235) (lf 8486421093999130017820) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526433) (lf 1103463281693196296) (lf 12953526433) (lf 12953526433)) (node (lf 15504007331) (lf 5682272791614206427148) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 1324114369164140578) (lf 963869283820683316) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14027399305) (lf 1130517865746268182) (lf 14027399305) (lf 14027399305)) (node (lf 130307900137643) (lf 7674566191972782178324) (lf 130307900137643) (lf 130307900137643)) (lf 3375481))) (node (node (node (lf 1155085) (lf 1008918475777507404) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 981890279936835648) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 138004682096710) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121032761) (lf 7674674281662374150170) (lf 8121032761) (lf 8121032761))) (node (node (lf 7822230220957683957892) (lf 918844280247222296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814563866) (lf 8486511197877514797142) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853205) (lf 747672309632122888) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 7453367412465659838520) (lf 3195163) (lf 3195163))) (node (node (lf 8117414155484147122316) (lf 85769960947740) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042054213) (lf 1130525561388253192) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 6272613637970259607564) (lf 130307497435301) (lf 130307497435301)) (lf 3211601)) (node (node (lf 12416491657) (lf 1053941277307781172) (lf 12416491657) (lf 12416491657)) (node (lf 129206509461699) (lf 1130531060154433562) (lf 129206509461699) (lf 129206509461699)) (node (lf 1067481769849749676) (lf 7453313349478921994260) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 102263909990424)))) (node (node (node (node (lf 1204363) (lf 837755301926486044) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 8486529194683838267446) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849541) (lf 1130507971215212582) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584161873) (lf 7010483406417541988374) (lf 7584161873) (lf 7584161873))) (node (node (lf 9731940489) (lf 126452897874022) (lf 9731940489) (lf 9731940489)) (node (lf 34638441930791) (lf 981894677983346760) (lf 34638441930791) (lf 34638441930791)) (node (lf 186922681647124) (lf 5682263782215928414216) (lf 186922681647124) (lf 186922681647124)) (node (lf 1040497) (lf 936836688792567840) (lf 1040497) (lf 1040497))) (node (node (lf 31338296188949) (lf 1008926169741606936) (lf 31338296188949) (lf 31338296188949)) (node (lf 12685058205) (lf 1053962168028708954) (lf 12685058205) (lf 12685058205)) (node (lf 1008928926708973774) (lf 8191237149027105013768) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375405) (lf 1044942872669372484) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 1026915281094344748) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 1130491477332590612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071984270166999206) (lf 8560172032700990390284) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3277151))) (node (node (node (lf 4630683653) (lf 963864887317676076) (lf 4630683653) (lf 4630683653)) (node (lf 15906218125) (lf 8265060181606887161914) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898083468) (lf 1103486374658949176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 8560117995003019984918) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 85770362912792) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 963882478497087564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038163) (lf 6789077433839769534472) (lf 14967038163) (lf 14967038163)) (node (lf 3326211) (lf 6789167522324991524902) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 8456634392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 125352379547748) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 6051198665889813790732) (lf 123709890896033) (lf 123709890896033)) (lf 3391803)) (node (node (lf 125905692565667) (lf 864790092018352180) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 1103473178237517846) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 6789095454835348815892) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244399))) (node (node (node (lf 145137145552900) (lf 100064887242806) (lf 145137145552900) (lf 145137145552900)) (node (lf 3691421747) (lf 1053944575440011322) (lf 3691421747) (lf 3691421747)) (node (lf 1513271053890756680) (lf 1130525565012131902) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8121147447) (lf 6789122479731647971354) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 100063074762776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308769138242404404) (lf 1053958868554301524) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15034122440) (lf 720650711867850760) (lf 15034122440) (lf 15034122440)) (node (lf 3522835) (lf 8560118005998136262698) (lf 3522835) (lf 3522835))) (node (node (lf 103914386186381) (lf 954848890426392604) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1130491476527284232) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7453160222693544607756) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 127005875298467) (lf 1008905280094470196) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1130491477735243802) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 6789140490831622602772) (lf 129207851638955) (lf 129207851638955)) (lf 3539321))) (node (node (node (lf 1207006484530044932) (lf 116557561659476) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1387139475112869908) (lf 8634103152771341254720) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5839167571) (lf 1130534361910591562) (lf 5839167571) (lf 5839167571)) (node (lf 2056379) (lf 6789149504627947126816) (lf 2056379) (lf 2056379))) (node (node (lf 47832446984211) (lf 963882476215304216) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916399583387) (lf 1035945569556414550) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 7231889363602151653384) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 8781532985775163473976) (lf 3375389) (lf 3375389))) (node (node (lf 1297089471455658008) (lf 810742498980167724) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 97926681079912863791333380) (lf 1103463281961631756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 7674566187574735667212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391829)) (node (node (lf 1908921) (lf 8264979114614571089974) (lf 1908921) (lf 1908921)) (node (lf 8634004080183119200394) (lf 1130496975696117792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574823) (lf 8781478922788425629716) (lf 69826572574823) (lf 69826572574823)) (lf 116557561364504))))))
set_option maxRecDepth 524288 in
private def p30924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec33f8f551312094c52e8a371f5208247de82f7058228041948bcb18820a8c1658c1f1372078c14942f78cfe19ec52e8f550c66191c321863b0d0207a40f881ff058e15ec5008a550652318c2d485a114ad082631986430d0219ec33f820903e207fc5fb857b14be16d452a420997da08245f54225848e2f8a104cf550d0a18cc323863b0cf619fc1948a01057e078c14989b905ae297a0f2c1e50cf619fc7fd8f5483cb1a1431986470c76079439e87e70e3e0bdc803902d1f7a1f1480a82c3052a01c433e867f027a1f140ee90150d0a1a0c31986430d0219ec5d981e303da05e42bd860f00ee1acc81989ed041206c459985ff167508261048224a06719ec4fb8b3d036208a2816c2211f8e08245f35007a0120bda802c26104f90bde17b8bed044226f41048c30937b01c433d867f13790bde17b832d207126f610e80251f5d0bde1048323044219f4323863b0cf619fc4de832705ee40ec0388fbd0582050410d80bf178a30bc8028ba2937b082419190331f7a40ea17bc67b05ee0ba480342f78cf640d451741e58c8e18ec33d82f70646082417c826504c240ec7de9033064e26f481e81e5205a0b1c503503d9f7a01c434286330cfa191c31d867b0cfe0b044d98295017e05024dec6470c7619ec4de902d1efa0b044d949bd8d0a18cc323867b137a281c1738292a077088433d867f1f8a2f9a81cc67b206f2d443528b52a06b1a7451650338c8e18ec33d8a2f05820ba454590318d522d4a17bc20905ed40be038867d0cfe00bc0188b93175602fc0ad813ea05b0ba417589b293db19fc19c8fbd202a1a1431986470c7619ec33f834b067a0a5416181dd13e6183c4f6902b8bfe1aca7e1c265065a0bd27ddc0a11f752e7e08b8113173e3f0c5c050298cf6409e2228612a04b2f9c2e68bf098f311541ef8c78a04719ec810c44b0c25407e33d8612a03b111404e501b8b06183a80cc44b0a45405e04f8ff6a02b02fc7d750098cfe4022809c059055a0422806c2612019404638686cd8faa1b32807c11702f9403613e8f9d05e9402e3f3873ca013402419c4afd8b1a12dc57e500985d20cf2803ca890d3a2a2a542c67b15062a142ff8a8aa00b045446e5003808a3dda800c03100bd3ffe611858d18d53ff63f186d69ff71a7452f4fc98ace18bc7e487a49ff301340444ff780de010c0444a5b8cfe19ec52d85fd14ad3fd602c806d0d0a1a0c7f9c043008a05da7dac4411f693fc63ea875a9f6b01bc33e867b1f693fbe1b084b707653fb6012821e9fd702bc2a081929f7b01c47de4fe980be00040804fe78b9a312a7f2c0751fc7110404e46eb8faa1baa542c67b151e2a1c3028a849f7701bc0b08fba9fc31f843734fdf896e041237dc7c10df53f7633f867b034a087a7edc03300bd0cde33f834b05560cda7ecc67f1f9b094c19c471b9f9a1c6a7e1c1551fad3f063f0871a981f1f8c37b46b38cfe0ce41298bb30d652f763f08756976719fc5cbc34f06711da637d87c10ed11c76384817e8d673f1c61e87c51f863f043e2829d181e315c33f8bdd02320ce419f871d02021b9c359870902fa050c7eb8bf91766051c0518b969faf19fc33e8fd580e204f25d9cbb3028e01bc5cb4fd38c8e18ec02c805b05861f127e0cfc7187a19fc1a5833705563f027e8c67f069a0ce27e7c6e71f9b1f8436446e18fc61b827e5c0431edd3f263f387c89f8f19fc33d8fc580e6086a7e1c2b51f83091c6164fb5883a100238ec0b301723ed235ec6bd0e391ede3f287b69f7b19fc33e8fbc9f7f01c47dec0c502812ece0a18145028e2ecc5cb8fbb809602223e2c67f06791b1636287c49f733ecc7dbc69d1f553ed67d78bf89f6726bc34f89aa9f6307247be4faf8cfe19f47d6c07102813eae35289ac9f5319fc19c4f9d9f3a1cf20c2c31b0a0e06127d3c083087d3e96094814c9f471f64394c7e50e513e8632a826705293e7e0d0802a8e671f9c3994f9d8fce1c9a7cdc481093d1f3607e82a68f031f3431747018e021bce3ed87808d8303f427387930d821e2c25d46c78d8e1bca3a2c7990f461d123c8c77d0f1b1f9c3c846c38f1a139436187949f331df43c4c7e70f113e5e33f8307061209d410c4f9584fe1cbc3638785093d3e4e13f8f918e021cae3ed872a9f1f120c273455d804a009c2ae4f8d8a0e020c0c38174830b061404181749f1703f425d4f498c8618d47a44f8986361a4a23dc5030be20e5421a447188e2025c23d4f8788fe12727c2c011004e0e7a7c1c30b1f0301cc0cf82188467067c11982169eff0a2406080ee9efb1954175831705253dee05e80ee861719fc18547478fc21d1a7bcc3190d253dde02b80a700d93dd63ae8f738f821bb27b8c31104d20a4a0d1c099013600aa0d0c1a10346193a7b7c057015e3db61eb806c9ed7112c04e44978186125a7b4c4ff08753d9e221851e9ecb029c0c74f63814e015c1e8806c8f371f843cd4f61817a03c27afc4ff087d3d7604a81909eb717d43494f598a723d5e22184789eab19ec33f8a609ea711647a8c7570fc21dd229fc53f0d253d3603a83631e993d3e02b80ab079a01b27a6c41908820ff20e0c1cf038200aa7a5c50706421a4a7a4c31b1e8f141c3494f45834a085a3d3c7e50f4d3d0e27f86929e830f7c274446f88ce11bc04e4f3f819a04ea79ec489091600aa79dc1a503c1) (ReplayFast.packedGroup 6 0x30c41b0833d06722ecc19b829d056a0cfc5ff8c2f178a046c05c8a850202050c0a38b9b0dce1bb45c6804b0fc21f0404587750eba101c53f46d7987a005c2258c65088e110c321863b0b4a1b5c5218a830d061a0403b840b08761d6a521c67f1ffe290652d8a588eb719ec33f8a43148a181452046d7987a005c2258c6502521d6c36b8a839506288463d4a83987a005c2258c65049e2e2a3adcc3d002e112c632844715051b5e0178361081601f436c86d70faa1f8c3ad877714fd3d5602d809c990b0f1422c4c7f80ea19f433d840506c600742008681149e02740518f5e987b092461e4a7f8cfa0efc1d68a7f08b1318e4d0807e987b094400b9023187a01cc7ee8c62981314d461c4a5d84963212526c5ff14b9005e00b8a4d190a30241258c3a981301cc7ee824f1851293652680171812092c6324c6b8cfe307c19c8bb3067e0d2c5fe8c1d024605f2527c0750cfa19ec5274c0984922932544c363014610fa527c441016230242024a4d8cf6005c31d867f0c8a31ac6328a89140230d4618833d06720a7415a833f17662f142668bff017212dc5428129149a18245274a8998fe005c54480750cf619fc10d8fcd0fc925be33d85fd0bfe296c094896e98cb1acc6324c7f802e30f463dc24f183131ae00b8c6b1402295a635c01718c70c8c3f24c41805e01fa544c4e3002e31fc5448bd3849630da544c0731fba2a0e1278c22802f2a24814867b002e184a525c36102570efc1d74017802e320404c8c731496317c6208c3b0cfe0cf41df801718f60d8433d812b053a1d743e086ed048e30a45d982b518162a0c5e94c418cfe0ce47ee8b33a07230a2525c017013240ac1248c3a8257406c1d740178cf6409c33d8613002e04ac62084e30d0618ec33f8645089231ac62d8ffb099a2f4c59984b70a1a292c5d985429883138c33d86130cf619fc04c844918b63fa461b412b8492138c33e867b185a318c03a8449003a101200bc1290256310400b8bd90cfe40b462f833d06720a7419f8a851766302a604c01d0139005e00b8a898892407a00bc01709c6310409581290cfe2f4c62d833d06720a7419f8a851766302200bc4e30cfa19ec33f82f11eaa006c00b801d0136087c5444c418cfe31048168c5f067a0ad4614903b8cfe0ce481cd033206b091c61d50338cf619fc039903184a6086a816c2f1187601cc815cfdd049a30a2620c4e300b23d54620867b09c63fec803c4490c253fee33f8c5b067a0ad41238c22988319ec81380590d0619f4340867b18823fe633d867f186e316c0398fe99f9a086a7d1c67f00e619ec10f80290cfa11242024f5585e2318e33d902709c61a0c33e86810cf630b4620c075089210042028363087e028c04e4c2d986e01cc7ee824d18452fde2a0847897a72f642718bd297971f5435b4bbb94ae30c41258c64973f12bc26f4b9b97fe05145d14b3d8226040a59dc11702052cce32285090c76133433e867f14a6293c27184b717a52a2e0f2902517f1295e1248a569513101461b4a878d9a1de2542c11713112a0e08b899c8fcb1f941278251183d1f96616824d18c91f2e3f287cb0c5d29fe25985290a41297e29684b71495295e1288c3c94ab14b422f46ef8da21bbc7f449ed833e27b251bc059098a042a3a9c7d50ea528be3a48760944301bc33d867f045e086a503cfa3200928060398fdc93db19ec33f8073045608724dcd01102f926a64d4870e93671a745a049a980c21f0436749a580f601844d0c6cd0db1267605c810093173ebc05f81788e7f1f9439f498982fa04044c0c6eb0e1904f634280710cfa19fc09e86831f5e02fc0bc80771f7a2e7c5cd811d177523763bd88c38e921b723c9c06f014608e47fc477f8fca1e4a39ecbed1f7a2f2a38fc7e50efd0bde130827e844b098417a42098cf619fc10f41e583ca191c31d867b0cfe082417b82251f7a1f1480483390586094c0ee89a50c1e40ac4d0422583ca082433f833d03ca19ec38f82531f8e26945f3822503da07745fb89a10b5e269a38fc1e51f52082217bc2090cf619fc7e689a88413082431986470c8618ec340867b05ee2fb439e825311861c7c1938b5111ba0afc0f181ed03ba2fdc2bd8b470b522cf246ec6330c861a0433d81f103fe2fdc2bd8b530b6a2cf238fc20905ee2fb439e82531186191c31d88dd03ba0afc0ff871f17ed237633d860f150a2fe239ec2f717da082431986470c8618ec340867b13520c9c196898b13020ba44d282bf03c607b40ee8bf70af626842d4899c85ef0824323863b0cf63ef417b81e9058e1cf4461825313520cb44c048c38cf6230c192832d1515230e33d8a2f064e281a39ec2f703fe318c38f867b0d4640c238fc67b0c8618cc0f8868103fe15ec38f81e90c7629fc54385a90b422a0a38fc253134a26742da89a685ef3ef403882090cfa191c31d867b0cfe0b0417b82531352260419681411796310405f8bab022a230a17bc6470c760b0410486330c861a0433d82f7140e2a1c545832d179631041518c1f03c607b42bd8c63151216d453f42f78c8e18ec16082090cf60bdc1938325145d0bde323863b058219ec5e582f713021c7c0fa81c518c6288451685b514551c7e33d8c410d0a18cc323829313660b5446e42f798821a1431986470cf60a8c16582d1183e078c14989f484131a1431986470c76)) (q (ReplayFast.packedGroup 6 0x28c0568178948b005c5f38fbd178a19f433f8071028202fc5d1811300620794224844b0c0630ec3ab83e187c2290e1df84b7132f01844c4c3ad0ecb2f74364452b802e19f433d867f17da30c4038852a8c13407c04c824d0c111d5e00b867d0cf619fc5f7852b1869182600b867d0cf619fc5f1852b1831180e00b867d0cf619fc5f88c370a573fb40a04523981e1d6219bc1430319086e33e867b16462c6c3028b16805b14ac22f4017805a086c500805b0cfe005c19b8bb306720cf419f829d056a148c80f86b3049630e45ff8bc50162045c05c809d131201bc0a38b8c8a4730d41258c77088a31ba00bc02d0436280400b867f066e0cf415a8603203e1acc3ab86090a461d92301c337043619fc19e82b5176600b450080170c061acc3ab86090eca110c52246098c76191428484cd0c111d5e19b821b0cfe0cf415a8a0104962f12304c67d0cf612dc577860915e9180e341867d0c7619ec322844b088a1b9c2a184cd18722f5c3ab84b7041e2bba19bc21b1402180c016821b14020cdc5dd86e7889611146404337805a086c5008017177619f433f844518ba2e4c61c402d805a086c50083370dce407c4cb46e7866e00b41df86e7203e260612586b28c07407c5dd4337843628045dd901f005b086c500867f005a2ecc19c833d066e0cfc14e82b50c0626044cbca4d0d6526062258c73179e301c623811b0a5a2674446c9810305180e01683bf0c061acc12586e7843619fc19e82b5053a2ecc5008bff0dce2f123b2ca5d1875180e1df802d043619fc19e82b5053a2ecc225860318162f64373c117133a1b9c3f086c900cd180e322802d043619fc19e82b50c76112c266844f17661a0c2a18a01002e19f433d86030eae083c58f8b0f0a1e2bba3abc67d0cfe294c528850f14911bde25b81028c07191431d84cd089e1a0c2a1867d17fe2f1429684b715d500b610d8a011776086c50080170cfa19fc225802d18b230d45c98c72805b112433d802d0492316c3078361077e005c2c18a4b0eae1d643f087e30d921bdc3b2806307ce00041078130805b086c500888d089219ec6188c2d185e183c1df8a010b06292c3ab87e10d92019c031812302360484016802f006a180c5e28ba3171a30cc0b084af1ec122360f4821a8c07300c1248bfe8437180c33f833906963f4c00b867d0cf6086c5218997184e02c4527901f013a308c3598073111a173460c49978436265c3014a438436180c5d980170d0619f433d844f1486150c4cb8bfd185214b45898b0f0c262c442fe86b2932f0c8c33d824f0c26319210dc60304361acc04c867f067219ec4cb824b206230624cbc21b0c06093c359421b8132180c33f83390cf6111410d8c27048e40c461c421b8c062ecc22584450d06150c04c867f0672005c33e867b150631cc603852d14a22c3c129821b132e083461a4a83888a180c5d986830896150c33f83390696005c33e8a8318522ff460e852d0246247a541c44b0c0640ec30184490646091c5418ff906c2292c33f833906960cfc5d980170eae1d643f087e30d921c243b283e308162e2c4f68a2117122e1c5c881231fb52e2e5ff8c2f0daf14b409181828c071b5c00b8603203e31646328c1f0cfa190c31d867b1715180e30186d718ba307c00b867d0c8618ec33d844518b216945cd8c64971716945cd46d797161b5a5e9c0b114b12f061da84789737163458a8b190bfa2c5a5c5cb8b0fc92e4e178869914a52e2e3018445049a309a541c67b203529fe3f187648c07180c36b4a5980e60272461c0750801180e301844b0fc91d86056809c8eb702b40c746038c063164301824d1841180e30186d7a03e1f92301c603183e1f9400b867b0892316c1b086d72036292a36bc7590fc61d941f1840b048e2e4c5108c308c071f9404d80990cf619fc30184b3049209346148c19096e087c5e080250215180e2248099077e19ec33f8249049a30b460c83611442086c1d68b8b04421d8420588c31881005e61e86d70c06005c80f8a5918c9005e00b86d70eb6290e33e85270c8e18ec33f8339067a0d2c26282c28eb7180c61e8c588c07005c36b8c3d0eb6180c80f8c650a47092c29148a5856a0cf2291ca010cfa302429146038eb619f400b86d70a4631fc5008c3d203e31945e98c3d0dae005c33e85270966148c294875b077e407c6328361075a1d5c3f0877508be116420583df140219ec1258603171a22940518f548eb71b5c61e901f18ca1d6c5214a618cfa19ec52dc0750809290e33f824b049e1f9419c8c19184e0d2c03980b11fa602723adcc3d0dae407c632875b1486092c5304a438dae005c33e85270966148c2948c3d203e31941df863b0c8616941d88a5b0eae04a43f087091485298633e867b0cfe3ffc2c68075080a3064014821e94b7296c1d88f5108bd1d6e1df8c3d0dae407c632863b0c86169433e80170a4614a429384b306c20eb43ab87e10e121dd422f845907be1d6c0948a43849e31aa3adc67b0cfe29842ff875a8daf30f400b86d7089631945218a59940229361258c349487005c36b8c3d089631941278c208daf30f400b84430dae112c6328a43140229161258c3894871b5c00b8443187a112c632824f184d1b5e61e80170896319412586d694831d6c5268a608eb719fc52046d7802e111c04b8099187a19fc36b8a01186e) (ReplayFast.packedGroup 6 0x1e663d187988f1f1e8c3c747858f461e123b9c7a30ee51c163d187048f671f1c3dd47718f8e1dc23d5c7c70f551afe3f386be8ef71f9c3da47498e921dea3aac7490ea91e863d087b28e2f1e8438b479f8f821e7a39dc7c10e751c3e3e0870e8d6b1f8c35a47518fc61d42389c7e30e2518be3e9862e8f931f4431746df8f9e18ba35fc7c90c5d02ee36f80ba80171afc00546bb8d76002a35cc6b900151ade35b800a8d6b1ad400546b18d62002a52fc0511efd08ce039823294bb02bc7ac43fd80ea0ff2048c06f01210236037808c8af719442bd42978caa0a5a14cc65505310ffe03a83fe880701d420145e38cf6178a0f0c05b03c1087e039821e842f01cc10b421980e6086252bc0731e890876039821c860f19fc18344ef8cfa13ba2f3c67b0bcd13c633e84f089e719f427944ed8cfa13b2087c059021d01b602b806c811701bc045408980de0222047c06f011d043602c810c8217016408545798ca215e22c0c6510b0115f6328857c8aff19442bf44b18ca612c22f2c67b0bc917a633d85e88bc319ec2f042958caa0a5214dc65505350a4e32a8292861b19fc18643098cfe0c22182c67f0609294e0388f3e827701c409d413980e204e209fc071027d086e1ee821a841301cc1044a518caa3dc2527c0491ec5293602d8f3a9493005c5be4a45802e2dda521c01716e9290600b8b72947f005c5b84a21802e2daa500c01716cd27b600b8b649373005c5b0498f802e2d7a4c0c01716b925d600b8b5892df005c5bd49699372017a4abc0b7028a04b2475c559005523a605e810891cf10ac23a48c18bda1a4a415c72d0e471f1c39141718be21a4a0b7c1710d2205ba084c05902111b962fa84348a5714e47b344018a6e063a10dc20b0c8e18ec10d8fbd0801086e105867f067a082c33f833920662304105863b0fca2ecc34286830c8614ac0ba86e503ca20ac81185a50d6619f433d821b11ce19ec094897512de25ca473c67b0cfe2902415c1e50cfa190c31d867b040205042ce86b31056138c10dcb1f043617fc58a482ba06a30a2295c0a9041618ec32382c31fa601bc04e852b1fb2082a295c04300de02347fb852b08c63fd2372c20b0c761f947e98bb30d0a1a0c33e86430d0205d437290230b4a1acc54585cd18322ffc5c68c35028e1634415896907c20f7c21d89568dcb1a0c1058bb30cfe0ce434086e517be2fd45f38a8b170a40a421d8bf30a8614b42058a3f041a094c4c7476b8e921daa372c20b118218ec33e864311ce08040a0859d0d66086c2fe86e491cf19fc19c84e31665230633f820b067240cc00b8b65048e2d9a37ac7e10de91f96804820a8ddb02d408881008417005c10581eb16da1bb41054757804e0e92376ca010dd9082e00b820b16da08040a087e48e7b1ab40c1420b84161f92107c0571ed9082e105820e8ddb005c1248b668dcf01247a746e58bf62c620a0c6430c7619ec0a0460380ae180a304c541031d180e269806c8a57010c04f806f0d061a047fb808d1fea0f4421a44058d4a2c8a1f0c0b108860272197c00b17961b62107c017049a2d92105c6430c7619ec10081418b42183a09ec7c10dc9005e197813d041619fc19e82b5053a0ce419f8a0100ea19f45d980171fae050439e8143016611244c086e6802f04f4197820b149e2ecc33f833d056a280433d801703ca2f9c125820f080a2fe2105c13d065e005c323863b0cfe0ce419e834b05863ef45f18247049e2f9c7d18bf8827b0cbc1f0867f067a0ad4500867d0cfe14ac038814101663f5c0a1832f202a0cf414e8339067e005c0f286850d062ecc39e813d0dce05e4125820f04161acc47488c12052112c043854311ce23b463c88ea8a570cbc00b81e50cf61bb45f3820f176640a4202c61317e62f7c5db86830c7619fc322844b17ea13342a18a5f17dd10067d484010f890f8619786470c7619fc19c833d07c23ef4200c34b05850f8633f832f0672005c5f88be3048e093c5f38bf917660d2c4f68a211f8e40a45ef8beb17c22e141108bf3024600cc7ed840b18c50cbe19783e118ca092c29583e1865e1a0c33e86810cf60f843018a010e7a1824376844f00ea10042028a891ea91cf634286830cfa19fc52646ed802e2a2a373cbc5150a2ffa304c01703ca2fcc5fc8a4f2049180e19787e487c30cbc1f0867f0cf6026433e8141004a087c52b43e1802e09445fc432f802e1a14341867d0cfe40a41978bed18ba01c47eb8141003202fc52280170e7a2fb433e867f00e2050405f8bab022640bc224844b18b6317c62c836114850cbe33d861307c240a400b867d0c7619fc322844b0c12180c5f986e71f7a2f5c26684b715ea0cbc5244609813209243ab46038892026430482490c0518263048a010896026c04c867d0cfe29447de8141004a02cc05f8a530b06292c3ae82490f8230ec5e28ba30dda12dc59e4a538c8e18ec0f081e9058129463048a01002e09245f34609813219f433d867f0c120504012821f0492093460c4609802e09345f143e1a052005c34286830cfa19fc3048bed18ba01c47eb8141003202fc52280170e7a2fb433e867f00e2050405f8bab022640bc0f284490896316c62f83e118b129360388fd70282006405f8a45949a0272304c2492052005c34286830cfa19fc3048a0118722f9c0388fd7028202fc5228f55149b))) (q (q (ReplayFast.packedGroup 6 0x35ee178833d1af541be111814b03e2396a6e6c06f00e234ec11181f11b7535de27a818e9ad7151c2b34bcb80e635ac5e58147029237325e5cd6b00de01cc6a181451aed222e19e820a909f14040c4817490470f7c2e7481b8a8e08342e844e587be1392153c265054d1ffe03a807109ee36f23f5c7eb10361fcc06c87fe90370354069884e8fd71fac40d80d710450a9e33580fd054e36b41788da88f9b19ac3e6481390d62f2c83e88330252223c40984f5112d204e4358bcb20fa20cc094888f10be01d4038906f09e213cc445850908fa121c43f88131f3319ac07e80d509763e6424f507d80de01c418d907f20fa05d283fc501112d41f60c48896a0f7035c7ca507984fe41de398878697cf01bc00f800f00e22f9a5e5c06f003e003c0388bcb10660c6c175835717cf2f9c0b74dbd890e13ca5e5cbcb03e2050c037801f001e01cc03882eb102603bc42a80d31a7636ec1118dbc9797094c42447438a12139a2c8c5910c9d0be610682f90ba21ecc3a148979796225a72ec7ab0ac935ae037807300e235ac72e814b1b7941d60178c62a0d301d44218c191089374635388449af741a46e881491af541ce34e88349f9f19547e7507183061f44386506f80ea01c424684f2a0db197c13282cf0f6b09fc3da82a69ae7052c0a28d7290d31a94434506b8d4e219a834c145028e351a314c04f011906a631186290971069e0d381a90c9d419e32781a9061541967fc83210115418e29b8524a0c3065c358505f87fe296c27c8ffa8367065c0d9505d814608bc046505b860604e282cc4ff08421a4a7a6cf4d09de12ac29d84dea0af08ac82ac19f042d414e7448eef069e0cd2828c04700d9413634e904ca09f16e42da8aaca09b1a945a54aa58b5e16cc2d58aa4a0971a94824c69d1571411e82290470d3e1a8c546504796aa1ab454850458d4a1a743548a8e9eff12347bf50438a8e15a262ec3bf18ba0ec2820c02f081601f281fc05101e940f605c812ca0771f4436c5039816a02e469d50358d6a1b2a819c055005540c62aa866f0c9d40be2c283aea05b099c18f8294a0570c0c10b470380f2105c381814ea053133c269839ea04b08fc811c0a301193b8e10685fd1dc5407e199826f06094056283808702f140462a285669fff11fc24f4fc98a8a3f227fdc48d09dd03e605f813881e703e400880f2874f14641ff439d873a00541d34ff9814a02327fbc73104f93fd6134830a9fdb1c7c3d385650c5212727f4c48709613f761ca84b09fb319c42664fd3862e072414d4fcf862e1a4a14bc267052d3f3618b82949f8f0e542bf4f9d9f3a0bda3a0c6f30e813ef62a685e09f5306241ac4fa389f63dfe09b84ee9ee303a42584f6d8aa2153c0154f67890e13b27b1c3130d253d660c3809c9ea303ac14c4f4f8e461d0a7a2c2130bc53cfe2a6857a9e77084c1824c818ee21e5a63fc26105f131ee2a385d289d312042744c7986060cf2381c7710e0531de03780a1013931ce27c84f298df013c0454c6b9186296c1b18f5e98cb3ff43ac4c6386c20f0462fc3af18bb1d940314c5b896e3fbc7ba810498b300dc62386ed1fc21b52623c14b00f531062a985e0987b14040bc4c3b806a0eec1d78c398eca018261bc4f509fe04ec008808a986b010c0454c33888a1842618c0c5021130b628e848d09d930a60628138984f17d421e4c23812e18542a9861298430a840804b6180f62d840bf4c1f854a040260cc48d09ea145c2764c0b817e054c09c4b3d8bd62cf2604c1391faa03342764c078d92018a5ffc0ad02c22ffc0c64c03869e064a475c03300c5156e2ad88ea97ff0d541ab80ad1f760584025823f0472022c5bb85030ca62fb25fec69317f308fc12d4bf58a0a1a4a5f9c0f117e30c7c14946bb8e2e1aea5f7c54108e12fb61aa869297d7059c3494be781ea14140ba4be38e46089a5f0c0ad03192f7e1a089688ee71dcc3974bd9815a2e125ebc26705252f3e00f810897971aac4544bc586a21a4a5ddc02f078a103c5dbc0611757268403e4ba38bda179a38ecfe10e392e6e2a68578972713440854b7d86720cec18a8b7c9723016404e4b8d8a8a15a25c5c02f00bd2e26364805e970f0bc40964b8586ae06325bec26f06152dee1a3825a96ef03c407c80c105252dd630a86130aa6179a5b9c35d07592dc6259810a96db088412d4b6b817a04325b3c05920392d960bf807d16c33ff43854b5f805e051c4b44b5d854626725acc44b0c290ace15c82b30c9d2cf62a685e69667154c2d04b1fa02205fa58dc26105e52c66207807c962f1abc0be4b1582063dcc35c4b1380520e82107c043013e083a588c02503a12c3e07081bb00552bbe29a847895d713140874a8b85de0cf2544c5030d252a16366806295071afc39347e786ba0eba3f1c2d711a1090602680a10482059c04447e1804a031c14a81d08fb70e342f88f490af11f562ba83a28f1f1e3c3e447d38d9a019a3e8c6cd00bd1f3e052842b01191f1e12186928f830d9c1b2864e84870134121843301191ef602f8fcf13391eee21986928f6b1ccc39347b1821619c415f42c58e721c3215ec2bd0c820b123c0c7db0f011ea63ed87a88d6f1f5435b47a38faa1ec239cc7d50e711b8e3ea86e28d631f8435847638fc21ef23a6c7e10ec502ee3a680ba8e971d343a547318e9a1cc2383c74d0e0d) (ReplayFast.packedGroup 6 0xed45cf50d7a0f61a4a2d1d0ab076a026c04a90d70b460f0486cc4791c25168e85583b50136025486c459f8b4618f42cf50d988f2382286bc1ff21a5435604a8192975b007400686530ca20e8c5d650d3a1560ed404d809521a611e46fc50d3a1560ed426f84af2199434671b81171d0d433e86783c707763c12867cef507823bf2866ce6521973c04864c3bb1df11f5600e800d0fa9431e1da8e64a18b05ac04450c3803200340ae8947062203da860c4ab0d253986017903b00f935c66b88e61029235f26b8c14b028a35c285fc62d0c4e12e285ecfe1020142ee08b8e94a173016471181131ba93f762818fdca16f1a9c40850b58bea021c21f50ab88ae42aa859c315067142c61b083e2a15f006409d8d591f59327e1a2833a90f321d41d58878991f32346508c89028e327a646cc8d191e05246674c8d8296051464650ad836215aa855c6a7114d42a604a8193210d429e84e8d0898bf015c68483bd1a21002602b8cb3077a32aa001c0090006317a852c05900ae33341de8cc4a147015c67383bd19bd407e18a901ea1430dfc3a886caa13f15142b2509d877e0f1477a509b80b2015c68381151985381684d83bf078a381284dc05719560edc654508780b2015c843509980c6425e1ae8988a12b319403e509388b24246355845aa11f0efc1de8d34a11717cc3494c3b86ba30ea541ca8304f9421e653908721163294846c1191939422e02c8057023e42260888cbea10f016465380571972328408a8cd89b57006400680f1063e03d2653cca70246045c08e8dae994f329c6e7811b1b55329e08981211c39214e02b805b19460d141268ca69053214c7a38828a10b33240888caea10717ac1ff50818242044c71d507f822e3a3283dc09520e7064c18d818ea0df044c08b8dd8a0d7016402b8ccb19ca04446585069801a006c2f885f503a140561909014a03f13ec09b81729fef045c08e8db49e8f0c7c7a34ef189f61a4a771c0d71c863b4683b82f69cdf016402b8e391a12045c7444e6d80b6016413382c29cd7016c733c54b0b41399604d809508f1390e06b8ffe9c33065c3ac875f0e261af43d081b703ae0b3c2df4dd18d9e1d741df83ad000a01826e6c5dd0bbe166a6d6c6490c9a06aa6d4c21f043209bc6cdc313060d2a1622c8a850ef13626021809f00d9361e30685530b3535ee2118d6f86c60ff26b2c0b7029204ba6acc3151e8d04c627181309aaf014c25783a4939b056c07c495b873601442bf494782ba03e2483c18b08da150a45bc77b0e4d2136187901e8ac31c9c39886bf0fbe158433c48219042213445b80d712b5213606980d9120d2086466894701aa273240cc84d1032035c410484d81aa034c4264be580b2042c00f809c82a301e40a84bcf8cfe0c3c3494bcb890a2dd6338864e91470ddc25187830f0e1eac39885690c560a02450c377112f151c2b246258c4a189c7ca488f8a02150a43fc48d099921ee33d860f0d6521ae1bb8fec846708cc59e486984da039414c47a58a8e1e943bd85ce87270e1c1c9802a82a3054438084a08eaf00443ab4867809e0242432ccf31d860eec76248438a8e159c41ccff70f5d0be617c883390d221aa17cc8651012210c42082a711162f3c04c8073109220cc43384ff11520be444787ff107a0cf445886131072228a17cc849115213fc404883304ca01cc038812910f6228c1068e6b1c320a8c1508e671cda0be40f68e6e85f301cc038820d17ca186417c83470a8e1a4c2f8889a90f713fc424807500de003c039802100e22cf42f6883d11363da42f3865308d2154c34988731142172418b85ad10aa07440d88e6490cf2f3c03a806f00e601c443d807910ce08344518b3d10fe223c0948d6d1aae0a8419e8d6e90ff226c43d806f0046003c3ff887f074a0cf44588379065a366a433cbcf00de01cc6c38d5905420cf46c448659082225a431c3170525218619e835890bf034424f45e580ea01cc2f2809900ea01cc5ba485780ea01c427d84f09097212c6b084091ab9212e205840d1c9121167788e4305463b42421c85f10831a7435288ac907b01d40398b3d00de008c00785ed10c520e61968ee2906f1f2440bc7850939204e3c287c88fef141c21d47f38c2a17a23f7cdcf1b7e051c6a242a7979e0b2440987f31096094c41c82eb102e0a9c28287f6854f20dc3f78265003e003c0398071107a03d406b827f0e4e1cbc3998785054e218424f481785d620dc3f782650592205c41e886520f5205e42b87f78ffe210c17588370fde01c440b87f701a604a46d480fd10821a9c267884490cb01d4038847d090213cc4214863887a10ec23483a290c3120442086a720d1215e4048dd0909f1eac396484b90d2204a40fc25f01a609fa406c25f04fd1fde00f800f05d603ba3f9c813179e1fcc3fb885690130c6c0378071109d1fde32f82c900ea007c007807305d61fdc425825f101203bc40f80d304fe1c9c39787890f0a1a9c433880d10c21ffc43284cf10c603f424184bb1b5a36cc2718dcc901b01d424f8fff0902218c60c886490130c6c5f3818920d51fce3f982eb06360d5c5f347f386ae204c839801f001e0bac0778221179e01d40378073004201c45e5820d1af637348378d571aca044440687f3167a074440481b11acd35ee175801f001e03bc5e5806f1af541f66e581471a7d)) (q (ReplayFast.packedGroup 6 0x13323fdc057147e06a41da90c70ff622062578de88ff714ec02b8a3f0a662bbc3498541012a016400c800d195636c46ea8117110241946a58b9f0ff637143f4813900f20c4c3f64dc580b6379c00d83150642085c1238dee91cf00647d683150275220602b8cab00b236c408b85290a12101c20c842b1a9600bc4018dc1110230240a18b6491030254187831304b5200e08b8e6081ef0ed4299809b012a007400680f711022bbc6e7839f080e10ac4018df51b22239c23c4dbf8f0e1cc414248e780ae342451085411cde3a2434990c31cc239d2401c803076a373c6e2480391020ed400e800d1b9e0e7c20c81a90136025402c8daf1bee12dc23c8541210e200460c88e71006138c6df4dcf91020ed40d4809b012a01642578df51b5e12dc6f18bf71b9d378e02c8daf00ae329404d8095022e200426784789103015c44084af194a37d41df8df89103015c51083b5110237a46fc488191020ed402b83bf194a371602b8a211bd1220602b8a21076a371207bc05714420ed4255888101ee37166f48df49103015c51084ab1bd2329207bc05714421a341da801d001a12ac1cf853309f242bc20f8507084e1a440d4850900b200641df83c11bf238ec7848e771e2203dc25b84e30faa0a4c440864d1b3b19042664d279fa2082a68fc4b7110e16ec4444c718032003418e832101dd2dee0d88285109e15aa577c09b012a10a423a485989fe0e7a407ccd30fe30c4c09c46c5812a00348624533803a00343298651074506a65778859076a015c00e800d035214cc29a8a451a1e349c0ff8d3507721b122d1c4af18e114ce0d48859076a015c00e800d0b4614cc5228d2f076e1b166f18d1e8a67216457781a90b461b141da85330fe20edc40749ed845a2dea407c057003a00344f6880f1442378c68349ed80b6015c00e800d13da378c67a4c7198e24382407c057101e31c467fc1ff1a4131c62578e0a901f015c00d880f0cfe19ec10f82471401203e40786931487091c521480f8032003432a880e9487015c00c800d00360a346d580ef095e0c8418a821719fd203e32980f4900f026c02d8057003a29843fec21b14811fc62d181a900ae216468686c521a51f76695840d19311b161da8057003a00341de83b91a3a290c6f145a3835221641da8057003a003451f8d250b460f0c6f18d188b47015c0d48d09097307fc69441a995de21642d183b500b206a41e283c707761b1432984cf09fa129c25c8f2f1c9e14dc86d8e9e8973005c02c85350a823c0c7288ea1022e2044400865d0cf21f643eb87290f1242fc25c8483100613b43ee8693051a09fc3f847dd8136025420d84748d8b0eec1e2836d002e0ed404d809500b21b1429a85410a7639447508c71022e36ac3fe869306ee11d42f888068d8b016400c800d21963cbc727853701ea03c474f828f0286045c6ec8eb883532bbc2d188591c0214d400b83b5003a00340d48de3213a3be20d4c85915de168c70085350a6e381c2998dc5002e00640068e0f0ca6133c2578801102206a4349828d01de0c6c35487f88353204432e805b03523c6c76a83c10cf21f74362824f0c42203a0d4c65d077e0f2478f86790fb21f5c3d387890352159440385731b39383e00b83b5003200346d580f501e2195414781430d26382c70783bf1bb23ad2707cdd91d6d367604a800d003617c42f985eb0ff6203c04687ed0432114c6ce8ee504463ada705c01d001a0e8c2f8839e9c0f005c1da801d001a378c74a83bf1d31380600b83b5003a00347008e07077e378c79285411d35381e00e800d1e3a378e2578de29c03371400c800d1c023c7478184af01ea03c414781431bb23aea700c3b5078238042578e069c033804703cf2903fe3bea700c0171bd300740068de387460e7c2f890e09bb32c7c7ed4dc5802e0ed400e8019001a371425783a3073e03d407886510be23d1a6e2c0591b8a0efc78e8e450a6e42ea6e2cdc51e4a392429b81171d31371629a85411c96045c74d4db79df214d477d4cb18772341a577c5a3112b2254352889290ef21dc229889290b3216402b8cab15de38241e48e0d03fe37d25d6c7fb08a6203a5cfcdc11baa05bc6588d4a95df216470583b5013602545774859876a026c04a8b9f077e0f0442c8e1315de385242ccb9f0b460ed45d68e65077e025402d80591b6a37e46f48805022e375c0c9834d05d238041528858975b0ed45cf83bb077e01645d685350a6e375c7fb881491cf026c04a80191f5a04ec18a88e718792eb65d6805712ea01647088db71c0e150429d8dd920de43ac2038429083243a47078dc506c242bc27084ed07c612943b387d50d9a3f6c6f150eb8136025423a50e9880e10ac6a88e61828e3982658c1470fd12e7e02b8cb100ae32948748057194a431c5cf50e98a6a2e7e65781ff0011168e1da809b012a015c29490ab0b462e7c23c8caea1cf226444f4b9f8a52168c8558b9f00ae14a41da8e651a4943961dc8d1c973f168c1da809b012a11e45cf50e38a9615ea44cc5b30b722262870c019001a03d407886551e8d2e7e02b90ab1a1a0ed45cf8d1d0772434e0ff8d308b47434c0ff85a2a1bf3a6486ec35721a9436e08b8815902a20422d1c5a321560ed486d90dd078e2e7c7328f1aa1bb0ed47328f30a1b742ac1da83bb0782436c7328f26902b1a7440a50db8b46) (ReplayFast.packedGroup 6 0x3254669808b011230dc7ad489180ae016466280091a12005c4078cdf016a044408186eb0e1a0ed47328d25215605fc0a1814b192a015c4ab88911a01255e02b805b048e33da448c095001a08bc0444859829601f211ac095001a08d4044419b83361ad2407d0dd101e0624823480f812a2e1225cc0370292037217ec01902ae0bf409c44a7803a003427e8858802f015c2538017001201646628d0916de28fc1da801d001a20540888cdf0a7a203c34988910bea17cc1d081ff0971224604a835704b522262eb8218901f016c02b8cf7012a006c1a9818d062a0c84444434580ae016466280b500b633dc407817f0e1a1c2c3758c0f0dda307c14e8d15068a0cd417782fd12ae334a407c0570296325404a8057003200340a18145101e022241dc14b16c9129e02b80170a82337c004805700b233140d4c111102903fe2bc80f78c9212c200bc4b3076a1372004c09b01ee02541da8479002e002402b80ff1a12341c1db8d0c81ff002400b80f70352015c07f89ed094e34942968894894f002400b883b076a06a4284805901ee137426f84a7099a19b45cf80ff13da016c02b8bc1076e14b467a8d230b1a22425e0c05b00ae33e41278d32973f026c30a49ed80ae337467183b719bd12e602b84b91a3234941e18d28897320fc69083b71a6103fe86e80f7802e002402b80f701fe1b1468c8cdf0a8234941e184b88d8b015c3628cdd0a8220fc67f46c580ae0ee4362854103fe339a362c3b9076e015c86940ff81ee005c00480571a12341c66c83b70a82343207bc0f7002e00240d483b500ae03fc5108b69194a342468383b706ba343429d823713da1b1464849ed8dba026c04a8057003200ec126824708ea341467e840700fa050c0a38887a0b63342146c09513d908de02b8d0900b232fc25b809b145e0ecc2c1858d0c2a344a07fc0f7002e002402b8237110e03fc68c8cab051a12e2521cb9f0d251b165cf869318e21b12146c0570786349451f83b50036290c349828d18e2328c18a8889842e2222521c09b012a015c00d84750bea17b410c8889848e340207fc009002e06a42948a43099e03fc14884b7111216ec4404b9f8136025421784749487002400b8057148632a41dc80fe948703dc00481a90a120ed400c800d01ea0a3c07f85a70b12136c5cf857d21ce251e02d88938cda1682443c019001a14ec27e850101e220ea441c05900ae330c423c3b7199120fe1de90e49077015c7028cae846f015c00c800d0caa194c07a8b5681ff002400b805719fe06a4004801701ee0edc07f83b50136025402b801b03fe2de46598d3112de08dc34984750bea17b410c85a3848e340a148c05900ae330c1dc85a281ff016402b829101fe168e0ff8ccc8523015c1dc8a43195103fe0f884b70a1207fc3478057196634846788581051a36ac63884cf01fe21440d8888281ff20fc5cf84cf0afe20ec1bb884681ef005c004805b00ae33dc6798cf5077207fc67d401780b603dc2d183c7002e3b140ff8ed8802f168c01a83c701ee005c02c80ff110e224c294853b0a822f0464e8df51c7231143498c0919460a44528831d128e1b144298e75028e3642651c019001a03ba604c059181238e264ec53b0a52005c02c8019001a07fc63a8e0d1ca61a4c14680ef1813050c4294bc19d1225d60ff8ea29127026c44380951781221e2d183c7078a03dc78081ff1e61214e08b8371963e017a11bc019001a12b4078850109bd03fe2d183c7078a03dc1da83711b8a03fc0cd8197046e214c0fc8eb8846f003400d8eeb1d7a08dc14782190bd60742429c09b012a006c23a81f90bea17b410c8eaa86e3168c1e280f700120ed404d80950036432c23a85f50bda08641238eda81ff168c01a83c7078a03dc1da8059003200340ff8e531e62399440185291d46045c02f86cb0d9e1c4c387817f028603c407784cf04f20a3c17388011d7a1fd407f81b706e21ad2401c5411cc9168e00480f71dea168c78d83c903fe3c7a2d1c3b51cca002407b80591c8a150486d8e9481ef002402c83bb077e20542d18803219603dc71b480387820efc1dd8009100607fc793480387820eec0048803077600241e085a30a82205408b81ff1d39200e02c87fb83fe39322d1c815077e0eec00483b500b2168c3fd81171cca39223fdce6521bd168e1da90cc81ef045c2a08e86801306a41da809b012a016400e800d01ee1fec2d1839f095e378c00483bf078236e470984b708e640a42a08801022e376a004c057076a0074006839f095e25d425583a10a66026c04a805b00b232746518009196612dc657858915de11cc81488850d2639ac2a588530cde15ec0e482ec8b4706a428483b500b2200c25784db0b46191431d84cc8b470ed42d18803880e06a43fd80f7076a14cc284809500b6015c4ba8887112613fc6e78de3195a0f047098deb15de106421585411aa6376c3498803049a371c70182fd178a096c80a8c08995b101c04d805b00ae32bc6518cb3083216246568fef06c21d6453f83e5049e172c3098cb49bc707fc07b4dcf80ae016464e83c103fe36e2449c8870ff603dc1da8893078207fc04d809521b1224e02b8e65195d221e3fd83bf01ee0ef402b81ff1965220644984cf110d1fee07b87fb1102382402b8cab079237160ff8e0c9103015c51f83b511012e7e02c86490c7a)))) (q (q (q (ReplayFast.packedGroup 6 0x421c00b83b521360edc4018d0c81bf015c03f800902262da4068908714420ed404a80df2152063425381d512ea1a4a0eac05b00ae33cc00d8321062a085c1238cfc81bf016c02b807f0012044c67983b501a2421c4018d0d046a33a40cb8c5f01be00740068241046e0e7c1d084ab0ae20752120c05700fe002408983b5144203448438b691006343411a84a703122fb4068868f1c160a6c267882501a6214211bc07f0012044c20380b501a2421c00b809500ae063c0a1850703aa10cc2108c911a1601f41b0832e846b01fc004811303ea317a0eac05700fe00240898b6901a2421c51090d681bf015c03f800902262da4068908714420ed404a8037007e00f46488d0719d2064412087c680ff002402b80df046a343462f82fd066e101c02b80df076a002402c8cbf016a08d46868017076e341c11b84b7068a1ba43708ffd03aa317c02d8cf316d2288404a836f1c161f5467481970d6a0d84685841f08462fb46488b6d00fd0dbe02b8059197e02d404a849901ba050c0c784cf10010cde02b80df076a002402c8cbf016a08d46868017076e341c1a286e90dc2075462f8b691442025400e800d073e0e8424c84ab0ae215d45f68ce9007a0cdc06e423783aa037c02b8235046e34321a2c1d501be015c00b82351a1a002402c8cbf016a1bdc11bcd0f0a6e42ac44a41d581be015c11a8d0d18be005c0048059197e02d466c90ab046e1bac37681030752015c02c8cbf016a016c67981d50d6e0bf601e81f519d108de02b805b19e60064386817f049a091c0a181451a0a221c67e423580ae037c02d8cf3002e0bf4683835d046a1bc48638535046e343a11ac05701be002402c8cbf016a0ed408184b3046a137217ec3b50136025423c82fd080e002402b80df076a28845b4819b192200dc02c8cbf016a150466c823510b212cc36c86eb02050bf61da809b012a00740068473073e133c11ac05700b2037c65f8017100212dc29a8d0e83372bbc04d8095001a10ac2399065094e1a4a0c8c01d001a10c444840df801200c402f801707820efc0048031076a026c04a805b00b2006c36486cb0e9a3ff406f90cf1d9a38fc78883450a8202d42398407083210ac7858d9706c20f9403f819b0b96088410c8ede81bf1b247f086cb002e0efc004805903220d141b78e3b016a037c11a85370dee3c3a11ac009002e0efc02c8e3b016a0ed429986e11ffa00c400e8019001a0bf41cf83a112ae126425585711b2a037425c814304690bf600c84070842107c2118d9500fa050c0a482359eba0bf473b40df8012005c1df80591c7602d402d8ec90d961b843648031076a00740068f0906c241840cd8eaf1dba1f542ba849909560e8406e80df028609e411a906908750dbe0c887ed068b0d1400480590d923f843658017077e00c402d8e8b1c763b2437680b502060ea40ea86b4868b0ed42998aef068a42dc40243458d9e1c3c02b8a2100120164294853b0a6a1a4c1a28e1d02fe052c0a28d5b02be386a1a2c0090d923f8400b80b5068a1bdc7464345801202d43648fe10d9600c400b805b16761bb41d484b70d6a075476541918d923f8400b83bf0776002402c8ef91c6e02d40c885411b6e3a1c25b8b3a8323005c1dd83bf218e3be200bc3b50136025400b834506de064484e8bf71e01064600b800900b20dbc71c8113188a0d1401883b50136025400c81911e0a0f247808aef0a8211cc20384270856364402f86cb1ffa01f40a181491eba39d417ecbcf02710646004805906de38e400b811300622e241b780170012016471c8113016a0ed41a2819116ca0c8c29e8c4502f6015c51f8095001a3f8437a8101053a414c1a782ef12ea1a4c17e8315062639d4044903d029236420c8c36f002e002402c8e39022602d41da834516ca311402b8a3f012a0d3c4ba819102862e14081810109660a7419a83152182135a5c2c01706de0ed4004803100b238e408980b50dd23dcc37086cf01ba3f6c24c87d51d592d9602d8ec5049a3bba4abc095003a0034045839f0286255a1b7c009002e0dbc1a24a43812a00340c6818f0112022c29e84331ef11fb61da880286df290c3f681ff06dd290e1ab83b503fe200c4ba89a193420f141e38f3093433c6c1e48f1e92eb025400e800d04b617d42f983a0904f07c42bd47ed83fe0d5c86a853d104e0d5c02b8a3f012a016400d90d5031a150434983150642085c0f889750792393c75c8da10fda3ba24bac0591ca63af47758da30fdb044c11187ec904f0d5c02b8a3f104e07fc1b787d0904f02545fc47d1812a43540c6853d17d50dbe1da853318ea0f1c6334345802e00244138e8906de268411e87d112ea301402b8a3f076a026c04a83c91d3e0d1423949a1812a003404687d1934225d21b7c0591c4602d402d8e8101a242e401883b5003a00346be8a430fa21b6403e840703e239f47ed81970d961ad4370836f01ba3a5424c839e8fa3034485c87d09487016c74081431ae2290c1268e929487006482d8e8300b6091c74049a187920f1c74f842b1d29255e24c80dc912312ac1cf4827802e002408e88148fe342ac413415f812a0064006815f0fe202223e8c0310fa1203e4d09000868b14ec521401780ae00246848017101e337c448852900ae016466280b50222040c375870d16de28fc04a800d02fe0d140a1814b028a) (ReplayFast.packedGroup 6 0xd7c20483e28337069410c419180820f0c2b1837e82bf031480940df82b235dc09d409b994a07cc6ef407f809e022200ec04907a601b200bcf790319002602c805701be01fc00b815f00120a2c86e8cb88013066c0af805901be01fc00b8009076a007401883bf023a0904203809b1cca35844078858813709041da809b032210b411a409b876a026c04a8479076a0eec148805900ae26043dd823484830ed41e083bf00b2026c04a8473048100760bd819b02be037c00b800901a20ed404d809500b2015c00e800d050e322c0a5833708e608d4664839f0fe212ac0bc43378012037c02c8057050e322c0a5817b0336057c06883b5065e1fc47328cc8865f141c0bc428780ae037c02c8b5b0336057c4c08017076a431c11a8cc9032242ac3dd88768337057c06f8017076a026c04a819b06da0eec23c8882833701fc0af907b00b2015c06f8981002e00241da809b012a016c00d828b197632e46618287199211cc0cd84070832322c663803702960d8442c86d50dea1d341f183e509c2172c4738cb7016e04b412382ef043e32f2143c0df050d0a2e02c83bf0782431c120c1ff1cad057e06f807f002e0024120828b02bd0a4602c853317990a2e1e0854100b20a2c0ff8e2a85170f041dd83b500b20a2c3fd805900ae26040cd81ff1ac50a2e08e80310a52052c1b8415f848214d42a0805900ae037c4c0807f002e00241da8b5b1972332c145823702be0a44645415f80b2015c4c08095001a066c832815f1986101c20e8cb706ba331c05b814509c60f8c3b4812e8523016402b80df130209045ad801700fe0a2c11b85410a6a332c65c853b0a5200241da8019006e052c0ff8ccd0772330c148822106420c4c18e8c4716c2206409c86d5094a32dc37a8f4d1aca138c663429180ae037c02c8b5b130201fc04a8bc504b50a2e1da8aef0521090602c80df00ae0904664828780fe07fc852424181be005c1e08059077e0a1c72b423580b2220c1dd83bf1c91055e28184b081bf002406f81131029037e00b8009102a044406f807f0d8a055a0d4c1550115055e1da84dd01a20ed404d809509be121425885050a06063c23989ec81bf01fc0ff80de820b120424e40df81be0ed403f80170012034404d809500b6015c0d4881502260cdc1a2810502ae335c6718589113e22641ca8473099e14d444284b720d5055e1da805b00ae200c67c8589113e16ec44e410582260ed41a28337016a015c2c1815715de0cbc6718d2b06c2041426785371a3e34ba082c05b00ae33e426e90d509660d341d98d170eba0a947b9810482af044c1da834509560dbc299809500b6015c00e8019001a1a4c0ab83a10a9639ac2bd866f0516327c176835306360c3c66b8cdb011604e41528c8d1039055e1da853302260d14255836f0d2602d4068809b012a016c02b83a90b42154c0ab84cf20f609020abc3b50a66044c1a284ab06de1a4c252805709ba055c67185350469055e04d8095003a200c29b8353031a1f440ab8f6909de296a1d4c58306de14cc04a866d0cde137464f83a906a606347a382ec8753016c02b8cd719c6336c20c8535054a338462d906a868b0dbc299801d001a0e8c1cf8e0b068a152c4a384da86df015c693898e868b016c02b8337068a162467c880319ad0d1643e80d701aa20a219bc0571a62200c67341a98352002206fc00901be04445d683b50012037c08890ab100a129c00b83bd077e14cc03f8057080e0bf41438c9b084610cc6968337007a07c46784337802e0d8402b83bf077a016c67d8009022242ac4b780b500fe2f140f887f919e241843ba86ad08b90bf601b883a81bf005c1df807f01be437419b40df81be005c1de83bf076a14cc03f8057068a349c17e81ff1936290c21981890fa10bf603f83b5002e0ef41df853300ae007400683a105fa0a1c64d42fd9a4e02540068a43011a06242f987d081bf005c1df800900fe037c17e836f099e0cdc29483b5003a003429b83a90742107c2e1887908a622041d5889c883f0ef41df80571a5a423c20584b710e90ea603b83bd077e113c02d805700363da42fa85ed043207fc2d18cfa86df43741a2c3bf066d0bf61da832f05fa007404d8a610012005c03f80df095614cc34983bf20f60cde0ff90a2865f026c00e800d0842420c1d042fd8012005c03f8037077a0efc1da8533016a026c02d8057003a0a1c8518cfb0a6e423c25b824f1a6e0bf41ff85dd0b450bf62108344850f07fc03f40df806e01dc1df844f076a14cc05a801d001a0e8c1cf8e0b05fa0cbc19b856d09b612cc1a2841f003a026c53080d120b2150c25f84c30a2e193c857828702de206406f4345803a026c5308407012a41641a9818d02863d1c03e82ed0db20a743758104866f0ed429983bf003a026c03b82fd14c200341cf832f077a025402d80570036428c67d905906a606341908315042e168a197c3b509bd0bf61da8e0b003a00341cf844f1ed2137a120c47919c508f60ff8826846f14ec3494235900e025402b8019178a1a4c12d8321047a0c4c09c8c8d1062209441684b70b7634d20eac53b08f1066e299819a81bf034402b8c8d02de1fa203fc00901a201fc8438057002e0ed402c80df197e0efc401908081bf0024068807f210e005c1da80570226075406f84b3096e343c29b84dc83ab015c00480d100fe)) (q (ReplayFast.packedGroup 6 0x233646d89b105a62332704ce090961388e711827c8c4f189c2b34e898cda193c143c555050d20de32f88369d07155c0ed85a09d0306b47be4e7d9e7a0e242584e7795220b544a045698f521cac142827d01a218ac2b484b0830b0c546808137030a323273ac19b058d39be0dd81c70055399633781dd1a1715542d047818b8a168228ec25f0cca1e020c2c137005213ec3f4848d0a3a13cc685818507fd398644a8ac899ff09a46708315109a0ccc172819b192219c467f4e5191ba1162541c1c7053120de12f82cf0d7e20dc2b087d704fa158c33c483b84be0b3c54146c18cd61b02350c83b0d421aac5a04e4b90be05ca71cc25f059a2cba663c11d198d388e42790429c3b290c8214c81990210423d6c7ad0841386e2fb86929147035c4514e158902205a648c26f1922168a40bc5b7102d338618a802519c10216042832e9c27097c33587809c23049c0b9456986da15a2488c50d0a1e2442707c5470ba1383633f90671919382e1f78274884b10940ba4e09954e0e2413a48438b6e097c166846b8362210a231c46308d536f628281371b792e7e1ef8410905b0ddc06b82cd105922561ef8379020a22543c181270f662e7c185482d836220b2703c379020a15ae521856a9b7f004c0128dbe9c0b097c2408f949c0705cc0ba8e01809603d26f7c0d7105937ae23f88369bd3123c0e04de78896147a6f1c4471185373e0e4857c9b8f123c3274dc58882230a6dfc0f51a6536de699804f02ed2cbe06b8b2e9b57111c1ff4d9186e63e1a6bbc54b0af9358e33785a09ac31f6433c4d598df61ae2699c17302ee02840464d2f89023d02695c01300520e7a693c1cb0b01348e2a881bd0afd347e2e38578907b141c2f8808510790e6628385f1002a02141cc8aaa9a2f111c2924d1584ea0c12685c01b013934060388021191928a632c865f0cb628a267fc33302160af267ec6130b3533ee0f8835899e30c1c184807304e933a60388073061133860998c8c84eb09d413b802a99a701c4037817695572aac21e485d839615f2408c87110ba2044166800899a30d8c1ff4cbd8cde07742a585c30b3932ee0938f40996f19442f88bea996b405c1ed4b31909a0ccc5984cad84fa1ca43c5483986c6100a313c6271071328e025808890f3034c43c4c9f909e404264ec549166d32460cd8304991b086418548db859e0b6446d4c8ba02e10fa638c25f01a60b347c9814e98cf03444064c5f8aa206f42bd4c478cda193a61bcb6d208522863d68896902f0ddc45087ad902e1eb261ac6910a0204ec1854c1f8902302623f8af29807141c7d34bf986f222525f5c67f1ab12f7e1bc8fec8f5f07743d74bcb814202225e0c0d511a92eb631886350b352e7e1038c7a97131e843af4add95ba1eb25c2c25f04f92db6427828496cb19bc1614b618cde18b2459c0d711652cc60cd85a2965f41e47214b2b809a0242593c25f059e09f2376c4fb062a1bb24cdc9af0d42266a587c27f15ba1cba57bc5490c0a173a577cb430d422ca256fc30f04de0ccc18347af8cde168a250c7ad0f5e1cc43c284a1050518b60ee85a0894318b42504add8f0a128a4f0c9fd0d42278256bc44107fd2ace336859a956319fc7b14aaf8cda1692556c5b50b72270a4a9c5b50b72254a555ca5b088210fa553c503072e3dc253cc2e9057929de53c86a30d3a29da53cca790d522c92552caa50d3e1a745724aa595ce1a945744aa393c62a8c34f869d16592a8e4f18b2f0d4a2cc24f1c6a10d561a9c5aa49df9546277c34f89e295471a8435589fa951f009c00a80f494fb00947d6446b88d6027253dc48f0055290e3c287ac947f152c2e1859a93db0b044d2c0c5027525d63ec87290e3e09fc316849e92af02bc23c49478d3e27f2473c1c50b0122be56f85ff15ad22ae2fe86051559229e2fe860515b1227e06c80d7117d22760158277113312443274895890213a43c8849c9123144457b48878922041c7ec48858e561e52441c6310d2522062fd8adc9027098440948318f021ee42e946af91021ab4357883091032204350869f14f5220654786ab14f921f61bb8f8686a70d4c5594879859e203243bcdf11bfe1a6c6fd4875a06e1a7c34e8b4e90b3216434f86a5115d2166455869d114d214634e86a513f520fe414869f0d4a27f241ec399087d20ee595869f164d20c659786a314f520b66df84a2905327ec34e89f8904f071c58747e1817a1f82412c12317bd2076221852486e3113c1b84819815a300a25cc0b7097120561e0883e901f194c5e541b3806606ca403c5ab209d201623f8f98900700bc4d2476989f61da235ac4f70d69200601b88588ff7141c85a47f989fe20f23f8c5a920211fb605290648fd313ec7bf47d585d63f4a3e8c5eb1f791f1e33f888a8f77230c1ff848706c612c2297c52f02fd1da609b84f08ddb04dc277864d06151b160c4888e8d6b04dc14545a384de0afa299c00303ad135e32585a0895715342f5857a894f19341614485814a023a216c4490bba1842213cf0b1e2e173476f442186f2410a20fc6670cba198c5a643d3925a240c1bc890a875316dc2d885bb166d0dc61df89a086df0d4c55885fb15690d4e2ff85fd15550d36185822b1f050d162d485b70b6a2aba19bcaa7154a2a8a148c09f18690a2e24384ee850f155c015424191c623541678940846b) (ReplayFast.packedGroup 6 0x2266338889893330384015499184d609b4015491f84e2247a3e7c04f0f9d24e6246878e923f09cc015491d888611ca488cccd096e34a2461ca39065a282a450c0870fed20b6450882d1cee27f2450c8f515220b644e0482d85ae20b244ac32511e121c6488891f0a22244a421c9250a16247241dc329064e2812060c0c10186193a408c5ef0cf61a4a3d6c65914311e6613982be8f23141c613478f89f613b2360c26104be27fa332c32d108911ae24a84ee8843196c58141058d3a299200dc5010d2500265518501062a19fc08286530d2617dc5518315208e06243d68aa30a02041482381890cfe194c18a86930842133c00d800910a221d42a3869d080a3eac23586a5146511ae0d8865f10761a942418b088843121c210401b8cfe2a8c28081050ca60c54823869310e2006c2fb432f9c92330c1df8e4480372a8c0c483150f5a2a8c26a8811003614043608799099e202446d87910d89006e55184cf003611ac4d38b1d145a2d4c58289390362199412f82cd195a0cba235c4d5108611ac3c7869f14620b3449e478f946a0b344a0446b8a8e133c26a879708d6286434f8a31160e24f412f832f09061e3a235c9af16aa28d42db846a90872c844cc8a1d1246210c54f4871801220fa361c66b09060f7c28886c3065d1e663268aa7026e1e62436c6590cba2c2242fc6590cbe28ca41bc5ab0b6a27ba416c9c105b623522e9c2070ba50e9e5518315090e04dc6468029074d1ffe3308b00874f140435a83a709e51e4629384470f21174e1ee85d28f3319343ff8e0b09e50b5654682d512791e46325864d01d212bc1b582748f1727e42db89c48e87151c2e746c18c9a0c546698e088013041418a826901d60a5417580088a3b16b45a44009820a1b04134831501d60a6414a82c919c2340455186530a0219fc34985f71362147426a80090d5221b2360c105062a2a8c32985010cfe1a4c2fb831504d203ac14a82c9053233846808aa30a0213544d8851d001221c228ec1bb1cfa39ba082c10510e90cbe288832e820b0414352869d0a3a1b043f48a328d83041455286a50d3a2a8c28e81890a020c5433f87430c9a18e4134869313f617dc360842109022c8a3a1c105154a1a9434e878b0f3227ec3a18b228f17041455286a50d3a2a8c28e8501062a19fc7e785f700362c8c240878b09a61e4455c478b927e06242808b090f1612ea40bc48108fe2bc23f4caa303120c543d6c33305d20d623ccc137003628523c8c3770b7222823a1c4810d83151c41b446b84be11aa28ed045020910967378292865f120c7c54105820a18e45518501062a19fc70d8269065e2a9443a8aa3030a134c212866309021e5c1bb8817093a06c44d5442593ea27e44ee8e1513890cbe137863904ba19345518501062a19fc82381890d262a9421088751546062428083150a8e1b0450c879115061afc3e4877d0f32127c068832f02e610bc09387430d89108618a8137084a13ca082c8750a3a108408283150f5a1fa4416889513222a5c1bb849d035a06c47be89c8905b0c5428e810508422a8c0c2879115951fa655184d308411eb65518185062a2b2c53b88950d4629b228ec421020a2a8c0c28ce113262b8455e8acd07be14742278a7109a62a6c1ba84110ede1ea482181ad03623df44e9451d957a2b840c28acd07be29c40c486c50a36134c51b88c3121a0e7454d83751e323a5c7238f21077e04641de8d1b1dee080c79141858a2e1fa2082c42110ea1eb482381851546151c552810508d2198c240879706ee205c24e84c3935606c44fc4105954606140c48ce10a020c5436285090986134c51b8e0310be049c082899913ba248c50e882d153d041624084e70f2a1bcc08283771576283c28e89c490bf21341998e748f5b411c0c28aa50cc6195455183151a02216446d848115460c543628509097e130c2698e0d024e139c3ca86f3020a0ddc3cbcabb0d3e2ada331c7911649127670e810488432a8c28083150cc6411c0c4879710be10845828ac316a62c7423f83790a2212743be878d09ce049c56f8a2d097624e2210c3151596108450a812719fe22541bc899915e61eb44ee4cff95822afc4e48a830a22139c3ca86f31c862412210caa30312140418a8cff1b7e22541bc8af308fe12743c187ab1d0210826dfcac1157e2414509851109752b2e7308b24942b2a8c28083151b7e323242fcaa30cc6411c18a8501026e217a3cbc663208e2b2c5748ae1157a384c0938137159a2a0c28883df1e821e5c3d98c7b040e213450a4e139546140418a885f9f0632347be8dbe8f5b11fc0d887ac8cc721d4823801b0d82217c541866317c71a7c58346638a8e2a8c0c48501062a198c2888aa50d3e26ac749883f0362384c518884d15be081c09384e717c61e5a709ce1304be1e543e484e70f0a049c7254e9395460624280831519fe24f425d8a3090bf006c3c8c69f16411e2e28486c508d2136a360caa30312140418a8b0b15d22c945aa847f102e2aec23486c50a12250425d8a3519fe2b7c4fe81270f22390a25dc47f0cd603f436084bb024e1e2c0b9871f10bd2866331866514313a3624186c08f231e442734e8b812e149a00dc3151a022a8c09b8c8d1f1a006c04e83eb0a321da250aca150d822432538ca710d5a2b92541c48109062b2a4d8c0e71505236e23684650139))) (q (q (ReplayFast.packedGroup 6 0x22b6850869d115941f61878aa68827104c1e184149e9717d47a54e8586220c2272dc6410c96166a20bc079082d38d674281171c6926862d383c11341372e83e8dba9aeb35d472d81491b9520ae4158b04a147169c2a58b60a14322a434f88b09ae3192c2be48359ae220d267ec64119f9135e32084d6a13734fc2b18d48a12b1494847c4f509e51fce04c807500e61fca7fac14702fd3fbe25783a28613094c17c42a780e601c417482a7061e0c227abc5351ead0c46039807106223fd2291cfef0a4604c2846c11919bd15ee31e86410af542262f8857890d30c5c43440f78a060e5407b8e4a98e7009c249813918e5420e1f5851909d942060398075167941fe2a881bf1c9541ee1bc889693cb2de44f28c82a0cb41944e950798ca6136a837c69d13f518b631a86310c5941ae34e893ea0d316ac49949e5877e31d241bc83713ca16bc4f3506783121362832c379139141860a190148a3f13ac28f5059832e075a829c44708961782827c62b04f9410e03287651d693d3620e80a51e9940de35288d0a06b2f743a74f539ea63ad2818c42b18dd405675a840b21294006328865315a52b6e17482be95b316bc496494d92c2035c4a64ad395a62b942d48ada92e319443298971159f16bc2da8ace92e31944329892995a216ac56c487192e216a44bb484390e2210c4944ffb8cde0b1a7fcc65306422fd2589c01316253fb602580909fc7112c3b04fd9874a13541d041818a5a06027e9c68d0d1e05d27e8c6530cfa13dc3494e5f89ea140409d409f8086027a6b6c04d1ff10bce196826505e5139624184e490ab35b442a81491cbd3f1e2f885809f7b10740258ff89f5702fc06184ee9bab14142584dc185ce2f5a6bcc68b0d1205ca6b6c14b10a935a60a581451ad1347e2f58d1e913700d41af840d2142018a41ac89b1a9520be41a869f105d2cce3098b330c29226e6ea81471b8121566bc81451ad9212644d8849036221527d3c03300c13e9601280ee9f331a744984f958d3a3cea7c9c69d1f231a944bc41038172040a7c6c0c101dd3e2e05c812e9eff0c6c0ba4f71888e13ac6b74f6389c2111c6b74f5d89c204ea7adc1a7042d3d3622084749e8f1a4c21480b108e93d161b083ae9e8300bc0304cd18882334279fc9410d3e24f26d8c3bf1b613c860088f209e771a9449f4f3784ca0bd2797c2cf11a13c9e08f817b194e42345784f2580aa00ac1c58f029e43009c1d04f1f917a1a9445d4f1d9e3a223644681009e3b044408c8d448dbb1d5436e4f1b818a042a78cc04501e9029e05381929c33162470c83ae9d3717ac74d4eef8a963bba787c3f318e5189e31186269e17097c1678b2e9e0701540e8457b85261a3c2bd4efb81d640b277ac44707f92c6632a8b189dbb0c5c76e4eef8b8615ea774c31703923b72772c3fb09d90b961728fa09dbb0b945eb4edb80aa29b23a2c74509cd3b6618a83070c720c240398beb0bda17d47cb4ebd80e202bc7f14ebb831e063427f8bec8d730d7c02086b89d7300c405b81451d6f04bc67f80609d6b0d841d64eaf816e04ba1a4c3490d253ab61eb80ab0a6a2472755c5dd0c253a862f585c71e7d3a6e2a685e2851713dc1454e998b8a167a74bc1270449343e71e907f1a1d26a618a830682fb26a40be4e9587763c9a718c5051f110a7e150829f1c6139b633882e71cd93a4e25b8eca9d03044c0888ce69cfb192c31e82c2980f00cc8308c069cef40d4031431386263cea73ac5ef1e8939ae0d38da89ccb044451c4791810e1e42730c5c51cc9392e2f88fc6960713d4581446b89f611aa613c5f3184d29c61888a70887302f4085443788721a3421b4b3b878a00d40304997822e37441df8f731676001c00089969c93014c7c280f09c8b01140364e1d863a070c1494e1b8af2317c1c94e1581b20bda709c053073d3836057901c9c173e947c882f68e03120406a849f0e023e9242ec27304e219bc735854b1cca0e4c42e891e9c13087c1224deb8bc6295c2d2443d80de01d421e4de9820e0b0a6e3c4e3216136fe31f8641019d027e04f808c9a2f153c1c5857899a713ec6694d018c9618f41604cff981e1b2a3ffc6590ffd33862cc864e91af0c6c0c48c3c864f0c9c46b4cd98a32150a669cc2d013932b6243848b1f59309e2a881bf0af5302632382be96eb014c07a4a9184e63eb2192c32515212c76015813319e127fe247836a884319c46e3441f883e10820e7c1cf13fd2c661339030960b08341134b038a2e3fea580ceb11b2e088c76f4af1994e33648448ca4916f22dc2e84acd8a9209846f54acb8e621f7c33c4ac3871612242584aa780e201cc1854a7d94fa085a536c07514d911ae09a846a953f12345ba4a9b93161a4a54bc20d05e52a0e01d8b1894ef067c10e4a7184d20a524c5c98b02e929b61b1802a947302d4081436986d20ff20cec4b1099e18fc326848b1e7a067450ec10b058522663288a0f0ca222646f447ff883e1ffa4ffc31f13fd286668b84f2938b27144d7432594ce0c9451a4a1584ce1ec2507c26716e91ec63d882bc8f1f13ec24a81350f1e282e6d584f28f1f13ec3c784ef07fe04d40d14a059506302456649ff838226444ff48c38cde247c327483b9076230a4ffc0e1052927d6018806093df0b0c4eec0c90c9d27165a9820d14cd2706799908f1e6d26c61de83c91a11) (ReplayFast.packedGroup 6 0x351c1468d42899702c480e4491888e147a1a6c52908b1087e2ee821e85f72d646a842e198f234ea15dc6cf00cd0aae34f851484af16346a54131843e366c10c40cd819a355412b81e303d207ac0f68d3f1912354c09585bd1a9d03366a58257004a17e41288d47019a35341b08131056a0aac69c8d4503d607b46448d53023616143b241319a9607840f1858321da07b469f8c89218a354a066c24b1a8609446a385f91a9604c412b801f004a03340f081e321da07b469f8c891aa637342de833b18f236fc6a78259005a2e42066c1310496350c2ef82511a8e095c5c08b7f053a09cc15a82b70556193c69c8d45019a34ec0f181eb1a7e3224019811b0f7904c612b8019003e04c46aa824b1a86066c1158d3f03da09540f58d53013a32242de82e11a9d04c612b80b3004a0bec222844b0892353c6a58d511a9a04c40f0829d069a0aec69c84b71fbe3dd475a42bb804a095c09881e117022dfc06280c905760ad46a38e6b21cd0d361df90cb191104c617d8d4b089235341b0844b1aa211146a782570166009c0088019003e2e045bf85830b2a354c1de83af0eb2303c24882ef04ea04c41a680cd1a75124617d8583089235342258d511a96095c0598025043e350c1248d47067a229414e8c5b1a710bee12b8019003e009404e82fb043e350c308852508290bee00f801904ae009c0088b8116fe09d417d8611069b165c67042fb804e0bbc05980c9092a03342488d3914b634ec6a686170b06352c29185271aa1095e6a0824f1aaa0bec3098d41048e350c1268d4704ae0c0c013801f0032004413a82fb049e35540128b8116fe176c1a68d510bb2124444e84cb019d176684a84950a4d0d366a082471a86093c6aa85dd1a9a172c1268d4704ae0c0c69d82ef0166138c09886fd0ed60f9c1b08d4a84af350400f82fb049a351c00c809d048e350c012821704ae0ce217dc0191a82131c6a782471a8609346a3824f1aaa02cc0128b8116fe112c6a882fb067a2e5c19c821f053a09cc69e833f0696176c29689ef05723c7469c42fb849e35542248d4d1a960d842258d510032131c6a782471a8609346a380b3004e004400f82ef04ea0c0c17d8d3b09c604c437c86fd1fe21dac1f385cb069a34fc0cb86b70066322410090cb218d131e1278d55088a2f4a0afc50917022dfc0af82ad202634ec08780b3018e124425984c71a96193c1df85d91a9a3ad43ac8c0f151604c22ecd013004e0ab4087815f0bb2355412781e91a81176622485d920bd04ae0198d4503da354c85083c905c2018c7aa86c90d9e02b412c8bdd1fc21c3c69e81230e8e34e40808007025618523a3cd451a7a048c3a38d4706821b5c0c18d510a523e723a3c2b5067504066a28c210202351c14e833a800309246a180730d922f740038001017209346a081eb191204ac0f18a4d03da07a469f8d531a8a0b8414e8f55029e02b469e42e1805a352a0a7c6cf0e761b243a3811706822094170814f05b904ae2c1812b1a9543c60f68d52a1df00cc20a50ed840207ac2cf50dba1b643ae0f68d40a1b7160c2c690daa1d309346a350e78492350a872c6ad14a943863a48458a1bf0edc5b94e19883211d263dc4fd09612fde1ea8bf68ec707a46a246ff8496355429290dc8b7b42840588f55088a11046a58d551a9a16140f58c8903c6431469f453387821624299441583c634fa016c0330792018c36987490da21e84364876317ba00b46aa861b0b0a40bc22f845b0b7a3174525835d1a9a1054223876d1aa21dec287860b049631ea016c0330792018c36987490896354430f802c86630d7c1f2414f829e1bfc8058c7f0d3a0cc2706c1eb1a96437c1008d532142015c7068e18a1bf35541278d409c3338646a74b89971217022ccc5891a95149604b80930a4a434464445259a9616546a980330782018c36480ad1a7a02c46a780971fc22f74019858317022dfc6a583bf18ba04ac03184b3000e1b3c38782490496351c6aa85970b32437c69c8117096e04046a8829d0676149419f85290305437e15a810d13bb031c4ee471b8e36018a86ecd4b015a34f40548c890162353c4cb84b71aa2092c86dcb591aa943661a5833aa1af045c86ac1091a71430e25984b7218542562ee90950a4d434e1df85330b061852868c057015202723b2c3c1075e1d940334bd3848e2f4c6a15033888a14d429247c18f8240ca867cd45055e34e2866c0c5146d432e1de82011aa5431e1d785891aa543160198c62a187043469c509ba1860eba70cca4f1a920d7486281f31a7e426c02081fd1a8a38640f58d40a18b0efc1db8c89149e3522861cb890b79430618183389f3b13142924cd18832334247acf9d0449238e1908216912b08e43e745938a6e13322c8c5930b210206190808102f121561498fa100a203c23f7c8550fdd20ee193889511e90c9e19388e2864b20ec19250bf977a088c5c150bb913e243a85cd0d10246046c71050b786ba40ba5e0c6890ca6150c26f495d98ea163461549498812116a46ec8dd08b5236600383ac853f0b2414f8844917322e44ae80d712910c9e19388d8913f227c5e0894ea16b032c09c4f2781563912653cfcf063603ca650cca715e23c9c6508115197142be1df83b71a4142ae0de84aa9047152441150a58be24292854c48101aa127a850c8412141429628183950879)) (q (ReplayFast.packedGroup 6 0x454657811b1bf1045608a81131a190cde576850f16190ca61878358834b2a8c15a8fd7057a04ec7ea81a504e60c3c42682c106b218c429e8bed04a62222193c26f15210bee68782fb1c52046c67242fb8246046466541a5804a0694426813885e718fc32682c085c3194484542b586363ea2157c5530a9a1722150c67b20421aca146c3df1902139213dc0d91da2128a12bc31f1ea108b610682f284570fcc5d141d7862a19fc3298bf483ab17d4450415f8c9618f415f414f8be60714777412b81e62bc2080c32710760ca419688e4800b102c271812f0dfa1bec3b586db07c6001403e40cd862e0b9204ac337100e0d1455b405b809e29b202bc60f0c2a11242f3402d87da17b4620400180b634e404a8d41000200b46a382a10ec500b604a8d4100b634e402b8c89025634f408b802d019a078c69f80330dfe017c6a186c9034a3f840a781e904b240e40804001812a350402d8d39005a00046a186ff082900060008d47012a350402d8d3900ae32240958d3d022e00b406681a5029e34ec87787bc800300b40588d4f012a350402d8d3900ae32240958d3d022e43bc02f86c9000242f20a7c30320b640ac7d684fb0101025602d8d3900ae32240958d3d022e00b404a80cd098e093c12682471a9e35546a38d43029e351415186ef0d7a057c69d830320b6415c0a18d3f1bb24164296858305f5057e02d8d39029e3514151802d012a131c6a78057191204ac69e811716ba1ef47b980330d9e34fc03381f50792354a0a7c24d1a8e43640ff8d5300b634e402b8c89025634f408b81f11a7e3f6c3648fc1053a14cc6a5412b815a00b205dc5370921016e02d8fc1005a02c46a7809700ae3224146829d017635041278d5521a6352a05dc0571912078c69f8033005a015c644812b0b0602c46a78595096631746a5405b805a02b469e80b11a9e015c64480cd0d92352c1df805b21ae019a02dc02d0162353c0568d3d0b2a13146a8852d00b63504384805719120ad4157814f1a8e35141a0818280b71b2401680ad1a7a02c46a7859500ae32242628d4b1aa20efc0338123049a35140af8d4680b300d41e28062805b00b46a990eb005a01640ea851280b302ec6a5805b00ae32246a783bf03ae35341158d4300e629647aa8d4100b2015c6448a4b145e1b4c1df824d1a8e0d2c1a7908700cd08ae0168d53048e43aa02cc05b005a354c02b8c8914b2096c02c81ff045634e46a28d3f054617620ebc0bb00ea3d546a0824f1aaa091c7558d428177352c02d802d1aa607d40f68d3f1a8202ec28941b3877e018a05dc057191200cc06681d50896353c6a88c5d077e430c14e85d880b700b46a980571912016c6a081ff03ea351469f803304ae352c2c6858f0b16075c6aa81d504b6353c11083bf21b60b840318d510d921b2c5ee874d0e2606cc13d822d089235341b08eb5180e12d425b86df0c5e1ecc05d82470a4508b62c68d550b062e045bf86110bde091c349822d1a85095e2168d4b03af00b402d8d4104ae353c19f80571912354c0fa8d3f006607fc6a283bf21b6018c6a886cf0e1e093436b81d71a8d10b6348868d00ae32240168d5303ea34fc01981ff1a8a016c6a0842d04ae353c12d8221048a081c6a5858d0b1e162c1df90db1aaa018c1708d5108921b243658d4d17ba1d3438983611d6a06cc60384b5096e09ec36f862f0f6602ec291ce0f09c60f9a216cd4b0a46353c348868d00ae32240168d5303ea34fc019805b1a82160c2c683bf21b635540318d5104b61b241228bdd14b210b402c8d4d1a7212dc75a452380b63504016825685c3065c0198063036a1c5c368425783aa095c6aa405ba1e200b602b8c8921420b842c185991a82016c29181e31a7e352c2c28d55099600b22ccc59905c30b8402c805b1a7235042de85db10b60a941518d4721b235122edc2e100ae32246a583c10b7a016c6a080591a720a742ec8d3f03e2351408d880a8b7b015c64482e11a960f0402d8d4100b2169c26b85bd053a19bc16181f11a7e176682c80330e3516f6170805b00ae32246a080591a7216f46a2811b05461fd22dec2e121b2016c8748d4085c30b842d385bd0b3e42842ec8f548b7b428402b8c890b7a350429185d983c634fc6a58057191200cc6318d4d088200b60168d4e8b7b0b84289c24f1aa90b8685080571912132c6a7809d079211246a58d4d14961d7c51786bd0da6318c0198d3f03c6350402b8c89019a093429980671a8e0a7486b833b03af0d3c69e405783e634fc0f58d41032e08046a990a11c1a34f402b80cd21a2131c127824d048e353c6aa8d471a86165c22585991a9635346a883bd06c214b41d7875d0ebe1e7c35e81d7053a430c28984e305c1165e22490d08b2b03340854525876e1f9a291c12b1ea9053e08b8123219d04ae0568d3d0256048c3b1412b819a04ac5268d4321ba4352095d0f10162353c0f481e31a7e053c69c82b51a8e09440958d54829f02c46a783c903c634fc03386c91fc202b469e81e91a8a0a7401990dd133a350c69d814f034a351c12a902a8a3f15342bf40af815e11145fb428d819a04220eacd53088a2e045bf80b10a3e160c1008595191235046a585c508f207540ff8d450a8234f40918c3b1a920a347a3451f9aa6111405881ed1a8230cc5c08b7f07aa11d423c85ed046e0a361268bd3048e) (q (ReplayFast.packedGroup 6 0x3cda6a1c5f5010e09124adc39b12b612c26a0c09110ce01342644d3f8146096a653c85909263b94015455b90b2156a212c85908491bb63478ca6842321643768fa30422124a69ec1530319266642c80e7133132a601282111f59047e66e811f023232a421c8cc293bb277408546ef8dde324a69dc3bb1da934e666681231c5534c68468cc49a53046c08c8ce686fb0d741be4d278bda13fc7e74d1f9ee63742289c0d50a25202e1bb85451015347627b8fe89a3717cc7fc487f8a2e21fa3f6c1730fda05ba3c1c7830b52151472e4d0f81d60c7c6ea8b2d8c9a0a52558c5450a250c2e1c78ab0842b1934249821506152a8655085b716590dc61b88d311d2a3cc258ccf5b0bcd0dc61b88b191a5103fe2f883950a0603fa00cc027003229844138dc099ff33fc6e54d0b9a1605240a38dd69a1700040a28d7e8dcb0a4480b84ff0dc928f653185b714793416038809c99ff35d40a581451acd339603c800094d70e8c1cf85f121c529a66728a690d4a29aa672c6a90d5a2ada670c40f00760edc1ae8525206a0dfa458c8411161196632e865899973cf42584caf96861a7c59f484b8eb21d441c044958d3a1a945634493892a124c01546df90961b7c6af840f1ca90a86150820a991310c46374a7b94f633fc5fa4911922234d2640c0731ed531e61ec8dfc98e700cc5424301860242d2503ca070cf12a263298a8898c70c3c1824c5b9e563b9c2e68f22987310b445d80d911a130d64bd869f12ed20164028b0698472c1c34f8b0a98432d345aa85a91685267e4d189ab0b52267a5fbc29504da0422081cf7502052fd6018811d00bd2b761dd8adc900f1b3c02f431d863a070c14d47f5900e1fd256ecb73006a30e2530c2e72059144e1bc8add0a2510d62238faf004e298203fc43b00fe10d23ddc4b50f752f4e2248d6e97372b2c17b43fd88920ff24b1c89f2176258c06989d4970f007c0774745825212043a28f368c2f0d7430b49d39da23e6a4a6cb87129a035406989d2970f243445e80d911a52ab61a2893c8f172ab43c54b819bb63a047154b7f824e3f0a5b6cf2109612d1612682491d7d2cd625190770db92c0e09c8b0292a7254c4b54a1b827213ca32cc65f0cb2286a599c7ad0cd628d258ecce91f2d159613985648a4707242914b19877a42ba316c5c50c590fbe1f78c728f1f00943c740098abe0022198c40906612c361e488ea88f302c423c459780ea165a578c0b104b52bb627a90829563153468f497192e2400254fc02f00c52a463368d0a951711247554a7b828a3aba483c4ff120d29e627b8f668b3305842cc4a4b87ae3c9a507c5eb173528260529030833b13f40ce49f7862a2c724f7c27313dd0c6618c8e088f1f00443c7498b8d0a262a4f9c4f518691f8600887e093a3195450749cf8cfa2a7a20fc659083d26261878cf08143028463741a9814206a24b4c0511f3d238e18a88e28743013c1b18423074124262208e1891cf0d1c34948e5877242da253c63f094d233e8538f009173152c810859a914309943e6480b901621f2299c5c70a6522762408f9b09ce22660688e109113171c47346f98b8e1be242dc1dd14f120ee4f9869f13ed20962fa8ab0901739743c1415186f211fc06a8150829b03640a642d78ace213c36e42d1964604a44bc42cb859626fc4fc82d113690b2e1658a0905ae28c2165c2cb059e2a32403c807169218145a748078bfa17fc5a247f5969a2d542fd8b528fe338d468247e79d22390408b8d1288f3111423c47bd8f6204223cfccd307f2027236bc4af0dad1dae0298fee8ecb0b9c0794763815a064a3a3c0fd05511c6e02984af1f0a03d236ec261050516465b687f08a4f39fc717811719e5147e1338898899317ac28f44bf80760df436e807c887f06c43d38729209e159a1b4c5b70b6a2aea006c8590e360964006428f8a4e04dc19e400d8e8e1d8c225833b06720c5409b813302f2149c80c828f001a133c73680f4851f2d6438d833b08961d1c3b18339026e149c338867f04de0a3c3438c230c9e1d1c3b18339026e112c25f8526851f1d1c3b18339026e406419d844b0a4e0c540bc8303026619fc13780712042154c40785e706d2236c21f805314da077c0d5828f0ce219fc137844b05862ccc26480f50caa16421b4c36907fa2c64547476382ea3dfc859474789f6140480c471b88963dac52c807116fa3dfc40484fb20311c5e08b89688e27047475c46ff8a8a199c31746fd815a3aea37cc38d1f8d1bbe68e840b1a351b7e4258e468daf014c54783a2807300bc01c803b19d51b46009802501e11af607380e1050d0a3e147903e8d6f22e435b80d501b2233a35bc90901a6273a359c0a1011d185e0cc8d59170d184622083fc836726240d945df82ea012c0b945dd80a201340bb45db818629ea2dec0bf0275166605085958096022a28ec4491af50ea62f7825a812b02541d4851d0b7216cc59a451d87522cfc2af83a90a39163e01482168b173db42be456586662b7c06282e9058114ce70d8c5f1eda0e4c69345239f62171c6b842998afa1604325868f0531144e1bc8564872f0e5c0ab42e5862e3b7402882e48a1f0c840b944c783ba3a6225ac027002a03ba216c42d01aa035c4a5442d92be034c4e8441580ea111c04e434592ee034c4fc434188d23d7a08ac1151b6a38ec0908cc8822b) (ReplayFast.packedGroup 6 0x3a414081ad0b15104e4dd8a6b0ca62a8c27e8aa9179e17dc4d085bb00322c3c34e8677107e21d44bc893f158e26b440f80790e5a31c43b881270f76104c5914aa98b7629ac2dc89b3134216ec34e89fb0b4e29ac2dd8aa313762aa42dc89b31a3219dc267869d03120c6c27e8a65127e2c246a4832319f609646bb86291a4b12bc46b4d198b760064587c69d14652aa653589b5134229ac2dd8aa31376006434e883f146625e44d68ac700f224fc63881270f760b4453249bb8b4e29ac4da87078a961c1a4dac5bb0b7226ca46fc9b505b2237a4d0d0a105321f547d88815871609ac35e422d907625f44dd822d13f50f0e4d088151a320f0c69249b1936234341e08f0088270f7c20947bb89fa121c14584f30a321eea535caa5208a2aa45878e1909be07242d38d7721c617c47c28a6b002a0d8c175818914a2409426d8fd318323eb270ccaa9161e072417585a721c617c46bb8f85062e0a6c02980f09c2b049c03b8f7e94d729ac709804f11ad2cbe0798000961f412c58781ad1552152c2d385bb107e1a7470a8b2f127d38561b6837321122b1a587d04b155216ec2d38d7706da006441f869d0cee28cc12f8b0f01ae24fa708c4f514352aa634e8e11155216ec5a04e118b6a16e455c458ba142169c25780e30b150c9e19382c685c30c8417049dd82be277253ac65d0cb61aa453a4e0f818203c2534c38b14d11c1e1ca90888533072414c40198d4a1c1c00c8def89aa2a8a57bc3dd15ed0da628285a70be203fc7e380e306d1311e244848b0aa10066623827b21460062383c01918961a9438348898be62222597c2d91bdd1c1e552906b165e2a8c34e8b09208e035c16c82e91ffe3b8c3c38a650e0e0ccc56f8329056a049c0bd814d12f1364e2808f889aff124c2764d63841a04a47384d1783923702625c83f1dd2411a597c6a515460064597827b0b661a742698ab8988f16cc8244b2f8ce2169c54ec1dd1ccd15460e581bd00550a6685085a70afa0a642a7c54f0aa21af2534c54b0736230a530cbed0a850da62d38d170ca242842bc86490c8618f41b4421b8436312a28fc1c10a9e147a4f6c4f50d2526fe008808c92cb0a2c223895292bf177c0468f7e92a7121c27b8951943602fc279494b855a0b0a479c0450961230e3298d4d118522ee27686890c9d1e2e3ab83da855b099c156810b017a0a5235ec0ed1ac50da64b484b080332a442d585b504f61e2c00c8a910b721af41b4478b80322a442dc8aa309a629a235ec2e9188d006654885b50b56006413dc69d1695006654885b906d2428482282e9003207743378e610d7a20fa00cca910b6a006434e8b0880332a442dc8369208a2a44551801909aa09ea2b0c0bf027d09ee16c87af0b6a1a745738ee314c9006654885b5208a1ebc00c8aa30cee23b4436827b09aa242a13dc26108fe38542b0827a803307743378aa3152216d42dc90a1208a0ba447988bb0032254c4a58e610d790066850801914c21e2a479c96514c22a7245dd0450f5e2a442da8aa311e6254c45d895104c226fc26a895e937f0b6459748f3952216e48508a6106d11f8e137833313da2b7a16dc2db11e60b644df42db85b61f8a6b1c0e500550ca6199832895231a944d94a6184b211bc3628d4f098d209e28c84ed15da1b141fa83f915ad077e0ef8d62803319bc18f82672142169c530801905ce37040ee882705862a440854c478b4e0774548866f214218b45b084c70c86192c2a985572042184c2228887034601a410287c107b528760718cca8f5f0ccc17487ae8d7b099c06686bd017a0b0a4f7c9ef14391af66a98edc8bb70bac53882691efa06ec0e38d930caa19fc2ed8c471afe1af42a980e51c11311e2ed8c469c1b0c446cd4e0984d20c3c7be82eb038e3e0c5388d95817e03c26c9c26905d638726a4c26501fa1f34836873501a235221b4c69d06d11e5e825879686d32aa41b48ab89ab7183404e48538066214a3ddc7bb1b552db67908cca94a7294c09d85bd16d92e6e0698b9a906308344184c978ca638c230ece410c3a38ea3eec09703191bbe6ad8e2d044638ca2adc55b0bd11b7e36f86ef023636543ee840b0812363a3eecef7081e364a377c6ef0fba10242078c969b2b3654784840d1df137ae7d68f7e9a870c846a14ddb9b6a08126e6c2051b9701246dac0a900d922ce46588b29b37096404e48598146023a10ac8590429332e42c8cca990321646404d0590b23412249c859092525a642c8968931321644c4479f90b21e7a2c5c8590b15105642c84148bb721642ed428790b20a1a6bfc8591d111af642c86bc9aeb21647f2405b90b2016a3e0c8590f8135c642c8eda8997216426548c390b2230a6b3c8591ed9357e42c8f249a2b216468a4d5990b23af26aac8591fc514ce42c853293ef21644fb4cd390b2334a536c85914d9067642c819c839f21640e7451f90b2147a4c8c8591321236e42c88da923f216448f446390b2118a6a9c8591cdd09d642c827499e32164678439390b20e4a52cc85914b11d8642c876098ef216463b4d5190b23d62413c859104d353e42c8f6a87c321641f041c190b2070204ec859013911be42c846e805721640154d4d90b23cf2465c0d901aa232a6a5c2ad021d2f7e5ef8d609a931cfc74b81728dff1cc437f4d4785a635826a2c5531bd51d0609490a90e82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c5c58d8b078a363214fc29f108a38f41528eca8ba734a469c45bd85120c5c32a8f8313e6174c4b28cd90b7924864da89ba922f245c49085111275285e06682e51b2a2b7a1e9c6a507a5259611b88db0bed25164b7860f06e208dc2fb841b12ca316c1dd89448aab18fc2aa859f200e0daa505c3710f2d252e18b82670cde0afc133866f1295280e6768cef076e33aa4ddc9bb19f11e963d28d6a937733d41db8cf6936b26d41e283bf1da526d669d8ed690bb00c401780008e73324c64c83b719290dbe1b7885c87870b8c39c873b0e1a1b3c5c581831b020f046be437187860dc24d8c11b12a60cba403c2e30e76201a4a9c3c50776393a39bc2e30e6e3f840c1895282430454090811b1b61262e0298055053525966968d030b9a34da4a9ccb919ae2d7466749459e6a3cb42e68eea922334b44888cd509c62bca485c69f1591232e5838b210a222d52455d05100da03b414d4869936222aa244cd8f21723a1c5af8e7286030c5c46585410a6a0d640fa886910c62f5c326864b04d60c04742848905160dac20d8dc4919f096404448cb862e12bc2b88a711f4217dc17c8396903b233c40e90c91a190e5e2578389072d22e61ca8470916717c454448ab9a223c441df8f049123192c1b5487d8c9615542ab86bd8d7a0a52435c69f146917d62fa801690bb22ac55c481da13a0edc683429385260a540288f608ad70ddc2b5887c8ed71dac01380f08a07207453c435386a62ad223dc0f7214a0e5428185f115862aac0268ccb20fe022404b80a514b611ea40fc487103e0d8c27948578be614ca35dc67d1de106d635d81b490ab0e5468e4397872e0a5240fc48714160a2a3ebc0e901c6359a0eac7fb14da07523e5c35d036510b661c842d12151eee269904a8f230eec68846ed919622cc4a2454f9c9642942a780f6872f19341cb43878b8e0e1a2edc3110bb5084642b82108cbb197459946858d0a1bb23c7c67b1a4d1c1e166881e8d07009c3c742458d06262a104c6850d02082412246d184ce21522e9c311013906ce1df81b28af7171442e441399d234520e7c1cf0825148e2e187068977350c2e9879089172dac086826d1f990b9e2e18d7685533ca479983bb1a6909764a983ff01f22592073c0e70357094c822412580a60e92073c0e7024a09a47d89046824b039c2e181c921c61a3c68b86810a96373c32a904505d61f54742857b0182014c092838b147e22e45bb90270d8a2a8a092c991035600aa073c1250cde099c0ee82e70586411418b8edd0fc2097442a8aa30a0220240738189146e099646d854284bb099c33782e703ba0afc161831709760ab2092c6a504ca122c42f80d5208a2a8c34e8e85154a21d4154893f161228cc5a08547209611fc16985c50cf204943ec825d0f95122e13286a501aa2a8c269904b0553217c34e8aa5127e28cc2458b4084cb4114742842505d60c5c132826914e229440758f830b7a2a8c7e88e0d15da17da132c4bb0d4a217c06a869d127e2c245328a3304ca0b4c33c82a90fad12ee2678aa2891721ac6a344898d7a354c14d439784d61af41cb8990884b0bac18b864d0916122421243938312140446b80bf1efd035635280d485531ccc07e87cd049a0aa2092c2eb01ce06241ef8469111e0e1481090ed07b50356551812509aa2a8c552812509a603541c940e7863e1404175818907be094c12c8027002a17dc0468fcf1f5e05d206ac0d501ce0494850869d0f7641ac2918469208e0c7c28081890d8a0964284809d0a322c8c25d8b088a471a743dd86770032411c28082eb04a6043c58485f701fa2f247e740e79546039c09284d307272a9400c869d107e2c244488a3281cf0354850812501ce41121c3c64b04d609b41c98dce81cf1f547d8852301ce0e1a14cc2392045035609289b501aa0a6406a89b5024a4284368904485330e3c14c46d18faa3ec429186d104da0e4a3ddc019146503563dd80d48f932bec2d58afe8ceb41a449640d58d3a25e4552869d003228cc55190450d3a24fc06a89b50d3a19d409284d316821a745848fff08fe1e1412e88750a8e1f2212ec2eb04ba099470e8e0914c90e1e1c38990936b2144551812509aa26d2241cb0909062c8a4dac6a5024a2a8c269801913431a745198ae716122246785893e8703288c568892d1e162bea005c00b0eaa0e02418c019144616ac51347bb9bde049213dc27b0b562d023c4c65d0cbe285a363d0a10b4e18fc7418d4c8b67097c501458b9f363ffc57a450d89c629ea19bc3370a1a224225ec30101f20a521efc413038e06ec1ef4413863e2fc414d80e713210f7e18f899913220a521d3c37914dd0da60d880791b050a06132883084af0e541b44125a09616cc2dd827b209604940a789b4838337346bb4125824a41120d5c1db1f8a06aa092ca6b154613f432990a113762aa41878bcf0bee104c0c4812504d203ac12b8ac302e604cc0e04125803229ac2dd8aa313762aa42098b0f0ca613f45e785f7099e152c2d381251076271c46889fb13ae0e9c36189da824b29ac5518aa91376194c27e8bcf0bee133c20981890a960c3c00c85bb10be169c167825f0d3a21d449f8ac716120e9c07e8b2307be120c0928ac302e605e42018c311b1238946638db2824b034414087270e5e1e2436384bd078204921d3c6b5074e146467e428181a2) (ReplayFast.packedGroup 6 0xbac5518259013a00e41ed85c503da0b94307844d07ba0a043fa8875065e1ee43798aa5183e127a197c743193a173a140ca2910ea1a94552869d1f6e26cc40b8a3305022992172c03907b6169c245878f065e11341ee83ef05ca1a7c5928ac916862ba44bd8a6702522fe21f7ca290d4a2a9434e83ef13662f7c563432f8baa108436f8f95032e0a7c1974421892a0cbc55f8ac11592144414f43f589a600e21f8c33d05690f7e5928ac91686381c57443c387e22e8a1cbc5590bd10a062a3828087072864277436b87f230b2172cac5167e2d245588ae4858b0de45724269969640445a0423b8bee03ae1c2846307b501562e98d111d1e045c71f403985d600e40f98039062e0a6c0228db4807300e418b865505d601540758edd05ca09a40c488090a0208ec3408a9b01460a6404e88db0a361b1211dc809019a03841338edd062e19546c9851f04760f7c12c8421013a156428d89650d8909a6075805505d63bec26f40eb80aa0bac551803910120f7c12c80eb004e123c04e8fb10212146c6ce40eb80aa0bac5518039099e20241ef8259004e123c04e81090a361b1426688db1aea18f41ce89fe80ab015455182eb0072133c33882671dba0c5c14981e30585015602a803905d62a8c18b829509121904326831706b209a42c9405581d6014455181c907061dac1758aa301d601541a7838303ea0c5c0e4805105121e4c01c833f052603c405f836b0bb602543cb82c5108a3c7c4f98c9b19ce051c66a436b81d60cf402ac1f5062e2a8c17581c900a200e41ac84cf01e2009c1d180550f2d03ae17580eb06d50e0e267803886d70bac18b829b10c62a8c320864d00720d644748592858b0f0c2e98d1084d72404353890484d323a45fb41e1895e39220dbcea5077e3a8a090cb81023a045c6dc40eb9dba294419e403980720c5c32a82eb09ba06244048501056a136c0758d0f1df605e44c587c51b260e5c812403985d600e2076ce811999039647d88f708aa23e202ac54106e100e626d831700720964455403989b60c5c07282c5062e136c07281bb0072262c03a83630cc900e60f181bb062e03944c581b7007219ec26d865501da3a14332802700aa048413486730f8104860e484db007206dc07281e304b203b42458e85062e06ec4c586650712015404a8559004e10943cb90570bce17a43468a1b0272156c257886916b2106c4e08869122204840cb4055862e135c02a40ed81ca136c25780cc81cb06dc01c84db062e039476e886305360814742864d04d61e5c07682590cca07841b583f707e211d41b8436b8aa60daa072c03901ca0c5c26d81bb038e01d433283f7036e0fc412c8475141503960f181bb038e00e426d831701ca3a1421286650ab20daa072c317019a252c072810b04ce0b0c253863d0fe60dac332430195be0ccc173cf1b057906de26d81b7062e12bc0fa829a858b12bc14d42af88ae249c2298900836f00e426d82af03ea13242e4831710c609ac14d80ed1dba3a1433286410c9a19ec2568fcf03da0dac2ea85a48317062c6ad4055895e0a5201cc4db062e094c26e84fd00aa3b74431829b036e191c13580ed1f9e199401c8389102a17da01cc383200e137412980551dba06dc18b84db053603b4431826b0cca0964173830107060fd427e8205119e0d6c528821d0c961904245849904f216942e4855f0a9e378c01c8543103a0d3c1a982c51dfe36642078f1287eb0fd404e4039867e00e420dc6a507df1a7449f82d3146500e601c87968707015426d8863062e094c14d80ed0c9a3b740db826b112219921b7c69d158d0cbe21b8a130dbe2382180c2e700aa137426d84fd10c6191c7e7820504a60c02173c2e703da282a173c4dd00aa218c323825304d63b740db83170caa07841738964862324f446582fa85bf21ac51842dd937633ca151c32f12a60dba08fcabf15921444560405589b6047c12984dd00aa0a8a154c1dd12950a8e27e8317095e033414a81b70c8e26441cb8fcf071617da0dbc31105f1047e0fa8a0b09b6047c24581f5062e137427e858704a6039407686550a8214d40f180b11f0207240dd8e850cca06dc04a8c3312de3f3c2de85f708361e5c1f789450552245c2e984271d9906de18b8e8509b621f481385550b39047e0fa84dd0f26047c0e4852906e2078c4a580950c1e0d4c79c8f2b1b4e34dc207803b1509047e12981f509b6137418b84fd0b0e1e4c0728529067e195413c854106b20ca405884bd1aea042c0e481e30ffa259408f886f0d4a21ca08fc841023d065e48d89230a22250201cc92105ba280c39c8197007206dc38a87190e761d5416f82a3065e3324207838286df211c66242dd924226c416e435386de0d4a332c9910d79115e22884571205161e59684b085c713f47bc42dd85c61cec36782dd100e2e2c4da448994e20cf2162ca0d153228ec1628664878f0f1c2c385891e0d0f1e76285851d9d0b1654c8a950a222a4a08fc2c5078612242e9811f077234c21e1d0b907760f1c2e98f04858b0f0c16284899a2232c468442c585c60b1439b43c393e60f0c24449f3878e27ca2adc475088a35d404c855a93e70eec7518e7b16be368a4ddcec5077e3b2202bc0570bc526d601a82a31ab924ee0298e0e908b3a7473c8d9f16be3482213c4271e0a38fc78b8afd1e290b7612382dd0e76)) (q (ReplayFast.packedGroup 6 0x66c144444d85d20412213c1890a020e4c6f544258ce22c0c083887e85470a8c55142c586361aea151c10505460ba42f58eef09920e6c840838b123e194427e8bcf0cf61a4c171854d058a01a401283470f610a8e12982a2859f1a9441f8aa5085a0fea151c5eb0ca2153426481051d423bbc7c282a31a5601a2151cbcf1cbe2b7a082c00d020a08b611686a511bd08b635282cf05a62342082c1050d4a2c3a099c1331b6d041655183f50a02194408285f3208a3de45e7888a820b1a9411683f5020a115c822818906360f7c32f86790fb20034151869d0efe1ca42808b5116462b1c40680d1099e05cc2418cba8547276c4e389fb1076234436184cf13ad08b6082845707be197c33c87d90d4a0fd434190450212133c21281890e7e1ca4006822d18ce121c6ea846311ad08b6280822d11a2275c26a8137203e36f407e89c31fa6207c7de809f054504161fa8457208a06241ef865f0cf21f643bf871f0a020414352904506362a9434e8875092a109c591410587be003432f867908ae0fd4822831b0312113428087d90d4a1cfc116873f0e5220340688173024e04147e18c7f16a208344d64463814618a222bc5eb07ea194433d8d932089113655181890a020c6c34181371c05109e69788991f35109632887c71b25108606c83fb8c4a25d433c43f782521c0a12ec4b504b90fd61ef800d0d4a217c34e883f12f228cc16786790fb21ca43838f9487e725f44a1898310f22312182c21906960c121f7c5130c462f7a1e1c69d07850f7e2d384ab01a90f4e27a84ee87871a945738bdf09290e5e10b8e9a870f02440088138870b154c2d2436f89f205c21b5c07915890a662ee8d32809b013414c432f8d562ca218ec85508f50c5e27e8ac2860f265403c8abe84670fcc11942eb8b4e283c06a42e788d21842168c9511b5603e427742c583b201a2157c2c515890aa62698094853f264c55e807912c10a6e7fb9084852b135404a40e5855e0392149c44b0a850a2617383068503288c2d78a1e84f7135482540e18bda0382090cb0b128203f451a40ed824203b4659426d809201b2134cc3115d60a2a11dc54101cd071e0e388a7115d07262ac858f0785071e573888115c5070e57285fd15d106ee4948ae4832f085c5d140c1818230820a8c4690bda3d7a09fc5a91279046e07e8b06823313f42a141158cf62302075c67d13d90036006904681cf1fc4073812302323302073ce1f0236336a070c67b1511030e1b58d04818309ec2d785b5167101a610b8056801b0c5c1758aa304b200e432a800d0faa0c74066829b052a29c474281c70c8e134c188899107e2122c044806901820e14234843707d2366a060c3f10bee1a4c27a853d06b20c8c0f98ca11f2a0b42034c2eb001a0c7418b8aa30536071c0668a71052a0fc401c87d51d0a0c44269848b132209b4326878f00d20fec7084069827e01a406083231f660b4407381f3194103060d68cfb03c607cc140817b0a820e1c06088e1032e0a7a060c1150c3e1a7c1ef4069867a33ec0bd8150801b0bac55182590072195403481bb03860a2400680c101c20ad40c488091332134c19981e303ea07cc085809d08de0b0c447863b07b603ac28c8d930c523eb47e940c1862e0bac00682930da2007c551825900d2027406180c115da13fc01c846f03920dbc11d8793035a034426982a904d20e5c21b836d065d0e5e18b86d1003e00e423783dd088e150c0bd83870fea0e5c34f8c20872f21d434f87a516850e1e572893d12ee2c843808a6284d30064352869d154a162c5218268818301a40e4829305d60c5c551800d018200e21b7c311142d0a4e1888aa2847701a40e48aa30f1e00e4006831705d61354060c6d1003e1d5c23780c082a31a94149906a818307d40f983da801b01a40e481c303760bac55180390caa3a140608501133207d40f9800d07e208ec5e7400d85d6062415a8e85038e096401c86550cf61e3c1f88d93053202747e9846f07ee0c0c447800d072d030603481f30181039e26985370a7a039c27782d081cf05ec26985370a7a039c277869f11960542149c69d14ca25e4591870115cd05465728a31100a25da073cb0b15922d0c574815112f5030603481c715463a1418880f10386072401c80c11c121e3c237875707b607d403440c180d207d40e38aa3062203c406180bf03920c5c175803901ce0a0414984ef01810a4e29d84ff0f150a0629b8860818300e42698673062e1e4c07880bf004e0a241498655050215041b783db074a1e3c2ae860f0fea2924060436f807219cc07880270caa0f6c1d2878f0aba03544b780c08503134c19f83590a860c8c23483cb06de0a04168436f85020dbc352867486df0f4c422428185020152073c069038e2a8c18880f1067a00e47428311039207d40f181ad062e096467d85370a8214f404e8fab07b6167c1b6860d01ce0cbe43a832f154a1a7c592849d16850cbe5728b21093a2cfa188c4d5007101a612982eb062e3704528833d00d10b9636f80fd157d0b4645e819712462384486874511dd0a061408311154a1a7c5928a3512f61d0453342818d4a0dbc4d98aa50d3a19dc1bc8a6505a239ca034c2eb062e37045518a51061200e432a8f7d0c96193426a86410c8e0fc4707806907ea012c49d838701a20d6460585370a8214f42778a610612) (ReplayFast.packedGroup 6 0x48c64a44578ca22f3c2f5845685af087424184890d3e2adc4d58b0712ee2ab45a48ac5075601e4000871b05ae1fd43078da485af15342f58d2300d1087624485f1072a151469185670fea183c10e82d70d3e2aec5858b4d138a0eac77642d7956e26ac5838b4914c62d3c1d582d68acf17c41ca8d230a8a153403445659c8611fc2a4881285b3030c4f48b3f0d3e0b622a2c4fd0ca62f3c2f68456894319bc2bd81dd0a9632f40a089ee85eb153402b42f18a9a273a16cc93105b22d0a16bc20d1dd905c6283817085073efc21c81728187428406140e180de003c039802100e221240e88cff1bba36ec178834f1bc1030e8238aa3059200342ed80c303120ad4194825306460c6c2808189107e3ecc0a681b104c2038436e80d111ae05cc03b812704523d3c17a40e18e5a1c9c391900b0452385411240c3a08e094c1649047001a176c0618297107e03841414297966219c422b4283907e3ecc0d88875029a20ac36e414d94ce1a7c53140c3801a176c41f80c301c32ab434f894101a625ea061c00d208e2a8c41f85db1f66038455280c30cde07743d785530f0206c43cb8377094242b459a8a3c81872a94006883f0bb63ecc0d882c901860a5c4268adf0652081c093817b044e1c84392872b0f521c14141814d0c5621c42b34297954a20fc7d981b10abe0b5c060869f14c62d2436e82610a8a1984398862f08fe037e2698b06818700342ed855f0592025414b82d70ce22b7c19487e30aca096406f80c281c3038433781dd0ced038626a84fd001a157c04a82d715be0c3c12c80e11a0a189e1518a5285af20fc7d981b10c4e1a7c5318b490a8a0b5a313ca670c4e2d3235ec1dd001a15ac81f8f1904091aae1398de88d0b23b434f88f08d07328479f42d793f2130c16b46778aa6096433acd5b0b49199678d83828cbf094c22b465d8bda025c1f6846500fd020e2f68f491b36236c1f680830d89188e3118d9a8c8f12140c4831b06520384278c25909e2123a320c90f117e227449245f78c9219344f7456b84e602f42fb42d585aa27e214bc55f012a20fc3cb864103620a5c2b58be28c8326344ca880b134518f64fc85a913e1189e2a282d6852f2aec5858b4d0b5a15aa133c26717e60a5a311c501104e146424686c50c2311bc26d45f783ba2d922eec05103a1176e0068380887b258c34f842c874737341028ddb008a31ea1b4c1dd0cde0da21c2cd5b0709008e0078023074610f22dcc3330b45129e394873f0b1d020e2f68f690bc22e8c0418c80892b41141f9c00d01d108b627d846b094d03a655180e90b72412c26984d507e503a61168494815702ac036408581d202122e9ca8f16ea2aaa055c0ab180516f631d88828b6702f4701449584a6214424a87d9087e3eda24ac69d0cf2197c24a89868b1f0bdc44c8224842b04dc27d8fa30bbe0852266cc31021209dc4d441ef8cda13343248ab303de2aba278c48709dd123e247848a892b06c4313442180a22c4407743ef84c216ca1e1cacb17090b4e13d904485030064140427b954609ec76e82d30703214416c8f9485a70b4c1e1437585d207741b4c85b0f32042a169c25305a609ec1748edd0906214434e86a5092a3edc1b4897885a709ec00c8edd04a6108434e89d51396253c1f788d484f700341698375078616e413d437586ea04142c784f10d4a0e022c7c2d306ea0fce2da89a10b6a41ba1bac37507870414548437585a616e43dd42d3820a0f0c267800d05a61a9446687891596163a169c3c30d4a00341f984850b7a0b4c42f86790fb21e9c39485d3112e176c26a83748bb7240c508870712b1174e49b89730e0e28aa2dec00d20dd0fce169885f20de35841698729087e0fca1bac375209512f6006885088431a9434e8ae7158e25e44d6837909790f0e006822d07850b4e46f82d30841163e496896b13ce1c1c51144219e5e237a1e1c105001a0f0c2104587896619722acc6910d09155633d8b18855b0ab4087454f8cfa22ea253c4a7194d147e394870688431a742108ad48a27225c84f8b4689f310fc3ec44138432104a278c6a513cd13be4048501104e02721e1c6a510be0f0a242c6530909084e2f782131cea356c02b44858cf617bc171448390ce12143598fed011e347424144bd81b22dea210c96d084227aa253c07100ea13c224fc6a5085912765368d7e88c7027c0b743fb94ea19e2151c51907f229e2082c1052089070632487d71ba9041612981c105460c6c082800d07f60ccc1a7825917ce2a8c226c09d091611bc3628519091d0fee151810505d20ad455143279f7e0c9a144c67105110a8e55181c109aa0fea0e0caa30382113428282a3020a202412982e904b2118c2458cad013a209c247cfad137e109a226c253020a12240e082a3020a096455182e903122024194809d0916113428d86c50882334c4438fac889b0ba40c483290899122e0c485010636257a226c41f0d3a1a946258875154a1e5c24a8b4b161229941b98acc8383041422682e90381122633785c3153907062e181dd03811136129844c88c719fc137830f0666324422b863d101d113655182a3020a0fec267844d08ae0f7c20f869d1f221a9462584631e750fee082800d07be3e543528c4b154a10b416c83fa890713f42a184cf1d1511ee12e8d1c88c7299416c8b9a88af09bc1878333109a))) (q (q (ReplayFast.packedGroup 6 0xc0406184dd09fa094c07b820504b2072c24482d70112087461a8083096a01a412e860f0fea100c6898ecf1e2e36647838f0d0b1241d2041c4fd0ca2048c0618c7b0aee020a07bc2e900aa01ac26e82530b860b5c10e8c3505d2170c16b848309fa1944091830101f201a47e280f680d315342f5806912b63e9207cc4fd0ca2048c0618c7b0ae2020e4738bed057a3c6c3f7406b83d6015432882e900d6020c1298def01e6156426c81890c4609640b883808107136c02a808300d603e40f18105072a3f1a07cc2e90186077426e84fd04a619440f38105087217c47258567072a236c680860f103a0d241a9869d0fce23f2041c1dd00aa0ba426e825305ae0ba402a84dd09fa094c22b8a5700d6077404181e30956087407bc25d0ac2159204dc5eb05e9020e25a82e909ba13f4129845714ae07740f3821d01f2020c1cd84a90ae215b416c82d10ac9020e264847b0ac901ae02a82e900d6171c12980830136136407b81890fb60964194844c81ef171c26c857b03c6041204dc2e906d61362041cdef00d7136c02a806b03c603dc082406b85d2015426e825303ba0b5c174805509ba13f4129845714ae077406181ed03c603fc25584830c1e1fd46898f171d663c1c6cc8ee10782088c4c6405585d2030c02a8aa3070a0764180806b01a203cc2ac814304a6188c280818904b2123c141842708de020c70086c51f8a09cc2b585091a9e0b0c32b85bd0866026c10082cf0fea00641278ecc81370f6c2d3809b0d3a19e43ec871f0efe19043f3858b038d026e1b48f3e80d70ba40ec8301070a2a8c2948055067e030c14e812b00d60adc237825304020d3c1a3809b0c46140424786c5050605cc0418d4f1f5a29f426380b3059e1fd400c8c791d1e38fc088888c859f3b3c1238ee081370154174838503b204ac129830101860b3c100805d018625345d28de5013637f409184f90cde125a27ccde507a237cc6fa85630b122cda167c019093e31e215bc2e903b20e1415b8aa282570ba40ec8301070a2a8c02a80c3059e11bc129834f068e366c09586230a021b14141844b1942131c79f841f00321a7433c84f9119104ae02a8aa3070a0764167834f04a611bc17483010a520ed4061812b0032127c6528df91bfa07d46ef827b080e31ca095c0c3129a2e946f281230aba39f409585f70cde1e022aec0c3174a0ae424bcf5b048e37b2167c2e9056f0ad421e82b1818637941268df083b30e14551852900aa0ba406181d903ba0b3c0798a8f0ab2050c12986230a02062415a82590bba125c0f5832905060ac415b8427089a3804041855d0c9e304c5b48c0110a62f1a167c1eb059d17de4a68935121a23bc49788d3123611fc13086ff05ed0b3e167833305d22294294833f01860a742fb801903da0d3c6fe8e3f19423a3c05a888c8bef22941a78682859f17dc00c82e9056a030c16745f785d2094c15a82590186253465281ed03c637f46ef80330a520ed42378d9b1bf22c3454286d3080e1d24047845f0002186c2058dff089237da1c2caa309aa01521c1c4fb07050da63fa87e6824718fc2fb4119818618bc779405582460ba402a866f09ba0da412981dd04b20d1c6cd83850cba2d9473e86390cbe136c4b281188cbf112c2d2465d8246042c17484dd06d20d1c0648f1b0872030c26d865309fa31ec47381731e4210cc3f786479f2630d202ac1230666137417480c3053a0da412980551b1209640f98201012a01b47478d97002600440228217021637f45808c591c7d015602a833305d2030c2e480950c4f3b341028545a0ae091c76f405583d60ccc17488a50a52030c19f81ed03c602547478d1100aa3ac4019907089f324c427c88d486d30d3c091c2e902460da4174832904a6172404a80c305d23bcc323824d1d99048e26d865309ba096417481230a8a19bc0ee89dd10b5048e801806d149e0044091454589ba13f41748253056a030c6cd83550b920254779865d0c8e2b7c32f85450c4d197615e82050fc2042a323ca570c5f092476f442d885a258c2ff86b68bdb01b400e88f28187428400680c28acb1fd43078fb3186a053443a8d630cc51096191820a870f342c7318d0b1ae6370a16dc6710d55030e061825305ab0b5434f882c85ab0b6c16a43818652123a061c3810185048e08582f318f5030e8238aa30592048c06182f18ca212843388489099e25340798565070e09bc14b82f10fc50e1e61a84250c5e00046a083870fea183c33185ed1b9118be7d980790c57242c56245658942122426780f3129a194427f85f1179e10942b287f50c1e3f546e48663186a17b6094814c8acb13fc250865d1b3512860c482590652133c6cd86230a36123c46d86c485af062419482d685b303bc012806882472a8c164812305b20dae2e384d509420dac28082590fb6115c22644a18b8e1944250436b929a03cc2e3857b06d626bc4bd8ac900f22164000436b8b8e15ec3ff836b052e1a7c583893d13f22d245728a630aca2d3a1b5c94d01e635040008fb30d3e0dac61a457b88d217c41c68cb51ebd13c633d85eb1b25030e0618cae8247136c16482d909122a8c27e845702460b5e32382b5063613c43fa887b1165048e41f8aa305920b6410e848309fa115c24482d716aa2aec4d78b0b12822d344bd8ac90756034c2298079000236842a08a4b1afa) (ReplayFast.packedGroup 6 0xd741db800d065239a405c806d07b2002c020c1811c5e04446f282f519e60114049830d1d86292c7648ec506ba0edc03683d91d9a07cc75481910ea61de4298845880173b340498407011a08840f9905d00163aa475f837906f606640da400b83e641747548ebf0082158c0cc800a865302fc07780f50286056c24c8d850607103c25f418183023b3417a820119e506060c08f1b096630c403882f519e6024c00c830d06063b147618ec907722dcc1eb875f20a21e8475484cb0ac60f1c2df43039e3612cc049830d219a3b147618ecb0772437c2968ff10ef2295422c861b08123b3c2cb8ec683030bd467980931cd20c0c6f2830d1d860ca400f801100da0ed41eb83d91d923b34762835d06923b2c0c081568693024c57580191a9e3b1476783c7205e186c5c4415781260ca4008806d07ae3b2400683b50192007c1868ec31cd237940a2817b183a3b2c29680a91b0a043c02a8093002201b41ec8ecd001a0c347618de503e63aa42b183490522055c37c88208693375412d850f0a021362194c093061a3b0c7348de5146e3b2c19483d71d923b140858181876a051425990df0eba3fc4387877921ca0602194cde501260c340bd90511b1200340b783290667080476643299d523b0c2b1810b007e12cc762835d07722dcc376884a861b00741e8804903e6376a181c2f519e6024c02280bd001a01b45c98f188603003407942f580ba05ec762811d1bca149c05e810b096600341588ec310ca00d484c42f3880e0b4a10fc21f04a23b3a133c00d01e909165a28ec083ab12dc76240a9881e394454140938152024a0dfc4b321bd024e13380a30126025c76281bf0ec239fa0dfcd8519e602c4764824502f606fc0ea870d0ef20bc476182f308b23fd4203840b1cd23dc476342f3816214c476442f1881e424a155cb591d9d075673f81d519e5099e13380b11d923b2c29682aa84cf3b2c76280a31b0a099c155c0ad1cfd099e13380a919e5099e0588ec9048a025c0df87790f3a116422f84070816103c7638ec31ade138415541bf80ba05ec12280b11d92024c60d8c1d1fe21b347a08527023a06fc6f280bd087212cc33884c121be0eb4761835b00a612bc4b4826684e7052c38e8e64848b02c405482dc83ab149c08e84c503a908261818ebe83ab10e46f241bf9cfe33cc293811d11d237920d1cbb1175e1a4a0b8c82b2009033e3ee8d051722033a043c47d09e62812014c651010e00a41228f4a8053141c1908651022a2a8c0b88029004e00542a081d482e3003455183210be619440b8853f1766082a0b8c1c5034600940438651064208240b841a3810e17cc3fb8aa3107a141c13982f107d61fec1ca8321037e068c2e98d43195205da178c3210be6194435d8c6a85b3194427842d7969a1a7c5a442d1904212544a642cf8cd2198451a42b1895e2dd2149c63d13d109ee0098fa484df00641f982ec836f06dc13783c1077a338a137ce9f0792337a0e8c61b205e161484d875f07e61e842e0415f946203a4511410789c21482010c2e9001a19ec061810700aa096412984a103a2133c079815f0042041c006867b00aa09640e882e904a612841a381590bd60bc407b82f520ae09ea0e8c671034b154c0ee867482bf10f4269826e820f00840068159001e007c40480ef00de01c417480c3172e1fbc41740218042041a08cc4cb0525041e174800d0cf6015400f810b1a02216c3f9402185d219c40e8802105e6164a010c2e90042069400682b5099e03cc33880c3020e17ac2eb85d509a6046433b82b10b9202542168f16820f041c17482530042069400682b5099e03cc338825902b2030c6cd841507da11246a2815f05a6253416788771bbe14cc4fe89af03622d0a0afc1e320ae057c02b42cf801a0ba415a84cf01e6094c06182f1129a09be2e480951bf907461748021034a096433d83590d1e1a2c3488d75013a111c5304021801a008417482532102003c0e8801f056a030c26787eb01de1fe46ef82d31091069633882e904a609640ac80c3034a193431c864b04e215542f582170bd2134c6ad81190b920254766824d1de5069617482530ce2056415f8a57167a04660ee81ed09a6025408c41598cf609bc199907d001a0ba40ac8aa3056a01543388c190fc505664268a8b0bae069418782e906660d6456f80c302b22f3c62a8251187d069619982e915be09bc83e8d9b07f226940d2428986660c3c13782890b710ade10688b705ed07361df8274837f07340df802a84eb217403041b7836e339a0d0c2750619032e32781a1019635c2141c5a906fd099e1338b7484e701bc03a843a84bb17f451a424fa0aa2cf2094c0d902521b7444284e883cf06c40f3421d83622e3207bc65101ed079e00689b683b30f042df419d88123212095c3b708b503fe7f08bdd096e236437b40f78be23d0a041cdd719c6044c713406b991e0e1c1df883480d3111430a405585d20154035830100d2171c55182530106006407b81f301f31be408240f785d2030c313408385d20daa034c4db05d2030c03580690032015418084dd0912020c07b85451d99020e27e808281ef107c00c82e9018606b40e58575033a034433c87d90e520a1462540838ca20ba408285f11c96239c0af406985d20154328806b0246137426d806901ee07cc1d1406985d20154328806b0246)) (q (ReplayFast.packedGroup 6 0xc0808ec300ba39fc06683b502862eec6c2816b02da0592080ce7f039e04041a48e2e8203033476283d119e60ed40018997096612dc76582bb0a4213840a1804100061bec3878f8b201e39a419f80bf026e0ce45ba8a1502023b020e7c041060105f676480cd076a0104001809302fa3b0c02983d119e63b140e7840101e23d8476580b31c5e12dc68f86f6839f42847648cf31d8a000c0a1816102a63614734802f1e821b2436586f51ffa01f482084071d8e0d8c6ab81cf05620bd40598e2f01fe04bc7b18eca82fb03341da804102fa33cc1ec8ec51d9a00341ae80f3028605846c2803b081e2a0c0da81910db214943a9828282fb024c0c78003028605840be41a797ba437c7624181800601820becbbb1b090596001809318363074679803502fa0cfc5fe40e581ca3b22066c4df008303347648499000612bc2568ec302ca0604203804119e60f647628ecd034e06440d9852483230d743ac8751032207cc75441b3827e2b6449741a78be2095c4448c8a827f16ac09f404180b2000c0204165834e101c0b241a7819a3b242578ec300b2126400180931c8a33cc020c03500822cea0c0c181019a3b2400184d111fe244c22a891883030334764800302ca09ac2578ec309663b141ae83b50006024c2078d8500de16640258595011a39fc0a1815b01c639a40c08cf307b2002c7668857017207cc7178ea916d6158c00c892e8303000c59d86cf0e1e14c40bf4165819a3b2400180e4819b0334238816509a2140c0984165819a058e049844108ed04c6001852110863b2a066c407093212bc7618a4b19e6219401a800300c2010676286cb0ea20df201ec00d00aa043a001c0031d92010473f801d8a822a8a00bce7f01261822001c0170006010473f80930a7a063a00bc03d0a52000c762801d089e010473f8093183630740318cf305ba005c7dd86b3179637942038011009e044c22c8ec31c5e1de41ae810b1fe212cc1d64017983a306c04980411cfe0074001823f002d018e14885f5202d00f600180411cfe024c0c740039d8a007422780411cfe024c60d8c1d028605840aa81691bca39a405b803d19e60b740898e2f0006064c0248ec306ba018c76580cd1d8204c41d684b3021e048c25884d882631d646078251025e3b3c2718c7708923b1a066c03102ce033425981b2819b01bc08782ad00a9018e51b84c5019219942904049983630740248bec800700740208e7f02ce05a460d8c1d0d26000c7618049809e10cc8124003803a010473f81551cd205846f2803d19e614a4018844f05ba02dc762835d00c62a1473b86d30812000c3a48c771d8e117c22486011d9d00f6024801d0086010473f81611bca055473480b702ce05a40a18ec5183630745f6834f03e6094c8128ec11d523b642198115007a3f1476186171d7d01260208e7f003a059c0b48093183630745fe40479d8a3ad41d88ec70a3a0f1a00ec0471d8600740668e2f1b0a010473f8093183630741868cf30226379402980491d8204c40c687631a7a050c0b181650a6e39a43498ecb017200141248ec71d7e0d8c2eb823119e23f12098c093008239fc0238ec3003a0334717830d19e6044c6f28049095e2a8c15a8300819b0af47178093008239fc1a7818d172e0c543b185011836003460e830d19e61a4c08983a91bca34f41588b7d004a08c410c401d808e3b0c6c2844f008239fc049801d0872043c0858f1b1bca009400f80b3018e39a40a4818119e60b7406684db09ba13f429b8ecb000a3b1c0d38ecf048a0ae47608b450d3604c44aa821f0bae075a122c799069e2e5c0c6831502ed06060208a4f1cfd03361da80411cfe00746c2810b003e043c0238ec301260f3c7668019019a3b1c0d383c70b3e0b5a066c40b030100766c2801d11d2379401b8c311cd2052408480110966113c0498ec5019a3b1c80a83b500da0b72066c0411cfe30c408480270022009404980491d82092475f821f099a26240c64049869e0cea00ec4b3008e3b0c6c280411cfe19c416d83531bca00dc0668143003a3b3485080190ec23b1402483bd1d06405416b8ec708920f1a024cecd2142024c76283bd202a3b1c536804919e631741e381a788922e4200ecd85008e3b0c1a980cd0286379401b84b3089e010473f80931836307400e8cf309820f3c76282dd202a3b1c0d3824504e3206415984cf0ada0604203839c834f19c40208e7f183630740d3828904e20d3c860428991c6010473f81770a022064138cec10b46087a066cde505b6010473f8093183630743ad818d099e0d3c14480cd129a3b043de8139003209c476682491d7e07d46d4821705a617bc37e435b99e600bc02984b3089e30741b2836706c627447638ec505ba41847bd4353808e3b0c1a4c00d05eb02f415841b591ba01f20c0c02f00c61b2c7fe807d150a050c294818e808f011c02cc3b71d89011e6c2804719e6103c01d8059150a1b4c3a49090808f36140c0800f0022011c75482011d9a158c762840f0076010473f835d19c20dfc1e3874f1aaa2f7476590df096e12cc0858e2e8303024c03683d91d9a36140f98ea9081e06043a9819106ba3b120c0c40f0ef2187c22d404181260bd467981811c5e04446f2830d14963b0c76481b51b0a103c02041b5830238bc0888de505ea33cc0228093061a3b0c5258ec91d8a) (ReplayFast.packedGroup 6 0x1b2c5ee8ffd20823b1c0728ec516e20eb2017cec90036379401b8003030233cc0178ec720764102017c18119e6036c764801b1bca00dc03b800300fa3b1416e81cd176e200c36486cb0da6101c1108fe10dea1b843a480dd0932011473f813d005e3b2c37b8e2f02163c6c0128757019239a40c1812d07a60bbc1218838805f006c001807700fa3b140e686d30e920d8c29b802f092204ba09ece7f00fa3b1422a813d1d96111c83140459d9214c402241818152036e7648ec300b23b247618a830db21b8c7f880030036379401b819d093606d406d8ec515061b643a98ff10daa103c0c0835d21be14941bf86b10cce06bc2d482631f9106d600d8de5016a02dc7178e691e3606fc762419d95061b6437180370606001c06e412f89c204bc7344181881e0edc0da413d88be000c52a80ff1cfe38bc08580c5030103961da809312120b72023c423009e0d8c0019029008e3d3407240479d8a013c211809318de18a41b184b30036379400183b507a20f2c1e784d119e63b2476683a50062309c030805b0d9202cc5ee81d9008e38bc262846a80fb12cc03a8003012601f41da83d107960f3c7628cf31d923b347a086c917ba0eb41d88007078e07642248b911c5d01f603e81631d9101f603e81cf19e501f60ce8ec50036379401b84b300063744030813d0df61b243658bdd1ffa0eb400381d91c5e1314765823f1cfe087c73481490972359403e8803025a1264270840704420bbc41c8d2b073a090e5e98396847f006c6f2814b0a5a011210fc4b31d8a0674001801b1bca00dc03086c917ba0eb400381d91c5e130403a80931862087c118c4490139087e76284b30006006c6f2803700c21b245ee83b11d9e0f1c766821f04a23b0210fc0931836307413841d9800637447b981d781261bdc20a8eca839f024c136419d889e024c18682dc825f006c6f28149016e1b2437a812e831f150423b418188163b1c03a8407003637947348149000630742948451030233cc40182210307006c049810b20e6063c0088d3309f604c20c0c03d014d05b600d8de50296000c0b6840710020bf436d870f162d05b6717816b1c5e3b147568e9282d7006c6f2814b0006024c73282730dd21bac2948ffd0e1a2004203840d1d860f3448e852f1d95058e0498d7482c3000c294817e82bb006c5fa8de4828f20046c240f1896612dc78d8e2e80772cec543819c806b03cc078805114a100be0668ef48037024c01d801b005e33cc2948161006a3b2416e815d1d8612bc0a3840708b2040c3bc414782ba3b0c00d803b0a52000c0498c6f1c2636141b18f411d8e1b4c20590e0806b058401a8ec3003628246c284af00a600ec29a8ecb0a8239fc29d800303c2365407884191cd23eac763814709c622d201ac03b0a6a3b2c049801b005e33cc7628003077600d403086c917ba03fc5b98e2f096610e20b0c03b09aa006c180415d803600ec294800303062cec5438c84805f391426a8300803700ec29480030126050c0178d85009605840ad8e7f1cd2006c761815d1d9205fc38686cd167633cc02c8e4500823b141ec8e2f06ba02e40b6415d80363b0c0178d8502c239fc01d81430a52000c5258cf3006a05fc38686cd10ca018200dc02f1b0a058473f81430076024c00d815d0a52000c0bf870d0d9a22547ed8ea88037024c00d815d861a33ca00dc02f1b0a058473f803b0a52000c0a1817f0e1a1b340b58093183630744dd8fa71d52090c00d40cd880e1162017c03b028614a40668cf302c639fc01782dd008b000c58f8f40805f00bc734815d02c639fc0668cf3008a3b0c01d81430a52000c0498c1b183a12bc1e5823708520e740bf8ec50abe15c42f5870d08ea3b3406a87a3088a0f1c0ec402f82c639fc0668cf3005e01147618077007614040a185290006049c7fa81750e1a1c2c18f86cd1ffa3d0403e83b5080e1c6a0b1c0cd19e600bc0228ec300a6050c01d800302a6062473481631c5e23a421c85411d920d6c16e8bb7080e40a20b1c541020233cc00186c905ba3d02080c0031fc21bd44ce903d06560a7417783351d8103360228ec30153024c1864045828600ec2948093008a292c7228ec9076a02a2022c36d028614a40018cf317763b242a08e7f02fe1c3436688651e81010672284d5008900ee00180cd076a04040eb8ec30082073c0a18163080e10746c2803b176e292c67941638202058c020c1d71d86040406683b500823b1c0c080bd008a33cc1ea8ecd046203c40258051043e3612118c1d71d8601040c0804519e600d476380cd076a000c0a182311b0a3d042068baa8463060405e8041001a38020c0c101019a0f5471781811d8d087e7548563113506060eb8ec30202000c5258cf31d8a2b7476284b3096e3b2c08080cd1d8a075c7618a4b19e600d476683b503021b245ee8f4520660f1a0c0c18119e5075e08083cb019905f600187d30ef1011605e804504cd05966a78ece820733cc00187d282033b2406683b50082000c0be81011d86059467980451d8a00341ae8f19065202f47348e2f020612cc26c41038206437a0b6c00302fe02a43888d850e92002c22c4165820239fc0b2816c8307024c203840f0b2a36120b6c0031d862cec36987490d9e1c3c06683b5012605b46c285950a62101c0c186ad08c105b60018b3b0da61d241da82f082cb)))) (q (q (q (ReplayFast.packedGroup 6 0x21943cb403f8036379405d8ec3007e002c763800300e633cc7628865208501ce1eb80cd1c5e00dc284800b0036379403980b3016e39a407f8fbf185224e40854073819a38bc0f98ea901763b0c0058ec700363794001809300e63afc12581991d9e1ae45b384790e1e01c403785291ad205fa039c0bb1d86002c763801b1bca01cc2658ecf1d8a083c6c28201081a3b344008c6511c903360058ec701763b0c1af801b1bca00fc00180b51cca2c543748a7f019a33cc0b58d85008606540058ec703e63aa40cc8ebf045e417410c84070b960f92066cf730d9e057205dc0370036379406e8e2f03aa39947b986cf01762fd467940bb81ba38bc00d8de5006e075473286eb0e1a02ec001817f0a5203341da800b1d8e05ac6c2842b08e1037637380dd1cd203942708fbf01ff01c4049809d088a3b3c128824b04123b02072cec5019a1b9c679801b1bca0ed405d800b1d8e2fd436486cf0e9a1c3c8588161080e11c206eccf3003637940058ec70a1a00da066c0bb01ba39a403880cd00163b1c01b801b1bca000c049803100c21b243678bdd0e9a1c3c0bf809d088a3b3c76283611d6a3d14285860707cd037601b800b1d8e006c6f284e30e2603363738cf28177006c6f28143029628246c240478286033463740379d8a011c01b8ec905ba02a61de8332806f3b2c01b807581263d5a023cecb006e006c6f280030126011c03a8cf3006201843658ffd0152110c29a8473080e10ac0a340a99d96011c0458d85009e3b2476280030036379403a8cf30062018436486d30e9201bc0058ec706c22f741d78093013a112c767824b0c023afc072845a8117006c6f2814b000d01d6049830d008f022c2218093008e01bc04e4047812601d404584430006006c6f28ec3007e002c7638ec506c200dc05480470d9601846798be502da3612045c00b1d8e3b141b0803700ea3b0c05480470eee022c1d78ec91292160c30082aa81533b0c01b800b1d8e006c6f280030a5214d476484090076116467987771ffa20046c48d84811701d401b800b1d8e3b141b087591fe21de402385290a6a3b242048458808f29fc0058ec70126011c764844308e6101c08383e2808f29fc02340759d8a002c763801b0152379201bcec500163b1c00d8de5076a01d40458037015312cc2628eb5015238ba045c01b1bca01d4761803f076a002c7638ec506c2000c29485351d92102401d845919e61de41ec8ff10ea63b34292813f06fd01d61da800b1d8e3b141b0801b1bca000c04983d1079e33cc766803100c242843648bdd075e353c1e34037812600dc22190a1013900de761800b1d8e000c764803707b233cc59d86c90e9a011e0838234806f3b0c0058ec71d9210247628ecd006e04ac3bc87771fe229fc2928235078e13846f34037a142024c30d8164801700dc6c2800b1cfe006c6f2814b02c6001a01bcec500ea022c20e8ec9006e3b0c1db800b1cfe101c00d8de50006111c1f58ecb008e14b40bf8459028605143ba8e6901fe2694717408b801639fc01b8ec300363794001809302c63b2403a844708923b1476580471d9e0edc296817f02860514148808b1cd233cc0088b3b187605f409d86c914aa13843cd85ff0a2902a67ba8e6480eb01d4049809c808f3b1438480bb008e000c01b8ec30e1a1b3459d8cf31fe23b2c0058e7f0036437c07880ff00b3055c7174047806e0164761400b8126011c6c2800b088210740c7400b9d923b1400180371d86002c6798b3b0da61d243648bdd0152011c6c2852501ba38bc0858011006e3b0c03a8093013a1124767824b0c023afc09580e5880e417206ec0a900b6000c01b8ec3001633cc59d86c91fc2075a02dc01b00b63792005c0471b0a00dc76180750126010c03683b507b23b14766835d001606441d78231078d002e04980471b0a010c0368ec5006e3b0c1ae83d9076a006c0058de481b7024c021806d00363794761803f0006437c0c88407011606a404681431cd2222405b891506f20372054c0371d86000c05d86c9167602a467940bb896600dc0d38ec2815312cc0238d85006e3b0c00d8de5008636241da83d91d8a3b341ae90df0322002e20381a91cd202dc005407d898a3b2a023c0371d86011c259807d1d8a02a47648007081e437c1db81431fe21de41a68f64815311042a083d712ad01f6023807719e612cc01b8ec30036000c7628865212e09d2023c01b1bca011c734814900bf007400340479ab23c6c71780bb1d96006c6f280b5006e3b0c0018ec91d8a0edc022c6f7096e1bc45178b72806f006c6f28003006e361403e8ec502c6001c0a581491cfe39a45278cf305ba09d43648f1b1c5e03fc05d8eca806f0d8c00d8de50006024c0238423009e022c0a180a919e600c402283b500c21b2c3708037074a126406e805b816a02dc7178f1b1cd100de02283cf009e024c211808b0c52309c02d805f1af613ec01b405f80be01141e783b507963b24054804702061efc766804f0126108c045844708923b2c2358ecf078e167c41c861b066e172c30540378126108c314804f01160d8c01b83fe80bf013c0498423011618a41b18c1d0a020b847ec4045809e024c211808b0c520d8c60e839f1a360e8201bc32118362042017c3211021001e0c08cf30036379401780b51c5e001c05980db1d9200dc001805f0d92) (ReplayFast.packedGroup 6 0x13945a7412f85d20ad2095cb071ffe2b92091c2e9011504261878c8c820f19ec31d864312de050406a859d0fea2922081c68f08663f4c0bc80bf0561040606a867881ff0034414400f801e2e1a041c29b010503ee0ff82be81e309f441440e98bc60ff42f340e584fa277a06ecba5174e1a4a06dc7ad0b0e2c2a067c8a1094e1cd2066cc3111d204244df816e819316b43cb40c58fb21ca414288508177003402a40b7899207e450740af8152003400b80d7012a37bc05740b5816e16d405a8830816f02dc14080fd15f102de2d585af050202d607e87c8815f06ec5678ad2815306cc499892b014f16d416b4035817e302c0a980348143388466e81131ba5024e00682ec8117056414b408989ea209a03ec65305c501d62ab81de805b1834016407381f60b92032c3510609018e13081b1200a1cb439387b32016206c34b8a9680bf0c1c4b3405b8032005c02d805f05ad0186463897f01ae264a02fc0d70365016e00c8ad2808b01144c2405980aa28c2024c38f05d500ee27f8824803f00ec00f404782223312022c1e71449010e006883e807f00344f0403b81860fcc46640318062176c49e80c3001a1a7c1204037929a2cba018c00d0bb600c416689f90bb600c416689468063030c2ed82de803f003416a401d818603a4165401b88da300a00bc8370525002e32d82ce800f413416b4003806e39fc00e801f1d8a002c763801b1bca000c01d8eb5145e1b4c05d80170286001c6c280371cfe00ec0188d8902aa05a40b38ff300163b1c00f8ec51d6a1d643708ec90126180c52783d901b63b3201dc017006e39fc0a180071b0a059c0b48155076a0b747f98f768063002c763801f1d8a3ad451786d3002e00dc73f8143000e36140b3816902aa01bc01f801b1bca000c0498c1d13ea33cc7f980a7007a00c42038253011900c601b8e7f007e002c763801f1d8a3ad400b8143000e36143ac8a7f02aa39a46e3807c802f007c76280371cfe002c763801b1bca000c00b803b1eca33cc16e8031208500ee00b8ec9003e00dc73f8ec500163b1c0498c1b183a14a401d80431b0a102c0548f5280870a4403184310dc900ee00b8ec919e60b7401d4017806e005a01dc0371cfe002c763801b1bca000c018803b00c23b0c369874908b2101c20580a11b09007e02184b3006e39fc01f801b01263074085801f0192031c01e80ce808712cc01b8e7f007e002c763801b1bca000c0a1804319e600c4085805b1e36032473480450a6e150476582dd09c63ada022c3830261010e25980371cfe00fc005801b0126306c60e810f1e36042c091902d1cd2007c008806d00aa029c84780371cfe002c76380030a6e0f647658ecd09c60064491403f80163b1c7628361006e39fc0498c1d1c5e011401f84b3096e3b2c29b84010326050c023806f008636247b783b507b2003402a8ec91d9a07446aa8ece808f00dc73f805f1b0900fe762800b1d8e0d84717803f008e0ecc02486e914fe0f942e5901b1d8a002c76383611c5e00fc02383b300921ba453f83e50c0e3b3a024ce2f003637940018a38808f006c6f2800300b101167178ec500163b1c00d8de50006011402380591d69011e022801b1bca33cc01f8e2f016a002c7638ec506c200dc73f8003076a0b741e08ecd015e3b3c03a8ecb0dee1ba43788a7f145e0f9430383b2808b0114679803f1c5e3b1401b8e7f096612dc7658047076a297416e4047806e39fc29b801b1bca00c40058ec71d8a0d8400180471d92018436486d317ba1d343a48f4521620f94024845a808f3b1401b8e7f00163b1c001852b008e138421590b11b0a1d9c3668f40808b006c6f28cf3006200fc71780b500163b1c76280371cfe000c7618865008a01cc76584b30a6e0224764852b09c242c43b386cd00c902260058ec700062cec36486d318761d343a48331046a2524024c5fb09c2379c7674047806e39fc29b8093088611da01fc01b1bca38bc05a800b1d8e3b1401b8e7f0006024c203803f1d92011c761840d1b0a012443280451d96110c29c847680e72dcc02cc75d1ee628e2024c0371f9639fa023ce2f007e3b2420380371cfe0f2c5f7403f880e002c76380371cfe102c2048d851d86013c05081a9028605a4734844f0036379401b8e7f0006293c67982dd0062018402481010d9100de0018093006e00fc764808b0a5a36140398ec300b2101c637814302fe011c3864059816e38bc0448047808e00fc0458d851d8a01646c482dc80b3002c76383610d9a3fc400d8de500060eb402c80bb93ea33ca044c03f011636140398ec3009e01bc01b8ec90a5a1424005801b1bca000c049870d02fe050c0a28089191239a41178239018a269424e8dad09d902de01f80371d9214b400180b701761bac386873c8177006c6f280b5006e000c05d40b78036379405a803f006e3b24296800308ba02dc3bc40bb8dee3b1205bcec50dd61bda039c047007e022c6c280371d9214b40058ec7000600ec03940479d8a0ed405b80471d8502de0058ec706c200dc01f8ec90a5a000c204803b08b233cc3bc80591fe20eb2023c3b5007e022c6c280371d9214b4001809307a2040c3868779008e05fa039cd8919e500fe0398cf3007e3b1402cc4b3006e142400d80f1096e0162039c0bb1d86000c0398ec518760f5476690a109960f1a039c05d0176)) (q (ReplayFast.packedGroup 6 0x16245b7415d9822162460a4157961a1b4c3a4815682b330942c48c6c82af187c22f411b83d22f641ab8093053a07f40bd8031076a00743288653003204bc07d8c2b16f21f643ef87a70e96054c29481571fd6320c639824d0bb2101c1a1869d0b06046c2898a8082af18d400e83570126054c056805b84b6084c19c805a82a7194c26c413d812e18d434384cb02a5008e31a868720a5007e31a86310c7218dc1fc854e803b00c482386310c72007c09e8adb208e0d3c0ab813d003a13140ac80231781056600f862d0039055e09e801f208e0074318863905860d2c7fd413d803e077400e405780ae2f1a040c11703fa2de200fd047003a09640ac801f03c607a40f68c1316d200cc8508f550b0612cc31a86311b0e31145598c5d204e313200fc159003a18d4318813d0f2e055c04c801f0b4207fc0404157a08e18e434581571b35056600e863503d60804449414b8d12194434586530d0e1954079814a807f1944329865517b601b45cc40238d12194432986870162007c04c802308e9007e31a86310996169200ec01f0d5e194400e84d30b91007e00e8651040207fc0fa85c90966195401f801f18262da4019804587aa0f3c0224157954e0c2201fc01d03ea07fc12986510b9200c460984d315de134c01f81b1133501166228c4d0f96310a01fc4d3007d007632886530d0e195400e82d70062411c0228095002e094c057899f02b20a1439687ab0e4608a403b81570b5208741b682af06822a8a0abc045003a055a0acc6550ca2011400b801d208e094c4cf81b102af194459f809509a60cba022d0470062007434486510d16194c343865518a20d2c1ab8c61181a094c17480fb03d207f40228c2b16f23cfc152811d17b6068c05e8c310111055630787f5190d015e5b48117180100768268651152218d40aa868700ae172c25985ab003a321c03486150892320c63a8c7d06c205643ac8a7f07ca102c5ca822f02ad056663a8c831d6a437c1da89e51b9631a200ec5ab003a0564628401d8caa030c00e83f30bfe20b20acc5ab03d225720abcd3f07e60ba40618c5082ab194c06a860f190e071c82680d50ca61a24328868b0d0e195443a86050a9217ec5a089fb003a1254628812f0fb21e9c3db843f112e41ec80889ad06da2b1c0d684bb0eca227c0d141539aea17820a5c2d101b903ee60b81f118a102065b48c4d077e311202dc5ef0bca016c07d814b03ba02020a5c63906261a24318868b0ca6195416380bd1c0609540a540fb8bca194431886391aa203ec04082c7057e10e40ff84d3012a31841268c2a8103030c32886310c7207a40f682c118a20aa421c405b8bde17940618639062618d434486510d16194c32a8081030e354407d8057045e05dc0a581e903da037402d8c50829718c431c82c7064e1e7c78d40fb8c6218e40ee80fb1b0d02062f785e50c6a1a24318868b187a020411781a500ad05262838e4b072a072c0de8a1d0aa1051e05a8bc6828b1e0c7c341418cf21f6439486a5009504fe2f58a0f03ea15fa09ec5c5112504ee18d8359054e366a025c04b10a1013602680a30c521602023c08301da06dc1e483bd008e32aa09bc237103904c639485070e7e0c6c07b8189084a163a097caa30d4a0064061812f10da19e2097c01901861a74352893f0cf20034428812f099e2b9a097c0d70c4904ae77e87911e09046e54083a714e503fe265859e81e30fcc54840e58d3e033a02cc6a700b1033e2028b248113380c07940858236057a036c94d00320b4202cc9df0d820392025c3ef01e100e636280b10072298c362806d1052033c35a84cf031220244658b21160e3cfc33f8501013a11940258f7f024e3a3402c406d901204ea01cc039019e03fa01cc4cf0d8a02c401c806d04a6122a036c4d5099e0bbc3628039010a32b4036408585de109c4e68fad004a004436282ef084e02944658b21160e113c404850100722b142478085090a332c5a7836d0519012e5838f3f1012062418d85010cfe012c0b9901f024e2c8446580851d1a0c4402c404b8d8a02945628b071e7e012c0ad808d15be08445188b5516421b0c0428485169d021636280a51012136c233809c80db022423a403996aa1b140c4831b0a02241c234803909b620a4018808500da04bc0bc8f7f01a2049c09588f5065a28c2097cf4d085e29e464b88cb1489033e57280cf01ae3cfa067cae504f2062418d80cf056a0b240978a6302560bdc4e98a310e4e2c84805813116fe2d52097cae5019e04bc583827903120c6c09b8b211f361bcc09e879514622b7c46581271f1d04f615a82c91c0904de09b8130819f04bc583847f0d8a20240678a6311b611bc56287971b221df43c680b104a635d42458769024e2c8446584e6819f1b1445480cf105204ee2378038819f0c8c0978b0703120c6c280812b14623cfc01880ce826311ac2808e02825f133c57284d30d8a02c40978a63030a2c847cd877d0f0e1e34398813115be21340ac812714b22d3c6978465158904c601c882900622034518412f8d8a02c42698039105200c42678ae513a62c8424684ee82571b1445480c30256133c57289d3164224e42208d9a8257030c17b872f0f0a1c9c805878d025604bc0c484d5160e1b1418d850111520c8c1128b1b11b6049c1038ac502e605d42ef828b01c602942ad8b211196) (ReplayFast.packedGroup 6 0x1f6421f84bc816f0a2c01940b586e61e5a059c02516d902be33d80c31f8a30ba056c1b10509001600280ea8157001408a40a9800a364a053c00514c102260028bea80f700145e2406b800a2f3a02dc00517d9015e002869280a30014327404b8cd61d1a01dca6713fa2d0c4d7803b16a5011e0d8859080770bdc396872303622c12017c0050a9a42041b7822b04660bfc0cf84931e1d006e00d81f30101006e002801b0102003403d803b0cf6153455181cb005e3e3426784af0ce6170c507402f800a01ec040802f00762a8c27e800d0036016c82281c50bd62f3c12781cb07ba2cac2a690810cf606b420d8797099e1964028836d0aea015c24382a304d2022474d8047019613ac339806b0316150c22780ed0b76012c39687710d3a1044563406ba06e1a1434e8a070b7624fa023c4cf051614d4831869d008e01ac45f4089800a2f3c82a405b896a0c5a028cccb1a3a067c074403b95460014040807b037a07140e590450036106c00684fd00a215cc2ba856f03f2170c5e784cf144219cc17c803a80a3020406a841b00a207c4095879680a3133c002808100f6411427e8577179e003420d80d5035a19640a0402f8036020420d800d00f600bc18e805104f6297c07780bf208a0e5417581ad038a148c0848a29028100be1ca80298a9a04fa00dc07b005217ac00d8081001a00bc044831b014e15d462f839b071642042828d5f01c6016c14c813500ad029e00d807b0052022416c84710102106c3cb8a0f03f207ec40e40898d5e024c017807b0052420400d808108360034044838b073615d40538d5f01c6133c02d80a920aa3a6a054c5eb0a9a1e5c10b8b3d01d2112409a822d0a6a418c2318868814f01ec04085752155022603d802921020204623807b099e00a450782eb010206b420d800d1baa03442e180c507f500be00280290a0a00ba014c00d0836020406a81ad0d3a1a9441f885f078628ca00dc0050102106c03d85f1072a00a434e86a5196e006c8228b5114ee325c1628fb914ca08341cc80ab1401006e2f8867b0036325c357401b800a19ec8528395038200a42f88797003602dc8288137062a07240a44081a08a01ec040841b001a04141ef869d0d4a20fc5518cb710be299433c81310fb102061fa807b81e24112036c0051b26062408140678bfa20ea02ec5b10f2d016e18a81bd0a0a35345618ccb1fba04cc2a840578a9a17ac82a80e8808b114c3cb403f86ee1e5a01dcf8d199500d6002803a80670394590869d019d008e49f80d715cd007e2d480a6803b070c570401387960252002c005003a41e2002d0a1003a18cc32a8031002600145f0835700aa052a002c013015a00c4002801d0402007c0ff81ed03ea2da40018c13032600cc1da83cf0a6e01146228c43189e12dc1ae8bc7180e02cc085401f803a194c8334013800a004c018801d03fe08040fa8b69182600cc00f80231e7d007e0188b691802050c00e86890d161a1c01a80dd00b6007a01ac0311802050c00e86890d1603440b98f1b003f2f1c3548716802700c4002801303fe08045b440138ca619540798031000a1a24345868700263cfc00f81ff01b9007e3298655093d004e02e8005006200740ff8022800b007432886530caa001400f81e903fa015c01a801301e601b45d08b9d16ae045c01f8d4b049a2ea2009c005003e07f402b803503d20074009807b1e36019a03dc01f03fa07a4009800500ae00d400e8d7900b6019e5ad8b630ca218d4318807b16dd004e002801f03fa015c01a81e9003a194431a863100262fec033805b1772301403dc5a10b1202d416b40678d121a2c5ce817302263c6c5dc4013800a007c02b801d0d121a2c08b811d002605cc78d8b988027001400f8057022e050c0fe803503e207a41da801d0d16194c3438655151e016c5de84d9006623ac36486cb0dea3ff403380bf02b60ac407a8b8306822f34009807b0ac62a0c44d8221217e2f545e88bc30a6a2b5c1738215042d019e5df81430d121a2c32986551c0605d45da8025016604b41778247178608bc10b405b8d121a2c32986551e3616ca01ac01d0d121a2c32986870caa30345bc8081023a2f6c0d18f1b0069015e0fe81f100620ed400e8f3f00ae03ec6068b7902a6019c29486d30e92016c0a182f305a611a464186a508c1016e0a985291bb1015e79f86550ca209bc7cc4035817a022200fc03118a2001400e803500ae008c0f5800300b6007c16b405b803a00c4628803500ae194400c810f028d015e32880a8806b00140188c51003a18c401a80231e7e03546c38d9b208d00d631a863103d61682011cc010d121a2c3438b6900ae047421c80dc800b00c431a8631015a016c628809d000a160c62285a1175a078c0f5844918262da48628c48800b016c0188c51000a03541da82d7003e000c0f58b69003a1a24328868b0c66194c3438655002e02bc4b880dd17fe00d421c80f3171e2fa45e3814301722a7c36486f5025a274c7c5401f8b123112002c6870caa00c402d8c51015a007434486510c621a2c3198653013a361c011813d003e02bc0548c4f189a03745ff8035087203cc5478b8f17d22f1c0a180b9016a001462483ed023e04942078c4280b702b431a835701262f643b1805b03d218d431885a102360b5c0f4852903fa07c41da81550a8205640ae815716c6))) (q (q (ReplayFast.packedGroup 6 0x133c174810f006a034409584d5001a004c00a8c7b09fa150c31f86450c9204ac46b8253192e36242178d6d014a11d422281ff01da166c2be8094802713f401a854301a204ac3738013009707fc0764035899e00d4174810e806b0344095853509aa00d40258083009e02840aa815d19bd013e08e811119860574662404b89aa034401a8c7b0c9204ac29a800d03ee362446b8105040615f40258005022205347268e5702ba394a025c57d000a05347528e9d02ba3a8a01ac0d10256135400680351b12235c00a403581a204ac006802b11ae00d44c78111130100d602784fd192e01b48124015802a0412015c12b0086034c32340158d3e022c06980668027004c03e801507220e6c029804f099e0014006814d01ea20a409580350062074c0ee80810056097c46b804b01c6147c39a4035a142169c07f4015806a004c24480b1002900ae03e80310165005601a8395071e1f1c009814f0f9e152c1c5807d2142169c484847508861114363859f147e396c55987d100a2076c0cd802b01921b9c01880150112024c1c9814b095e36fa049c12b01f6024c11d4089805627dc63181a1031a024c05f812c802b169c00984451cb601f41c7833b067a019400a403580fa00d41b184191fb100d600280350112053201ac0350113135403e4035802642842d380351e420a1c5b0808900fa00c412980b381260052044c00d105200d48508b131a9a0394002807d09fa113c1b680df024200c42b4876f082e038c03e87cf01b234940634035801a20a4002807d002642841b68389085200d406f81210dce00c40598f031372033c2a988751c4630dc130810501120422067c8c30102097c7118875032e036406780c78d4603ba059c031000a155c0598109019e2bc2059c00504c24014711872d10ea1c8c5d18207044d00d600985a70dce00d42ab81db037208141298b61012500d603e8031085610a40068005006a20a41b680b904c202cc43a8e23035a0c6482340b3890a411a03ec3cb00fa00144f1811280a3050405e401380a2004c03ec38f117101461e5805080eb02b4427821c80a3001c04a904700ba0e5407286e7025600c4006844f06da01442f5887519a201d45cf876d0ef6181c411407589fa006429a80bc80a3039441484fd089e01ac05c826100a204f403e80a901be040407184170ee609fa028c0e5089e01443f28a2080a313f403580b900fa02a406f810107ee038a00ac4cf095e150409586e71942031c003807500220054086866f00a101d62d390a1099e150425786e70256328451080c7000e01d40648005029a13f4373812b19423c6c0b080b302150326534810e818f133c2a084af0dce04ac6508f1b09fa0174064800507360e5407a800d0fda054c0828df480a3133c2a084af0dce169c0958ca11e362884252807500a2004408540518a82428401580c700a2152c0028fd9029a058621587ef02de038a03ac02500ea04320afc4ff04c905761db879682b70ef43cb415987761e5a0abc3bf0f2d05561e2879682a70eac3cb414d8b6e1e5a0a5c4e11fa905262708fac80670fac01941478a3200ca0a1c5170065050627b8032827f13d4019413d8cfa00ca057c67f015d01ce21b80728233026408c41378cde0dd209ac02504f604340964005800a32ba01dc005007504ce00282de826300144cf4039800a00e2097c005053d04b600286828257001479f4085800a021206dc00501b5017e002805e80c300140304037800a00da094c0050c55021e002808681c300140704125800a0532090c0050985047e0029064823700141574115800a0482039c00500e5044e0028aa08213001451e4105800a2ab2081c0050fe90406002834481f7001419240f9800a271207ac005160d03c600289d881df001454640eb800a2af2074c005139103960028ac481c700144bb40df800a26aa06ec005135d03660028b5481ab001456440cb800a28d205cc00514c502460028a46811700144fe4081800a28c2033c00512f5016626a87970b860dc2004c005001232dc657402f800a28b412e8a308047135400ec005001a008c1298055003a2a8c0178caf036200c479f80d7114602b43cb872d0e5e21d43d587851ad6390c30c80de805f00140178f3e80ab00144d589a70bfa26ba017c0050fea17e465e854b0b860074006802300922acc0174049800a38e416f402f800a308a011c00513fa019c414401b8232184a002c005208900662438032800b0064002802300360ba4129808a804737bc0024019954600140068023099e135400c884100a9006600284fd05d200642ed864518a6288412c85ec8047001400d84d5000a006c01184d10009008e2ed8659000a006c06580490cf21f6439480f9035a003402c400583562a8c34e802301aa001425e85db0d4a411c09180811466217c0d683c28047001455280b9097a176c2f586a5208e008c035812301b213d45198e050065008e352904705b225e2002c6a5004602040d684bd0bb6217c5198b270e621f7c08080b914ca26b40118081039606b455284bd0cf617ac12783dd208a0b644bc80d9025200cc0178005158e02442ac8ce4804712f42ed812f0fb21ca43528a6500460bda05cc0b91521033e27f806a81971a8405cc1ab0171031618d8507015502e605c8fb6817b13b401940b9a08a0fcc00c80c3025e) (ReplayFast.packedGroup 6 0x13542e280110d7a2e9c85080ba8023001c004825904a600341f8800a800f000c0f481ff06960d5c15380070d1a0042005c08f001604aa008cd9b0232167a003c00703fa07a40ff810706a20ba4129800904b204ac00680a900ae023c27e800b808600dc02f8049025d001e1a582a703fe07a40018253001a00c4009866d1b36399c74184d71b0e0194003400989fe000c129803100160d1c1a7834b0156004440480091b36057c00a833d088e077410d80ba802313fc005834701560d2c1a7800304b2094c006812b006200443e280f7001e027446d815f0036005401e844721da04d43f3812d04320154017802319461b5c21080730ddd003e0188071001d0046005834b069e000c00680310f5e077400882db02720054007c06f105e003c3f740159b36146c0af4011800619bc0ee87af00160d3c129800d002612240088d9b02be02ec321865e802320cc417800f01c1002e27f800304b200c400990a1002a236c362854306ae004400580bb10b628840208ba68023003426784d301e637e46fa815b02ae37f41008ca4801713fc85088db002a150c362800304a6002c80b8a4f21da165c21b400b89fe003401890a111b600542a1810f06ae0d5412986c50006366c01682590026288407b8007001600cc05e863f0c9a006463184db04321714741400b963a002c7ae83e9004a00442094015800600348508d9b005a13fc12c825300260f8428d844b028e111c09b810f21da002c15a81e903fe167a005c03100fe1a3c2f88007163a3d740128011004e09dc10c8088800f001401d883f10ea3ee403181248007094c01880150006002c003804300523ee2003c5a7000e13fc00b805d0df20e341a087db0f2500a609482530006169c0058015009a00340188029006a19fc054803700f2191a01ac2530006169c005801518be00c40038013042e026c43a81030a9200aa005c00d006200540038253002617ac43a81030a92002c7dc883f00570adc092400b84a63ee400382530246002c001800d0062005401485f10bd621d42a4802b107e001c1298123001600e400385eb10ea152408185f10d1a004c406825f0e5a1c9c35f87b308fa173c1ee8035017a120441180ea806b17ac340803e805700340958031002620a45528081101a097c71c87270d7e03d40158481028500a685085a7000e094c006801309fa135402e882901be036433080170bd617c443a810301ca152415b80b902460204406825f0e5a1c9c35f87b308fa173c41183dd017a051c6cd401784a6037c0068829000e004c0358c5f0172085c04d88750206152415b4003802a0964129800d000613f400b8035020619ec16c830b004217ac014809b00f6016c136806b099e04d410b4035825600d40188013008a07fc1ab81fd1c2e34dc7538117099e10e472c40459e2e171c10085711a263bfc0ac8f06806b094c02284fd04b200c4009806b1f8a00d4054807b1e2e37fc77081f5194603e4759869f1b32088c06f404589fa00c4009867b05b20c2c2f5802900f60e540f08dfe802f183c5ac80690cf617ac0534003802a001c00680310026005c16c80210bd6153404d80f3047a29346fe80030b8e08046528df502ae16346fc80691bfd005e00a80310c1e040c00b8681006b190c11e8c56802f040c307825310ea001c00a80430062005c01a8fb9007f001c43a85490206004c15b8125000e21d42a4810304a6004c187812301ee002c0948133101a097c39687270d7e1ecc2e7882307ba04fc0a18147010e01c46cd40398d3e032a00bc8750a92094c00b40358a92010c129800d0062004c3e18fb9056e049418780f700561a7c31080d5089e011436285c701e6385a015c2531f720964006803901ca191c0478079006d005e39487b70ba2005c00fc01305ee094c34f8125101a048c0404017802603e44068123019500560038253001a00c40028015107e094c0068031002600ac00b872d015a3ee200bc7ab20221a7c0904015852a00140038013002a00d409880170182007c0d880ad00ea046c396836d08d21c8c3d9822900ee054421b8af710e900d6009883f000a3ee40d88c9f015900ae06e804701b100560028095002a00fc5524015800a20fc5bd8fb88027004c006843d01a2235c1298501031200542a180a5063605cc01a80a9005610bc269809f011a3d3423a803902560044222804f019a04b40f7800700ba012a027c31b02e60ba43f4812d0292130405e4035824e19ec0f28fb504161f1480480c3015e409c7f38c568057005400985010312150c4048610802b03440c48501063605cc093825311ae004c006803500560ad409d81fd03fe028c221851b09b600541ed806d0c5100d6129880901860ba46cd84470a3602ec0f282a11fce02ba015c323001a03440c48501063605cc12988d700261f14618812b0056027c29a8083006a134c02780d71549013e414804501d100d606881890a021f14095825311ae0c8c01585350026136c04f800d01a20c6c0b9828f012e18a41ed85c70b8a00140038aa501ae03c4414811f028900ae068812b00620034129801300c20624280831b02e6049c06280f70012001441f81b101ae403404840158cf626f421a82a1140229042e688748027034426a80130056133c27e88d703120c6c6c481731e3604b2009c013025600340c480148027)) (q (ReplayFast.packedGroup 4 0x2c3c38731006220fc009880d003e032a007c253001a00c400987af004212247dc8875003a20fc00285470055002e05a84a28003001c129800d0062004c005830f0246036c00083590646003c04580cb022a097c3da400f800e0004007800904b2094c00680310026004426a846f0a861b1409f808f01e600dc6fd851100bd003e0068809001d004600080070016094c091810f0012000c12c812b0062136c27e854308ea111487682fb0d2a1f9a000c541002a004c006803104a60024003800b0246043c0c486b30002400c38d80111c6e32fc0aa8e3a80230034003801509b60024009812b0062094c0058123021e062435980010e36400c001811500b21a7c04240019bf600440004015801a00c4004825303121acc003800b0246043c00984d501e600dc6fd80119b5e37d425b805e8017001c004800304b2094c006801103120d3c8508017002a135400540158022001c1a780032142005400bc1dd0cde302405d40158022001c26d800d00620d3c0c4817b0026043c00a8c0b016e20fc3238e0b024900560188dfb1be236bc34c81148023001c004800304b2094c006812b0062004c00884db09fa150c23a8441013204648768a21017600f419e88611942039c3f382fb0d1e1c6c34d8c410076152c2e185788023001c00180310026) (q (ReplayFast.packedGroup 2 0x94c00180310026001412f880d0e4e1ccc14e8001000e04ac01880090d3e22b46cd851b089603d408780fd0f9a1a5c72040098002001c01888b101b20f846cd851b0896043c08a861c800b3ee409987af0042049443a902102e232f40d88004800300042678aa5001204a4009800300020034267800f09a6) (ReplayFast.packedGroup 0 0x1546411c006883f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30924 : (runProg 6 (evenMask 217) (s30924,get4 s30924 0) p30924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h23 h64 h76 h79 h84 h88 h99 h108 h120 h124 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u24 := (R u88 Z1182 88)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s30924 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4014 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5427,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1921,Z6310,Z1921,Z1921⟩,⟨(R u23 Z2832 23),Z7140,(R u23 Z2832 23),(R u23 Z2832 23)⟩⟩,⟨⟨Z287,Z4590,Z287,Z287⟩,⟨(R Z1312 u58 58),(R Z5642 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2089 57),Z6680,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),(R Z7416 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4852 u76 76),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1485,(R Z5809 u124 124),Z1485,Z1485⟩,⟨(R u126 Z2390 126),(R Z6822 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,(R Z7749 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z5218,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1736,Z6032,Z1736,Z1736⟩,⟨Z2612,Z6944,Z2612,Z2612⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5495,Z1076,Z1076⟩,⟨Z1956,(R Z6424 u99 99),Z1956,Z1956⟩,⟨(R (R Z2901 u24 24) u54 54),Z7194,(R (R Z2901 u24 24) u54 54),(R (R Z2901 u24 24) u54 54)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4704 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1347,(R Z5691 u124 124),Z1347,Z1347⟩,⟨(R (R Z2161 u46 46) u58 58),Z6733,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7471 u99 99),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z560,(R Z4879 u76 76),Z560,Z560⟩,⟨(R u126 Z1546 126),(R (R Z5835 u120 120) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6861,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3530,Z7803,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),Z5303,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z6118,Z1761,Z1761⟩,⟨(R Z2663 u99 99),(R Z7017 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4220,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,Z5537,Z1119,Z1119⟩,⟨(R u71 Z2007 71),Z6536,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z7256,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4770 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5730 u124 124),Z1390,Z1390⟩,⟨(R u108 Z2219 108),Z6755,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3331,Z7588,Z3331,Z3331⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4903 u76 76) u124 124) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1612,(R (R Z5861 u120 120) u127 127),Z1612,Z1612⟩,⟨(R u108 Z2498 108),Z6888,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3593⟩,⟨⟨Z899,(R Z5351 u127 127),Z899,Z899⟩,⟨Z1828,Z6184,Z1828,Z1828⟩,⟨(R Z2691 u20 20),(R Z7061 u99 99),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4384,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u57 Z1242 57),(R Z5583 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u8 8),Z6594,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u57 Z3029 57),(R Z7300 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z472,(R (R Z4811 u76 76) u124 124),Z472,Z472⟩,⟨(R Z1419 u20 20),(R Z5784 u124 124),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2295,Z6787,Z2295,Z2295⟩,⟨Z3413,Z7651,Z3413,Z3413⟩⟩,⟨⟨Z689,(R Z5019 u124 124),Z689,Z689⟩,⟨(R u1 Z1672 1),Z5976,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,Z6912,Z2563,Z2563⟩,Z3651⟩,⟨⟨(R Z969 u87 87),(R Z5401 u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1888,Z6240,Z1888,Z1888⟩,⟨Z2766,Z7086,Z2766,Z2766⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4028 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u23 Z1025 23),(R Z5440 u120 120),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z1925,Z6328,Z1925,Z1925⟩,⟨(R u23 Z2840 23),(R Z7153 u99 99),(R u23 Z2840 23),(R u23 Z2840 23)⟩⟩,⟨⟨Z294,(R Z4614 u124 124),Z294,Z294⟩,⟨Z1322,(R Z5648 u124 124),Z1322,Z1322⟩,⟨(R u121 Z2117 121),Z6713,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z7446 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4863 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1497,(R (R Z5815 u120 120) u127 127),Z1497,Z1497⟩,⟨Z2401,(R Z6841 u99 99),Z2401,Z2401⟩,⟨Z3469,Z7754,Z3469,Z3469⟩⟩,⟨⟨Z800,Z5231,Z800,Z800⟩,⟨Z1743,Z6048,Z1743,Z1743⟩,⟨Z2623,Z6973,Z2623,Z2623⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4102,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5502 u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1962,Z6440,Z1962,Z1962⟩,⟨(R u57 Z2945 57),Z7199,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4724 u120 120) u124 124),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1365,(R Z5697 u127 127),Z1365,Z1365⟩,⟨Z2171,Z6740,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7491,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z609,(R (R Z4888 u76 76) u127 127),Z609,Z609⟩,⟨Z1560,(R Z5841 u124 124),Z1560,Z1560⟩,⟨Z2454,(R Z6867 u99 99),Z2454,Z2454⟩,⟨Z3564,Z7815,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R Z5309 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1767,Z6134,Z1767,Z1767⟩,⟨Z2667,Z7037,Z2667,Z2667⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4248 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5551,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u71 Z2019 71),Z6546,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7267,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4783 u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R (R Z5752 u124 124) u127 127),Z1394,Z1394⟩,⟨Z2228,Z6759,Z2228,Z2228⟩,⟨Z3351,Z7592,Z3351,Z3351⟩⟩,⟨⟨Z657,Z4947,Z657,Z657⟩,⟨Z1635,(R (R Z5866 u120 120) u124 124),Z1635,Z1635⟩,⟨(R u57 Z2518 57),Z6893,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R u84 Z905 84),(R Z5371 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1837,Z6196,Z1837,Z1837⟩,⟨(R (R Z2713 u120 120) u124 124),Z7067,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3833⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4412 u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1268 121),(R Z5595 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2067,Z6622,Z2067,Z2067⟩,⟨(R u57 Z3033 57),Z7322,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z484,(R Z4818 u76 76),Z484,Z484⟩,⟨(R u84 Z1425 84),(R (R Z5788 u124 124) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6796,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,(R Z7668 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z693,Z5031,Z693,Z693⟩,⟨(R u65 Z1703 65),Z5990,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6919,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3666⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5406 u124 124),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1898,Z6254,Z1898,Z1898⟩,⟨Z2771,Z7102,Z2771,Z2771⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4042 u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,(R Z5461 u120 120),Z1054,Z1054⟩,⟨(R (R Z1945 u46 46) u54 54),Z6350,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2874 u87 87) u120 120),Z7164,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z298,Z4654,Z298,Z298⟩,⟨Z1331,(R (R Z5652 u124 124) u127 127),Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z6721,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3209 126),Z7452,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z547,(R Z4868 u76 76),Z547,Z547⟩,⟨(R u126 Z1533 126),(R Z5820 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2413,Z6846,Z2413,Z2413⟩,⟨Z3475,Z7761,Z3475,Z3475⟩⟩,⟨⟨(R Z808 u79 79),(R Z5266 u124 124),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1753,Z6064,Z1753,Z1753⟩,⟨Z2640,(R Z6994 u99 99),Z2640,Z2640⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4114 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1106 88),(R (R Z5506 u120 120) u124 124),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z1968,Z6460,Z1968,Z1968⟩,⟨(R u121 Z2949 121),Z7224,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R Z4732 u124 124) u127 127),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1378,(R Z5701 u127 127),Z1378,Z1378⟩,⟨Z2187,Z6745,Z2187,Z2187⟩,⟨Z3317,Z7529,Z3317,Z3317⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z4893 u76 76) u127 127),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R Z1576 u15 15),(R (R Z5852 u124 124) u127 127),(R Z1576 u15 15),(R Z1576 u15 15)⟩,⟨(R u64 Z2474 64),Z6876,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3570,(R Z7825 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z882,Z5321,Z882,Z882⟩,⟨(R (R Z1790 u3 3) u39 39),Z6164,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2672,(R Z7046 u99 99),Z2672,Z2672⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4278,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5559,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2041,Z6562,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7275 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4796 u76 76) u120 120),Z440,Z440⟩,⟨Z1401,(R Z5776 u120 120),Z1401,Z1401⟩,⟨(R u108 Z2270 108),Z6769,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3357,Z7602,Z3357,Z3357⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4976 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u88 Z1643 88),(R (R Z5870 u120 120) u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u121 Z2542 121),Z6898,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨Z915,(R Z5379 u120 120),Z915,Z915⟩,⟨(R u108 Z1859 108),Z6210,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7073,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4506 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5615 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2077 u120 120),(R Z6642 u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3060 121),Z7342,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4825 u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z5793 u120 120),Z1461,Z1461⟩,⟨Z2345,Z6804,Z2345,Z2345⟩,⟨Z3430,Z7738,Z3430,Z3430⟩⟩,⟨⟨Z700,(R Z5049 u124 124),Z700,Z700⟩,⟨Z1715,(R Z6004 u99 99),Z1715,Z1715⟩,⟨Z2598,(R Z6925 u99 99),Z2598,Z2598⟩,Z3675⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z5410 u124 124),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1903,Z6272,Z1903,Z1903⟩,⟨(R u126 Z2815 126),Z7128,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u87 87),(R Z5479 u124 124),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1951,Z6404,Z1951,Z1951⟩,⟨(R u64 Z2883 64),Z7176,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4674,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1339,(R Z5662 u127 127),Z1339,Z1339⟩,⟨Z2136,Z6726,Z2136,Z2136⟩,⟨(R u64 Z3221 64),Z7463,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z552,(R (R Z4873 u76 76) u120 120),Z552,Z552⟩,⟨(R u126 Z1541 126),(R Z5831 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,(R Z6856 u99 99),Z2429,Z2429⟩,⟨Z3496,(R Z7797 u99 99),Z3496,Z3496⟩⟩,⟨⟨(R u1 Z817 1),(R Z5290 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z6102,Z1757,Z1757⟩,⟨Z2657,Z7000,Z2657,Z2657⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4196,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1114 88),(R Z5519 u124 124),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z1973,Z6476,Z1973,Z1973⟩,⟨(R u121 Z2953 121),(R Z7250 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4746 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R (R Z5706 u120 120) u127 127),Z1386,Z1386⟩,⟨(R Z2210 u44 44),Z6749,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3323,(R Z7547 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4899 u76 76) u124 124),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5856 u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2489,Z6884,Z2489,Z2489⟩,⟨Z3583,Z7848,Z3583,Z3583⟩⟩,⟨⟨(R u84 Z891 84),Z5336,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,Z6174,Z1821,Z1821⟩,⟨Z2680,Z7051,Z2680,Z2680⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4342,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5578 u120 120),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6576 u99 99),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u57 Z3019 57),Z7292,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z459,(R Z4800 u76 76),Z459,Z459⟩,⟨Z1410,(R Z5780 u120 120),Z1410,Z1410⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6783,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3375,(R Z7616 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z682,(R Z5009 u120 120),Z682,Z682⟩,⟨(R Z1655 u128 128),Z5960,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2550 121),Z6905,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3644⟩,⟨⟨(R u84 Z945 84),(R Z5388 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1864 108),Z6224,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2757,Z7079,Z2757,Z2757⟩,Z3859⟩⟩,⟨⟨⟨Z267,Z4534,Z267,Z267⟩,⟨Z1288,(R Z5631 u127 127),Z1288,Z1288⟩,⟨(R Z2081 u120 120),Z6656,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7375,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4842 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5802,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6813,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,Z7743,Z3445,Z3445⟩⟩,⟨⟨Z704,(R (R Z5055 u120 120) u127 127),Z704,Z704⟩,⟨Z1729,Z6022,Z1729,Z1729⟩,⟨Z2607,Z6936,Z2607,Z2607⟩,Z3691⟩,⟨⟨(R u84 Z1011 84),(R (R Z5415 u120 120) u124 124),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1911,Z6292,Z1911,Z1911⟩,⟨Z2825,Z7132,Z2825,Z2825⟩,(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4018 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1016 84),(R Z5428 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1922,Z6316,Z1922,Z1922⟩,⟨(R u23 Z2834 23),Z7143,(R u23 Z2834 23),(R u23 Z2834 23)⟩⟩,⟨⟨Z288,Z4598,Z288,Z288⟩,⟨(R (R Z1313 u30 30) u58 58),Z5643,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6682,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3198 126),(R Z7427 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z4856 u76 76) u120 120),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1487,(R Z5810 u127 127),Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z6827,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3455,(R Z7751 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5219 u120 120),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1737,Z6034,Z1737,Z1737⟩,⟨Z2613,Z6949,Z2613,Z2613⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R Z5496 u120 120),Z1082,Z1082⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z7195 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4716 u124 124),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1349,Z5693,Z1349,Z1349⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6735,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7472 u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z563,(R (R Z4881 u76 76) u124 124),Z563,Z563⟩,⟨Z1553,(R (R Z5836 u120 120) u127 127),Z1553,Z1553⟩,⟨(R (R Z2451 u79 79) u127 127),Z6862,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3531,Z7806,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),(R Z5305 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z6124,Z1762,Z1762⟩,⟨(R Z2664 u99 99),(R Z7020 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4224,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,Z5538,Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z6538,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),Z7262,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4780 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R Z5748 u124 124),Z1391,Z1391⟩,⟨(R u108 Z2221 108),Z6756,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3333,Z7589,Z3333,Z3333⟩⟩,⟨⟨Z652,(R Z4934 u120 120),Z652,Z652⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5862 u124 124) u127 127),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2504 u128 128),Z6889,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3594⟩,⟨⟨(R u84 Z901 84),(R Z5360 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1830,Z6186,Z1830,Z1830⟩,⟨(R u84 Z2696 84),Z7063,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3827⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4388,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1244 57),(R (R Z5584 u120 120) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2057,Z6596,Z2057,Z2057⟩,⟨(R u57 Z3030 57),Z7302,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z473,(R (R Z4812 u76 76) u127 127),Z473,Z473⟩,⟨(R Z1420 u20 20),(R Z5785 u127 127),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2310,Z6788,Z2310,Z2310⟩,⟨Z3415,Z7659,Z3415,Z3415⟩⟩,⟨⟨Z690,(R Z5020 u127 127),Z690,Z690⟩,⟨(R u65 Z1692 65),Z5978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6915,Z2576,Z2576⟩,Z3661⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z5402 u127 127),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6244,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2767,Z7092,Z2767,Z2767⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4030 u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u23 Z1027 23),(R Z5441 u124 124),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨Z1928,Z6340,Z1928,Z1928⟩,⟨(R Z2846 u39 39),(R Z7155 u99 99),(R Z2846 u39 39),(R Z2846 u39 39)⟩⟩,⟨⟨Z295,(R Z4616 u124 124),Z295,Z295⟩,⟨Z1325,(R Z5649 u127 127),Z1325,Z1325⟩,⟨(R u121 Z2119 121),Z6714,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),Z7448,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4865 u76 76) u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1498,(R (R Z5816 u124 124) u127 127),Z1498,Z1498⟩,⟨Z2402,Z6842,Z2402,Z2402⟩,⟨Z3470,Z7757,Z3470,Z3470⟩⟩,⟨⟨Z804,Z5243,Z804,Z804⟩,⟨Z1746,Z6052,Z1746,Z1746⟩,⟨Z2629,Z6974,Z2629,Z2629⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4104,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1103 88),(R Z5503 u120 120),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z1963,Z6442,Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z7200,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4726 u120 120) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,Z5698,Z1372,Z1372⟩,⟨(R u108 Z2173 108),(R Z6741 u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7505 u99 99),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z618,(R Z4889 u76 76),Z618,Z618⟩,⟨(R u23 Z1564 23),(R Z5842 u127 127),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u64 Z2462 64),Z6869,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3566,Z7817,Z3566,Z3566⟩⟩,⟨⟨Z859,(R (R Z5310 u120 120) u124 124),Z859,Z859⟩,⟨Z1773,Z6136,Z1773,Z1773⟩,⟨Z2668,Z7038,Z2668,Z2668⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4260,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5552,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u71 Z2023 71),Z6548,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z7269,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4787 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1395,(R Z5759 u124 124),Z1395,Z1395⟩,⟨Z2234,Z6761,Z2234,Z2234⟩,⟨Z3352,Z7594,Z3352,Z3352⟩⟩,⟨⟨Z663,(R Z4949 u120 120),Z663,Z663⟩,⟨(R u88 Z1637 88),(R (R Z5867 u120 120) u127 127),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u121 Z2535 121),(R Z6894 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩,⟨⟨(R u84 Z906 84),(R Z5372 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1855 108),Z6200,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2719,Z7068,Z2719,Z2719⟩,Z3835⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4416 u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u121 Z1270 121),(R Z5596 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2069,(R Z6632 u99 99),Z2069,Z2069⟩,⟨(R u57 Z3034 57),Z7333,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z485,(R Z4819 u76 76),Z485,Z485⟩,⟨(R u84 Z1431 84),Z5789,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2336,Z6798,Z2336,Z2336⟩,⟨Z3425,(R Z7671 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z695,(R Z5044 u120 120),Z695,Z695⟩,⟨(R Z1706 u99 99),Z5992,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6920,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3670⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z5407 u127 127),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1899,Z6256,Z1899,Z1899⟩,⟨(R u126 Z2803 126),Z7105,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4044 u76 76) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,(R Z5462 u124 124),Z1058,Z1058⟩,⟨(R (R Z1948 u46 46) u54 54),Z6362,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z7165,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4662 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1336,Z5654,Z1336,Z1336⟩,⟨(R u121 Z2126 121),Z6723,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7454 u99 99),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z548,(R Z4869 u76 76),Z548,Z548⟩,⟨(R u126 Z1535 126),(R Z5822 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6847,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3489,Z7762,Z3489,Z3489⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5275 u124 124),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1754,Z6068,Z1754,Z1754⟩,⟨Z2644,Z6995,Z2644,Z2644⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,(R (R Z5507 u120 120) u127 127),Z1107,Z1107⟩,⟨Z1969,Z6464,Z1969,Z1969⟩,⟨(R u121 Z2950 121),Z7228,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z387,(R Z4739 u76 76),Z387,Z387⟩,⟨Z1379,(R Z5702 u120 120),Z1379,Z1379⟩,⟨Z2189,Z6746,Z2189,Z2189⟩,⟨Z3318,Z7530,Z3318,Z3318⟩⟩,⟨⟨Z631,(R (R Z4895 u76 76) u120 120),Z631,Z631⟩,⟨Z1580,Z5853,Z1580,Z1580⟩,⟨(R u108 Z2481 108),Z6877,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3572,(R Z7830 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R Z885 u20 20),Z5323,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1791 u3 3) u39 39),Z6168,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2674,Z7047,Z2674,Z2674⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4294,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1219 84) 88),(R Z5565 u127 127),(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨Z2042,Z6564,Z2042,Z2042⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7276 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z452,(R (R Z4797 u76 76) u124 124),Z452,Z452⟩,⟨Z1404,(R Z5777 u124 124),Z1404,Z1404⟩,⟨(R u108 Z2273 108),(R Z6772 u99 99),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3359,(R Z7605 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z679,(R Z4999 u120 120),Z679,Z679⟩,⟨Z1644,(R (R Z5871 u124 124) u127 127),Z1644,Z1644⟩,⟨(R u121 Z2544 121),Z6899,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3635⟩,⟨⟨Z917,(R Z5380 u124 124),Z917,Z917⟩,⟨Z1860,Z6212,Z1860,Z1860⟩,⟨(R (R Z2744 u54 54) u61 61),Z7074,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4508 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5616 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,(R Z6644 u99 99),Z2078,Z2078⟩,⟨(R (R Z3069 u124 124) u127 127),Z7354,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4835 u76 76) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5794 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2346,Z6808,Z2346,Z2346⟩,⟨Z3437,Z7739,Z3437,Z3437⟩⟩,⟨⟨Z701,(R Z5051 u120 120),Z701,Z701⟩,⟨Z1723,Z6008,Z1723,Z1723⟩,⟨Z2599,Z6927,Z2599,Z2599⟩,Z3677⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R Z5412 u120 120),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1905,Z6276,Z1905,Z1905⟩,⟨(R u126 Z2816 126),Z7129,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1073 u87 87),(R Z5480 u127 127),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1953,Z6410,Z1953,Z1953⟩,⟨Z2884,Z7178,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z329 71),(R Z4688 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1340,(R Z5670 u124 124),Z1340,Z1340⟩,⟨Z2145,Z6729,Z2145,Z2145⟩,⟨Z3231,Z7465,Z3231,Z3231⟩⟩,⟨⟨Z554,(R (R Z4874 u76 76) u124 124),Z554,Z554⟩,⟨(R u126 Z1542 126),(R Z5832 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2432,Z6857,Z2432,Z2432⟩,⟨Z3498,(R Z7798 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),(R Z5296 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z6104,Z1758,Z1758⟩,⟨(R Z2660 u99 99),Z7001,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4214,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1115 88),Z5521,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z1974,Z6484,Z1974,Z1974⟩,⟨(R u121 Z2954 121),Z7252,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z410,(R (R Z4748 u76 76) u120 120),Z410,Z410⟩,⟨Z1387,(R (R Z5707 u124 124) u127 127),Z1387,Z1387⟩,⟨(R Z2212 u44 44),Z6751,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,(R Z7549 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4900 u76 76) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5857 u120 120),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u108 Z2491 108),Z6885,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3585⟩,⟨⟨(R u84 Z892 84),(R Z5337 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,Z6176,Z1822,Z1822⟩,⟨Z2683,Z7054,Z2683,Z2683⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4350,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u88 (R Z1232 u87 87) 88) u120 120),(R Z5580 u127 127),(R (R u88 (R Z1232 u87 87) 88) u120 120),(R (R u88 (R Z1232 u87 87) 88) u120 120)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6580,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u57 Z3020 57),Z7293,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z461,(R Z4807 u76 76),Z461,Z461⟩,⟨Z1413,(R Z5781 u124 124),Z1413,Z1413⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6784,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3376,(R Z7645 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z683,Z5015,Z683,Z683⟩,⟨Z1659,Z5962,Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6907,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩,⟨⟨(R u84 Z947 84),(R Z5394 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1867 u99 99),Z6226,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2758,Z7080,Z2758,Z2758⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4548 u124 124),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1290,(R Z5635 u120 120),Z1290,Z1290⟩,⟨(R Z2082 u120 120),Z6664,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7381 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4846 u76 76) u120 120),Z493,Z493⟩,⟨Z1475,(R Z5804 u120 120),Z1475,Z1475⟩,⟨(R u126 Z2384 126),Z6816,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,Z7745,Z3446,Z3446⟩⟩,⟨⟨Z758,(R (R Z5056 u124 124) u127 127),Z758,Z758⟩,⟨Z1730,Z6024,Z1730,Z1730⟩,⟨Z2608,Z6937,Z2608,Z2608⟩,Z3696⟩,⟨⟨(R u84 Z1012 84),(R (R Z5416 u120 120) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1914,Z6298,Z1914,Z1914⟩,⟨Z2826,Z7134,Z2826,Z2826⟩,(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4022 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1020 84),(R Z5429 u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1923,(R Z6322 u99 99),Z1923,Z1923⟩,⟨Z2836,(R Z7145 u99 99),Z2836,Z2836⟩⟩,⟨⟨Z291,Z4602,Z291,Z291⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5644 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z6708,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3199 126),Z7444,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4857 u76 76) u124 124),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1495,(R Z5812 u124 124),Z1495,Z1495⟩,⟨(R u126 Z2393 126),Z6839,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,(R Z7752 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z798,(R Z5220 u124 124),Z798,Z798⟩,⟨Z1739,Z6040,Z1739,Z1739⟩,⟨Z2619,Z6961,Z2619,Z2619⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5497 u124 124),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1960,Z6430,Z1960,Z1960⟩,⟨(R u57 Z2940 57),Z7196,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4720 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R Z5695 u120 120),Z1358,Z1358⟩,⟨(R u108 Z2164 108),Z6738,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7481,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z570 u44 44),(R (R Z4882 u76 76) u127 127),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1554,(R (R Z5837 u124 124) u127 127),Z1554,Z1554⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6864 u99 99),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3533,Z7809,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z849 65),(R Z5307 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z6130,Z1763,Z1763⟩,⟨(R Z2665 u99 99),(R Z7021 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4228,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R Z5541 u127 127),Z1127,Z1127⟩,⟨(R u71 Z2013 71),(R Z6542 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),(R Z7265 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4781 u76 76) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R (R Z5750 u120 120) u124 124),Z1392,Z1392⟩,⟨(R u108 Z2222 108),(R Z6757 u99 99),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3335,(R Z7590 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z653,Z4940,Z653,Z653⟩,⟨Z1633,(R Z5864 u124 124),Z1633,Z1633⟩,⟨(R u57 Z2509 57),Z6891,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩,⟨⟨(R u84 Z903 84),(R Z5361 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,Z6188,Z1831,Z1831⟩,⟨(R u84 Z2702 84),Z7065,(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z4392,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u57 Z1248 57),(R (R Z5585 u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,Z6600,Z2058,Z2058⟩,⟨(R u57 Z3031 57),Z7318,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z476,(R Z4813 u76 76),Z476,Z476⟩,⟨Z1421,(R (R Z5786 u120 120) u124 124),Z1421,Z1421⟩,⟨(R (R Z2316 u46 46) u61 61),Z6790,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3417,Z7662,Z3417,Z3417⟩⟩,⟨⟨Z691,(R Z5026 u120 120),Z691,Z691⟩,⟨(R u65 Z1694 65),Z5980,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6917,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u84 Z998 84),Z5403,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6246,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2769,Z7097,Z2769,Z2769⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4036 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,Z5443,Z1032,Z1032⟩,⟨Z1931,Z6342,Z1931,Z1931⟩,⟨Z2863,(R Z7156 u99 99),Z2863,Z2863⟩⟩,⟨⟨Z296,Z4636,Z296,Z296⟩,⟨Z1326,(R (R Z5650 u120 120) u124 124),Z1326,Z1326⟩,⟨(R u121 Z2121 121),Z6715,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3207 126),Z7450,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4866 u76 76) u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1499,Z5818,Z1499,Z1499⟩,⟨Z2404,Z6843,Z2404,Z2404⟩,⟨Z3471,Z7758,Z3471,Z3471⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5256 u124 124),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1750,Z6056,Z1750,Z1750⟩,⟨Z2632,Z6977,Z2632,Z2632⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R Z4110 u120 120),Z35,Z35⟩,⟨(R u88 Z1104 88),(R Z5504 u124 124),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z1965,Z6448,Z1965,Z1965⟩,⟨(R u57 Z2947 57),Z7205,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z4728 u120 120) u127 127),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1373,(R Z5699 u120 120),Z1373,Z1373⟩,⟨(R u108 Z2175 108),Z6742,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7524 u99 99),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z4891 u76 76) u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1566,(R (R Z5850 u120 120) u124 124),Z1566,Z1566⟩,⟨Z2463,Z6872,Z2463,Z2463⟩,⟨Z3568,(R Z7821 u99 99),Z3568,Z3568⟩⟩,⟨⟨Z864,(R (R Z5311 u120 120) u127 127),Z864,Z864⟩,⟨(R (R Z1787 u3 3) u39 39),Z6138,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2669,Z7041,Z2669,Z2669⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4274,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5555,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R Z2024 u99 99),Z6550,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2963 121),Z7270,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4793 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1397,(R Z5766 u124 124),Z1397,Z1397⟩,⟨(R Z2241 u99 99),Z6762,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3353,Z7595,Z3353,Z3353⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4950 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1638,(R (R Z5868 u124 124) u127 127),Z1638,Z1638⟩,⟨(R u121 Z2538 121),Z6895,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩,⟨⟨Z909,Z5376,Z909,Z909⟩,⟨Z1857,Z6202,Z1857,Z1857⟩,⟨Z2735,Z7070,Z2735,Z2735⟩,Z3837⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4422,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 Z1271 121),(R Z5606 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R Z6634 u99 99),Z2071,Z2071⟩,⟨(R u121 Z3058 121),Z7334,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z486,(R (R Z4823 u76 76) u120 120),Z486,Z486⟩,⟨(R (R Z1443 u76 76) u124 124),Z5791,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2342,(R Z6799 u99 99),Z2342,Z2342⟩,⟨Z3427,(R Z7672 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z696,(R Z5046 u127 127),Z696,Z696⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨Z2589,Z6922,Z2589,Z2589⟩,Z3671⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z5408,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1900,Z6260,Z1900,Z1900⟩,⟨(R u126 Z2806 126),Z7108,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4046 u76 76) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,(R Z5471 u124 124),Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6374 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7170,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4666 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1337,Z5655,Z1337,Z1337⟩,⟨(R u121 Z2128 121),(R Z6724 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3219 64),(R Z7461 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z549,(R Z4870 u76 76),Z549,Z549⟩,⟨(R u126 Z1536 126),Z5828,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6849 u99 99),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3493,Z7766,Z3493,Z3493⟩⟩,⟨⟨Z811,(R Z5283 u124 124),Z811,Z811⟩,⟨Z1755,Z6094,Z1755,Z1755⟩,⟨Z2646,Z6996,Z2646,Z2646⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4120 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R (R Z5508 u124 124) u127 127),Z1108,Z1108⟩,⟨Z1971,(R Z6468 u99 99),Z1971,Z1971⟩,⟨(R u121 Z2951 121),Z7248,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4743 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z5704 u127 127),Z1384,Z1384⟩,⟨Z2200,Z6747,Z2200,Z2200⟩,⟨Z3319,(R Z7539 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z632,(R (R Z4896 u76 76) u124 124),Z632,Z632⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5854 u120 120),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u108 Z2485 108),Z6881,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3574,(R Z7832 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z887 u20 20),(R Z5324 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,Z6170,Z1818,Z1818⟩,⟨Z2677,Z7048,Z2677,Z2677⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4308 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1220 84) 88),Z5573,(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨Z2044,Z6566,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7278,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z453,(R (R Z4798 u76 76) u127 127),Z453,Z453⟩,⟨Z1406,(R Z5778 u127 127),Z1406,Z1406⟩,⟨(R u108 Z2279 108),Z6777,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩,⟨⟨Z680,(R Z5001 u127 127),Z680,Z680⟩,⟨(R u88 Z1646 88),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u121 Z2547 121),Z6900,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3641⟩,⟨⟨(R u23 Z928 23),(R Z5381 u127 127),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u108 Z1861 108),Z6214,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2748,(R Z7075 u99 99),Z2748,Z2748⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4518,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),Z5620,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),(R Z6646 u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 Z3076 64),(R Z7355 u99 99),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4837 u76 76) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5795 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6810,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z7741 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z702,(R Z5053 u127 127),Z702,Z702⟩,⟨Z1724,Z6012,Z1724,Z1724⟩,⟨Z2602,Z6932,Z2602,Z2602⟩,Z3689⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R Z5413 u124 124),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1908,Z6284,Z1908,Z1908⟩,⟨(R u126 Z2818 126),(R Z7130 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4062,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1074,(R Z5486 u124 124),Z1074,Z1074⟩,⟨Z1954,Z6412,Z1954,Z1954⟩,⟨(R u64 Z2886 64),Z7192,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4698 u120 120),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1341,(R Z5677 u120 120),Z1341,Z1341⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6731,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7466,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z557,(R (R Z4875 u76 76) u127 127),Z557,Z557⟩,⟨(R u126 Z1544 126),(R Z5833 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2438,Z6858,Z2438,Z2438⟩,⟨Z3505,(R Z7800 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z5299,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,Z6110,Z1759,Z1759⟩,⟨Z2661,Z7011,Z2661,Z2661⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4216,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1116 88),(R Z5530 u124 124),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z1975,Z6492,Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z7254,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4749 u76 76) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5715 u124 124),Z1388,Z1388⟩,⟨(R Z2213 u44 44),Z6752,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3326,(R Z7550 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z4901 u76 76) u120 120) u124 124),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5859 u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u108 Z2493 108),Z6886,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3589⟩,⟨⟨(R u84 Z894 84),Z5348,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1824,Z6178,Z1824,Z1824⟩,⟨(R Z2689 u20 20),Z7056,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3818⟩⟩,⟨⟨⟨Z141,(R Z4362 u124 124),Z141,Z141⟩,⟨Z1235,(R Z5581 u120 120),Z1235,Z1235⟩,⟨(R (R Z2054 u8 8) u39 39),Z6584,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u57 Z3021 57),Z7295,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z462,(R Z4809 u76 76),Z462,Z462⟩,⟨(R Z1415 u20 20),(R Z5782 u127 127),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6785,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3380,Z7647,Z3380,Z3380⟩⟩,⟨⟨Z684,Z5016,Z684,Z684⟩,⟨(R u1 Z1663 1),Z5964,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z6909,Z2556,Z2556⟩,Z3647⟩,⟨⟨(R u84 Z952 84),(R Z5395 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,Z6232,Z1871,Z1871⟩,⟨Z2761,Z7083,Z2761,Z2761⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4570,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5637 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2083,Z6666,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7404 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z503,(R (R Z4848 u76 76) u127 127),Z503,Z503⟩,⟨Z1476,Z5807,Z1476,Z1476⟩,⟨(R u126 Z2386 126),Z6819,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,Z7746,Z3449,Z3449⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5205 u120 120),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1734,Z6028,Z1734,Z1734⟩,⟨Z2610,(R Z6939 u99 99),Z2610,Z2610⟩,Z3707⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5417 u124 124) u127 127),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1919,Z6300,Z1919,Z1919⟩,⟨Z2827,Z7135,Z2827,Z2827⟩,(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4026 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z5439,Z1023,Z1023⟩,⟨Z1924,(R Z6324 u99 99),Z1924,Z1924⟩,⟨(R u23 Z2838 23),Z7149,(R u23 Z2838 23),(R u23 Z2838 23)⟩⟩,⟨⟨Z293,(R Z4610 u120 120),Z293,Z293⟩,⟨Z1315,(R Z5647 u120 120),Z1315,Z1315⟩,⟨(R u121 Z2115 121),Z6710,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3204 126),Z7445,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z535,(R Z4862 u76 76),Z535,Z535⟩,⟨Z1496,(R (R Z5814 u120 120) u124 124),Z1496,Z1496⟩,⟨(R u126 Z2394 126),Z6840,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,(R Z7753 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z799,(R Z5221 u127 127),Z799,Z799⟩,⟨Z1741,Z6044,Z1741,Z1741⟩,⟨Z2620,Z6972,Z2620,Z2620⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5500 u120 120),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1961,Z6432,Z1961,Z1961⟩,⟨(R u57 Z2941 57),Z7197,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4722 u120 120) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1364,(R Z5696 u124 124),Z1364,Z1364⟩,⟨(R u108 Z2166 108),Z6739,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7488,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z599,(R (R Z4886 u76 76) u120 120),Z599,Z599⟩,⟨Z1557,(R Z5840 u120 120),Z1557,Z1557⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6866 u99 99),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3563,Z7810,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R Z5308 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,Z6132,Z1764,Z1764⟩,⟨Z2666,Z7036,Z2666,Z2666⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4230,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5549 u124 124),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u71 Z2018 71),(R Z6544 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z7266,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4782 u76 76) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R Z5751 u120 120) u127 127),Z1393,Z1393⟩,⟨(R u108 Z2225 108),Z6758,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3337,Z7591,Z3337,Z3337⟩⟩,⟨⟨Z654,Z4946,Z654,Z654⟩,⟨(R u88 Z1634 88),(R Z5865 u127 127),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u57 Z2512 57),Z6892,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3606⟩,⟨⟨(R u84 Z904 84),(R Z5370 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,Z6194,Z1834,Z1834⟩,⟨(R u84 Z2708 84),Z7066,(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z4396,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u121 Z1265 121),(R (R Z5586 u124 124) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2061,(R Z6602 u99 99),Z2061,Z2061⟩,⟨(R u57 Z3032 57),Z7320,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z483,(R Z4815 u76 76),Z483,Z483⟩,⟨(R u84 Z1422 84),(R (R Z5787 u120 120) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6791,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,Z7665,Z3422,Z3422⟩⟩,⟨⟨Z692,(R Z5027 u124 124),Z692,Z692⟩,⟨(R u65 Z1695 65),Z5984,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6918,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R u84 Z1000 84),(R Z5405 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6248,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2770,(R Z7100 u99 99),Z2770,Z2770⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4038 u76 76) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1038 23),(R Z5452 u124 124),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z1937,Z6348,Z1937,Z1937⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z7160,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z297,(R Z4644 u124 124),Z297,Z297⟩,⟨Z1328,(R (R Z5651 u120 120) u127 127),Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z6716,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3208 126),Z7451,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4867 u76 76) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 Z1530 126),Z5819,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2407,Z6845,Z2407,Z2407⟩,⟨Z3472,Z7760,Z3472,Z3472⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5261,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1752,Z6062,Z1752,Z1752⟩,⟨Z2633,Z6993,Z2633,Z2633⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4112 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1105 88),(R Z5505 u127 127),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1966,Z6456,Z1966,Z1966⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7217,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4730 u124 124) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1375,(R Z5700 u124 124),Z1375,Z1375⟩,⟨(R u108 Z2177 108),Z6743,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7526,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z4892 u76 76) u124 124),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u23 Z1568 23),(R (R Z5851 u120 120) u127 127),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u64 Z2464 64),Z6875,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3569,(R Z7824 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z873,(R (R Z5312 u124 124) u127 127),Z873,Z873⟩,⟨(R (R Z1788 u3 3) u39 39),Z6162,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2671,Z7043,Z2671,Z2671⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4276,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5558 u127 127),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2030,Z6558,Z2030,Z2030⟩,⟨(R u121 Z2964 121),(R Z7273 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z436,(R Z4794 u76 76),Z436,Z436⟩,⟨Z1398,Z5774,Z1398,Z1398⟩,⟨(R u108 Z2269 108),Z6764,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3355,Z7596,Z3355,Z3355⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4951 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u88 Z1640 88),(R (R Z5869 u120 120) u124 124),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u121 Z2541 121),Z6896,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨Z910,Z5377,Z910,Z910⟩,⟨(R u108 Z1858 108),(R Z6208 u99 99),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7072,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4504 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5607 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2074,(R Z6636 u99 99),Z2074,Z2074⟩,⟨(R u121 Z3059 121),Z7341,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4824 u76 76) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1447,Z5792,Z1447,Z1447⟩,⟨Z2344,Z6801,Z2344,Z2344⟩,⟨Z3428,(R Z7734 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z699,Z5047,Z699,Z699⟩,⟨Z1713,(R Z6002 u99 99),Z1713,Z1713⟩,⟨Z2590,Z6923,Z2590,Z2590⟩,Z3674⟩,⟨⟨(R u84 Z1005 84),(R Z5409 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1902,(R Z6268 u99 99),Z1902,Z1902⟩,⟨(R u126 Z2807 126),(R Z7111 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u87 87),Z5475,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6394,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7172,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4668 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1338,(R Z5661 u124 124),Z1338,Z1338⟩,⟨Z2131,Z6725,Z2131,Z2131⟩,⟨(R u64 Z3220 64),Z7462,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z551,(R Z4872 u76 76),Z551,Z551⟩,⟨(R u126 Z1539 126),(R Z5829 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2428,Z6851,Z2428,Z2428⟩,⟨Z3495,Z7768,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z814 1),Z5285,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6100,Z1756,Z1756⟩,⟨Z2652,Z6999,Z2652,Z2652⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4192,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,Z5517,Z1109,Z1109⟩,⟨Z1972,Z6472,Z1972,Z1972⟩,⟨(R u121 Z2952 121),Z7249,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4745 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R (R Z5705 u120 120) u124 124),Z1385,Z1385⟩,⟨Z2207,Z6748,Z2207,Z2207⟩,⟨Z3321,Z7541,Z3321,Z3321⟩⟩,⟨⟨Z635,(R (R Z4898 u76 76) u120 120),Z635,Z635⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5855 u124 124),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u108 Z2487 108),Z6883,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3581,Z7846,Z3581,Z3581⟩⟩,⟨⟨(R Z888 u20 20),(R Z5325 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1819,Z6172,Z1819,Z1819⟩,⟨Z2678,Z7050,Z2678,Z2678⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4316,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1222 88),Z5577,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2047,Z6568,Z2047,Z2047⟩,⟨Z3018,Z7285,Z3018,Z3018⟩⟩,⟨⟨Z456,(R Z4799 u76 76),Z456,Z456⟩,⟨Z1407,Z5779,Z1407,Z1407⟩,⟨(R (R u108 Z2289 108) u124 124),Z6780,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3373,(R Z7613 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z681,Z5007,Z681,Z681⟩,⟨(R u88 Z1649 88),Z5958,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u121 Z2548 121),Z6901,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5387 u120 120),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u108 Z1862 108),Z6216,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2755,Z7077,Z2755,Z2755⟩,Z3858⟩⟩,⟨⟨⟨Z247,Z4526,Z247,Z247⟩,⟨(R u121 Z1280 121),(R Z5630 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u120 120),(R Z6652 u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 Z3089 64),Z7357,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z491,(R Z4838 u76 76),Z491,Z491⟩,⟨(R (R Z1471 u30 30) u61 61),Z5797,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6811 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,Z7742,Z3443,Z3443⟩⟩,⟨⟨Z703,(R (R Z5054 u120 120) u124 124),Z703,Z703⟩,⟨Z1726,Z6020,Z1726,Z1726⟩,⟨Z2605,Z6934,Z2605,Z2605⟩,Z3690⟩,⟨⟨(R u84 Z1010 84),(R Z5414 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1909,Z6288,Z1909,Z1909⟩,⟨(R Z2821 u120 120),Z7131,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4068,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u87 87),Z5494,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1955,Z6416,Z1955,Z1955⟩,⟨(R u64 Z2895 64),Z7193,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4702 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1346,(R Z5685 u124 124),Z1346,Z1346⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6732,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7469 u99 99),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z558,(R Z4876 u76 76),Z558,Z558⟩,⟨(R u126 Z1545 126),(R Z5834 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2449 u79 79),Z6860,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3527,(R Z7801 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),(R Z5301 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z6112,Z1760,Z1760⟩,⟨(R Z2662 u99 99),Z7014,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4218,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1118 88),Z5535,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z1976,Z6534,Z1976,Z1976⟩,⟨(R u121 Z2956 121),Z7255,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4750 u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5723 u124 124),Z1389,Z1389⟩,⟨(R u108 Z2216 108),Z6754,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3327,Z7568,Z3327,Z3327⟩⟩,⟨⟨Z650,(R (R (R Z4902 u76 76) u120 120) u127 127),Z650,Z650⟩,⟨Z1606,(R (R Z5860 u120 120) u124 124),Z1606,Z1606⟩,⟨Z2495,Z6887,Z2495,Z2495⟩,Z3591⟩,⟨⟨Z897,(R Z5349 u120 120),Z897,Z897⟩,⟨Z1825,Z6182,Z1825,Z1825⟩,⟨(R Z2690 u20 20),Z7058,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3821⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4364 u124 124),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1239 57),(R Z5582 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6592,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u57 Z3022 57),Z7297,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z464,(R (R Z4810 u76 76) u120 120),Z464,Z464⟩,⟨(R Z1416 u20 20),(R Z5783 u120 120),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R Z6786 u99 99),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3410,Z7650,Z3410,Z3410⟩⟩,⟨⟨Z686,(R Z5018 u120 120),Z686,Z686⟩,⟨(R u1 Z1666 1),Z5972,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6911,Z2560,Z2560⟩,Z3649⟩,⟨⟨Z958,(R Z5400 u120 120),Z958,Z958⟩,⟨Z1879,Z6236,Z1879,Z1879⟩,⟨Z2764,Z7085,Z2764,Z2764⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4584 u124 124),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5639,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z6672,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7413,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z509,(R Z4850 u76 76),Z509,Z509⟩,⟨Z1481,(R Z5808 u120 120),Z1481,Z1481⟩,⟨(R u126 Z2388 126),Z6821,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z7747,Z3451,Z3451⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5206 u124 124),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨Z2611,Z6941,Z2611,Z2611⟩,Z3708⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),Z5424,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1920,Z6304,Z1920,Z1920⟩,⟨Z2830,Z7136,Z2830,Z2830⟩,(R Z4012 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30924 ok30924)
