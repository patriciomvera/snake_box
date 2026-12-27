import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s40022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 8560009908611962896406) (lf 57349)) (node (lf 123705863954589) (lf 837764096744439852) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 1053958869493825620) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 134701986218032) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 3391859) (lf 855768597501820954) (lf 1155085)) (node (lf 57727649128485) (lf 8412553067204515938358) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 1103469878763061256) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332567638062) (lf 134705744511064) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 837755301054070812) (lf 90165322760228) (lf 14161240211)) (node (lf 3959873587) (lf 954865384040333370) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1130504671472320532) (lf 52232775721031) (lf 52232775721031)) (node (lf 135805122822326) (lf 6789068428839538032652) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 87421711769747) (lf 1026920777309929512) (lf 1071957873766563896) (lf 87421711769747)) (node (lf 66524816023593) (lf 126451891093568) (lf 66524816023593) (lf 66524816023593)) (node (lf 8265145767599913156766) (lf 1130494776672829472) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162391) (lf 8781532961585907662860) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597573) (lf 3293521) (lf 8560117995003019984918) (lf 1597573)) (node (lf 12013854883) (lf 819754096684089396) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 1053959968602800214) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738601) (lf 138001058037816) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828892453707908) (lf 117656804573224) (lf 7231916398394055458848) (lf 918828892453707908)) (node (lf 15704998060) (lf 100063611715638) (lf 15704998060) (lf 15704998060)) (node (lf 5436465227) (lf 1130514566271811592) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 5903624711100845686792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147925125) (lf 918820094346887196) (lf 8191183122324250886182) (lf 12147925125)) (node (lf 1387139475112755220) (lf 1053944575440011322) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1549291054346977364) (lf 1130488178931875862) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1810621) (lf 675616915288408076) (lf 1810621) (lf 1810621))) (node (node (lf 18143888187405) (lf 131948912050216) (lf 999906875724726340) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 1008923977697722454) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101313184) (lf 1103509462792863776) (lf 15101313184) (lf 15101313184)) (node (lf 3211553) (lf 8559964871516177481748) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 999881586957139990) (lf 2483200005)) (node (lf 125906229436549) (lf 954873084245606452) (lf 125906229436549) (lf 125906229436549)) (node (lf 127556839309448) (lf 119855224127578) (lf 127556839309448) (lf 127556839309448)) (node (lf 199018786078794) (lf 1130534361105285182) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1695903) (lf 13422878840) (lf 882793493800976416) (lf 1695903)) (node (lf 103915728511141) (lf 981884782378696758) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716465226540220432) (lf 1103469879031496716) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023669) (lf 7010483398720960593928) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 8855473069064303984668) (lf 96762929397808) (lf 14429642899)) (node (lf 34638307581975) (lf 112158239719488) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 137998776270870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 720652910891106316) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 1035944469373550632) (lf 111056580640842) (lf 8117414157133615939724)) (node (lf 69823216705583) (lf 126457259999334) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 1130514568150859812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 6789140490831622602772) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3457383) (lf 7010483408616565243930) (lf 581639)) (node (lf 100066766635142) (lf 1008905280631341108) (lf 100066766635142) (lf 100066766635142)) (node (lf 129206509478091) (lf 1053968764695822438) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906480301) (lf 134703731048522) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715081) (lf 963856087935942684) (lf 6789149506826970382372) (lf 10805715081)) (node (lf 35737416605737) (lf 963872580610555962) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 137998105247756) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 6789194527430081380360) (lf 2007269) (lf 2007269))) (node (node (lf 12416360585) (lf 954862082686615592) (lf 855785090176237624) (lf 12416360585)) (node (lf 7010591510958326464662) (lf 117656200593472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 1130504671874973722) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 747674509863337996) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 123153356161064) (lf 12819112095) (lf 12819112095)) (node (lf 4362592289) (lf 112158642733132) (lf 4362592289) (lf 4362592289)) (node (lf 1892455) (lf 1103492970520854566) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 909808493958610964) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548869) (lf 3162443) (lf 7010555464011580047382) (lf 548869)) (node (lf 123705863938193) (lf 94566053576748) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713432342723) (lf 981902374967394390) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108013067185963174) (lf 1130525564072607792) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 1071941381092065306) (lf 81000834017446539126980612)) (node (lf 31339370061833) (lf 837769594302578742) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495239061920055308) (lf 1103473177297993736) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058063) (lf 1103509466953613406) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801187861) (lf 1026906483658850332) (lf 999889283538616356) (lf 46732801187861)) (node (lf 12148170899) (lf 8265123232001670463546) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 1103492969312894996) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543862660726840) (lf 7453151215494289850380) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 102815008776339) (lf 1080966172666970152) (lf 882809985267433534) (lf 102815008776339)) (node (lf 1531963) (lf 128651317035072) (lf 1531963) (lf 1531963)) (node (lf 1004422578034032798) (lf 1103486373048336416) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293463) (lf 1071933684510670860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3424597) (lf 855766398478565398) (lf 1335443)) (node (lf 1351717) (lf 109963242897460) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1008926171352268890) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196226605860044840) (lf 1103512762938409016) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 253963) (lf 100059853537291) (lf 8781442900588476366880) (lf 253963)) (node (lf 26941055082509) (lf 109963377573942) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1103503963624030216) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074417) (lf 5903633718300100444168) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525670533) (lf 8043744272225569259548) (lf 999890383050309670) (lf 117108525670533)) (node (lf 103916265447573) (lf 102263038083130) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558297154224275530) (lf 1130493676490096662) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 69826438225983) (lf 6051225687487578062860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223397525) (lf 119860189937704) (lf 1044946171204288582) (lf 88521223397525)) (node (lf 12685058221) (lf 1008926176720978010) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 1103473179177041956) (lf 7181492323) (lf 7181492323)) (node (lf 3326241) (lf 7010456383720266088468) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 8560199059796312801302) (lf 10000343173)) (node (lf 1026919682161262724) (lf 918833288083767348) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 1026943868799320160) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1103512763743715396) (lf 16040943819) (lf 16040943819))) (node (node (lf 2214731789) (lf 1026938371845161046) (lf 87966836375584) (lf 2214731789)) (node (lf 103915460010125) (lf 1026920778652483638) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 8781370829800298774536) (lf 2007219) (lf 2007219))) (node (node (lf 118208171532435) (lf 1053928083168247836) (lf 909823887658270768) (lf 118208171532435)) (node (lf 105015777091735) (lf 1008922871206674496) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 1130525562327777302) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 8781370831999322030092) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 1008923970718318632) (lf 1071967769371279434) (lf 2214846491)) (node (lf 96114251527134608588390430) (lf 131954818089072) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603336999258325028) (lf 1130525563267301412) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309873) (lf 6789149498030877360148) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3309929) (lf 6125057707475405668378) (lf 1122313)) (node (lf 26940786663461) (lf 1035926878395613236) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509461699) (lf 1080992561483350122) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929871) (lf 1130525565817438282) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1204243) (lf 1080949679992406044) (lf 792723700276658212) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 1053944574500143162) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531272257522516036) (lf 1103464382010146836) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147495) (lf 828737102924939272) (lf 8121147495) (lf 8121147495))) (node (node (lf 101165808402580) (lf 1026919677798285352) (lf 882806687403638840) (lf 101165808402580)) (node (lf 9076653869361651826838) (lf 119855223881792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424664186958) (lf 134700509741082) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3326221) (lf 792710506137124876) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 125352782102568) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 963886876543598676) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 137999850078246) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162431) (lf 1071938082557329428) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 792716003695263766) (lf 548875)) (node (lf 2617548835) (lf 981879284820557868) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1008923972329013334) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 1103489673193881656) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112710479126669) (lf 3539321) (lf 6125057710773940551712) (lf 112710479126669)) (node (lf 89464347826477860678582308) (lf 954863182198341686) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 121509793800333) (lf 1103483072902791176) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436268750) (lf 5460866824533992112136) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10537312403) (lf 85770363207708) (lf 792724799788285990) (lf 10537312403)) (node (lf 12550824099) (lf 1008908579568877626) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568553951382) (lf 134700107235348) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056429) (lf 8559955859918876213260) (lf 2056429) (lf 2056429))) (node (node (lf 981871590655615122) (lf 112155286831144) (lf 1044939574134489150) (lf 981871590655615122)) (node (lf 12819341499) (lf 1080976074177642572) (lf 12819341499) (lf 12819341499)) (node (lf 6510338129) (lf 137999447277600) (lf 6510338129) (lf 6510338129)) (node (lf 3244315) (lf 76971720179724) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3178841) (lf 882787995034877974) (lf 1089541)) (node (lf 55528894341157) (lf 981883680853590068) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 8855473103149164445786) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388489) (lf 1130514569895690302) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 647199) (lf 123151745286155) (lf 8560118000500578123808) (lf 647199)) (node (lf 11879686309) (lf 8486421108292781178934) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 1103512759717183496) (lf 7449731143) (lf 7449731143)) (node (lf 132507124957360) (lf 6051225685288554807304) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1237015) (lf 8486484144393913319452) (lf 8781478938181588418608) (lf 1237015)) (node (lf 9002857885867424759956) (lf 123158724870208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350171) (lf 1103483073842315286) (lf 122610379350171) (lf 122610379350171)) (node (lf 1040449) (lf 693631313126834188) (lf 1040449) (lf 1040449))) (node (node (lf 86322065875085) (lf 13422755880) (lf 127550328799302) (lf 86322065875085)) (node (lf 1564735) (lf 1080987069293920352) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1103483074781839396) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 6051252713483388846100) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3375461) (lf 1044917583902015510) (lf 11074117765)) (node (lf 30239321546787) (lf 954862085505450036) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979623499) (lf 123153759010912) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 16844980294) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473609) (lf 126452897874022) (lf 909815091028377632) (lf 3288473609)) (node (lf 7449485359) (lf 1035927978309894198) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1103489670241091596) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 738665110377365512) (lf 2023603) (lf 2023603))) (node (node (lf 10805764245) (lf 94562295316520) (lf 1071953475720052784) (lf 10805764245)) (node (lf 135802102669463) (lf 116556286296128) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 1130534358420930582) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 7010501415318493364236) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 117655797940264) (lf 1071978764487606352) (lf 2080595991)) (node (lf 12819316894) (lf 963882478497087564) (lf 12819316894) (lf 12819316894)) (node (lf 130307766132901) (lf 1130500274633703462) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424565) (lf 855765298966937620) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188972292932182022) (lf 3506539) (lf 6789149501329412243482) (lf 1188972292932182022)) (node (lf 31339370061863) (lf 98964503199796) (lf 31339370061863) (lf 31339370061863)) (node (lf 981897982156300482) (lf 1103458883646619656) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826572574767) (lf 16845045840) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 810733702887145500) (lf 828752496087728164) (lf 10134659219)) (node (lf 132503030833297) (lf 109963646009402) (lf 132503030833297) (lf 132503030833297)) (node (lf 117112149942421) (lf 1130491477332590612) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 74772696924168) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 98964099989544) (lf 101160975908920) (lf 1269787)) (node (lf 31339772813353) (lf 123153356161088) (lf 31339772813353) (lf 31339772813353)) (node (lf 123710025195735) (lf 137999044706330) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260687) (lf 828739302619283468) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140627843104918) (lf 128650914381864) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570617411) (lf 8412724220483030745172) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 1130534359494672422) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 693636811356061718) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 7453313350578433622038) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 1080958476622889004) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 1026938370838528086) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243881) (lf 1130514569493037112) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 774704907479523460) (lf 3383707) (lf 6494001599448057430048) (lf 774704907479523460)) (node (lf 15772115117) (lf 1026920777310011446) (lf 15772115117) (lf 15772115117)) (node (lf 1062970472097464460) (lf 1103489669972656136) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913489) (lf 6789032397843495747592) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283283) (lf 109961632743452) (lf 828753595599355942) (lf 117110136283283)) (node (lf 1387139475112869924) (lf 8855473085556978401338) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53332287348821) (lf 1130531059751780372) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007261) (lf 6493929530858903093260) (lf 2007261) (lf 2007261))) (node (node (lf 1286173) (lf 123151745286184) (lf 999903577189843006) (lf 1286173)) (node (lf 12819325107) (lf 1008922878186094676) (lf 12819325107) (lf 12819325107)) (node (lf 123710025212065) (lf 137999447359520) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440925) (lf 1071933684510818316) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 8781532967083465801750) (lf 4630585349)) (node (lf 125906229436579) (lf 1053941275965259828) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 1053962167626055770) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033566408) (lf 138001460691006) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1302673) (lf 9060728896) (lf 855771896036704288) (lf 1302673)) (node (lf 12684992677) (lf 954863185017077814) (lf 12684992677) (lf 12684992677)) (node (lf 16040845519) (lf 1103464381473275916) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 6051252706886319079432) (lf 811091) (lf 811091))) (node (node (lf 10256777044239291965446) (lf 1008892086491807772) (lf 8781505959779352690736) (lf 10256777044239291965446)) (node (lf 1499191) (lf 13422805056) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 134700241305622) (lf 122610245066907) (lf 122610245066907)) (node (lf 925793) (lf 6125039685380314759180) (lf 925793) (lf 925793))) (node (node (lf 121506840682637) (lf 112158642372648) (lf 130849266401350) (lf 121506840682637)) (node (lf 35738356211759) (lf 125357748322404) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442819) (lf 1103489671851704356) (lf 15772442819) (lf 15772442819)) (node (lf 3522857) (lf 720657308937617428) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221798021) (lf 3506533) (lf 8560289131788860375062) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 963869284760207412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 1053967665184194660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 138003608223814) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 8456699915) (lf 1071944679627030560) (lf 5436219409)) (node (lf 1450033) (lf 1080963974583681078) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1130514566540247052) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 6494001586253917896712) (lf 1859795) (lf 1859795))) (node (node (lf 12416458903) (lf 819754091852234792) (lf 7231979461982978293816) (lf 12416458903)) (node (lf 105015642742935) (lf 1026938369496236096) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 1130493676758532122) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 6789149493632830849036) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 119854821228584) (lf 6375596055) (lf 6375596055)) (node (lf 35738356228129) (lf 1026932873280389196) (lf 35738356228129) (lf 35738356228129)) (node (lf 9003074085041039229092) (lf 1103489671985922086) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 81369229738004) (lf 3408183) (lf 3408183)))) (node (node (node (lf 900799099506311300) (lf 3309935) (lf 8560081968405024210970) (lf 900799099506311300)) (node (lf 57728185999399) (lf 7822257256844736544822) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173398212802) (lf 1103464381204840456) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 69826438324303) (lf 138004279394384) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403111059) (lf 8264961085922410414108) (lf 8191183121224739258404) (lf 10403111059)) (node (lf 16107577488) (lf 8633995063081749282874) (lf 16107577488) (lf 16107577488)) (node (lf 1098995421161226388) (lf 1130494775867523092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986667575) (lf 5903624713299868942348) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 918834384642424872) (lf 909828285167910968) (lf 85231410240267290920763402)) (node (lf 66524279136297) (lf 125352379449408) (lf 66524279136297) (lf 66524279136297)) (node (lf 123710025162911) (lf 1130531060154433562) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195157) (lf 855760900383555596) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164884652048) (lf 810742495222071340) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 8855464092651374805076) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 134701986136112) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260741) (lf 7231844335302459260950) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 7453223278585886048278) (lf 90117)) (node (lf 15100813471) (lf 918828887084367916) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021381) (lf 1080980466855444564) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365787996386) (lf 138000521101360) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 42334217805837) (lf 3424627) (lf 8781505947684724785178) (lf 42334217805837)) (node (lf 31338833158153) (lf 8486340043499488362550) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 1130491476527284232) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332299202606) (lf 138004279394392) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7748434236364146507923) (lf 109961632284700) (lf 999889283538534436) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8043744288718243676218) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 1130507970007253012) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121032793) (lf 7010429357724455305228) (lf 8121032793) (lf 8121032793))) (node (node (lf 120407194837147) (lf 100063611633704) (lf 1044936275599753272) (lf 120407194837147)) (node (lf 11511056563710617616424) (lf 126452293746752) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1008928926708973726) (lf 1130500274231050272) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211543) (lf 76971183226892) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3342673) (lf 7231979443291280621590) (lf 1204359)) (node (lf 15235080355) (lf 837768491032854580) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 1053959969005453398) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642281) (lf 1103503966845255736) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 253969) (lf 123154362794024) (lf 792721500045443104) (lf 253969)) (node (lf 128655344107682) (lf 100064014368822) (lf 128655344107682) (lf 128655344107682)) (node (lf 5436465223) (lf 134699301863432) (lf 5436465223) (lf 5436465223)) (node (lf 7584161873) (lf 6051198663690790535176) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295408773) (lf 7896161312436369653788) (lf 8560118003799113007142) (lf 14295408773)) (node (lf 101716973740181) (lf 1053944575842664506) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549304248956297302) (lf 1103469879702585366) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1126034063100707004) (lf 675616915825278988) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1279039888305635348) (lf 8053588008) (lf 1071964470836396100) (lf 1279039888305635348)) (node (lf 12685107381) (lf 1026938376207237206) (lf 12685107381) (lf 12685107381)) (node (lf 15101296800) (lf 1130531060557086752) (lf 15101296800) (lf 15101296800)) (node (lf 3244321) (lf 6051225691885624573972) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 1044917583901933590) (lf 4630683653)) (node (lf 810742502000967812) (lf 1008916279774150708) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127556839309448) (lf 8486529217773582450784) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407546245323) (lf 1103492972534120516) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 113260302041222) (lf 1026937272333533268) (lf 8191237162221244547104) (lf 113260302041222)) (node (lf 97318390243469) (lf 981884782781349942) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 1130491476795719692) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056437) (lf 720650711867850760) (lf 2056437) (lf 2056437))) (node (node (lf 12282224791) (lf 1035913684256079900) (lf 1044931877553094704) (lf 12282224791)) (node (lf 93696104730989123407855654) (lf 112158642372672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 134700241453078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 720652911562194956) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 1080980466318344232) (lf 999910174259544138) (lf 8117414155484147122316)) (node (lf 69823216705567) (lf 1080992566852059242) (lf 69823216705567) (lf 69823216705567)) (node (lf 1603338648727339076) (lf 134701180911652) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178801) (lf 738671707447132180) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3539303) (lf 720660607472500762) (lf 1122439)) (node (lf 126455045701766) (lf 1008905281033994292) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410282221763) (lf 1080990362460094566) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 138002265931850) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 1008892084880736284) (lf 747687704002871332) (lf 11879456905)) (node (lf 62125695672361) (lf 981886979388473402) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 1103503963892465676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007253) (lf 792708307113869320) (lf 2007253) (lf 2007253))) (node (node (lf 12416458889) (lf 963869282075574312) (lf 8781505964177399201848) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 1008926169741606976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701911) (lf 1130507970409906202) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 7010555458514021908492) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 1035953265466703912) (lf 14966595743) (lf 14966595743)) (node (lf 35737953509409) (lf 8265105231896812109908) (lf 35737953509409) (lf 35737953509409)) (node (lf 61029942616135) (lf 1130514568285077542) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391803) (lf 81369766690836) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 7231916392896497319958) (lf 155655)) (node (lf 15100813457) (lf 94566456229932) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853827) (lf 8412724221582542372950) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365787996326) (lf 1130534360165761072) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81000834017453136398098442) (lf 3408249) (lf 84668301574170) (lf 81000834017453136398098442)) (node (lf 57728186064937) (lf 837769594705231926) (lf 57728186064937) (lf 57728186064937)) (node (lf 121509793849541) (lf 1130494775062216712) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411994831) (lf 1130531064717836382) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10182836931262867980292) (lf 1035913683047809052) (lf 1071946878650286116) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 8486484160886587736122) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068439) (lf 1130514567077117972) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056427) (lf 666609716033650700) (lf 2056427) (lf 2056427))) (node (node (lf 120409073901723) (lf 102262634922024) (lf 104458973921342) (lf 120409073901723)) (node (lf 172627486793778) (lf 131949449314368) (lf 172627486793778) (lf 172627486793778)) (node (lf 1843297) (lf 1130507970812559392) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 909804095912099852) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3473749) (lf 8191210135125922136086) (lf 1597587)) (node (lf 29140078370853) (lf 918833285130879028) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 1008926171754922074) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404901) (lf 1130534360702631992) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 385035) (lf 102258876825611) (lf 7010591498306157215776) (lf 385035)) (node (lf 164929965760548) (lf 109963377623094) (lf 164929965760548) (lf 164929965760548)) (node (lf 6375989323) (lf 1130525561388253192) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990184) (lf 675614715594063880) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136348821) (lf 8265105201110486532124) (lf 7010591507102250238000) (lf 117110136348821)) (node (lf 101716973625493) (lf 112163608428608) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275482) (lf 1103473178237517846) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1040505) (lf 6125012663782550487052) (lf 1040505) (lf 1040505))) (node (node (lf 88521223397517) (lf 123158724870184) (lf 1071967769371164742) (lf 88521223397517)) (node (lf 12685058205) (lf 119860190183514) (lf 12685058205) (lf 12685058205)) (node (lf 15504023779) (lf 1130494776941264932) (lf 15504023779) (lf 15504023779)) (node (lf 3195173) (lf 693635711173345300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 8781559988681230073878) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 7896161325630509187124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50033081294923) (lf 1035951067651424352) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772442827) (lf 1130534361507938372) (lf 15772442827) (lf 15772442827))) (node (node (lf 3288473613) (lf 117656804851798) (lf 999887084515278880) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 1026920779055136822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 6125057697579801018376) (lf 2056439) (lf 2056439))) (node (node (lf 118209782145171) (lf 1080949680529866780) (lf 96762929479728) (lf 118209782145171)) (node (lf 135802505339063) (lf 1026937269984591936) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853205) (lf 1103509462121775126) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 6125057699778824273932) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 1026938369496236072) (lf 122052099637328) (lf 2214846487)) (node (lf 105015911309471) (lf 131954818138224) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603338648727093284) (lf 1130531060825522212) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3326257) (lf 7010555462912068419604) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740061023700435124228) (lf 3359083) (lf 6493992588950267789338) (lf 9740061023700435124228)) (node (lf 31338833174565) (lf 1053941276905127988) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 1080992561886003306) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929839) (lf 1130531063375659082) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1543675923) (lf 85769960357916) (lf 8560081973902582349860) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 1080966172667019322) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531272257522515988) (lf 1130485979774369812) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147479) (lf 828737103596027912) (lf 8121147479) (lf 8121147479))) (node (node (lf 101165137297544) (lf 1035926877187244072) (lf 882806687940509752) (lf 101165137297544)) (node (lf 9076653868811560468630) (lf 1026943867054456896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 137999044624410) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 7010591487311040937996) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 1080990361923141672) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 963886876946251860) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1103503965637296166) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 5903651740395191353366) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 8560081966206000955414) (lf 286739)) (node (lf 3422855203) (lf 8412724198492798189612) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182403) (lf 1008923972731666518) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 134702523007032) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552868493) (lf 3187075) (lf 6493992592248802672672) (lf 112711552868493)) (node (lf 89464347826477860678565896) (lf 963870381587300406) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1062970472097464516) (lf 1130504670667014152) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957436235982) (lf 5682227753418909384712) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12147925139) (lf 1008916278163537948) (lf 8560081975002093977638) (lf 12147925139)) (node (lf 12550824083) (lf 1026922977675739194) (lf 12550824083) (lf 12550824083)) (node (lf 135254360342678) (lf 137998642118676) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056413) (lf 8781316788803793485836) (lf 2056413) (lf 2056413))) (node (node (lf 981886983952629915) (lf 116553870213160) (lf 909831583702794302) (lf 981886983952629915)) (node (lf 105016045559963) (lf 112163608789068) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332689952801) (lf 1103492970118201376) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 999876089399083020) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3227993) (lf 7453367393773962166294) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 1008905279020466228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736546106338197510) (lf 1035947769116541018) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957033582820) (lf 134702925742142) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 647215) (lf 126450682822667) (lf 8781478929385495396384) (lf 647215)) (node (lf 12685025453) (lf 8633995060882726027318) (lf 12685025453) (lf 12685025453)) (node (lf 7449862223) (lf 1130534357481406472) (lf 7449862223) (lf 7449862223)) (node (lf 132506990739632) (lf 6789095448238279049224) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10256632915856606773254) (lf 981870488727535644) (lf 855780690921766960) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 125357748158528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733439179) (lf 1130504671606538262) (lf 121510733439179) (lf 121510733439179)) (node (lf 991345) (lf 693631313797922828) (lf 991345) (lf 991345))) (node (node (lf 121506572230805) (lf 13422805032) (lf 130849266335814) (lf 121506572230805)) (node (lf 35738356244535) (lf 123158725066848) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 1130504672546062372) (lf 15772475619) (lf 15772475619)) (node (lf 3309863) (lf 6125039689778361270292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 1071939182068891670) (lf 13221601413)) (node (lf 56628540153895) (lf 8265105214304626065460) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 8855473108646722584676) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 16442392646) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957257) (lf 126452293746699) (lf 87966836457504) (lf 5435957257)) (node (lf 4228243495) (lf 1053942376416755766) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 134699570216972) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 738665111585325064) (lf 2056419) (lf 2056419))) (node (node (lf 10134659209) (lf 918828887084204072) (lf 999895880608448560) (lf 10134659209)) (node (lf 105015642841255) (lf 116556688949312) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 1103469879971020826) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 738667310608580620) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 117656200593448) (lf 1044957166320730200) (lf 4228112411)) (node (lf 12819284126) (lf 963882478899740748) (lf 12819284126) (lf 12819284126)) (node (lf 128108474179749) (lf 1103483074916057126) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 882786895523250196) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9731907717) (lf 3162479) (lf 792718201510559770) (lf 9731907717)) (node (lf 26940786663433) (lf 837769590544482358) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576194228418) (lf 1130480481410842632) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 69826438324327) (lf 134705073340496) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403094675) (lf 6863008536317934354460) (lf 7453313358275015016484) (lf 10403094675)) (node (lf 11879678096) (lf 109963646058554) (lf 11879678096) (lf 11879678096)) (node (lf 121510330671253) (lf 1103472078591655956) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 999873890375893000) (lf 8523800631) (lf 8523800631))) (node (node (lf 50029725442067) (lf 98964502642728) (lf 999900278654812216) (lf 50029725442067)) (node (lf 66524279136309) (lf 123153758814272) (lf 66524279136309) (lf 66524279136309)) (node (lf 123710025195727) (lf 134700509888538) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 8191183108030599725068) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 131949449314344) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1008922872817385556) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 1103483075587145776) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178821) (lf 8559982887014198624278) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 828744800177422358) (lf 1106053)) (node (lf 12013838499) (lf 94566456688684) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 1026938371241181270) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500754985) (lf 134702523088952) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918820095555379332) (lf 9060024331) (lf 6789149504627947126816) (lf 918820095555379332)) (node (lf 15772115107) (lf 1035927976698970166) (lf 15772115107) (lf 15772115107)) (node (lf 8707854107422429315212) (lf 134699301781512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913457) (lf 630578719320277000) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10537312389) (lf 8265060165114212745244) (lf 7453313359374526644262) (lf 10537312389)) (node (lf 1387139475112869908) (lf 1035930176930496570) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426882133) (lf 1103512760522489876) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007229) (lf 7231799293808627335180) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236565) (lf 125351036977192) (lf 1071961172301512766) (lf 18143888236565)) (node (lf 105015911276699) (lf 1026937276695609428) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101313244) (lf 134700912541728) (lf 15101313244) (lf 15101313244)) (node (lf 3473693) (lf 5682272796012252938260) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 909809593067552790) (lf 1409392645)) (node (lf 99517413499013) (lf 1080962874132135988) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 1053962168028708954) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 1103503967247908926) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 8456241163) (lf 8781505950983259668512) (lf 1695889)) (node (lf 11611185293) (lf 963870383869182006) (lf 11611185293) (lf 11611185293)) (node (lf 130856783569098) (lf 1130485979237498892) (lf 130856783569098) (lf 130856783569098)) (node (lf 811059) (lf 6125039683181291503624) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 1008892086894460956) (lf 882802288686039088) (lf 84023517546408279781031942)) (node (lf 34638441930791) (lf 954875276826345536) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245001371) (lf 137998776188950) (lf 122610245001371) (lf 122610245001371)) (node (lf 925761) (lf 6493974566855176880140) (lf 925761) (lf 925761))) (node (node (lf 6936696433977169445004) (lf 963886874261880872) (lf 1044957166320730182) (lf 6936696433977169445004)) (node (lf 69823350956087) (lf 1053968770064531558) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 134701180829732) (lf 15772442787) (lf 15772442787)) (node (lf 3375405) (lf 720657310145576980) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3539301) (lf 6051252716781923729434) (lf 73735)) (node (lf 88859811120685952419553286) (lf 981883682867068980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 1080989262948466788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 134705744511046) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940489) (lf 810733698323644444) (lf 1044923081460219936) (lf 9731940489)) (node (lf 26941189365801) (lf 100064014827574) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134467) (lf 134699570298892) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 6789149491433807593480) (lf 1859763) (lf 1859763))) (node (node (lf 12416376969) (lf 98960341893160) (lf 855785088968278072) (lf 12416376969)) (node (lf 135802505322663) (lf 1035945568885194816) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832738461) (lf 1130494776270176282) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 7010510422517748121612) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 119855223881768) (lf 6375858207) (lf 6375858207)) (node (lf 4362592313) (lf 1035940072535146572) (lf 4362592313) (lf 4362592313)) (node (lf 9003056068993060733092) (lf 1130511269750145062) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522871) (lf 81369766608916) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106507) (lf 3342703) (lf 828746999200677914) (lf 106507)) (node (lf 57727112241161) (lf 7896044233139708969014) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 1130485978969063432) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 134706147213392) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013723795) (lf 819740902141902876) (lf 8560118002699601379364) (lf 12013723795)) (node (lf 1466419) (lf 918836586618650682) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1103478675661520916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 6051198665889813790732) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590831888008332066826) (lf 963870381587218472) (lf 101160975990840) (lf 85232590831888008332066826)) (node (lf 35737953542185) (lf 125352782102592) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610245099727) (lf 1130534358689366042) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227925) (lf 855760900920426508) (lf 3227925) (lf 3227925))) (node (node (lf 87046201075363972919820304) (lf 8264952087519248678956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 1026937271326900308) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 138000521019440) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342661) (lf 720658408449245206) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 738672807629848598) (lf 155653)) (node (lf 10805813393) (lf 954857684640202796) (lf 10805813393) (lf 10805813393)) (node (lf 11953868503918561476612) (lf 116556689244244) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266394278) (lf 134701986283568) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 84667764621338) (lf 80999653353768227677749252)) (node (lf 57728185999397) (lf 8633913996089433210934) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495239061920104516) (lf 1103472077786349576) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090855) (lf 134706147213400) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1220629) (lf 963856087936139292) (lf 1071946878650204196) (lf 1220629)) (node (lf 12550840499) (lf 963872582892437562) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 1103489670777962516) (lf 48934106488855) (lf 48934106488855)) (node (lf 8120901689) (lf 7231790286609372577804) (lf 8120901689) (lf 8120901689))) (node (node (lf 120407060603027) (lf 100064014286888) (lf 1071957873766629432) (lf 120407060603027)) (node (lf 12416639157) (lf 1080992560946430016) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926708908190) (lf 1103483074513403936) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 76971720097804) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3375445) (lf 855766397270605846) (lf 1335431)) (node (lf 1466531) (lf 837768494790950964) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 1080981566367072342) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196226605860044900) (lf 1130525564609478712) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 385041) (lf 126452897726504) (lf 792721500716531744) (lf 385041)) (node (lf 15704998050) (lf 954873084379824182) (lf 15704998050) (lf 15704998050)) (node (lf 6376005711) (lf 137997836746760) (lf 6376005711) (lf 6376005711)) (node (lf 62129454063665) (lf 6789068426640514777096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295670933) (lf 8265096193911231774748) (lf 8781478932684030279718) (lf 14295670933)) (node (lf 99517816152213) (lf 1080966173204283450) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 1130491477466808342) (lf 1794139) (lf 1794139)) (node (lf 8523735135) (lf 8559964867118130970636) (lf 8523735135) (lf 8523735135))) (node (node (lf 1279039888305635340) (lf 8456241192) (lf 111056043720774) (lf 1279039888305635340)) (node (lf 12685107373) (lf 117661166927958) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 1103512761327796256) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 6125012668180596998164) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 1071939182068809750) (lf 4630814725)) (node (lf 1026919682631049378) (lf 1026930678283665460) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15570903176) (lf 8855464099248444571744) (lf 15570903176) (lf 15570903176)) (node (lf 131407411962059) (lf 134703328395332) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 116557293224020) (lf 8781532972581023940640) (lf 1187857)) (node (lf 130304007577765) (lf 1008906380142968886) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078771728) (lf 1103472078054785036) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007267) (lf 720650712538939400) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 1035913684658733084) (lf 1071953475719970864) (lf 14429708439)) (node (lf 101717107957927) (lf 963886874261880896) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 137998776336406) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227907) (lf 720652912099065868) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615890572) (lf 116556286296104) (lf 1044946171204337738) (lf 8117414157133615890572)) (node (lf 69823216672815) (lf 128656283205738) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603338648727339044) (lf 137999715794980) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244337) (lf 738671708118220820) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3178857) (lf 720660608143589402) (lf 1237127)) (node (lf 1035927981061849222) (lf 8855464075059188760628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206375243971) (lf 1080990362862747750) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 134703731114058) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879587985) (lf 1026906483658653724) (lf 8560036937906308562980) (lf 11879587985)) (node (lf 62126769446957) (lf 1026922976333267002) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 1130525561656688652) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 8560081958509419560968) (lf 2007221) (lf 2007221))) (node (node (lf 828750302433935496) (lf 981883680853491752) (lf 882806686732550200) (lf 828750302433935496)) (node (lf 9076653869361651925142) (lf 1035947767908483136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001951) (lf 1103489671180615706) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260685) (lf 792710504929165324) (lf 3260685) (lf 3260685))) (node (node (lf 10671579287) (lf 1080989262411497512) (lf 10671579287) (lf 10671579287)) (node (lf 4362477601) (lf 8412679184486756958292) (lf 4362477601) (lf 4362477601)) (node (lf 61029942616103) (lf 137999850012710) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440955) (lf 1044916484390387732) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 792716002487304214) (lf 155659)) (node (lf 1008894837821505680) (lf 918828890037256236) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571876035) (lf 8486511197877514797142) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 1103486374658949176) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112709673787525) (lf 3449251) (lf 1044919782925271066) (lf 112709673787525)) (node (lf 57727649128457) (lf 109963377115190) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 1103478674856214536) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436268774) (lf 1130534363252768862) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10182981046450943836164) (lf 1053928081825726492) (lf 6789194543922755797030) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 981886981401952314) (lf 12282388643) (lf 12282388643)) (node (lf 135254830145746) (lf 134700107169812) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056411) (lf 666609716570521612) (lf 2056411) (lf 2056411))) (node (node (lf 120409073868947) (lf 102263037575208) (lf 104459510792254) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 131949851967552) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018385) (lf 1103489671583268896) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 8191264172823892541452) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3490133) (lf 8560145016600784257046) (lf 1597603)) (node (lf 55528357437477) (lf 954862082686713908) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167501956) (lf 1026940569861783642) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608659657) (lf 1130511271360757822) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385031) (lf 13422297095) (lf 828750297064472608) (lf 385031)) (node (lf 164929764360204) (lf 7896125297933001785398) (lf 164929764360204) (lf 164929764360204)) (node (lf 7449731147) (lf 1103509461182251016) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919587504) (lf 675614716802023432) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117110136283269) (lf 963856090218020892) (lf 828759094365454384) (lf 117110136283269)) (node (lf 103915996881045) (lf 116561655005248) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558295504352788506) (lf 1130494776001740822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1040497) (lf 6789095450437302304780) (lf 1040497) (lf 1040497))) (node (node (lf 103914654638235) (lf 125357748158504) (lf 5906235462) (lf 103914654638235)) (node (lf 12684992669) (lf 119860190232666) (lf 12684992669) (lf 12684992669)) (node (lf 15772459235) (lf 1103478676735262756) (lf 15772459235) (lf 15772459235)) (node (lf 3162407) (lf 693635712381304852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3342687) (lf 82469278318614) (lf 13221568645)) (node (lf 1026919682631049348) (lf 8265096207105371308084) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 50032947060803) (lf 1035951068054077536) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444023324234498250) (lf 138002265882694) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5435957261) (lf 1035947770123173978) (lf 1044923081460072480) (lf 5435957261)) (node (lf 3288719399) (lf 8634112154473037873206) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1103483073171226636) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 6493992579054663139336) (lf 2023651) (lf 2023651))) (node (node (lf 118209782210711) (lf 1080949680932519964) (lf 999895880608383024) (lf 118209782210711)) (node (lf 101717107859607) (lf 1053958868151468096) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 1130531059885998102) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 6493992581253686394892) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 1035945568885194792) (lf 127550328864848) (lf 4228128799)) (node (lf 105015844192414) (lf 13422805112) (lf 105015844192414) (lf 105015844192414)) (node (lf 128108474425541) (lf 1130534359360454692) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375413) (lf 792714902975676436) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188959098322862084) (lf 3441003) (lf 6789140494130157486106) (lf 1188959098322862084)) (node (lf 22542605918217) (lf 1053941277307781172) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768067) (lf 128651317149802) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574823) (lf 1130534361910591562) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 774704905868115996) (lf 7010591500505180471332) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 102262634971194) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531270608053633044) (lf 1130488178797658132) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 8560117987306438590472) (lf 8121147447) (lf 8121147447))) (node (node (lf 101165808402568) (lf 1053941275965161512) (lf 8191237175415384080440) (lf 101165808402568)) (node (lf 1515577) (lf 1053965465221333056) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 1130514567479771162) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 7231952416195958210572) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 126451891093544) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 981901275053113428) (lf 5033730115) (lf 5033730115)) (node (lf 65427854647335) (lf 1130525563401519142) (lf 65427854647335) (lf 65427854647335)) (node (lf 3350935) (lf 6789095455934860443670) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 8781442895090918227990) (lf 548883)) (node (lf 6644080675) (lf 1026915281094344748) (lf 6644080675) (lf 6644080675)) (node (lf 117111747322053) (lf 8486529212276024311894) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498665) (lf 138001057890360) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293049477) (lf 3219847) (lf 6789140497428692369440) (lf 95118293049477)) (node (lf 12550774947) (lf 981884780365217846) (lf 12550774947) (lf 12550774947)) (node (lf 990904631520952460) (lf 1103486371437723656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407344877774) (lf 5903588682303826657288) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14295408787) (lf 1026930676673052700) (lf 7010591501604692099110) (lf 14295408787)) (node (lf 1482805) (lf 1026922978078392378) (lf 1482805) (lf 1482805)) (node (lf 135254830145686) (lf 1130525562193559572) (lf 135254830145686) (lf 135254830145686)) (node (lf 2056381) (lf 5682272791614206427148) (lf 2056381) (lf 2056381))) (node (node (lf 981886983818403986) (lf 117653516058664) (lf 104459510874174) (lf 981886983818403986)) (node (lf 12685107379) (lf 112163608838220) (lf 12685107379) (lf 12685107379)) (node (lf 53332287299617) (lf 1130514567882424352) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326235) (lf 1044912086343876620) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 882787995705966614) (lf 1409359877)) (node (lf 99517413499043) (lf 1026919677798383668) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504384708614) (lf 1035947769519194202) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108541542600) (lf 138001460625470) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723245044590002182) (lf 9060679744) (lf 855771894828744736) (lf 81605370723245044590002182)) (node (lf 11879686285) (lf 918834387595395126) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 1103463281961631756) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 693629114774667272) (lf 974931) (lf 974931))) (node (node (lf 10256777031044682629126) (lf 981870489130188828) (lf 855780691592855600) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 131954818023488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733373595) (lf 1130507970141470742) (lf 121510733373595) (lf 121510733373595)) (node (lf 991329) (lf 693631314334793740) (lf 991329) (lf 991329))) (node (node (lf 88521223348365) (lf 981896874993221672) (lf 122052099637318) (lf 88521223348365)) (node (lf 35738356244527) (lf 123158725116000) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 1103486373316771876) (lf 15504007363) (lf 15504007363)) (node (lf 3326247) (lf 6789122476433113088020) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3424613) (lf 1044917583902081046) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 8486466143189543338036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 1035953266674679908) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 16845045830) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288604689) (lf 131950456012912) (lf 999887084515360800) (lf 3288604689)) (node (lf 7449468967) (lf 1053942376819408950) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 137998105100300) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 8191093033839028895752) (lf 2056403) (lf 2056403))) (node (node (lf 12416376981) (lf 1008900880973791272) (lf 1071953475720118320) (lf 12416376981)) (node (lf 105015642841239) (lf 981902372551442496) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 1130491477735243802) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 8560027917512914272268) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 1008926169741606952) (lf 1071978764487606360) (lf 6375596059)) (node (lf 105015844192414) (lf 981896877006602316) (lf 105015844192414) (lf 105015844192414)) (node (lf 130307497435301) (lf 1130504672680280102) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506485) (lf 882786896731209748) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490004101) (lf 3244399) (lf 792718202181648410) (lf 13490004101)) (node (lf 57727649128487) (lf 900822192269770806) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173398221003) (lf 1103463281693196296) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61030076833871) (lf 138003608223824) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013707411) (lf 819740898383806492) (lf 828752496758816804) (lf 12013707411)) (node (lf 16107577516) (lf 8043699252721969889338) (lf 16107577516) (lf 16107577516)) (node (lf 1098999269653364932) (lf 1130493676355878932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986798679) (lf 5534689831825006821388) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 837769590141796392) (lf 1044936275599605816) (lf 50031738724379)) (node (lf 35737953558569) (lf 1035953265466703936) (lf 35737953558569) (lf 35737953558569)) (node (lf 123710025195679) (lf 137999044771866) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 8560117989505461846028) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293661) (lf 131949851967528) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 1008922873220038740) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 1130504673351368752) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195205) (lf 6493974572352735019030) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 828744800714293270) (lf 1204357)) (node (lf 15235063971) (lf 819754092523339828) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 1035945570093285462) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 138001057972280) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891648401540) (lf 100059182333963) (lf 747685504442744864) (lf 918828891648401540)) (node (lf 12483657890) (lf 1053942375476887606) (lf 12483657890) (lf 12483657890)) (node (lf 1062970472097415308) (lf 137997836664840) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211025) (lf 630578720528236552) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147990677) (lf 8486421093999130017820) (lf 828753596270444582) (lf 12147990677)) (node (lf 11363446580124630417428) (lf 1035930177333149754) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526963769431) (lf 1130534358286712852) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941725) (lf 675616914617319436) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236557) (lf 126450682822696) (lf 1071964470836248644) (lf 18143888236557)) (node (lf 12819325083) (lf 116561655300180) (lf 12819325083) (lf 12819325083)) (node (lf 123709958095008) (lf 1103503965234642976) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490077) (lf 5903633724897170210836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 82468741365782) (lf 2483134469)) (node (lf 125906229502117) (lf 98964100087860) (lf 125906229502117) (lf 125906229502117)) (node (lf 15570903236) (lf 1080983765390327898) (lf 15570903236) (lf 15570903236)) (node (lf 1630363545429098570) (lf 1130525565012131902) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302663) (lf 112163608428551) (lf 882793492593016864) (lf 1302663)) (node (lf 15906218149) (lf 963870384271835190) (lf 15906218149) (lf 15906218149)) (node (lf 12396716473473078771788) (lf 1103466580496564236) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 679987) (lf 6493974564656153624584) (lf 679987) (lf 679987))) (node (node (lf 10671546515) (lf 1026906485001322524) (lf 882802289893998640) (lf 10671546515)) (node (lf 34638441930775) (lf 963882476215304256) (lf 34638441930775) (lf 34638441930775)) (node (lf 120410684874907) (lf 1130514567211335702) (lf 120410684874907) (lf 120410684874907)) (node (lf 794689) (lf 6789122472035066576908) (lf 794689) (lf 794689))) (node (node (lf 8117288054694580748428) (lf 1008922871206674472) (lf 1071978764487606342) (lf 8117288054694580748428)) (node (lf 34638576148527) (lf 1080990367828803686) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 137999715713060) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 6125057704176870785044) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3359079) (lf 6125039693076896153626) (lf 188423)) (node (lf 88859811120685952352403462) (lf 981883683269722164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 1080989263351119972) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 138004279394374) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 85766202261532) (lf 1071944679627096096) (lf 10805715085)) (node (lf 35737416622121) (lf 109963645550650) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 137998105182220) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 747672310840082440) (lf 1728691) (lf 1728691))) (node (node (lf 10805747849) (lf 109963242799144) (lf 7453340390867895566392) (lf 10805747849)) (node (lf 135802505322647) (lf 1080981565829988416) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 1130500273828397082) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 7231871351402665394188) (lf 3326217) (lf 3326217))) (node (node (lf 10805829787) (lf 1026943867054456872) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 1035940072937799756) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 134701315047462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227961) (lf 1044916484390305812) (lf 3227961) (lf 3227961)))) (node (node (node (lf 221195) (lf 3482023) (lf 8191183115727181119514) (lf 221195)) (node (lf 31339370061861) (lf 8043618185729653817398) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921925) (lf 1103466580228128776) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567834702) (lf 138004682096720) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161207443) (lf 819740902544556060) (lf 8781478931584518651940) (lf 14161207443)) (node (lf 3691421747) (lf 918836587021303866) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 1130500273425743892) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897477251082) (lf 981884780365135912) (lf 999900278654894136) (lf 85232590957989897477251082)) (node (lf 66524816023605) (lf 1053968763756265536) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610245099679) (lf 1103472079396962336) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277077) (lf 882782498684698636) (lf 3277077) (lf 3277077))) (node (node (lf 10625756967207516225552) (lf 810742498980167724) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1017928978064244931) (lf 1035944470581657684) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135805324288167) (lf 1103492971191943216) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162439) (lf 720658409120333846) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 6789149499130388987926) (lf 286725)) (node (lf 15100813469) (lf 1026915279751872556) (lf 15100813469) (lf 15100813469)) (node (lf 11953940561512599404548) (lf 981902374564741206) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1071984270166999206) (lf 1103503966308384816) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 1044919782925189146) (lf 81000833945388945089052676)) (node (lf 57727112224777) (lf 8855274924974350483510) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495237412451287052) (lf 1130493675550572552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090831) (lf 138004682096728) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190509573) (lf 981870486714056732) (lf 8191264186018032074788) (lf 46731190509573)) (node (lf 12148170915) (lf 963872583295090746) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 134700107087892) (lf 52232641372183) (lf 52232641372183)) (node (lf 66527500640313) (lf 666609715362562060) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120409073885339) (lf 102258876825640) (lf 8560289150480558047288) (lf 120409073885339)) (node (lf 12416630964) (lf 128650914381888) (lf 12416630964) (lf 12416630964)) (node (lf 1008928926440472734) (lf 1130504672277626912) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277079) (lf 1044912086343794700) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3391829) (lf 855766397941694486) (lf 1597575)) (node (lf 1859747) (lf 837768495193604148) (lf 1859747) (lf 1859747)) (node (lf 7822338331541218279556) (lf 117656200872022) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040680) (lf 1103509464403476536) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 647185) (lf 9060679720) (lf 792721501253402656) (lf 647185)) (node (lf 1417261) (lf 1008916279908368438) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 134699301928968) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107241) (lf 666607516339306504) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 954848890963263516) (lf 91265371340838) (lf 99516339626117)) (node (lf 103916265447589) (lf 1080966173606936634) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909840411) (lf 1103472078725873686) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523735103) (lf 8781325796003048243212) (lf 8523735103) (lf 8523735103))) (node (node (lf 1279039888305586188) (lf 116561655005224) (lf 999910174259494982) (lf 1279039888305586188)) (node (lf 12685107357) (lf 117661166977110) (lf 12685107357) (lf 12685107357)) (node (lf 7181475939) (lf 1130534359092019232) (lf 7181475939) (lf 7181475939)) (node (lf 3293473) (lf 6789095454835348815892) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9463472261) (lf 3244383) (lf 909809593470238742) (lf 9463472261)) (node (lf 1026915284114751620) (lf 109963243356212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127556839309448) (lf 1026943868396666976) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943843) (lf 134703328460868) (lf 16040943843) (lf 16040943843))) (node (node (lf 1140957193) (lf 1008923970718318603) (lf 87966299504672) (lf 1140957193)) (node (lf 103915728511117) (lf 1008906380545622070) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716473473078755344) (lf 1130493675819008012) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007251) (lf 720650713075810312) (lf 2007251) (lf 2007251))) (node (node (lf 14429905047) (lf 1053928082765594652) (lf 909823887121399856) (lf 14429905047)) (node (lf 105015777091751) (lf 981901273039798336) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956382669815962) (lf 1103503964563554326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 8191075021639542636556) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 116556688949288) (lf 1044946171204403274) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 128656283254890) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134550210374361710628) (lf 134701180977188) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260721) (lf 738671708655091732) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3228009) (lf 720660608680460314) (lf 1368199)) (node (lf 1035927981061849222) (lf 1026919679140855860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 126452293894246) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574827) (lf 138002265997386) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 792721505079361672) (lf 1035913683047612444) (lf 6789194542823244169252) (lf 792721505079361672)) (node (lf 62126769446953) (lf 1035930175722225722) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972254741) (lf 1130534357749841932) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 7010591485112017682440) (lf 8523817079) (lf 8523817079))) (node (node (lf 87970997764232) (lf 1008905279020367912) (lf 7453367412465659838520) (lf 87970997764232)) (node (lf 9076626847213796245654) (lf 119854821228608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 1130511268944838682) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293453) (lf 792710505600253964) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 125352379449384) (lf 12819095707) (lf 12819095707)) (node (lf 11806208975238511067168) (lf 8634040113371674230868) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 57731273252903) (lf 134701315194918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 1044916484390453268) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 792716003158392854) (lf 286731)) (node (lf 1335331) (lf 954857687056285740) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 8855446079352376918102) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908841) (lf 1130507972423172152) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 3473785) (lf 1044919782925336602) (lf 95118293082253)) (node (lf 57728185999369) (lf 918834384642506806) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793849485) (lf 1130500272620437512) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080995317913796814) (lf 1130534363923857512) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182981059645083369476) (lf 85769960554524) (lf 7453277330577507614758) (lf 10182981059645083369476)) (node (lf 12282388627) (lf 981886981804605498) (lf 12282388627) (lf 12282388627)) (node (lf 122060220809366) (lf 137998642053140) (lf 122060220809366) (lf 122060220809366)) (node (lf 2056379) (lf 8191020978444014092300) (lf 2056379) (lf 2056379))) (node (node (lf 837756402579759250) (lf 13422297128) (lf 999903577189695550) (lf 837756402579759250)) (node (lf 172627285393434) (lf 8456699968) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332690018337) (lf 134700912394272) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 8560199054298754662412) (lf 3195163) (lf 3195163)))) (node (node (node (lf 873787397950718084) (lf 3539285) (lf 8781505945485701529622) (lf 873787397950718084)) (node (lf 55528894308389) (lf 963869282075672628) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687883331) (lf 8634112174264247173210) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789404873) (lf 138001460543550) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 385055) (lf 123151745286151) (lf 828750298272432160) (lf 385055)) (node (lf 1351106279510409228) (lf 8043699250522946633782) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 1130531058946473992) (lf 6375989319) (lf 6375989319)) (node (lf 132507124990128) (lf 5903651732698609958920) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7822230220957683957892) (lf 963856090620674076) (lf 8560118009296671146032) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 117661166649408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350219) (lf 1130500273559961622) (lf 122610379350219) (lf 122610379350219)) (node (lf 1040481) (lf 7010456379322219577356) (lf 1040481) (lf 1040481))) (node (node (lf 121506840682651) (lf 131954818023464) (lf 122052099571782) (lf 121506840682651)) (node (lf 851282596235411612) (lf 1026943873765376096) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15369789635) (lf 1130500274499485732) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 8559982885914686996500) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 999881586957221910) (lf 10000375941)) (node (lf 1368103) (lf 954862085102796852) (lf 1368103) (lf 1368103)) (node (lf 58829040083011) (lf 1080987064327864416) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177963) (lf 16442327110) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214731785) (lf 119855828156506) (lf 1071944679626948640) (lf 2214731785)) (node (lf 4228259887) (lf 1035927977907241014) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1130507969470382092) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 6789140484234552836104) (lf 2023635) (lf 2023635))) (node (node (lf 7896026205551422750854) (lf 85770363666460) (lf 1044931877553176624) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 1080980466318344256) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 1103512760656707606) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 6789140486433576091660) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 1080981565829988392) (lf 130849266401360) (lf 6375612447)) (node (lf 12819316918) (lf 8043744298613848326220) (lf 12819316918) (lf 12819316918)) (node (lf 125909316706469) (lf 1103478676869480486) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391797) (lf 792714904183635988) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061023700435124228) (lf 3457387) (lf 738675007189975066) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 1080962874669400116) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478226456770) (lf 131949852033136) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856897071) (lf 16442392656) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 810733699129049116) (lf 7231952429390097743908) (lf 1812127763)) (node (lf 91882494649641645491159056) (lf 102263037624378) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531272257522401300) (lf 1103469879568367636) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800679) (lf 8781478916191355863048) (lf 8523800679) (lf 8523800679))) (node (node (lf 101165808386184) (lf 1080962874132037672) (lf 101160439038008) (lf 101165808386184)) (node (lf 35737953558581) (lf 1080987063388209216) (lf 35737953558581) (lf 35737953558581)) (node (lf 105785658228184424395685918) (lf 134700509823002) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244303) (lf 7453313345080875483148) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 126452293746728) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 981901275455766612) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 1130531060959739942) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 7010456384819777716246) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3539277) (lf 828744799506333718) (lf 548899)) (node (lf 11208532131) (lf 1035922480349102124) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 8855464093750886432854) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 1103492971728814136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552966797) (lf 3416479) (lf 738678305724858400) (lf 112711552966797)) (node (lf 15772000419) (lf 1008906378532094006) (lf 15772000419) (lf 15772000419)) (node (lf 1062962225558880396) (lf 1130507969201946632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 6051162634893771505672) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 1080973872201596956) (lf 7231952430489609371686) (lf 99516339626131)) (node (lf 31339638464533) (lf 8634112156672061128762) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 1103509461987557396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007277) (lf 5903633720499123699724) (lf 2007277) (lf 2007277))) (node (node (lf 981886983952621714) (lf 119852807749672) (lf 1044939574134571070) (lf 981886983952621714)) (node (lf 12685107355) (lf 963886881912307796) (lf 12685107355) (lf 12685107355)) (node (lf 6510223393) (lf 134700912476192) (lf 6510223393) (lf 6510223393)) (node (lf 3375389) (lf 1044912086343942156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3342681) (lf 8191237156723686408214) (lf 2483101701)) (node (lf 125905692565667) (lf 1035926877187342388) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511622) (lf 8855491117547673960538) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131957033582792) (lf 134702925807678) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1187975) (lf 8053587979) (lf 855771895499833376) (lf 1187975)) (node (lf 15906250925) (lf 918834387998048310) (lf 15906250925) (lf 15906250925)) (node (lf 16040714443) (lf 1130484879725854732) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 693629115311538184) (lf 974899) (lf 974899))) (node (node (lf 10256777044238822162438) (lf 8486511165991677591580) (lf 855780692129726512) (lf 10256777044238822162438)) (node (lf 9002857885867424645268) (lf 13422755904) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245066955) (lf 1103489670912180246) (lf 122610245066955) (lf 122610245066955)) (node (lf 991297) (lf 6051252709085342334988) (lf 991297) (lf 991297))) (node (node (lf 103914654638221) (lf 112158239719464) (lf 127550328864838) (lf 103914654638221)) (node (lf 69823350956091) (lf 1080989268317175908) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 1130507971080994852) (lf 15504007331) (lf 15504007331)) (node (lf 3408169) (lf 7010483405318030360596) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221666949) (lf 3457381) (lf 1071939182068957206) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 963869284357554228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1035953267077333092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 134705073340486) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 9060728952) (lf 1044923081460154400) (lf 5436088337)) (node (lf 7449600047) (lf 1080963974181027894) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1103492968776024076) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 8560027915313891016712) (lf 2056371) (lf 2056371))) (node (node (lf 10805764233) (lf 94566053412904) (lf 8781695110963702595632) (lf 10805764233)) (node (lf 100617327796375) (lf 1008923970718318656) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 1103472078994309146) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 8781388846397831544844) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 1080983764853276712) (lf 4228112407) (lf 4228112407)) (node (lf 35738356228145) (lf 981896877409255500) (lf 35738356228145) (lf 35738356228145)) (node (lf 9003074085041039229124) (lf 1130507971215212582) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 8781532965983954173972) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490069641) (lf 3285391) (lf 792718202718519322) (lf 13490069641)) (node (lf 31338833174537) (lf 7527109351664846848054) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173263995074) (lf 1130484879457419272) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030076833839) (lf 134705744511056) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 7527091322972686172188) (lf 828752497295687716) (lf 14161191059)) (node (lf 131953275011216) (lf 8486421110491804434490) (lf 131953275011216) (lf 131953275011216)) (node (lf 1098999269653364884) (lf 1103473178103300116) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798647) (lf 5682263784414951669772) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 100059853537320) (lf 1071957873766481976) (lf 50031738740763)) (node (lf 66524816023607) (lf 1080989262411497536) (lf 66524816023607) (lf 66524816023607)) (node (lf 123710025162959) (lf 1130525562596212762) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178773) (lf 7231979437793722482700) (lf 3178773) (lf 3178773))) (node (node (lf 10625612834976808796176) (lf 8456699944) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 8486529211176512684116) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 1130507971886301232) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227973) (lf 7010483406417541988374) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 8191183113528157863958) (lf 1335429)) (node (lf 1368227) (lf 819754096281436212) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 1035945570495938646) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227497) (lf 134702523154488) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 918828892453732493) (lf 116557292929064) (lf 7010555469509138186272) (lf 918828892453732493)) (node (lf 15704883362) (lf 1080963973643763766) (lf 15704883362) (lf 15704883362)) (node (lf 1695823) (lf 1103492968507588616) (lf 1695823) (lf 1695823)) (node (lf 7584210993) (lf 5682263782215928414216) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295474325) (lf 918820093944234012) (lf 828753596807315494) (lf 14295474325)) (node (lf 1387137825643986964) (lf 8855491099955487916090) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 1103466581167652886) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941693) (lf 7453160222693544607756) (lf 1941693) (lf 1941693))) (node (node (lf 15944730714125) (lf 128649974513704) (lf 1071964470836330564) (lf 15944730714125)) (node (lf 12550824091) (lf 981902379933450326) (lf 12550824091) (lf 12550824091)) (node (lf 123709958095008) (lf 1130525562998865952) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178785) (lf 675621313334919188) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 82469278236694) (lf 4630618117)) (node (lf 125905692565637) (lf 98964502741044) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490487432) (lf 1080983765792981082) (lf 13490487432) (lf 13490487432)) (node (lf 199018987479138) (lf 1130531062570352702) (lf 199018987479138) (lf 199018987479138))) (node (node (lf 1695879) (lf 131954818023431) (lf 882793493264105504) (lf 1695879)) (node (lf 12684992653) (lf 8486484158687564480566) (lf 12684992653) (lf 12684992653)) (node (lf 12396644407632502292496) (lf 1130488178260787212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1666396739890462770) (lf 6789122469836043321352) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12282159251) (lf 8634112140179386712092) (lf 96762392526896) (lf 12282159251)) (node (lf 31339772698647) (lf 1026932871938015296) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 134700241387542) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 7010483400919983849484) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 1026937269984591912) (lf 1071984262045827142) (lf 8117414157133615939732)) (node (lf 69823216705591) (lf 126457259950182) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139264581) (lf 1103492970386636836) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457325) (lf 6493992585651732906004) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3408231) (lf 6789122479731647971354) (lf 319495)) (node (lf 127005875298467) (lf 8412724202890844700724) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 125352782266468) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 138004682096710) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 109961632088092) (lf 6494001601647080685604) (lf 11879456909)) (node (lf 62126769446959) (lf 954865381221597242) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569923) (lf 134699570364428) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 8560036922513145774088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458901) (lf 918833285130780712) (lf 855785089639366712) (lf 12416458901)) (node (lf 135801968320663) (lf 117655797940288) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034775) (lf 1103483074110750746) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 7453232280287582666764) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 1035951066443415592) (lf 10805829783) (lf 10805829783)) (node (lf 4362592305) (lf 1053954471044661324) (lf 4362592305) (lf 4362592305)) (node (lf 9003074085041038983332) (lf 137999849930790) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277113) (lf 1071938082557181972) (lf 3277113) (lf 3277113)))) (node (node (node (lf 614411) (lf 3359091) (lf 855768596964950042) (lf 614411)) (node (lf 26940786647049) (lf 8264979114614571089974) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 1130488177992351752) (lf 44535388921869) (lf 44535388921869)) (node (lf 110620845065368920025317422) (lf 134705073340504) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 837755300651417628) (lf 7231979450987862016036) (lf 12013756563)) (node (lf 3959857203) (lf 954865383637680186) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1103483073708097556) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 6493920523659648335884) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897410068490) (lf 1008906378532012072) (lf 1044936275599687736) (lf 85232590957989897410068490)) (node (lf 66524279119913) (lf 1080990361923141696) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008928926708973774) (lf 1130493677161185312) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326229) (lf 8560172032700990390284) (lf 3326229) (lf 3326229))) (node (node (lf 10805829789) (lf 819749698234925100) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 1053958869091172436) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 1130514568956166192) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211591) (lf 720658409657204758) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p40022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x330a99bcd95039634f2989d3131a4207246925335826603bc0758cec8cf7017c3b887b1016a19ec12e533381aa3662925d24b14354cc625884a71ca14cbe44387aea65b03440658c72a65709a41398c86a6531e8c993c8870ead4a9e02f8273254d4c7e06a931f1b014c960cc81f6a647129c6f2532180ba02d4965813aa63f034498ec16319154c6e06c80b48fc322643f0531981820f5298bc0d501a2320a98acb870e562e225bec70b16fa2dfc3368b88a627072c0e88d54a623378c2f58e4ca61f22543b05263a4c60baa986cd5b261717ac6b553098b8a49ce35f927310a14c1e336866518754c160288098a5934b243d753038cce30d2980c1c9033a02d404392ff8ed6224c3af52fd808e026258bc70f0e162c743338b1692831c3c3868c31163205d44a052fb808e01240e1474180661d2c03782570ea6005c3a087fd08654be625684b11c994afe403874d816a1d343ba474b8f5a1ecc3a0874b0ea6201495f52f78ede02d23a3c0b50ed61dbc3a087470ea6200495fd2bf00dd4bd61f592f3816a4bc6219876f25df221c40052ed85760a82975c7b310962012974c05f00c2377a973c3ef0a0e10e2972c02905494b8e02f92e18e1e1c2c96fc25525bb083c15252db8e1e4ab296cd2a91b054b5e2588dfaa53b4a74119474980ba1d2296ac5071ad54b4e035800502654b1606c84a725894b0e96180b4a58f4b1c2538ca4a5a303bc3a452cf80ba04ca966d2cb01691d263a480b4970b221c3c24b7f8e162e345c2867316fd4b2e3c292c9910e1dba3a4c7490ee14b1e16892bd194a4b1605a86a125871dcc17687c98e961f22960d2c11aee076469052c183a207546a452bf801210ca95ec0d901a2329295dc1b524b54ae64498780a56f01ac92fc0b524be1d4a95ac067068e09823c9c8770f254ace387870b255d4ac6387870b0d864abe10f82a4a4d3079c1e84e8f845e302a361d2af1b9a49a494f87130daa1b2c3618df1256209b4135826f196638ac7478063008e01e4944843b02b605846d38e4b1cbe144c74384f51aa2347473e91eb0a0a16542738be2a5631c3c95881c707a14ac69588e0b04660ad493447498e921e1c09952b1a55e37346f882110e1e1c2c1528029250635ec03e92b3256203549448da6a5671c3c38582a5004a4a7c24f9259018607bc74652b1859a017c38780b50ede1d1c1e787af06720952957d269057608ca956c339079d49ee93d87aca557074409952a983564a2a953c03500d54a9644987aca54722543c7526999ce08cc94e92891b4e0324934807b054e1c3c386870b05620a946e68029005a00f49418d7b033a02143af87410f1a0f4406081ef03d611e47468d511cda4a86077852702f54a7638a87110e1e1c2c94e529f8e1e493a94ec2cb2537086415252999cda4a562508e7ca3eb11ec386848d1cbe392c73e806109460fac94a8e8d096a16142c4858b09fe47d294bc8930ff94a56251806103aa02d43b5876f0e821d1c40c8801097e157c21852938e824a463cf81f8a51f07dc05a928da4be1e7a945c70f0e1a064a944c70f250f07841e852858e1e0f42941c1e7248d4a063c388770f6149fe099806b24fb1e0493dc8930ea549e60fb810b24ef1e8493ac8950ef149ce44c887e84671c3c38582a080830c5c0208232a4e31d2c3d9526f8f6602d43a58772a4db1c3c3869266849b497473e4245848a007c126526b8e1e0d241e75269838e1c3c38681c9039635ec6a8926781f2065a932c2e924c702d4930c7c324bf224c3b5525d81b20ba43e187410ed602d42518e5ea4b7013c04c5259895e397a92bc70f24ab02e41ea525380ce085c130525180ce085c131524f81720f42926c72b24971cdc5055249804200b412152478e1e1c340cb52398e1e1c2c34a80c107a11f6e37184150aae13d23a7c74f0fb5088e91c87e08443088411186dea48b051c1b3524382ea068a3e7c8970f9d49063728303066148fe10e802ea47b0144123523b8dc613442ac811f09ed48e644c87cca46f1b8c1828125066148d626684eaa4671534391488391061afa918c7991053223441448398e3e1aba3a8c751107214a23f3c841109e1f9a917c899107148b607282f2a457082c2d152298a561afc41e888d11051f4644687d0a44f156c048820903814896113829ea447194c2a684670925488626584e8a43f00740158426a43b086414f42b984320ae414e521b8f5a224c3e15219817202ec2c247e991261fa2000c009000a00042518505086204d490bc803242b21dc3c3521387460c14197521183c6161210ec21b043a1b7a907c70b1956483625a8478a4171aac904c4b90185481e07b84e2a40b154c24c52038d9a1b6428848439126210a900c553093947fe50483a515d947f6385870f164547ee03180e300f147e6031843b00f147de07282f8a3eb10c48f9c4bf23e31ff48f7c893103147b60898235005d145628a86cf0a1d47ae38985a28b0732842938caa8aff160c060857ea3d3090411c802ea3cf156c39151e5843e0a72429c89710a5478e2a98722a3c31b7436781e503ce0d928efc4510a5947760808190a3b71b6436782610c1119ae26a84d7005d19a6334866b0169476618083b30715099e10f826692ff47641bb838112fe14744bd51d9a3b20de4549851d152d47664ca851d1331475e12983750521) (ReplayFast.packedGroup 6 0xbe49aa867505aa376c35493931b954d56385870f25b919ee0ce80848ceb1dc403e81c7016a1ec4060870d0e161c3c12e85e10d2a376c33a867b18762c8c0ba89489bb74e4c6e643b5876a1c5438981f3049e070454ec05b038e2a749c4878111261d4c9aa826d04e6376a9aac0cf038e016c93f806b059a00dc6edd3a11b5d2a76067824f038e2a7493f82cd2742357254ec24f04e609b454e4ceb9ad6141c6bb4a9da6ee35721dac7150e2607cc12781c10332033c09881c70182016c386870b1ab601f407793890f021e1c3c2889310ee221c3a987710f2205e40bd83b51bc611d42468ddb007201b21dac07d038e1b5c36585271bda07bc1b58dd7153a0ed422980b4849f071c060870d0dae1b2c385870f24da079c0f481dd049e33ac9e292b306d64d546eb8ded1b024ec411982a5054e00a4016819508f206646f1807f272e0f749de8dd127764e8443b8cc90eca02129cbd3b126aa07dc9bf87a5272e21dc67c8765269a021466453c5849e07a49e292b31bd94f1612781dd03ce071c060805b0e1a1c2c38792b326aa375c6c09341276208cc15282a7005200b410c819508f236ac0cc8de300fe4f1444a8761010a33249d08dd107ba0b3c13f9264a78b1db43d080b5077207da9d8c033006a33249a68cf8a5bf0f741774ceb849e49b49598d2c9153164c26242518d2e0be2127c1dd03d2079c93681c700b609446758d251a6a352406782d3275e093c9d880b50ede221c3d792e104da113e9c98d28849f49b40f38ceb1a6a0b4c0ee8d25019e094436b86cb049e0dac02d8d2f04e60f74454844e99d707740348ceb25be033c98b8d82a5bf33ac96f93b784e609b46d752df84a2071c9db82d324ff016c969884b0f660954009800724fd33ae12881c700b61c2c3878ceb276e0b4c9e292d310961ecc96f52d380b61d6c3c492d2a78b077406780c72742330a9e1c4b324b14b26964825aa7831a5434893b98d5218229dbc25124da079c36b86cb049e0dac0ee81e9038e016c386870f269e362c71e80cf00d61d4c3ab87591126221c43b87810f464eec0998139158603a42b193b899d7079c1368ceb01720be40ee826d04f6094493681e70dae1b2c127836b03d24eda9dfcda30d52369a9dec70d0e1e2b0c1db8a7ca7771e943c381c700b61c343878133027203a42af93b9832a06640fc53b7a76a4e4c3898dc91b961aa46e68dc50b3e1ca42c98ac6a76b4e4c6bf53b3819e4eae0698d9884a3079c128834127564d9e139826d251b37dc675d3931b6d22ae05a928d03f909460ee81e724da016c3878d251a6a033c1698251274e09cc1ee844f11560efc45d444fa4da077469281e71a6a0f740f48d49275e071c9c0926484a349b49b38cbb006607a46a493af03ce34d416981dd1a4a033c0e3805b276202d43b688950e861dac44987530ebe4d4c05c870d0e1e01ac128844f032a066404282a705e5113e93681dd1a4a0304386870b005603a40798479003233ac69e844f0342021a9b3d26d03d235249d781e71a6a0b4c0ee8d25019e071c02d93b1016a1dac4498753269a33ac01a806b04da34a49b39304a76301ec9d08cbaa75f12bc69d53ab83ba079c02d870d0e161c3c1a0934f1b16033c03587530eaa224c44a876b0f021d849d580ab059a37dc11993a1054a0a9c6678029010a06640ca53ab83ce07a471e81c700b64eac68180eb026a141c71753ad895602d29d5c1e703ba362c06781e91c7a071c02d934d199e01ec05a93a9894a12bc72853a79bee0d046975367a4da4d9c694529b970a1e426d7c70b0e1e4a6c6d7539384324e4a3fbc8870fed4e963f68806a7471aa417c53a18e161c3c15a82a0a73f1c2c24f93231be24e763548690a5ff4bfc05a539b80a20aec9ccc219048547be05a84c523de1daa9aac0cf018e36049aa8cc8a72f03b40758d5b24da34b299ac70d0e1e4cd409980e903294e560e3928b26254e4e385870f05620a8a95ac21725694e463958c5ca71f085c121538d80b6031c9c64cf5806600d467a8cb7260a33f29c6c08500da4e2e9938762a71303bc09953878e1e49a29c2c68927071c443555381854e08ca3f1c8970fc54dfe02d80cf039607dc099937d970a1e8a9bdc82326f31fb43b453779ab24dd606f937385860bca9b8c5a30afd4dbe1588242921b243439b8946a60b037c161930494db29ac3958a6c8e9b1d34411536d803a011c0e28194a6d7081c2d1536984d236da9b3c7150e2602e40ee936b05e54d4e9b393690e164d4a9b5c2c3038920ee44b883aa6d34d9c3858b88a6cf1cdc38593658e6231b29b1c773016947f66b1926d1a69209e44b882695d30bfc1c64a9d8e161c3c54e936323f92b56385870f15d22a763858a9d07660efc5c44a9d8e162b541db8a9ca6c70eec54253618e221aba9afc6970d1931ae3998c6aa6bb0bfc18c535b9c6212b4720535983ce0f529abc20f05454d560ee92a8a6a71cac5c353518e6e31b2936c1e524d94d36386870f26994d3e386870f006600d46678d03269b03cc0d88194a6970c041df838ca577037495d47798ef222543aa53499ab609c46b045838b0631fa9a3ce2504e237b29a2c4b90b094d0e1f78018a68312bc6ef533f84fe36aa99ec0db25f94cee0799282a67302e492d4ceda67233b465b819b197d33b60d0819d19d94ce66788d55033e)) (q (ReplayFast.packedGroup 6 0x2b5434b86690d2235423b3c1f10f66212c3b387868f134f046a84787849e07b4690807d03c63494067870b0e1e0a849d082a726ee32ea33ac07d05a6071c060870d0e161c3c97087b310961dcc05a82a5005a11e469e84a11a810f260e387b30f5e212c44387890fd604ec1e485670f1d07d62588d9083e307d454a81f10f0e04c436b86cb07620dac16983410cea4b6c3d84897854e0a823d8c2d3049e2a2c97187b310961dcc3ad824f038e016c6b880d3094a02d4001806e8ceb093c139826d0cea09b41398b0f0682078c3d888970f1e2a8c0ba856111ea080454b48978e1a1c3c53f8a7c8f0f2a544da9367049e26d46b181f5152a4d5409886d70d960dac946878703e2016c96a88971c824dc49d380d116214dc606093398e161a4434a86d30d964ee244bc24f1ac601f49aa8131038e016c16a84b316fa4e9c44b82570f66212c3b980b5018e486e9d08cce96fb0b5402d80d1016a1dac3b78893110e1f0c3d782ef04ae1a5c33285e116f92c4616680c10e161a5434885e10d2e095c90d82ee936b07d49468787152a093c9448d5516224ce20f8c1f5049e07c494689b51ac64a246aa528d83c607bc6c549b583e22a540fa89b504e609b49469289161d26d609881f503e21e1c54a80c10e261c3436b86cb0e221c2c387933906d64b549b882cd274e0a949d0802d199e11e471a84991c6211fc29389b4a6e34d5403e81c70182016c3858e3501a6129405a876f110e1ebc12b85e10d2a390444bc5eb1c5d220644b88810d7d4b569aa81c700b64dc496a8254a6e30304389870d0e221c2c38782cd1bee0a949d0802d199e11e471a84991c6211fc4bc5339952a07d4389870d0e221c3c94483cf06724b4c6ca852725b60b346c193a11986366424c847f13694b6e02d81c725c24b563d9884b0f124e22969c0c10e1a4ab6385870f15c51e1e71e92891b3d07c654a81f50262093c36b86cb07620d041b581f115161e1c3d88e2d8e1e26144bac3b712e91ec6139826d1c124e4c6e4478786820b4c0e3805b03c64e243c388770f624b84588c27304da2c3e9da8d82951735dc0f18d5483e30d049de81310d961c3c36a855d03e22a2c1db85670a2e29ea545c24f25aa157409886cb0daa145c55e41f1876204c4127855d03e24ef453f83b702ea07fc47e4a7f8e1e2a2c2b0820314fd2a560fa8131049e030438686d70d961c2c3878d5b1b024a240f1836b1bae37b454a8a9d0a4e378c571c479005a0a9254ec70d0e1e4ef41d983bb161d2a560fa8d8103c637b409892891bae1b5c365836b049e356c060870d0e161c3c152802d08f2378c293878f8e1a1c3c54a8b69077e2b8a1dac52716d107d638783b5255a07d41da878f03de37b41278d5b019e071c02d93890f02224c3cf81fd0b2637923c7d2db049e071c9cb878f153919d69698d5c877b016c136803700d50ed60fa80cf049e071c02d83b5077a4e5c33a8d631bee03bc9c4937f0f0206640ce8893199e1d4c0369305006e36da33ac233077a071c1da80cf05a649fc136939703ea07cc12787150e261e3c6ae8d590586070433a478f81de4dfc0cc8674877b0ed412781f5019e356c6eb80ef0f1e4dfc5888cc8876b07cc098824f03e207d406783b51ab6375c3c78cc9077a2c460cc819b19f24ce4153805b27420aec6e88dab059e09fc01b82e900d61d5e99387c4877b1e3c664824f1ab607d406781c700b61c2c38781f70eae1e941de88770f8e0a9415093a104320a9c6e88dab04fe0ba23c7c24f1ab601f40fa80cf038e1c2c387819d03ee1e9443b876505420a9c01980848eaf03bc03e878f02f10ed63ab824f0682358c03e80cf0262071c05c805b1c6a2c440188033006e00e46678db71c5a026404d9305054e12349d38e3104e60b34250926483eb033c098824f038e02e402d870f076a0ce41e781f50682358c03e87571c6a2c440188033006e00e46678db71c5a026c982848d274e38c413982cd09424c8e92f80709623093c6b180ef03e604c40f880cf038e016c389870d00da1d4c4498781026a13fc9b84757819e071c0cc932303f21e8c443875716214c8e3878339079e0d0471c85951c692c4638a871303e6093c0e0870f06720f3c09880cf00b601c413993a1274d1e3e38687910f1e221c44a87850f4204d40fc867b89fe162c2bf41f58e1e0ed419c83cf019e07cc12781c700b61c543898d5b1bae01f407783b3077607d40cc81bf02f2047c3c8878f160237a444388950f0a1e8409a851903f107d60f987130e1e24040fa85a316210ed6067824f038e02e402d83b50cea356c03e93890f021e1c44988770ebe1d4c3b89323016a4e7c6d5803700d609fc6e882f327420a9c33d8cc8a73f033c05c805b273e01ac018803319920aec04c539f849e356c03e80cf01720b746e8930505e633241539377806619ea991c0c10da61b2c3859323268237c46f6869503de375c1ee8dd1273e182233ac24f038e4e5c33a8a9d9aba2a74969d3931ab12a76067824f038e030402d870b04da084493f92d305aa212c6bd87b326ed19d60e39397153a033c02d93890f02224c3a98675199636bc019826d00d54e5e0678273059a49fa33ac05b038e4e243c388770f621e044498753019e0304385867524fe01ac16a8007006e376c9bbc2591b97178434a4675819e02e402d826d04f6) (q (ReplayFast.packedGroup 6 0x4e8466e4949a6160ec433a86cb0e161c3499886d30c1a4f0c0ea807d00b61c4438780b50ed6224c3af91f50e520a8415282a7005a086423b847b129205d45918b1d0cca2c9c35793a1275625360198088929311ec153805b016a1dac449875f0d961b4c30687110e16022c9d593a1012e1abc4a2c94d129219944a253ab99923354663939f8bd609b43a351f580fa07c4386870b0e1e0a8415282a7005a086423b8dcd08f647d401b808919cd4cc62938e6301a64c2c73693c303aa01f402d870b0e1e4acc1528de3041e086416a8dc104da4c443b9530b8e1a1c2c998930b096e11d423c8e5908f60fa473a939d8946034c38586910d2a1a5c2f084c123e24dfa9cbc4a100b60fbc219537f80b610ca985d3311cd239d40f8870f26164cc425080d300fa4dde0e9926180b61c2c38792b3054a37b410c82d324c23722665c0d1018e332a9b3c81909814d0e1398772a6634cc4293929903e24d0638783d11c614cc629381d500fa4a6473184a524dd4c2e1e88e3ca5c3009c06152db804a0a92942c1f125094b5603e870b0e1e4acc94c82a51bda39a4107821905a6372401b8e7500b6034c25080b50eda22543a193431cb14b4e72692998e1e1c2c152802d0e1a12dc23c526f80b61c2c3878e632566034c937528d896e2b8a937c2a51bc608641698dc124c302d413680370ede4c9c03752599d1a141c6a84e8b801201b23bac775016937be6a485271a792df6443874483e34acc0f84b0f80b604d254bc0c101721c343858475013633642938ce4952b02e41794a7f876607da4dac59323dd1fae9468e3d03c2367a3d8d32710391d1e02d87468e9b00dc13f806a8cd34be494c444f9c7a07b469a43b58ed602d2127c897258507c633481df03e23604067824f1ab601f43d881c700b6113c6f69341016a1dac449881901821c2c1da86910d2e22a46f241f18e160ed433481df089e016c38781f10e9a367c06787eb26e226d470447eb8e9a0ed4227827304f638243b38e8a8e9b1ec4060870b076a1a542f0866903be093c0e3805b0e1a1c3c3f5874d1aaa033c4ea82a5005a083c23c877300fe35b24eac4af1ad51d363f587b101821c2c1da86950bc219a40ef81c700b601f43a6935527561dcc2578d908e9b030438583b50d2a1b4c365874d0c1e18223a6c0cf00fa1fac0f887b101821c2c1da86910d2e071c02d937113aa1d3405a83dd24c20bba4eac70b0e1e12bc6fd89b587ba4b7458847eb81821c2c1da86910cc619a40ef827304f626d49b880cf0e9a1294701474d849e0ed44ea807d0cd2077c33180c10e161a444da87b1038e016c3a687ea93ab35743b38d78936b4efc6c147eb81821c2c1da86910d2e4dc44548e0283e31ec4060870b076a1a542f0866903be07ac22781f1038e016c8fe8d8b26aa38f403e80cf27521dcc139827b1bee1d9c71f47b1876a19a40ef81eb089e07c412787150e261fac16982cd23fa362c71e8df70ece4e8471f81c1199e167c71a827b0f611fae1da866903be07ac227824f0e2a1c4c6ad8d811bae37b41678dd10ece4e849c98def038233246d5859f1bca0a1c3d8c19d0b26238a1dac66903d60ed433ac67505aa0b5c6eb46759be20b4c72043b58cea113c12781c700b61c2c38783b51be235ec746925900fa02d43b588930ea60a9410c83bd1b990ed633a844f076a37b41278d7700fa071c060805b0e1a1c2c38782a5005a083c10c84791b9239a413684ad0ee617ac72c43b58cea19a40ef81eb0e1a1ec43f592d3136a36046eb8de31ba21ca41da49b5a6aa4edc4da43b587ba0ed24dac4b3038e016c03e80b50ede221c3d781eb03be1dcc12a85eb067238bc39489b513aa36542938a9c936b1ca44ea83dd136a2a724eac07d09661c345b48b7d136b149c6ff47eb8cd207ac0ef84b3049e071c385870f1ab6358c6aa8d5d0e5209cc1ee82a51176083c5be47b1896619d412787b11ab6093c0e3805b0e161c3c15293a12726083c65f8d5900f609b498587728f6312cc33a866903be071c02d807d016a1dac44987530f6236041de93b48f6312cc33a81c700b601f405a92d30ed6224c3a9875f0cd2077c0f5824f0e161c3c3d889b50e521fac29382a127420a9c9bb8cd8936b01f4385870f05424e841539377199d1fae33a866903be093c38a87130e1a4e849c981c1126a06741de8cc68f631c54389870d1bae378c394852727420704664819d12691eb672887898bd6379233ac66903be4eca334c44f03e2093c0e3805b0e161c3c6908d2d1a9201f49aa93af054a0864694826d0f12354416a86750cd21dca3c4c1f1049e34842278d4901821c34385870f054a00b423c8d3d0a4e34b410c8d2904da4ebc9aa807d038e016c38986950bc219a43b982d31a6a4a246928d410b3e164c4ea4773a4de095a334c0d31a81113e0f881ed1a5a19a4139826d089e34ba3b3c0c10e164e72334c1f103da34b40f78d3503c6349436580c10da61c2c33483dd1a5e1e249aa824f1a4201f416980cf038e016c3b387b310961dcc3c3d33101691d9e169870f04aa0ecc1dd898c8cd307c40f68d2d26aa07bc69a82d30182016c385866904ae178434a8d510ceb17ac69d466980b607c40f681ef1a6a093c6908d2d03c63494067867500fa0b4c36b86cb06d6071c060870b0f661eb442588930ee61f0c3b393a705de) (ReplayFast.packedGroup 6 0x10dc1f483ef279e4c4473640bf894605cc03e805b0e1a1b4c365870b017e38f46eb81d5162e390433a860d0bd602d461a8c2f0ed61dbc3338893110e206440084c50ac610da58bc4a302e601f438584b71c620fbc40393970bc2179c34686a91c7d201e3ff88951016115c23f921a817f128c16c807d00b6074c4038675016a1dac3b78893110e1d4c4008b1f09fe2c8c05f815100da002401a937f1a3a17ac67c40bf817e05c40f8805b0e2a1c4c36b86cb162e053c1b1815500da06fc01b8cf4964701f40e9870b0e1e49649309393054a141c694820f277e34b258fc76f110e20043b588930ea6128c3d6c05b0f59201e0e984a300fa016c4038b1f016a0b4c6f685011bd12c7e40384b703a6128c0b9805b00d21c34385876b0ede224c4438753103220044a4937f0bc21a3434b86a9098a01b42228005175a158c96a4807896e074c251807d00b61c2c3878b1f016a0b4c93783ef27420a842188cc9054e201c23f937912992c7e02d876f110e20044a48430962f1c2c38792e49293074c03e83ef24dd05ce66392b102e5251605a92cb026905ce663817327951eb60368009086111be388870b266105ce9e092b30946251438687ad03e205cc2c2858b0b1213fc663807d00b625247208af9162e05dc05a934108dd2c5e36586d30c1a2c7c58b494980b625224a2d2b312892526251870b0d221a5434b85e1279925160b98cc70f5a01f402d93391c8212c44a28b230f122004443876f016a07244a4478989621c340f8858909fe016c3c483e907de4f3c9888436a79f1c34385847896470b546f2478989621c340f8858909fe016c3c48438928b331c0b993391c822c8c9e7805b02e61eb438681f10b1213fc2c2858b198e4ce47208b2308de12c436586d30c1a01f44a28b16a79f1c34385870f15c64c4258bc4b1162e4f3621b91f1098911be258870d0e161dac3b78893110e206440084bf086210dc23d83e908de4c42591ccc702e64ce472084b10d961b4c306870d0f5a07c42c2858b0b1213fc03e805b07de10c43fe88011126221c40c876f098a12fc2288b23128b05dc05a82d512892c8e34b870b0e1e2c8c3368b1882e705cc66393cba50a38ba0b9c1732783331c9428e34a6831dbc44388010ed6224c40c805b0e1a0fbc9cb84310bd613fc6e8857f0d424f020b9d2b30f5a12e438881730d5e331c72084b5093e1b4c365870b0e1e183415082a70e9a05dc58c8b1f8bd62c7c6e84b198e1e2c5c58c474d95f201f402d874d1bfe378c13986a124c52be616882d51ba105ce9598cc70f5a12e472084b503e21b4c365860d27964d0457b93a1198e333c0b992890392330a57bc7130e22020423f84990e161c3c57c8afd0ce62bda9e5c7ad093e01f40bb8175279a4f2c9d08173998e1eb425c8e41096a127c0b98cc8a79b331c3d684b91c8212d424f8de302e70b540b953cb80660fbc23f80870ec61d8444388951002206c33d4cc7a75e331a9e4c0670185339e9d08ce6a78f01c499481fc964f074c03e8b26a78b02ec1794e8b80b63a2a9e0c58b09894cc634886950bf61aca956c4b91cf919ee02d870d086219ec25f4cc78f5a4ab4663490387ba240a956c70d096a4ab297cc70f0549331e99892f925664cc416b81d302e6331c0e9807d1bbe0b5c02d80b50ed6224c3e187530e161c3c6fd827327820a9c1518219077a36f29e0c2d705d61a84728534381ba168a663c2d700fa074c02d80b50ede221c3d7876b11261d4c3a68de3262237fc1398257000e01aa3a6c07d00b602d42268dd10ed6224c3a9805b0e161c3c15282190e9a36aa226c05b016a1dbc44388010e161c3c2f59397054a380c107934282e701f402d80b50e161c3c9c993a105420a94153820f02e639343b688950e861dac449875f00fa016c6de8cd5006e11320b9c07d00b602d43b688950e861dac449875f198e00dc9df8de319920fbc0b953bf80b617ac1368772998f1db444a87430ed6224c3af807d00b6370466383ef006605ce0b98084a6631eb49988e6d252a4acc6f883b10cea074c03e805b016a1dac4498753277a382c976c27300b61c2c387806f006600dc67392ed1b994ef63b588930ea64acc6f883bd1bb54cc6959930b276a4edc99853bb84e64ee61a0927ea76f4edc72684a11ca14ede25484a31cc54ed616782d31ba14cc698584b903a601f402d870b016a1dbc44388010f5e4cc49d5cdcb26ef016c385870f1bbe37ec1528273041e095a998c70d03e212e42c484ff00b61c2c93783ef1b9610e2985c4b926712c9e077834126412c7e388870b0e1e1a843578b270ce62c7a3d6d30b0f5a3a3472c84b100fa4cc494293771c794cc63d680d31ce911364a68085089a05ce0b98018a5c302ec17c52b1819e034c4a4ce35251236624a2c1f10e1e0f446eb494186720f5249fd2e108f11eb6959930b1292390499881f10e1e4ebc3d683d10ce91eb6386870b0e1e0a94016847708f6086415082a70d961b4c30693c303aa01f402d8711016a1dac449875f103225349d5848d2742025c35789450ac224fc4a084c30f5924fe38586670cda2c5c0ba893e9c834ac472049458e261c44385870f093a1abc04b894502ea2c8c58e8665164d251638589449c97016c6f88e0b1c9609cc01c806e92934ebc9598948a7671a5c26053af81a2031c0698e0323eb)))) (q (q (ReplayFast.packedGroup 6 0x3cc745ce8b018519ee959867a9d17037c07281c488ab1154743c50700da392e2188c3fa52e1d4a617c0bf03e21c34385870f186a358a33dd339185e02fc25b84b9187e36bc61d8c3105a619ea617c0c701a647d233dc07f093e02fc02d80b50ede221c4008c2f1ae22c5c33d926d25ce35026d7c0bf03e21c34385870f186a35aa61fc0bf03e21c34385870f186a356a61dc0bf03e21c34385870f1ada30d69728196985f4d4c2288c2e9863075c0ed8d4924da35da617c07f00b61c2c44b80b50bc21dac34688930d2e4d9a4a4d3931b81225e02d807f257e4e5a3fed2a30ffd02fe9d780be8f1f2a743c740bf912e02fa0b9c3dd0f1d02fe05f81730ff9233696b8e0a912f02fc42fd299276d02fe94292b3017d1d1e05a876b11261f0c385870f100e1dcc19c820f153a0a8c15382e8817f02fc0b9870b0e1e379471a82d3054a0a840e9820f054e233205fc173017e380a0b9c173094e128c25092d31cbd1b0e153935682e74acc42f80bf0e221d1c35786c302e6225a466c07d00b602d43b788870f5e05cc139926504aa0ce454e48978da61b2c72f860d186d217e05f86c31bf51d1e94292b30d86252436187471c5d17be2f7874d9102217a3a3c0bf00fa016c3618747059e02d43b788870f5e1d3438593aa8e9b02fc03e805b0e161c3c25c88cf1bbe38bc1698273016a1dbc44387af26ee17843468697112e498a3a3c0bf1bf51b0e05f81730e1a1b4c36587110e162334357874725661b0c3068c37186237442f59303185d1d1e95980bf0e222334357874d02e601f402d86d30d9619d43068747016a074c7208c371bed1d1e36586d30c1a1c4435781f10e1a1dac3b78893110e1d4c400874709fe162461a8e8b186f1a846184c358d961b4c306870d1bee37447058e0915f31ca42f58c34919b1d3405f81730e1a1c4438586910d2a1acc3178bad0e562eaa3a6d2b3017e05cc36986cb0e222334357860d15f21d340e98e4118621a8461d8df698631c343858c3f186e19cc6184c3b80b637446d78c3b0bd609b43a5474d817e23343a68af98cea2be4361474d8e221c5405f870b0e1e233415082a504320b2c153802d00fa016c05a876b11261d4c40c8e871c961d34745d2ed1be1392e386870b08ee11ec24684c10d42392a743cdd11b5e4e7c70548cd83e21c3c25c88cd07a2233a466c70f03e20f444664cf98bc24d7a61dc1f10e1e0f5419c8dd11b5e09b497148cd897201f446692611c79233625b80bf00fa016c385870f054a08644668dd71bee36dc1668273006e4ada466c0bf00fa016c38593b5016a1dac46688930bc22064346869716cb16442624b23816a202c3b64b17897239d2585d37d03f925260e98e2e817f4acc05f48cf83a6075471e407180b601c2466c76f110e20049cb937f129238c205fc1f10e1e0f4405f4807a59202d23c4c59303f902fe05f8e35017e1e2424f93390ffb39442588e7c8f131ff405f880703a601f402d93390cea02d43b78887100239f43c48e50900f05cc38686d30d961c3c25c92ad1ca2379430685eb161630d41db8b648ffb02fc6f281d300fa016c3fe93390cea02d40b981f10e1a1b4c365870b0c1a233c9de85eb119a30bc61a86671b7a30c23fec1d3017e01f402d87fd0cea02d43b588930ea637949c983bd1b891ff60e980bf00fa016c25b8e631bca39441f782d3016a1dbc4438801086619ee38585e10bce1a343548e78817f2c5c33d8dd7017e05cc0f8870d100e16242c2933909fe162c7208e2f0e1a1b4c365870b0e8e17ac30687fd186a30bc449866710321312403c17300fa12e425a8e2f1c8238c42f583ef100e4e5a58fc7ff10172254405467b8cf62c5e24f84a3094e4ce472f467b817e19ec99c86750e1a07c42c484ff267201f40e9805b016a1dbc44388010e8e1dac44988190b0a162c38584bf08f62c8c23a8e4c8e8f016c58b467b83a602fc03e805b097212d433a80b50ed61dbc4498887103220043a38ddf1bc60fbc67c867a8e8f01f40e9805b016a1db444a880b0ed6224c3a984b9096a05cc3a38e4d16462c7c22b474780fa074c02d80b50ede221c40093bd0bd64e4c3a3939704da370205fc0bf187638ba663c4a51cb130ee66380bf02e607c499c88cf8e1a1b4c365870b1cb2397c3068729186a30ec46786651b7a30fa71fc05b016a1dac449875300de001c3b94dbd8e161c3c1508d1d85e2030a663c0bf1c5e02fc0b9805b198e05cc3868e591bbe397c39493931b7a09b44ed4cc783a6127c03e870b0e1e12dc7268ddf05a602d43b5876d112622543af880b1646115c00493a1054233541538088964711fc9d08cd4963f016c004806f04da4e4c6de40bf82e601f402d870d0da61b2c38584a3017e4ce433a860d163e38f46eb8e4103aa17ac05a8c35185e1dac3b786671126221c40c8801098a158c58b4b1f817e4ce433a84a300fa07c402d870d0e16074c05a876f110e200458b8b1f01ca24fc3b7888710021db444a880b0d961b4c30684a302e601f4591937f198e4c442f5845719f311fc67ad3a11991331e74685011d0d2c8e38683ef085e39a4736872918692c7e25193390ede221c400876d112a202c3b5889310321d4c0b9870d0e164ef458f847508f211ec1f484c1260e4dfa58fc4a302e601f4745937f262217ac22d8ded1b0219944544b178862) (q (ReplayFast.packedGroup 6 0xfbc4798d3501de074400c8743112a1db405a80cd1c6923ce6eb8aad1c8238bc2f586cb0da618340378c97243638c49d087150e261c4424c8e3502a6055c23f81c319da2472400c1d300fa2ab433a86d70da61b2c30688f306d623d46f18d3d1cda4c441a0880091eb1c4438993a109324e4c385870f05420a9c152807d03a623d436586d30c1a19a4974820f11fa2ac455f8d2d19ea37946d5833d08fe033401e8dd52602058c6c04abf8e221c4c24c83411a8232ec69d847f15ee17ac1df8bdc95634e84385891b156633d45588de492371c34385891b157d2ace38585eb1ca23354558c47f156619cc55b491b959a114455848fd80fa354473e8ce71bb6397c0778af491eb19a49748c3491e71b2c55686d30c1a19a4974870f0e160a94014802505420a9c9d093930e2a1c4c36b871116fa126461a80e302b6030c1b1814f02a6055c2bb81c319da23cc33d88f519ea37a46f28d810b2a246c23f83c291eb0cec70a8d871c3a38842f58595126d23ce38788fd11e60edc47a4b7d955a1c3c38582a518762be636586d30c1a01bc3868c8b196632742c18af919552ab6387870b054a4e8403787130dae1b2c38886d509322f5c25c8b7d1aee35ac6b18d6d18fe356c6b88cbf187611fc1b58d210a2e0d042838aac96fb2f5c25c87110e264e8424c870f0e160a94037870d0d961b545be8c971c6238d490d8e3d1c5e30ec23f85271a6a145c5e7c507179d2f5e387870b054a00946de869096fb01f4617870b0e1e0a8415382a527424e4c974930b276e30d461d8b7d1bc634f47268e6319b239a4169834101de141c066932096fb4c2c36586d7155f0dac974807d27421c3c38582a5041e0a841539393155e03bc5be85270f1d2df673a8e591b92339457ac3ef007a11fc066808900322df43b14aaf8e221c4c24c870d0e1e37bc6a08cbb08fe2bd45eb83bf155d30d60378c35194130ee01480250dae1b2c36a815b06c614340a74c3580de322c6528c8718e60b4c01e847f019a30c697f8088985f30bc6b1930b186130be98588ce9607149c6f783411bd920063938ad08efb34b419d8d328e83168c2c2467b9be20cec715445580de320c06b8ca48787378c19d8e18878321dc3be406fa50a01ba0f8c4a11ae101be0378c2e817f4acc6eb406fa56601ba058c6a1098101be38683c3078202fc0f8805b08aa028c0588c31096a16249e7880109fe0fa41f9926d1ace35746b58d5b007209cc725806e88ab0f049da80bf08aa37ec6b58ddf01a249b46bc445587820f0c3a093b5253202fc02d8d7b1aba356c98684b101a209cc71f874b001e095a1e1d2b307862c0c936845503ae34ea22ac3c108aa0f0c33a8b03186a49b433d8ccb1bf519ee22a867507820f0c581926d0dae1b2c1b5867b095a4a5233dc233054e01fc386870f03e2065c074928b033230d4936805b016a1dac3b78893110e1d7c3a98785187619ec63293b1010a332403582bb267d319603f805b016a1dbc44387af0ed6224c3e1875f054e4d4c13982eb24ca199454e877304b6114400382110682022469482bb197519ee02d8d2f0cf637421e1d2b307851ece1ee81f68787115433a83c10e820f0a226c70b25f10f0e36586d30c1a19a405f87111af635746b68d5b0bd611343578d7116321a841e18c64889b01fc05f8d5d01a2113222ac3c108aa11bc1e084550f662c0c9368c35276a37ec6ef88011af34eec69d47b38e821eca665cde3277634f2400c0bf03e21c3436586d5100230c261ac1f1019e034496c8cca95c7065c01489a98e160a92400c5130b111ece22a83c1017e35b423783c1017e357405f8d5b04e60fbc05f93530e1a1b4c365870b0d2a1a44304862f1ae24e7422889a888ab0f040f8870d0e161c3c61a80bf097230c49d7849f00b61c2c6ae8d6d1ae235dc6b582cf00fe225c05a85e10ed61a344498697103213142c68d74878330bc95983c108aa07c46d78b0287831154386870b0e1e2b8c22a870d03e220042c484ff078219d436586d50f6649b428947b38cd202fc02d8d7b1ab635b42f583ef272610e46ac8805042209b442587b304ad200636583c10da6183433a8455017e07c402d870d0e1630c46bc847900560fa49238d7b1aee4c3425887290866234c40088870ede4ebc05a4d7988aa07c47438daf1af13a1e1e080bf186219d422a81f11b5e034c33480bf1af6356c6b685eb112d36be38a87130e1a1c3c8fa4d79817e35c222ac455017e07c4386870b0e1e30d46b8445588aa36ba61dc05b1aa219ec6f84b03817e35aa22ac3c103e21c34385870f186a11523a0c70f0e161c340f88c348cf70d040994455a56602fc6bd82d701a6127c6ad85eb017e016c9c993a11ab232fc1368740878302fc0f887150e261c3438793af0782358c9458197004603cc74580bf23fa358c9a7805b093e12dc25c8e311c7a38bc1f78e8687830f049599338878311549d780bf03e21c34365870f0daa127c25b84b9186236bc33d8d71162e398c936819700fe350428b80e90a0e302458183c1077e4c8233dd2b3096e30ec0f8870d0e161c3c61a80bf097230c424f93af0e16356c16988970bc2179c34686a91af111569d780bf03e21c54389870d0e1e19ec6b1928b032e008c0798e8b017e47f46b1934f26a6016c24f84b7097238c471e84551c5d47d694581970046) (ReplayFast.packedGroup 6 0x4ed41e481730e221abc0fa84ad07b619e40b1806f0dae1b2c3878ca50d4205641b58c7b06822a1c1db8ad887b71b5c3658dd107c20d8c6fa833b07b61c9a126c669076e2ada0fad3b503a601f4385870f1c1637c473e805f0942036405a876f110e1ebc0fa867b1c560f5c138824d0d86095233cc16300de1c2c3878c8b257a329402f80b50d424b1c3b582a711260a8c3e1821926560bba1f0c06f02c6323a0fac06f02c632ca0b9c3c9089e4ed40e9807d0dae1b2c385870f03ea05cc6f18dff1cda365402f83dd01aa200473481ed06d634f456a8341154619e4333824e82e707d422783c90dae1b2c385870f02e607b41b582a1253a0aec1f08d811b06369c6928d7f068209a4716872687c30a9c36b86cb06d61e3c9da81d300fa0f841ee80d515aa114c3b887871a5a017434f92c28f0f2b5402f92c324ca199c1348aa3068234a23b8cdf11b9a017c134926487c31b5c365836b1ba2382c9d383e10e4d05ce227806f02e624c464741f5889e0f249da81d300fa1c340fa8de31bfe39b46ca805f07ba03544008e69253a217c2c288cd0f4a21dc3b8878690bf127c47b48019b2a39b40e9807d0e1a1c3c9e18729016a2da4577876b02ea224c3cf81f683eb113c1e493b503a601f442f8173253a20046c081f51b4d23f60ad851283eb017c0fa870b0e1e0a846cc82a7057603643508d7f04d2498a393c727154520069da83dd100237c436986cb0e221abc6f287478c1a1d1a400c0d507ba074c03e8801095a23de02f870b0e1e0a8415382bb258a49941348dc49003017c06a83dd03a601f438688010b0a23343d288770ee24a5405a48cd8b1607f2400c05f0e161c3c95682a1054e0aec92e82691b9905ce1e488cd11ee05cc4008dec91ef1b5c36589211b3d05ce0b9880107ba1b4c365860d1cb217ac3938b8282e71b5c3658e8d0a4e05ca466c06f0e1a32cc641858319560f743948b6890bf4ed40e9807d1ba22334705805f1c0637ec47a83ef0bd64bc2400c6d70d9624823a3c6a116fd0f2622793b503a601f4037870b0e1e0a8415282a7043220041e4885f0e8e32846f18dff1b82398c974816304d203645428e1887931c4438a844f0e161c3c15082a504320b2c40080dd041e00949da86d70d9603040ef86950d220dac2f088f71516078c0ef806f1916160c655932b18f6017c54e825701de0d041e447478e221c54227870b0e1e0a8415282190596200406e8025054e4ed40e9807d10be030c25c92e912361d1c0b188fd0a4e2c5c9a38e2501b22a161eb92648e8f1c3c38582a504320a84153806f1916160c95e932b0e8e33e493148018e1e1c2c152821905420a9c22793b503a601f44008de31bfe37046ca805f04d20f7406a885f24c9200622787110e161c3c1528219041e009400f88010172030434a869111ee2a140378c8b19064c5c995805f07ba2c4247bc025003e01bc3888a85191d200638887150e161c3c15082a504320b2c1078025054e4ed40e9807d00de217c40084b90186036c5588c8e90034ed40e9807d0e261c345578ab10b3e4ba447b8de51b0220046f648f780fa074c9da88f70ede221c3d786d70d962acc1b5878f0a4e2c0c6e4826904a92ace03e81d3276a23dc3b788870f5e1dac44987c30e162acc2f0868d0d2e2afc293815b11f92afe6cf8dc901aa09a496f4ab384ba095c19d826902b636ca558c06f1916320c98b932b00be0f749324aaf8e261c343878d831c12149c2cf8e030b262d8c58483b718552ab60238a7c9517011c542c6b314fb18bc03c4a7781b2129405a491b80de323c48d8e0892931dc405a49318dae1b2c70489218a4e23f4490878e82e705cc47e892182b60daa48ec4a12635246e293816311fb1b5c36583630f1d23de47a8e031b3239d406a93ac91eb128405a80d901ae360a400c3dd0a4e164c5b1444f8dae1b2c385870f0daa20040e3844f1ac635b46ad807f00be0b4c9b88d7b27264e8415084ad1ab232fc153803d11e630c40648a8b1aaa157439481df06d634846ba85110682140c55e48f388fe35c23a1ce6b129209bc71689768cd31c34385870f150a29f42288a76889f01f440081c701824ba499c86690cea23cc7188dd71c8238bc9aa83ef0bd6113c69a80ef24364e4c6db803d00321d0c44a876d0ffe02d497380c90fd5113e6eb80c12672390471785eb0d961b4c30687150e261c3409881df089e362c293921b274206740e0893091e71b2c40080c126721b4c30686d70e1e23cc6f18e6d262223d41b58d3d06822a0c56883b7153523d6731871303be07b46ca859f1cd2164c3948c4c91e7200406093390cea1b2c36b88f306d623f40f193a10d961b4c306866925d21c5438987110932070447a891b1bca33246c0847f15ee067447b83bf1241246e388871309322afc559891a91fb1b5c3658aaf11e7200406093390cea19a4974807d0dae1b2c0ef81ed15f24e4c0ad83630f1e149c6e48e751b3e4e844798ce491eb01f473e8ce71bb6369c479c47f019a00f4980480190022ab46bd8d5b1ada358c9d087130dae1b4c36587110c1a35ac2f588f306d634841a08499123523ce3658aad0da618344008d7b1ab601bc63f8d6d1ac64e8438986d70e22056c1b18d6109320cec55848019002486c9c98db7007a375c02f8aad26b638c403e86750e1e1c2c152820f1c5e))) (q (ReplayFast.packedGroup 6 0x1e043c28893110e1d7c3c883c31aaa4a843f543c3854e01fc2278cbf11e60f0a227c07f01de05ec54b845107870324045424d80de31fc6418583190e31cc077803d033a0324042817b0ebe05ce449878c817f02d4935870f07a207bc6908def2512349438a87130e1a4e840e08cbb033a241c3988934816b4acc36b86cb02e649b405a8365078602fc69e8dff1c6238641eb84531bc502fe959824d1bae02d41268e0f078637dc138817302e247f419f870d017e077495486d70d9649b41b29353026625f42288978849b4acc0b986d70d9649b405a836526a602fc0ee92a90e261c4422784990cd102fe0b983c3016a093436b86cb24da0d940b891fd1b16383c6fb83e3017e114e19f827112ed09360b980b508a61b5c365926d06ca4d4c959824c88a705cc05a926d0d3e04ce3898711093102d61e1817300de02d40b18ca1192e01fc0ee928b03520664954926d00de323c63d932d18e631dc167805d03ae00ec9c080850ec222543b6891d194902d695983c302e649b40b8806f08aa02d48fe8c971c62375c6c58df70396058403f80d5059a340c0758e3902664a2c0f48e3d2752140c4a241339c72362c6eb82cd039611540cc8e3501aa01fc48e859525261daa05ac17324da11541e1806f016a32846f18dff266e365469e8161068203541ee8d0b0cf21e0473388930f3e07f42ca8e62816b05cc1e1926d0dae1b2c1b5878f26a6114c33d816108a249b422a93b500fe1c9c0eb80b50ed61dbc449888710321e143a081e90e86066409980eb19fa343c6898d150b1a12fc06a8cf08e87075c93684550e1a1c3c0ca933501d20d0409a8de90a0637b23a0d26d08aa1c34387928b032e06640748132816b01fc47a80b52666380a099c1d70ed61dbc44988870f3e1e1409983411ba2360498f87b28e4f49b46928d2f039a03541ee80b50ed6224c3cf81fd03ee35142c781991a9207a4945467b8f1e4d4c229807f276a49b422a806f0e1a1c3c6458c8f262e31ec641834103ae0f7405a876b0ede224c443879f0f0a19e463b80f3264a065233cc0eb02650f0e95983c28ceb00ac21543c382e61c3438783c303ba2b8a334c67b0f1d113e33c877c878705cc1e1806f192e362c6eb817123fa49b436b86cb06d61c54389870d0e161c3c36a93a1054a00a4923819503d2071471e81611c1e38e42ce8511067e25fc2c78ac487c31cec0fe424d849a1e3a1e1c17324da1b5c365836b07c21c9c334867501c64d4c38a87130e1a1c2c387823327420a941538029032a07140b082f90d2e038c03187130e221aac24c8a7d089e0f0a393c0490e4d0f0e6ca8e6d1c320f0c98883d915351c9e38a87130e1a1c3c9b646c38c621aaa334c17324da1b5c365836b07c24d4c38a87130e1a1c44385870f27420a9424c8029248e06543b381c502c21e3c361824d88a219a433c824c8d87378c1e18742889f01fc227469fa69a05a233dc451049919e619e83411ba909361268a8e889f07c43c7845508a6114433481d7016a113c3b58005112630c440c84c119b919a66968d251a660f6419d8a8e88ab017402f8d2c889f02d43b5876f1126221c40c8785098204cc1a08de487c34d4c936806f0e1a1c2c3878c8b1942320c63d805f05a601fc0e6834107c232cc256823327264e8415282a7190e31cc01480c9007a30c4923845103d22b0c3948caa87c301fc02f806f0e161c3c6528455094202d43b788870f5e0f8496e825c87c301bc38585e10d1a1aa465785e7193905ce959817287b7077c06143c9805a10aa127c217048d07d607182f883e307c46cc80cd198507c606b80c919b905ce22781731ada07c46ae8d7100de31fc6ad805f00fe358c9da81f5123a075c0ab8d2083eb01bc63f876f110e1ebc0b18d5b1ac635849a4833b25c507c60b98d6d089e358c9da8d5d1aaa0f740fa81f11af6357436986cb0e221abc3a38d7083e3358c6ad81f100fe0f2406a81cd00be0f74385870f049d07d622781731ac6356c9da8d5d1aaa03546b6807f039a017c6bb89d5016a1dac449879f07ba35dc6aa80d50f1235c20b9c44f00de1c4403e8173192e38c46eb8df700be0b340fa83e11c6a1abc33c891d07b61dbc3348e0e8cf339046eb86d30d9618347178c370bd605dc58c43e19bae37dc166805f00de325c03e867902c6383c13883e103a219ea1f0c70d0972078c2c2858b1c6a0364250806f192e038448e876b112620641e492630986081c153847f07c119e66fb8dd707b619e4707467b82ae34d233cce3d119e01bc64b82cd00be01f471a8a770ede19a6443878502ae34d4077833f02650f6e0378163192d07d60b9844f1c6201f46c581c903ea4d6c6fb8d8b01aa375c02f82cd1c821c2c3878e350d420a8415282a704324da493141f587b607d21efc06307bd0f8697e8cce87bf012c03c43db897201bc64b80630e221c2c1ed80b90d2a1a443598aad25390f6e389870d0e810f2625c870b0d2e1a420facd8b1bee38f429387130e1a38d42cf859307ca2d8a0b9c07d089e01bc0e993b5079205cc0fa8ca11bc637fc7368e6300be129c06c80b50ede221c3c2815702c634f41e1938883eb0f24227871102e61abc36b86cb03ea0f6c1f0836307be19e435086691bc919e63878aeb171a0efc54f466995aa1a843338e1d06762a8a1f0c17300de4c7403e81d3089e) (q (ReplayFast.packedGroup 6 0x193c3914dbd90aa21b2216c6570d6510962128021085936de029848d1b670fcc2134daf8fae0c626d5c5710b35367e2a584d309ed362e41388530b861ae42744d87847a0cd26c1c6310bad360626884f89aff106427e4d7981ca166c0f1920a9aef1b642ec85d700b20fd42134d7589a213da6b8c3030665359e42487ba9ac71bfc0a383649abb16b43264d598a9a119c29f4d558dfe051c2884d518b6216bc0174d3589a614fa699c3a50e4534be1048201018534b60958334902f205c3e082ac9a531f843cb4d15902620fa469c5a70c8122ce459873111a5344e1ce93589a17017c40292ef24e24bdc00782569a0701fc25683b499fb03740614cf9803a090a67ac71f0e42124a678c54d0a891d363a685f0952f07dc54b808499db014c04d4ce788ea11e41f9920099cb0cac02a824899bb4c3c3ff4cd981a6031c0688f66999f0fbc665c433199330fc0354cc785a20b5c7b14cbf80ba141c4399217027532ce01d805d019232ac33c8cafa5721d7a655c1a10109329637286e10491328601c80d1051a01aa64ec5b30c99325e0658481007e0222649c5550389323e01c8433191730fc0364c87808e026a2bdc57b09b214fa641c1e501f2063a63fc661093531ee29c91dc98ef1a642f1867e98e7021454b81f898cb03fc182818e989b038c61dc04d23f130de2e9842b0a9613da61ac4d90a9215c429f4c31819a00fc2418088985f1c1c3144c2b831e064c080853e97bb1d4c03545838b76160a5ebcbd7094a12bc8d24bd7a386128c8d34b7f8e3e1aaa5bec5590e452d8e1d5832e964f154c2494b19a4f6095a226c341089a4a0412a4b1787ee109a588c15920052c3e42e883d0a512c262668528960708441de927b04a92be6181832e95ef12941da4af580ca07ac0614ae38066120c0368ad9a716021a56ac5ad0bad0f6e03283da959b16942e44ac383de482255fc4d10fb52ace2ca84be95630fac2184aaf8d0e030a3dac7ed0f692ab602c8426953b07e40438a97a61e1e82547c3f708512a2e12b8a87802e10ca542c4b90d2529f61ae83550dbd29de2ca807113ab4ca40fc497f82e605ea4bec2ff071525e62418086929b16540fc4935826a4a0412e493181720f4a490c21d048d24762c7850303f24df409a491b8a0e04ea486c3b52521241e1da936691ef139c08648f588f61302479c38902f1233e2ab8722911b034444648cd87d610ca454d32f1039226640c84be836f06dc04c4897810a0da43b143f787ee0fd436f489583aa0ed2449d27d0f1d223635084a709810da6993806a86c30d843688368910f4bac219466980b619a2442c07b18611dce02f8772900f017c40348838952225a3a5c0610e9521fe09091ec90fb034c25f487b894a22a243cc2cf25bd21de1698b2690e712ac973486f80f64e3233cc1cb0cf121ae0318a7c90d3072c587486789464dfa430c07b1299217e386920e80d7016c035406d80b601b20bcc07d02f1095602f8254811301ec044417b80fa05ea0bfc07d02fd10d6030843488670184219408580f6021222cc07f08b110c603084308873018421c443780c210da0bec07d02f9096602f825884bb017c12e425780be095a12dc05f04b504ee02e813a826b017409a413780ba04da09cc05d0271115e03f8456810f01ec043408b80f6022a22dc07f08b52176446888290ab223442a4019910e0062427c88710cd20ce44388328fbb221c3ee477b910e1dea1dac89307691cfe449873e9013224c43947f1912620223f7c7f10fdd1f5e3f887d68f831fc43e047b98fe21ee2420c84f108120b6427882c902b213c40a479d909e1e7242bc87d10dd213643e8860902721f4409484b90fa215a3a2c8990e89212644c886a906f226442e47ed8fda21ea41ac7ed1099208e3f68836901f1fb441147fb8fda1fea400c84b10f11fd642588688fd721dc42447df90ee20d23dfc8770fbd1e9643b87a48f5f22543fa47ab912a1eaa35fc8850d7d1d1643f86be80331d1400c473f8e7e00623c7c0ef00ba4aaa33dc1c90cf51e361d192368f1301648fc45d98dc21762199c6e506650cd6372833484c3019c130426580ce0992131c06704c50e8638783a089ef1b8c27b45418e1a15022a1c70d0a85151638685448a7f1c3429f414f80ca053a2ebc6e10bad177e37085de8bb71b842ed45dd8dc2177227ec6e309f913e637184f889eb1b8c27a44fb8dc613ea326c70b0c9901e6031807886631b9419843378dca0cda197c6e5065d151e3868546817f112405f47878946331a3c2c6e524251e0602591fa84cf019c133477d80de32ca3b8c06f19551dbe0378ca48edb01bc650476b80de32723b3c06f19251d860378c8e8e8f01bc645474380de321a3a0c06f18e51c9e0378c7e8d3f01bc65743c3854e0f0a33dc07d01da066c0bc46698b2a4f1a2c1c5b9005d1156329872288a721f43df444f81a24a9a0dec64f0d6506ee0de8721037511360e9805f06824e221e1c315048509360f18588817f02d49c380b50e1e02fc1e741338fda203a05fc70f016a1b2c36b80bf06ce07ac1e840bf867202d4944807f0e2a1c4c385870f24d60f4498981ef017e04cc9c993a104660704153824d02c233b44864133817e02d438783d103de4a24935931308aa01fc1d887150e264e4c9d08233089a0704153801f049a04cc0b0933519da) (ReplayFast.packedGroup 6 0x47496252cd808e4b3263dc1e918f54fa62f5874aa7cf061c2a153e58bd618344594f3f8c2a3cfa9f1c029003a0922912c3a1074a48920dbc0dd036d096610b8264800f001c12c53e18db618229efc5ad0ca217629eec0d10e954f6e36e8366a7b31d4c036538f80964e3a9ebc30507460e8221ac3eb08694f5625b86490d1d1d2e003874aa7a708441358254a4bb12e40f78584a103015409750678802392a7bdcf7b21013cd679a925d20cd4f462a884f6a79b03942d053cb97762f043328bc6977719b43338bbaa78f1bf42d58602948b0ac490e4915948a2e6c0848914935b2ee431189ac912f00cc44b4539820214e29e1c06301b648229e0c5950989321e06d8c86a77f0ac42e993bd8432091a9ddc4d30a814ede0f48dcca76b03342538884a76316dc01753af87da11f422b53ad843e0a7a44bc0c7112d14f6080853d032d4eae1a48d12a753033c0354045808a170420353a7896a14ec2c253a185e6196c17c539f80ca0d7c1ab82210dbe0fec017539da73a2d2428d8b70a73b146428e8b50a7271b3436286d30db24e361108262a3df0b3c06c86a523dd4e260298098a57f01f4030850103aa4afc55852f18bd64bc29c3c55b03894e060d5809a89d31334274535b80764d6a9bfc53b03214df612185dca6f30ce46894a9781922a5a9bbc4e30dbd3cd60d0819b1e694dc60ec936d8a0e04d29b4c54d09314d9e0d080c9010d4d7e37f836a872715646ba41ad8076067c08640bd817a008c0d68393031d4d6e0d08a9ca6b3019c37d8608a6af0aa404453558ad620d43c55353905e1f5c190534f8f1620d42b7534d8da2145a9a4c5eb25f14d1e1909341a516172a581c26d160527560e581fc817f02fc3b643bd93aa0ef299fc80325de485497b800d02694ce62d585d8a66f1b643668512a66b18e431b85ab0bb9182e16993b88c0f182c3668606a667004421c4f319e62418c0cf8f409e6306840cd8f30a663119c32651fb874e0f42750c3ef08ad3a7e0e891fa9d2b08bc9ae4e939d263a84748819d1d3d3a4e7498e95033e3aba749c1a103363a4a665c2310b95001e00b800719954cb632b85d6a65700e403684070f5e1d52992c5a50b854c7e3a9929708614c7666e8086991f0fac647531b84d209b47714daf9b5e37a298bc75705d54c4e17e822f0b4a37a437b927294cb0eb4532531187461c8a986c2b105e54c2e2a78722a61309cc13690e6a60f16ac30447ad8eb2200c3d653038c92192c301474b8e96095a980c2a5053e4bfe18592fd874a0e8297cc21125e30b5412b4369897e0da440e40278042009c016866b09f14bb605d8694a5d71234974c3f308e14a3e0e683d9251d4b9e076819f02f514e629c8196a5c7088413052df87ae0a2c17751e7874e479a96ec52702fd4b660e880ef02754b5e26d92d587f61b7a969c0b707e6015c01752cd81b601e2965c3ad0382324c07981968c8b12dc32283fb08e522466978dde907f215c41f45bf8f9a1f5c3a288910b7e1c22914c30102ea48a2964c08324614b1e2688fd18dfe1b7a35bc5a70b851ad635a86b71fa14b161c28df68937119c24d52a98b564aa295ec81510b136ce2ec85d700b236ca08cc30902320cd2958c40d083a00ba918c1a7246213b233ac01d0ce94ab602980a0a557169c2e28daf9b5e216a58ccb1900d54aa631685d6a54f08b42e552a1a5423c8423e8f1aa54311fc24090348d7f1afc94dc82d09d14a5632b8722a527156c24c4fb58d0a1ab27d3cfb51f4e067478052918b8a4a2e42587d2a50b0bf418d52818df6144a93ec5511ae949ee7d8819d1df549be116926d8b4e171231fc5a70c7d3e7622885289f373e6c77a819d1f3949ae2d3926188a219027e8c4eb06361f5c4174f159fd6068478a45f58bea1b7a7dbc84b0b853cfe1168de8999f12a46674f2f9e7e3cba7bdcfd1033e3dea79fd2611f6e067c79f47e38fc61f62797cf2f20c1499626c85449f5300cc036938b10c13cce0d0819b1e653cbe7d481a11e5d49860cd819d1e0549760cf8f44a4b3087c131524780a6027291bc225044e1b7a90dcb1f08b5484e1fa84d1085618b4213520f80be084439f51fd8bd610da8fdc0ef128947e603f84ab076947d61468e6d224547b616981db25ed430e8f6858d0b2a430a8f6d1a10b2643028e1c0df056a02728d3c1e7073a063a801c0e51ec707840614ee581ca3a360f180c29d0f0ac473ac219053939b67368ee504ee444a736c28b04e20a2476f4e6b8e6e2e0a734ce591cd21cb43988b8a9cd331bc39d8b8e9cb31ccc39587371719392e2d385c89c8311fc23e8f049917322c2184e3f81ba3c2a71ec4a3199210da71cc0331c6b11fc0434e318a4e115a717c7b1098123de02188f68ef3139c3bc806c9c5b0e6c1e74e2b81d603bc77b47798ef20432712c0ff032d251602e89449c4307440bc929b0269386602c802e9c2b16d4707c6fd0dbd382e05d86909c1312c42f184329c071a841774dff83ca03e40a74dfb83964b3409c4df786060eac1984df5873a0a726f8c0df013929962ad8097038925be4b78a6512e2187c5334a658c4618744b4496f94de25bc3108a649bdb15442d14de98b4a17126f2c8530b89378e2d293089bbf15542ce4ddb8aa21c8a6ebc55109e9374626c85409b9b03cc0c74dc98db2175a3edc4d30fb5371626984f49b83))))) (q (q (q (ReplayFast.packedGroup 6 0xff2a73c4b508e9539626d86dea9c749d43ff54e1a45e4fc2a6fc0c9261e32aaa6ec0530385536e95885d6a9b30f4c1d054d7896a11ca6c1c6571b05535632b9450a9a7195c2ef54d1837e070c06e809ca6bf051c9af53f1899a477a707c01f005a109a521c147172d287637085ab1c1d25664ac837706f2256a4acc95907022872520ca4327e22902a60d4cf28b753041b7945aa99f0df41bf837312ed53361be837f13254ffe1be837b13c12ece25a8586972f2ecc9ff8b9717392ece5cc8bb30a362e82a65ca3f070225caa64c3110741531e05d858086230c44189802ea98b08140e280db02cd530e1698b02a983260c1bd8aa0a52b1b8494a52d180ba4b42a5bc559296d52fe26884f4a3cf1b8432e91e6a97b087412154bb82e214b2a5cc3f308ed52de08f84fca96b196c69953f5a7ea2e1a6e2c54b1b8925561188954a9671bf42db86dea963159c2b08c10a95f0e044b154ad89de50bca55c5510b3552a61be837f1349529e1ff84faa94b195c2d5862b0bad528e5a1808314155286a468e4aa5234a44190549f8a96134c02c805509f54df632b937c89df13bca01529b8d6e4a6c42c54938802524aa2ec4cb180d2546118822f12a1516639a87370a362d5a5b5c73716d513bea2c84ef0cb211dc32d802d053d479e38791e689df13bca178ddf28c950de62f873116f1362e2008d8a89df13bc98a524d833e121a277d43709de5164a36847489df13bca159459286e11d423b8bc307f60fcc15885dd28ba1cc441489a3249a2de2a2ec82913ee317c926c401045e524a277d42b28b213bca1b87370e5604240cc844908ea11dc05d802d005600849be809f049604bc9268b430106517477d822b13d113be0cc9459089250dc23a847717860fec1f982b10bba13baa4ec37d1335526e25b86aaa93350344a754978fea2012a4ac4cb0e89524e08494611c95524639b8b42a91f0bf437b8744a91b4a2c190548b8dfa0d9aa44c62f0d55521e24392bd0b91521616c94838cc61abaa40c05101414b561fc92d4a8ff18aca288607278e494a4aac22f12a951f60e58944a8bb08c4200945ca8f7146c28f8c0aa6fb00b4010937ca8db02eca3654798106121aa3bc2d90d5d51d6363872298031cac60054738fae0c7aa38c4b7018551be62f872f188d51b61798bc2a6fb0fec1f9937ca8d717742ec8631084d51a6028809aa8cf0424a32c86d281b1cdca06546190b2216c3eb882d28c20c7aa31c22f1349518635e84eca8bf1bac5b0545da0ce4af4243545b86e2268a5b6c73516d95166a26942e90db253c398890e90532d043988be089df1cac39b942b168624445bd84010212169c469886d10aa20a42e1870309dd515e2ec86450d5551561be837f133d514e1bf8990a8a316ac31585d892bf0e044af544f89c206342a0544d8a92166aa25cc470a323062a24c4012441511e387830b1c29511621e804d0889510e28d892a9a671c3c699544181820f4aa1fc86d10aa1adaa1ed43d0e621cac5b3543d96d21cdc620438f8fce0e3aa1dc73d131d500ea1c8731280550e65a98737180950dea1793518aa6166a98ad3150e624d42a17d42f286b1cd4a19c7370e562dcaa17d42f0e6250c639e8c50a85f2e3c3978b70a85750aca16c73727d950ae5388731147950a60108248a84f054428a5425828e1452a11c1ff0185088e111897ca84313b4a0fc82d10b150761fd83f30bad506e26e802ea8331b64366850ca82f079407c8190a82b222c3e7882706361af4275541386f60dbc4c24bbd8cce19cc5de4b978a3a2e5aa08c02f0626503e26e86dea81b1cac488540b81b2241a9fac37b06fa27c2627c6c10e4531262fc8694978712dc3574b8d971a1cc439e8c48971b2dec3978b6a96df1cc439b8b2896932d24398873d17e92d265a4872f16a5190642e886d0c811ce639c873b0e7a313a39cc7390e5e1cb45b74739971a1ce45b94a63a7ea298a5ddcbbb178531ae635872d0e5631a2635cc6b18d950260ee80c296db1cdc5b64c4f989e1cc45b74dfb80ba37eaa03c51f12314d4e9a984eea80b1cf45a994038e562d42a00c72b16f54ffe28f851917494ff61c38168a7f708641244bf397e61cac5fa493b8e5624ea531ca610e56298a9f9d3f30b1a16546ce53f98a3e146452b53f783ba08329fac73d27dd4fce6cd85931cfd4fc628f8a46a7df28f49f6c72b147d0da60698368a597155496551f580d247d261bc059186d31ce0648c72923b073c48e4a7781a629da334c0d30cd14f9e06993c0a57f12bc95f535b81924d6a3d6c0d30f594b7e16792de9c07036470151ed80be47b29f2c0cf03f138f60698e3c997f076465f4c77896231da226c2d30899220e0698882a44b1b6c91241ad81da06b29abc03d26ad4c2613b9308a5bb075496e449b8a9a126a963c6e3258d377e1038ddea3fb12c48fe4979819a25e2710c0ef1c4132ae01d8caaa77f19643594ae3819a2b8a43dc0d710f521e606a887890e70184439486f806621ba9d7c54f27cd4e9e02c93bea6cf12849d7529983d24e9a6bdc1e926fd35b601d936690c307bc1e9467980ba19e242fc0c710c101be037885e9ab701f403f8d6d1ad64acc6ad92991af61b4c36593e4a7d71c34387819500561c2c0c980c108f2079c05a49a98e1e00944d44d5d8ca2357229cc1e90a714e4e2fb9392a58b) (ReplayFast.packedGroup 6 0x1b2673c4750cb2339a980d237260157be12482472bdb0ea4181838506611eb625187ac9c070b447014bd78aba2f5a63fc09718fd566e2a985a2aa7f153ca9f528d8c924a329e1c1ef27854d5e06593568937194c24d4cab819232aaa58c5492b3506162a78184a67f197ca58533b87464cea1dec0cf0779125e02e933e892b125c38e8494a5bf0b3c9b187c925bd221e2f5888725e157ae0e5958c991700e403648698f5a48544348015000a322a74fc07d1d3d57a6025923eabcf20ac42592a6abcb214c2e555e3875a533aaf0c12527a1577e1d48722abbb015c21355db82a6053c1848330abb31a5435555d7a3ca1832100c59b0b46080490555d58296144aae9c14b06cd574625585271d41573eab0956eab9b1b3c3688102ab97036c04e50b98b5e104c2eb4ee19dc244dc1f190b89a5f153c69755c98bbe17642d78426ab8f4a2405a55c5970616a45c455c38db61b341b255c1a5461d52adfc3632b7b050c1e855bb8076073454b55b98c021b7aadbc4cd09d956d60f783d082cb4a1c0b24d2f9a5e15142bd81e9018556ce37e8608a2bf1bf4335915ea96316c411b85d898531a141524b71a9622dc4614557baaf62e3aad8d11504da3b9aad7c6ff2b5b051c28955918b625642ad5c1410205539637f94e4ab534f5c0f094d8ab4f1cac96555a594920dec4db5453a8a628aaad1d51114b556861218a31842e49124cbca3106fe265aacfc3031c29567639b8b38965b2cb428d8b2eab3715c46e855998e1e0e9ca67540f8df6503aac8c6572b21145e0f783a0830b061428b4fd189b23f42a28c6571d0e5142ab6c5ad0bb255b402c85d69f6b195c3158fb4ab2f493c1794979807e25e2ac4c21905454cee182833099f3079c0cb4c07805233e25e8cc0717a230824d4c9a903820714ac480f32676015c05a959587e600baac9c4770b5e0fcc2ee5591803e00b4a35558f826a00341da558d81d604d25ebc4ab17ad562e06f9568ab1300b4014870d032e4a0c0609587a79e02d2ac2c3f908e153b6370945d0dc255bca7652278172489aac1c9ed06f629a2ac0c263248955fe5d98544830306040df81df020555f62838e9eaaf72ca41d98adaa8bb0c0c7e84bed88c6124a4c2c38106ee2612553d51928ba2fb20c1c1830a812a965528aa70a3e2aa2abcc5eb13d9553637e915faac21b7a5e0d54d22bd29d61db8a74936700d4036498d931e0df44ae49879782186c4d94977930a26341d989a492eb261c4ba897695bf2b7c767930921c155de52b93f593a20dec5af4a6ba7ea29aaabad4af145e53361bf8994945b5334516838112c155ce1b3957181fa1b7aab7c6ff281d045e08b802eaadb16b49cc85d8aad70c1c184802eaac30c34ab05569a5da1abaab3c1ed02d955961c3813f02cd558e1b6816ea95315e42cf4adfa9522b7aab0c30f005d557e34a86b0930f0eec1df8986a47348e405a54af86fa52baaaec2532229457e57683bf154142ae8af859521552dc62b18c068233046419a8307005d28ce5b88a32a95309fc1348edaa5974b2ca5489f706f62e3aaadceed225e09cc89155598dfe137418786deaaaf07140e181ff032d55560a18166aaa71554a17554faa9e2d42922c6ff24892946580935d14a14a4e04b9292aaa31b741b14a7b876e0eec53d50afa2c244b41ee90ae9dc30f5c1ec90a695bf44349848ee095232b7c1df8a90aa9f27141bd8a4eaa9b0eec1db8a88aa9707b41b04e6d9cda0a3c14582791db1552607a80f70dbd532e32a870b0e454ebe37393aea847078c2c35413840a508a9ffd545221a09ec77052cba99629c263fc55b18fd34be2a7853e92e725cca0989a484474d741db822296e34ffc5b8837f133128ce5308967070228ca625c9e104a6312a047cd2f0186023c965451789c215020a6c579029a145aaa3c9f306f62e2aaa2c275051a3b6a2bac5750b41287e4ac8a1ea8b719541d6870b299d287ea2d8a1f147a0dd44b854cf8aaa1c8a4acd4cf12b1550e215843eaa834814673845d24194d069a08318aa7f061c2a248978552225aa9ec5550b4554ee0ae843ea9eb53d48ef553995421cc456d55378e6229c2a9ac231045e255a4d7c6210c3a26ba5e8c45117a154ce4458708aa6318bc21e550185fa5402a97c62113412d5626684cb16a954b62008b92aa571004414552997961cc459a552794121cc450d5525979a548e3988b36aa4350bca8fc55526d5547611689f6aa37540c15753af8de21bcc55d522781761622012c3a7285e061c14f9227004a030c22f8573275d546626684cf17d120fe41f91dea47b086491e55178a3a2f929d8c6fb0dbe16d49d843738dda0dca9ced39d16ad304e28d8c12a96752cc01755158d7a14aaa89c80f0f5154465b3837b13b152de1ff94b6a92b5254428550f8cb21272a86c4db1c29542e9bd84bea9c35384428543fa87e18fa2dfc0d90d420b44931437385fa0dcc3a286bf0b7e222418c85c10e115426309862113bd541e429882724da541c27554f5a9ea392a68ad41f20cd121668a84848ea31d444285507820a08a419a4ccb8462332ca82c2ad2a071f0442d550184624aaaa7fc2530be153f625a8580a9f720fc31e54f9805a138aa7bc4ed283e1adaa7ad22f10a153ce20084e929e3507c2e5529b88024a6aa77c0bb0b0d53b626d91e8a9d712e42c054e989b6)) (q (ReplayFast.packedGroup 6 0x258c4e889cb0212147c30e88e1139208044e748c18c1e1b8437288a714ae306446581090c3e24b46128c2711821cbc60848c18e321c5c100d6790401229e30787190dc21c5c28f86230c42302c60b88c911471acc6bc85a2913f1b8cb3d8be883ff227c46081ff0a3e228c44f860f0dc21b9445388c3021225bc4b489150c2625aa461c60f0dc2239430e861311d2245447348a792ba042446f48a38e324dac30786e1114626ac4ee88c32a1107fe460889f0c1e041437086e512e2229c08488eb118a18440ff88d10d821c5c36380bb24161432468c8a70e2e270c35948c5913e1b944b8810911d6229c30789b11187041438c86c50d821c6c36385130a1a180c0a288c49183230c307889f0c2a188430f88c1020a1b0438b86e50d8e235435586b3122a29a44688109128607fc4e184b90a19270e38c871b1d15245638b86ab0d8a4d64222868900ee270a46ac60f0dc21b1436086c711aa184422285130a1a180c03b8145241107fe36086c7028a07fc48a851093871b043638513028a030a460c1050dca23045238bbf1792042448c89c30e2e1aac344941293871c6438d86e5038a4b340b78167134f051c1c348c3913e1b8437288c314ce04244d3893c918b12e446289c3282607124e1c0db0889269e370871926d651ba48ac7190e36531438b81bf03d2482a461c89f0a3e188c38c86e10dc61b944618baf26d62452461c6c70d821434289860f1185231603280c2918707b403287190dc21c5c22281570b46311403b920a913f183c37086c50d821b8c38b86c7113e23145fd88c30c36188c5fb8b9b2cfe2fe2462c60f0d8a1b0437187170d8e1854310861f17fa23145ce967f1805227e30786e10d8a1b0437187170d8e227c4df89c50c3a184c4e189a7138259fe28986030a1a07b425c80c30d6659f60718444acf71b843718be50c4226eab3cc719245558160219604acef1b8c372892b14a604245f156758a0a140c72b567385320a6c12354ff8dee53fa5bec6e3075a2df21b8c22f06e20bf495556718c1a4b8c1a986deacdf494c3c283ccacdb0fe429b8478acd755240175669809e0282b33c65f047a4ce2b32c65f0bb1573eae7802eacc712e47725661897212d464e451783d2145a885c4d92b090d0e1298301068541660e881d520b13aae02d805d00c23aaa882d10b220a129c880510b894612c4885565f8b2607ea672c21719c95936b24827f2c99597626895aeab9715242aa8190a25f011cae542b7856e0bd282fd58707e602d23a8c4cd0b4e10042e184510ea10e2e1df830107153e762678f9c8c2f44bc30b819f20bd57de35493d4aaa319742ef54bd8ab213ea9f4c685193906fe38d8719037d44be0d08616a22706840cd8f2a95cf1b3caa84a9b97062b9c1df8a9aa1d7085c1ac8260a1cf12c49f44fbb8a0a57aa7d9c0c700d53eb60e680d70ee93eae37b82532bed3e967d58fad1f4a44bc13491229f5b3eb4140826f22193eb6873827521c13eae7d5828b050a09e486f4fab9f4a09ac13e91129f4b43ac872827121f53cf62ab84fc9aa73cf46a981a119793cf60cf819b1981315662a8f0698a7314c77e4f2d9e1a3eb40ce8fba98ab3ee40ce8faa98a73e940ce8fb2910f3c1477e8f07096208441f588868c2f3cf40cd8f2c8c23185c62a89e713e618444f649eb93ce25c4118895693cb08ac1168a668c2f314c4f589e50c2e278a4f5c6130c3a27aa629c61b0c42188c6294c5b809652f262ad65d18b6186462a565d8c2a187c6315649806e5922b2dc28d00e1596601b806c8f8f1e943e3565781de04d2b2ad2370539594e25a853b25d130ae0f3839d1855594625a92e8ac9f087c2fd826293a71cac4e9564d8eae0ba2b25c2cf11553fbe0e68feeac9309fc0355647a7d61c9ab22c5050a41590e019806cabfb57f40fe438d86020e32aedc4a709623e0a585c1cb16164b3a3fdc7fb0ed1253602582490486197c2eb493781ae253247cc15b029e576c9f148e391f2238c1298936ac83087c1304c4398862fdc28f8c54ac7f342c219963d8022005c3b95629ac5215142a085db2c770fcca6b563988ce33c2b1bc5730b3558d60849284ac67051c0b6531781a24c5c035424b80b20f24125563189421302b17c25f048558b6ab5802f02260cc2761c3a3066928c61c2830314623b0ab15c12509f137de0958df6ac531b642a0854507f6535ab13c4b508e14d3636e934cab3f1b94acf56258ad605ec9518844ac472f0c343864c90af215c31f53dd80b25652761c3852b011f9e3f3852a94430b349ee497392e628841b8837b1545288651f837514413a9e0ee818e9d373b0c7538e9b195e3aaa058c0d9016158860d88190ac3f016c95b561d81b20bac260880f0f95586e121933b0539586601a80ed0336033c0bd95c100d9585e23e8044ac2b0764281958cac2712bc558561189461414558560f80c612d406180e10b45583625483ef0861582e07681c902f5089e150829d044e1932b04c58f039e4f92b03c0f91af51de601a87789237076448d560587d6139c2024caf9ada32bc33c53bb8a964eea5eec26d17b9580e2588211110d58063248472abff033c0fb95fda65201b2907c4191b053ba676d85eb1dd12f7601b920f17b957ee17d8744abf3141c43455f786020ecc1a155f58dfa56cc36d836aabe70ffc21f55f1a64e) (q (ReplayFast.packedGroup 6 0x1e0c9878c312ab52f9664c86a91962129c21f959d027e31e419c80e90dc218d42f08c9b07d610cc4019215026e141465348c99902567419c82f101d21a5c46480f101e631e463e81d1259e1e2c4078be4ab3b1b941c3959c97cb04445f280d7098e1654653559d943e32425f2c02b003a1b84371847b0856026c64c848318e1232664080d70dc20bc400e802b00461b8c32d869717ca540c3548cb1094e567440d84c108f610ac64c847d0906327c63884b51192026aacecc75054e4c3c655955b856a31c25f2cc751902035c38c859f195221ec2c9881d103e2e143d286e51466073c0fc819b17ca357c07c816897cb1b9437093e3070e0ce409f86791a4e2ff40848be51a86542628d8a60aa07008c36486c7241607b40f48102a9f7341c65a8cf31a1a3424251803d019a11fc04494dda6f613026c9c47f0342364aa66c89f041953163728387143e389aa57c0d32cb2322c6dc54a9928a125c872c01508613b3e76790fb224609b47764ecfa1ca09ec1378ecea1cb43841438eda9dbf3b7c872828f1d953b7e14182851dbd4ffe10185a09cdb39b49ff955aa8df07a42988192976b03fc0c74a75877629d255ccab916020ecc5a94b07960e2af41d98b6092b7256c4a8899a96631cc44cd4a7f94fe2ce439e8bb494ff1cc43978b3082f303bc3b1875f0eca2e140b987a50f1e29fc0bc546781c651660268078a82736cc2125407891614bcb284f35870a35c2275c4cb0a3613aa796cf351e59372620c8dc91bad35fe2a88d7ea80b1144a7d8528a7eb1964a44527b8da21b6c3014fa3a4f63e8a7d8cf3720b6067c7d84f31833e3ce262acf3118a94f8636893e0a7673bec2e08f04a6b3161c2a48544a63b1ac496dd3a10d554af60ce81f890e74bbc21947fd90e61ff496e52738cba175a747d2db01853a2e017818d2991380606f809a9b431e1499d80552ce535e62cd8c258e3a1aaa431c51d10c5306e3958c1a98171ccc5ae4c0388021ada5f2c9631a8657ac6cd4bb3855e540c2e44b9988c2193252fc6e10c71270e3958b6092df25bc4e189fba7ea0df4a6649c38dca295ca578a2e92df1b0437286c72b5a287a4b3c6e30dca259c525475781a60344700444f81a209cc22782cd0eae0bba4b1c9fb285d07fe0758136835b27ec0d6814710c605640ab8c91006a077c0ff8e1b01a601b43a9875d252e203c70d89c31c261a5c251960d098a385c2c68bb31c4506b6431815902ae324401a81ff03be1b8437186e5035a053c9f18db117ca139c70886751c26386c23d84a301a601b43a9875d252e203c9d989c2835b218c0ac8157192206b44b18e1b01a6218c0ac8157192200d4371806d0eb21f7ca02852092c7218c0ac8157192200d40ff89fb020a139c4b78e111c36034c03687530eba4a5c40789c30d2e131424f89629387389c37086330bc2384c251843692c7131426384a5094211ec71189631c2d25be0ac8e111c3605640ab8c9101a616340368e230ea64a5c709960d1c2e270c4b741ad90c605640ab8c91006a07fc71381df13f61b8436086c7041a031407280dd1be6333470d806d0ea61d543ac875d252e49d43ef880f035a384c286960d0946385c21b96070bc2357c3198267033e1a5c6e984c504e6147c47541ad90c605640d685211abe1634a0b8e230a76385cb068e1293f727ec371940294272fec11789c493f727ec431820728cd27ee372942a92cf4fe452948d192ce297c11689fa90c70414468816f0dca218c1c3495592aa284c11589dc922708bc4754863820a23440b3814710c6244c28f873d16bd244e08288d102ce051c4898862934f3a3c4e449138e32168c489448989124af42e54913a8b23042431c10511a2059c0b788c110c61b8ca0248638dc61b944d38be28e9f1d3c43148fd819e01b2468c8fd1182234247ec1050e321c6c273891303fe302c47e87190dca168c5cc86e51805302e6d0843b1b19300e21d8a411c892e6673b8a418b2a28ca47ec1ff0e321b0436388fd09ce2e645208e2702b6352c2d18e772bd6072c2ca8b850f4624dc0cc85132ced29060ff88fd09ce2e6438c86c10dca1b1c520843b1c2239142d1815b0b2a34dc28995eb0396294c5c281090f4624da520c1050e321c6c489d2cd038a168c37186e514820424a03891297331c6436086e30d8e36146d08d8d02b610ec2d18b9891fb1b043638c0317ca302c47e8d84981723046018bfd0b2a302c0ad8e1a98172f9436086c70a252f9637086e30dca26ec5f2822f1495300e6058c031b62056c69395eb0f16208c2908c178b2a370a601c6e50dc2300a605c6e10dca35f4601c04b27f52ff637086e30dca2fc44de822f14992fe6317889e97ef30fcb0642099182231410488c2975f16945cdd2730b85230e38c88c301852e662898b9692272e640848912939f4fcc4e78d9694d34a5c3f949cf8b1e165473949c3896a12344b149ab819a583423f931c92df1c6c38c92990385258e38c86e10e361b8c1f992e9085614eca6e495d83ae563248ac0d3191523a623d867491cf080ca5448e58e56567246ac6e30dca2e745238109123123463718b489197030438b920a9193504c06181e9037d231636086c703c6077c28848c38aee166a460c7190b4522863988c26913f1c6438b88a28403598c35541ff8c1e1c6437087170dca07fc44f88c11142) (ReplayFast.packedGroup 6 0x11ec0c086e10dc60bc434b847f090636fc6dc83f3085636ec02b84a319e613140cf858b27ee355a474c04f025d224e260881b101611620c0c181019e031c6be9375198106060c0813d054e0ad415886e30dca35f46dc8cc510de06640d08cf3098f015c0974181856a0a9c2638181056233122e0c47d2c61060609e82a7007217040c08dc28b8300e437186e500da21bc3aa819903424c3c8408c311a19131e01c8d7d1b2e4dd46608181830230c2226cce9195632e21e4c6e10dc6007c1e44181abe21d8a09ec6e10dca1a5c9f1813d030203c4079844d070e057c19c85c11b8e349c6ab8d7d0f1e1e2c90a880f0eb2370c06786e10dc61654a5788e9098d17060c0844d02be04f44df86e30dc2170433a871903021b94226815f0b4611ec1c3833901e204f4074869711ea59644e087530eba4ae440781371a4634fc2ca84c68b8304f4372844d070e0ce40c0815f01e603c44df85c11aca224c69b49bf81a6033c6cb45c18dca11341c383390302057c078813d01d21c6437086e311ea59643a9875d2572203c2d189c1026e348c52a8d4b050e17044df89e70a3e277252ac6970d5234fc6a784a727cd23d6372844d070e0ce40c080f301e204f46b98d431127224cb2c444d830203cc078813d0dca1b849f1802300521b0436482f10d2e113450f811106720d9c1b282630bc22f7452a81e1041a2fe44c688f494ab06040788be3027923d637086e31a4e355c6e18dbb0f1e128c647878b1b72203c47a8674931b1b94141898d14a92f7601486c10d92060407886e5089a287c1b3826306ca044409e802b003a008c178865b01a6033c0638d970e321b84371900303c208345fc859b19b610a425a8493013511360c080f1027a0bc437286e127c636c401b844d004634745ee8be380d205b25eec49f0d2e0444106858b1426386a226c0c1030203c40798d5f0dca1b849f18db1027a01a40118029089a400c0b6444d9a621b0436483651c1a09846e9826d0422113252ac6e10dca2ee44d8822f148d06060c0813d00d21b9437093e301d2371c01b88a7067204fc0b58d4314aa4b3c90a875900da034c7374a55867202bc05181d7160638dc1a38de6914f1b941c38a1f1c3d060636086c7030205042894181827a0bc434b86e50dc24f8c0118719054e06042c585a30b363b9425a849f114e056452a8cf31a1a00dc5094a55806a258c5098e4f0a0a34fa509c0d3098a1ec403648a780d21b9437093e301d200a40b5813f01f2287c1308d5f1c3636c47098e171ba601f406983ef17b9060603481810dca1b849f186c90d8e229c081813f02b2287c464cdb1097a33fa453d3f7033206ac4378cb5198a12f64e0896283031b9437093e3119227046e18d7d0b2a28ccab28db0827b1b9437093e3003a008c014871905e212f403c81810d5218bc6268263027a347424f8a13114e054c0a0813f02ae03e450f85a31b0a06fc70d8db11c3e33fc2ca89c12ced284e37286e127c603a438c86c10d8e0e1c0b0816302b60ce42d1851313be39bc7298d431d0a379c6cd85eb05aa035c0e588b30e91277e46489c11a4e14146dd49c18dc61b944e089df0a32147452749df93821b94a848bfc93831b844e08bfd0a36311c11789e093831b8437185190a3a284a464c6e112c6259c6798d0d19de16544d3413d8dca1b849f186c10d921b1c09e88a7070e05844ef836a914f1b0436385130dc21b243728367143e36c47088e291c3e34c47098dd307d614142f5960314aa08bc60a418185e212f401186c50d82196c35588c90d12030c30486ab027a2704344802300521c6436086c90e361b1c130889f0a262f8c1b2816102c6540c0c089cd114e39bc6a18d111cfe4fcc2839676914f273c4538be58a0a14046a34be38d821b1c289802904c2008c3728ac3068e400c4f189cf1466229c6988e130a0e388a453c6e317c627244538c1093c71b947378e1f27e628ca4efc1e7020527060e385e101d239dca628d4b06724b3c3c593a51cb6128c21b85051d01232632d82f1097a1aac01180290d821b2413188c9298a04fc1b583671a962b0c0b08e891a2e3a04471c50312c5232601482630dca1b849f188c911c636a42f38dba91c700a413188c90cb60bc400e84bd13821aac03c80230dc21b0436486e3113e10f433a88e306d60d9c5618161139a179c6958de719ee278c4b149cd9a72394c683967512c527063728387143e384c2f38dd291931b9437093e3119236ec014826305e2007425e807900461b0437186c7113e10f46e386751886238c2898d270a0a2732464c023113e00a413182f1003a12f403c86e10dc6196c21e867511c6232472989c11bb9238e3728153027e056c0ab80f914ca287c6af8d851ba6386c70f8cff0336165447148c991921b0437186c70a2627344f18d2b1a86270613789c113be147c4f649e38d56008c28385051cfe379c9058ac303d208441378e37089a35ca4e6cc1d0c422732464c6e10dc6278c621826f1bcd12f6651801d2b3a04fc63c802b00521b8436086c90dc623245f28429097a18bc64d8263194e0d9c282815f12c631d225ec6e30dc22f9433a847b1192567409f8c79067203a4011865b0d2e1aacb318ca9094a0764967878b101e12f42c68ca697cb2324ace813f18f20ce407480230cb60a9c64c8be50d56598c65481d9259e)))) (q (q (ReplayFast.packedGroup 6 0x6b637186e509fe14145cb8c79040e054463a88d50a3628b2020c1ad114e1b940d68a1f070e04f46c281571a62010467f831712c506b6020813d035a058c0ad8cef1b36348c4b185051b1d06b60d68e1f008206b467f813d1b0a258c0ab8d31062f141470941ad808204f437281ad02ae2304677844d1b3506b602087190d821b2438d82f1054e1a5c0b4836706ca13bc0f081ad259a0c5c10681c3073a4a1a18bd2cd042a1c64372859b2c1e4b2ca7d86e5062e1cac52341ad80c6196c0d686ab079318bc92c42159b8e349c6dd8bdd19e506b60f08d1d05e2196c354868911b612dca66826325260f22020c13d0e321b0436486e50d8e05840ae81530b4636146cd8a1f06ce13bc6be8513008104f600d813d0dc61b9434b821506720e1c50f959d035a01240a9812f1a62066445381cb1c36035c49b87a9101e1afc70941ad8dca085419c8a1f070e33fc1538863199a32ac3b287a50342006cace81f30e321b8438d8e1b10d634c445385a3035a232449b84ff038e23e2435ccab0eca1e940d081cb126e229a431c6e5042a0ce450f838719fe07cc38c82c31b62168c25e88a689df012c3d5421583e61c642d184ef10c60854033886b02a62584453835911952586372896700ea1eac4648a1f028e25824b3c6e314862a92465c1f30e32168c43182f10d2e229c71b8e6f13c6050c0e680d71a3a127c46584b9096a394c6268e851cca018472382d700fe11f4483486b83e613bc4318215027a1b8c3728169009204bc15a886a92c31b945198041182d236e354843c90d71c6436086c90e360bc432d9259038221ac10f96410d560d941ce8c2890c707cc431816c89df08540f9801b0e321b8436086e50d8e0e1c1a684ef194e059c6728c850b46328c4e085950a26269c4b344ef82c208543728387069a13bc68881f30d821b1c28988da89df05843728215070e0d340f982a712c20ad4277496182c21b941c3834d12c613fc46dc7190dc6168c5cb807513be1eae37086e5042e0922226c7ab1465085610a844d10c7019400d959d0286347424f81f30dca0a9c34b8ca71182328c06b859514661314648881b02aa4c3c63a8cab097a31c41618c84889b08540f986e502a6056c460844d1a2233fc51985951a1911360f982151182056c372844d14661b943dfc72f25951eae37186e512c6218c28c954e889b387c25e82b11b6108563d582b5027a0a9c34b87bf11b608542268cd31a7232cc683444d81ae1afc40e881b170a4c3c22688f58396141409c48db8d821b2437186e502c201241b3812f143e06646668d311c26386c0e58595000231ca3dfc6c10d92229c277816106cd1eae15a801b0d2e31e464d8c7103960324653850502721e2c4078ca30d7f128c9e044ef99be350c6598d10842b336c6868cb31a7d084e075874880370ad400d418180d205ba087c401099653da020c9c113f6259a00dc181006e04f438c86e505e2006c069806d0ea64ae42778041021e33341418cdf042a084c66085a31481084e1038212842b1b9446d88dd06fa23aa109c9c112dd043e0878cb50e32337c4b189c10b46081c109404189de006c0698181006e01b43ae880f0ea64ae409e82f10d2e0664020810f196a084c6a98cc110f6338c6bd8cd719be12849f342138dca0e1c19c815912c232e43c78cbc821f1b941c383390e3205540af8cdf1972168c5fe8cc0808313bc00d80d3030200dc03687550f5649d4034813d054e33344c682832be6066437186e519a2131c65a8041062e25bc00982150426043c4b884cb0dd6146c35f44ef8036034c0c0803700da1d643df8755261e1d4c9528069027a1b941538fa910de30c423d847f0332295447a8a1f131a0a0c19c84ef17c60c5c1c1873712e113be3728a1f0672196c09e86e3025e008402b8e4309de19243558e490c5e49646ec82d527a5295617882a710de066400d80d3030200dc0368755261e30c47d487532572016c09e87190dc61b941c3833914aa2f8c097815502be015c2d18d8d1c8e34dc5fec9c117f3072c09c4be3854e006c0698fa908fe11ec0c0803700da1d549878c310ea64a9432d86e10dc61b946828d09084a0fcc27786490d56346c3178d0724b233dc136934894ab066423d807b0dc61b940d0819f14aa364c6a98d8d1af6469c1f98d9d1b1213bc25281db0c920ed416b8da494ab05644b08d731a3e258c2828d6892c3469c0ee93f714aa064247ac1990dc21b8c3728e111c2e0fcc277842b0532015c67f819f02de3a9c6af401b830204f437186e505e20a9c4b0801b17c604bc010805719b6031c7d4886f2c861d4c47a91a71b2e06746b748f588f6031c03d805b0dc61b947198d9711ea07340ce84ef1ade19246bd8e7b1ce60b5c25983b48037057c0a88bf900362f8e0cc886f19b5006e37186e5025e006c02b8be297f31b0436486e506ca287cb208d31199a38346e980c70682530a5f1c71903c2030c1068cdb0b36031c7d484b511e925866868181027a0bc4153896097bb14144b149618dc61b9466d886f033206840cf8d971ade469c0ee819127ee295470d831712de0a0c4b889610a3639ba52ac7190d821b24372838702b20dacb1b93c893bb01642154181856206024dfc0c71f5123d673084811c8913bea6b84ee8303370c15a8cc50066031c036875d101e0a9c43781991f52) (q (ReplayFast.packedGroup 6 0x3c3212bc25709890cfe01b828480272a6c77e80e118763c3478283db059a09c419f8f0b2c22200c402921524e204dc00982549537010443ad64f1e2501062ed81571dea21d477f8a551dfa12c40708c3b1e0a2ac440192ef242a20740208a8386725902020c0630272071c0ec8f0f01863c2c25a8041016121d62ed84b1189a3c145588803100a4bbc90a9271103a058c78088751dfa0b542f5833f04ba004c09b48759e023134782887506720cf478181e12cde287a43ac0e10272071c05181d927923c3c25a81f51e123c2c34b85c08c4b018c06145db93c610be2828f0c850b034c03540459e1a0384031842f1e0a0fac43a86251dfe012c77d80451e261a64541828507b7058c7804045a7663bec78283eb0c1e10f425196631e1e140421887ff0f5e585c0228f0908f612dc32283db0bb614545d1442f81c2018c2518061009a189400883ef1e122c5454d84b7159610bc06181c703c607847878f030b1a47bc77f816315a23c043c587071046148a565c4a315952c5602684a31e26178c58a8acb959610da58ac1631e021a642f18625002a200c40292150fea30bc13c828502ae3bf477d8ef524a61414572c339026d18965728f130bc6382434c880502c61fd47808c2f0e0e09e414286251dfa3bec2de9253042e57ba572c4a3153610c4565c50513c52a6e07080630946200c9779215103a2b2c5688eff15362a92568c0e100c6058cb3190031e02030c1ed8f0f1e06077477a8e2b067a246a565c8030fbe12e478785010b1a058c78087070a452a9606c86a5098921d61768f130d4a036443a84b9096e3c3c78485010b8247c4b0648758d4a038403180d9094621d4977881d098a2a6e2c68e8d1e1d21d6b0889e28b231f1477e80d91012206443a92ef0962131412b85658bc2496212bc4b110ce4e5c21b85911e12159412b8f0e9507178c9d98e09292e189a3f6d2531df514ce3f686491e263c3c25982f905e61b7415882b3066a1dcc2998efb1dfa084431d82d50d2e19fc43a932f25f209741358339070e3c023f6c2f905e61b7415882b3066a1dcc2998efd1df64e8436c86cf0fda030425b84b51e263c1c3068f0f0bd60f447818729119227bc573836b04da056c74847ed87f232dc65a8473246611e23b9c299295a14f625a966c8a673c2c17c9259043e30a478984a7255e18ec2f082f305661a5c9d083f9196e32d478387230a6614f4060847108f6122c78283eb086620149778801103a19fc05284c08a7b0be492c92af1e0e018410f8c291e26129c31d85e100ce1b7417982b105660cd434b93a101860f4429e96611e063bdc78782d700fa074c394867f25961fb478087751f5a034c77c81631d21005e02f87750ee604cc00b845a95030ce46898ef694ab3c2c3e2c2d50bd612c406c86a114863a443e282711e02058c7868ef90d7e207441092ef100210cc21b867f07d20fbc2c885010c763c2478784b512ce11ca3e2c6a105aa17ac2588a470f8a21d470187310d05291e2f584b125de4cbc219801725e1290e06c82d504e6439a520c4a31e1528b606c8f0a93c7055c77a49df894e3c2a4d3c003001e2c624c6c20b0b0d25be9dc8ef492cf071c0f981cb03923bd477b80f90a76581c0cb83a7270d213e25a87b58c921a5212bc4a30f6a21d440492ef103210cc05883e9002e0fac23d82571e091ed616886a101b2128c33f863b0f6a10cc977881d098a162c94c8ef703a60744781884f1de91ed60e383e9241a14ec77b81d303a23c0c77a835907a5095e1768f1105a21a84251965129ae14ec29b863b1dee30dc0e981d11df63c0c77a884f1dfa17ac134867f0f6a095a427c3592c81164600882d10d42036425180610eea241c40787ed098a164433f87cb8bc217ac3e1d2591df9164623d83ef1e120fa431d94d70b223c3a176c2d10d42036425180610f861f2c701828d051609d41408e911e023bf477d8163256a3be478181cd05da38241f4801107de1dd48f789071e121fb42c9847b18ee3c3c31d94d685db1f0c3e58e0304ea3bf435080d905a20bb41538805100231dc31d93ac8f971f2c146828b04ea0a047488f011dfa3bec0b192b51df20f7478147cb8d420b4406c85e309461f2c40e8875098a1cbc34147cb8d42178c42787370c511f0e2f182d10d42036425187c50f861f2c9778809101e382421b8c770d0602c426283e907de158c31d847b1e12535c78749619032035c78686bf0d2e07d247cc8f90392073477b93ab1e0523e60ac8ef891b7056c78048cb87220eb414e45f58bf217d230bc6171f4d232654d8b1d07662b42462cacb16f60ecc58a48a7914e2a641df8ae4914f0eec1db8a8090d72a6c1dd83b71505218e5e0957a89df32341ee8c94889b2d4448781091479060e2a78182862f133ca0241ad968e2cec7ce8b44827b3b848574041890611f4784401b803604f40208c81035a057c0ac8c75194e31e44b18505193506b600d80412b3a0ce409e8c810d821b2464881ad06ce322403281df1a3a127c18b86a919620b5422684b51936327c2f583ef0866201493893d305623212226cca3194e1c64372859b195216345194317803601040d68c89194e324465684450e0e09e44d841ad80ce4964020801b194e326c648813d1902196c18b86ab195a11143448707035a34744628ba4862f329c64d862f12de) (ReplayFast.packedGroup 6 0x17fcadc421180560e2407481c701fa138408084dd1dea11e477b8f090d2a178478387fd0b123c3a055d2fd275900660118029038e3bf416a82cd1e263bfc00c80ab053e347434840ab9dfa0b4c78180ab073a00ac011801d0622006416a8f130052071c65b8cb50c8e08447878acb09ba504428581029597305c270858884233bf416a8f130c923c2431d82d31e0602ac1ce8ef7071202cc074852725ba1e5409980ad88b60fbc78340ab9dfa071c16983d11e05006677e82d31e06071c1e882d51e2612dc7848f0707de12e47878f0b059a3bfc1698f03016602b405580e907120e7477b852725ba1e443ca92ef0266116c9b3863b1e0a291477d8211003200dc7488c4d159526d60e789b499b7075c66d8d390ea64a5c95c92cf002a3c1c2b288669a7333040364cdb83ae00240028037259e3bec3c59251274a1784463c8671e0d176e2c981cf1e0e128c46385eb1dfa3c3466d85db0cda21ea463c593039e07cc2ae8f0707d6128c66081c70866200c97787eb103a21ec34c8f111e1a16842808cdb0ad619c439485251a724afc78188c71dee14541ce92668f97071c25a83f11aa63c4c7838f051d221f2c2518cc1191d354e25a8f071e0a071c1f884410d52071c25a83f11d22128c66093d50bc2323a6a7c3dd2c9534e666080610026313477c8f05039e4bd269bc5392ce134ae25a83f09a3f19249764d1b892e10c2671c1c705a20fc477f4cc181a6035c68d41c7838e3c1a43bc06d001210ca0e3cf0b094621dc77a81e51dee01f40e38ce31dfa017c0ef8ef901ae07ac78182d325ee4bbc0f68f0f018226d434b8f0d0a0210dc8fe85e10d263c4a43bcf0d1e16128c6718efd0a0a330477c801303ba07847488ef71e06034c43b4cc19e16071c06b859519821e2c5c2880f0f460f8435f4cc199c63bf447a8cc11a3d349e91b82a49a3f0d047814d1b9df2004c7484cc1838e07ac0f381ef1dea38ac9b68f0e878f03441eb82cf2c9a33041e34ce3843e338a684c78b274a10da683d2170271338e1318f0704c20ce42f081c71e1a050c77a850502721e2c9d28cdf948210da66dc5012c2615bc3f5880299a7141c21b4cd18022159421c4cc187120a9c8f24cbd8672098265cc0d32c3d32c677a85071e1e097c4304ba383d6053a3fac34717463c02321c33900d2128c06987f50ea64a5c95286430f8609ec2f380068feb034cb2d80712cb23bfc13d8efb1dfa085c929834d0fea3bd2321c4a30bc210dc3218b65885e3bd2321ce9101a61784433800900da1d7440793971e120fa42518437191e3c1430781591e1a111477c8ab30a021afc23d8f0f0d32535cb288f130b66190c6cf9412902312d478747f581a6128c19c8347070a098c78185e103ae323c78287f51df659643a992972572219c00a92ce8feb01649b7475b81ae23d435f880f0f1519f61d492408c4f128c01b82850eba203c3ad87f50ea6202494b80d316ca3c4c34c85e31c12131426086271c7a4e5c1f58f09090e12d44088f0f1092158c469867c96cb128c01b82850eba203c06984b91e1e1a8c5b249e380ce0d5c36f83f701fa19ac271445989420fb422c488780263be406b843b1e1a3c1444385db0d7e1a5c35081f51dfd176e1f584a3103a4bbc2b28432808b3c2c6268f0507d60ce452080e300263be40e580630cee3c242198803242a04e496785071c5607d41798f0f03d212d468e404187de10ca009c0131e223c2c0228f068027038478380411e26004c9d18efe8027176c00989e2995b038461d4c9587ba07f249ac00d001e24d2649ca551df931f6350940a98ef072c0e68c479dea0d647814c438d4a3c2a61fc359029e03ecab84c37a52e4ae461b833906b204e477a4c3784ce3c1c617c5e1086d26d625289b4982f07bc32493590b11305631d82a497fb207440c8b852b1d2f8e33b8f06925717842f386930d523c421f8c06301c6030a102d6070a76324c1d3926683033c3c1ed8f0f252e2c740628431030200440048f0100da0d341a493271dfa47b47814181828e2c7494b820506da0602102c1f31c7e08141058f0d0b1a140449587ad156210c43ef83f1246214825eec06901ca558a5d2c1cd059e0ed25d1c28f08662cee61f8070963b3c2c2518f0696330fdc70c4a9b80ce32dc65a964900d63bec0188217007200bc1fb8f04901b036403084a100fe207497b85c115a21a94788467781ae07cc1f78061094201fc03186771dfe2b4458c880d103a4bdc0e381cd039e072c0e48f031e1e3bd477b8a9b0d7e3c3254dc4a10d2e1a847898ac31c1618ec22d8525282e499c92e83a7192519de06b83ef0942018c0718c4d1c822a6c7878677039a072c0e48f031dea3bdc7868ac315663c4c40e92ef2c1a10cc27f85eb1bfe0d6477e4677989a3c1407180d707de128433b843325de207412885c08cef313472080e31e1a035c1f78061094201fc559881b1032202c1da84590cee4e8c7894a9b989a390406b84a10b2612fc40e92ef15352c66977960d16320f6c7874b1989420fbc97784332c1a13fc0318b19039a072c0e48f031dea3bdc6ff83591dfa17ac7898ac3073a493a58ccad100c201fc25080d7076a20641f792ef0866178406b84a11e1a2acc35f8e410d2e1a8421d94591e262c5605d869295a30b3416888751df92b2e21985e71e212a6eb0683db8a02))) (q (ReplayFast.packedGroup 6 0x71c27f85051dea0d640a7442f9dea075c4b7417f8b5a1772052c1cd192901161308f0704c617841f580451e26277c3258c8e808b17842fd8f111e16330425187f4804719541654019839e47e200bcf071482006400b8ef88033006432580131d222cec78380a51dfa008c0bf8f13008a3c3cb318eff0032004c7488a210bc2122cb06884f1e1100660bf8f13014a3bf40228f0f0046005c77c80132cc63a441398efe802f05fc789842f0c96122c00b8ef5003203a4a3e417f808a3c3c325848b1e0e005c77a801901d2071c3238eff1e1605fc77c81cb10d23a441f884b51e1201fc4a2417f82fe011478780230c8e3bfc0528efd00263b9474893c506bb09b41588efa82ff3c1c0528efd0bd6192c24580171dea00641ae81cb02fe3be2323cf07192602962458f07002e3bd40748029014a178421b8803242a2b94130448b9e0e005c5b242518bc2098a022cf0701d2005c77a804512361e2c9d282511dfa076428380190c963344990404584a2011477e4251802e3bd4245834104a23c0a245cf0709163c4c2f580171dea0764283801901d2192c49a932084a30944540448b802e3bd40ec8f070a0e0064074864b128a10be1288ef7005600a421744398c920a92217c07f1e1212dc32482a5031a11e21aecd0b2c7a10e212dc4af2af9094612d8efd002e3bd40e8807d1e0e0064074864b1e16128cabe87491e1e0ce4128425d838e0f4a12dc02904c6192c12d8f110bf62a0c7838f130962005c77a807d03a203a400c874884b73c1c520801702e2183c12d864b0bfe3bd40e8807d1e0e017400c80e9005600740118029038e32dc65a8949242a011448d92d91e1e13fc25c858909c25534130425bab9a49ec30186d9020509461a088611e05084613d89a7100d01160148cbc802f3c1c00b8f1304a2008c0e38045018603141088efd01f23bdc00c85eb0962096c77c81c92c7d096e062817f8026439c748401781fa03ec65b8cb504b62a1c0e3801702fe3c0a12dc2510046071c02280c3018a005c78182111dfa03f407c801900561a5434885e10d2e3c1c12e8f090ee611cc23d88611e160ce425184c11152096a12ec2510046071c02280c3018a084477e80f91dee0064254963f03923be4009874b1d2109467838023038e011406180171e06084477e82511e26295477f83f11d2209dc78083491261094607d80fd008a32dc65a82111dfa21dc78885f5002e3c0c0e3869307a61aa41a48eff04e23c020bfc35d07a50116325804482671cb42b64045893e084477e80f91dee006402281d503923c3c77c84b900263c4c7838e910bd61d2c13b88f91e01011624f80bb002e3c0c1088efd00be03e477b807d003232dc65a894926c64bdc3ba879310024bbc09980451e26097478385eb085e0fac7828a551dfe05fc31d82510cfd05fe074802b00520a9414f8389072205fc29284770cc2122c391442f893e10ca12ec0f91dee01f400c849f04223bf402f89490f261dd409980451e264bdc9778f091e0e17ac02040ad84f601c2022c49f01d200a425c84b71e0e3c3c784852725ba0fbc022401784223bf402f80f91dee01f407d801900520ec40e9825d0c96005c24f84b9096e1dd47838f0f1e1204cc29383ef085e116a00bc25d0c9603e477b81d30762084477e807d01fa03ec00c8029038e32dc65a80ad0bc217d47838f1110ee0adc323863b0c923c3c78484af0a4e005a43bc1c704ea09ec77f83f11d21191e15b86470c921b7c37d935910ed02b612e80f9076203ec01480ad1e12192415b40ad84ba02b4783864b01f23bdc03e801903a6084477e805f01f603f458e877502660fbc34a81c7196e32d431d845b0a4a21dc543c6470dbd21de2858588815b097432580f91dee01f400c81d304223bf402f802b01f603f458e877502660ec40148f0f10ee3c2429382b70c7602b243bc6490ee711e4239854d0a81097612e864b99823c2a217c63b056d097612e8f12867717ac783425d84223bf402f80f91dee01f400c81d313be4bdc977936324e23c1c2f5842f1e020cec543825c885f084477e85eb00be03e477b807d0032074c97b932725de056c43b8e90856f0a9497e829e842304fc217404588b60e2460a40198052006413080451e263c1c1088019016603a40e38cb7196a0ce418782b70bc217fc3458acb2ade03f42708ef50b123c3c48d878b274a334a15bc019014b00a4131404584220064014866305a23bfc0228263193a193c15b4045803200a413082110c960b4477f82d71e06198c7838019016602bc05280e900520ce41ac835b1dea098c2f086030ee601147484773991e4b3c7829215274e1d64b2c8efa885f00a41304211803200a41308f070056008c00e801904223c4c957831105ae3c0c1ce8359020613841c882d11dfe4eb41588335085e3c2423c877325c110be00c82111e260b5c78183591dea0ce405780e9085e04ee6af813a842300640748029042212e425b8f071e1e3c2469c82650672355c77a85071236357e90b960c9aaf00a400c8d3904ca32dc65a80f901fa0d7c1ac93009aa70c3c07c8359015534e61088f07096e3c241f784b91e1e006405980e9005600740118cb7196a178421987ff25464b941c4831125ba2b2c0808ef6982f32fc77a421180520a940118019005600740148cb7196a0c4410882631597) (q (ReplayFast.packedGroup 6 0x3a441428031001200e401b88671e0a3bec40285d3042e1f2412382a705d5065e35084a300223a4451687530eba4a5c4078256815b3bfc17c8197038e4f2477e8f0700223a440568f110d523c4c78582d504ba09b49868efa832f3c1c0cb80ad1e2232dc65a849f040a4f149d182f91e263c2c34b82871dfa4e4c92c96410bfa18bc31582ef1e1212d478785332ce21b7c781834506061ca49658f0085df00447488cc1038e4e5c977881d098a1704260858b1e0a11ec21285591e1a083435f8ef8850f004474882d506ba09760088e911982439a102d3c5274232dc65a82b30e45065e0568f1127463c4c2b2833b1df902b605685e10f8602b42f38f06815b004474880ad00ce3bf413d88a5015a065c37e80670c1e4f8403283671e0e004474886431e15065e056825d00223a440338efd04f601943258f0305a610ba056c0111d22005c0e38cb7196a02b413d8287051e3bf477d8f012792494c10b834f093e0d143258b191e0a323c78340ad815a3c4c0e382051dfa065c0614205840a02b430781c727923c1c93d8f0b00223a4400b8cb7196a0bbc77d9253042e1bf458c8f050fea00e4312d3a50eba0a12102c2050f850bbe0088e910c4e3c2a102c0ad1e26004474882d50c963c1c258874a832f0b540088e91093e192c3a58f06815b004474881c71e16030c66084b71e0e3c249cb93a50eba065c1028ccf006e3bec92880ad1df908160088e9104f60a1c77e92511df5065e78580111d2212dc7848f07272e4e943ae84b91e1e33040568efd0c0201b40088e91002e32dc65a8005007200dc7828efb24a6085c58c833906ae305a056c011015a3a42008c1c700c6081478986250022065c77f82f90d12030a0cbcf0b002218942f08f07040a3c4c03181c70946030c25b87c51e122074009c3ef10e5004631285e11e0e081478981971e22004c77c8063002e32dc65a80e31dfe3c2c25182ef1dfa1804008828105163bec780804b24a6085c1a28c77005e2b2c58c83e907f23c142198f0925de2032008c625040a3c4c1778efd0c0217fc0cb8f1101c63bfc78586a51e0e128c2f080131df2071c65b8cb500223bd43d38aa5103a208497787c9086e21e427f8c3f1e0500461778efd032e3c440718eff1e163c1c25186250bc2018c00b8011154a207497784330fea0fbc7828f09009a087caca40118c4a081478982ef1dfa17fc78580e31dfe031405d85e11e0e065c78880131df2071c65b8cb50b16164c7878011059e3c0cb20925d06a63f442c340118396128c0308629252e0ed400884328c531a9443287350c510bbe783819705de3c42312cf07032e3c4492c8efd0c4a0bbe05d80e310ee3bfc78587a705dd189678381971e22496477e85e7040a3c4c0098ef900c6071c31286771dfe200478580c31e12128c25c83ef1e1e10cc8f8887a8cef3bf40cb8f1100c6071c13a80c307b63c2a312c1971e221a5c17c8c431dfd08160cb8f11040a178c7834205840a3c2a2edc2d125ed081678685db11663c1c0cb8f110d323304258806100263be435f881d101e4bbc219843707de13fc28085051e123c3c77a8205096a338c3ba45db9e0e065c78882ed1dfe038c34c8cc10962198c0098ef9038e181c9e48f0d0d7e20749778433086e0fbc28088111e110bbe16684a30bce2a9440e92ef265e2a2a0cbcf0700263be40cb8ef51e1633041778eff15a23c342c0c4a303961414427801129510bbe2c082ef1e25160678580131df2071c400887485df313478285db0b023c1c78584ff094e33040098ef9032e3bd40e5867707d6346c17785148bb731347828f0b00263be478385db0cee3c3c3e58f088b03313478281971dea3c342c085051e0d16067858f0d00263be42ca84a71982065c77a81cb17421684783867707d6346c177cf09096a338a0cbcf0b0b02004c77c8017038e32dc65a82ef039e07340e48f0f1e063bdc2858f070cee3c2425a89670a7611c40cb839b25ad0bbe0e382ef1dfe038c44388071e1e12d4312488780263be443acbe31e11201e1778eff038e200478982ef1dfe313478280130bb63be2400c4b707e116060098ef9163a3c347838f0b0cee3c2410282ef1dfe313478283eb0b023c3c2808431252e25822c0c1c71e16004c7838ef90cee3c2410282ef1a563bfa102cef9038e073c0e48f0f1dee12d4102853b0b010bbe78388db00263be41f184a300c21e9c5688cc105de004445547a780263be42ca8f0c85df004c77c83e30cee3c2400b82ef1e0a018c0269595041e10ec2518ad1038e1e9c977932f086213fc0a7833910023bf413882548f4f33043d181fc85df004c77c86771e12128c5688cc11e1a16540ad8f0107c6201c0fe8efd0f461e9c1388a470f9258fc1778f130bc21a5c9ea480795a2004c77c8f0d0cee3c241f584a3198220044278ef5100e3bec13e888710e9213e0e585051a35201e00b80630096085c01783f9196e32d49cf96409003004c77c83e306da018c00b8cb7196a263c13e8efb042e012c01783f924a64e7c0b447f5894623323e2c0131df2128c25b84b91e123c3c33b8593154a3c421edcf071dfa0b340308cc1093e1f1478984b709723c24787807f07de1fd497b92ef07b610c23fac1cf1df2004c1ed8e9116765832348c1d903b6311a323c037018a23f40358ef904fe039477f448b802e) (ReplayFast.packedGroup 6 0x164426d85128bb70c0c1c28d6315f21e141e8872111cd16461c285650a6515be2da86028acb0154025816a8a6700bc08995ee8a63176438f8af889170c0c1c29244890b0c0c2d594ed29a910be9278af487b70ea46c343c7841616821aec65b0d650cee033947085df12d474642ed83d253f2175c6cf0dba0d92146c451090a3e72143c06704b9095e386854d04ab1b94aef4251882a3cf2110c3ab1a5908463bd810c83b74f7cb1441c78a3651220d7c1ef0b0d065e11d812d06690606911829e816f1b6c3668362815312940ed83b480cb1234a5c404581e65882018c0d50bb5005e2938bce8023035c57b400f80a65652003c0cf2bf10016003801102ce0014059803100223a440728eff059a0b3c77e8f03002e019413f800f1df5005e002803101ca3bfc1678f03059a3bf405980af1e0e06043a98c3709163c32002cb1d0009003e018821704c61bf405b80111d22005c65b8cb506a60112002c031016e00447488017196e32d400781971dfa0014032834706a60d6c78082831df6085c022c25d008a3c12032c0071dea00c406280111d22098413392531df609fc77f80e51e163be47838cb110d1008e1828ec2800b001c77a800500ca00140c08753252e001c77a81d11dee003c0cb8efd0152084400b81af06a60d6c78381c7043e0e748d38df5255e232c01141c7806238fc05b8017196e32d410b825d1e0a09443fa41af800a001c77a81d11dee344c0074005801e065c77e80a9000e3bd401880c500223a4402d92b7000a00dc3a48efb0672494a054c0071dea00c406280111d22071c03e80a90006003477b806b073a1d4c95c8941259d065e0d7800f000e3bd40e38221032e074477b839d07a1065e0d78197006108860038ef5006203140088e9100fa02a477b937924fd08460038ef50062039477c81cb032f031400881971d2106be00780071dea00c406280bb00223a4402d827310ee09b477f8f111df603947858ef9039606bc1da92f70ea64bbc1088009000a1d2412988c6835f001c77a803101ca3be40e5807d150206ba108c031018a00440368e90801f001c77a8031018a0044748805b1e06075c0078eff04ae3bf41a0860b04f62c0c78882111df5003e11080111d22003c13f827305d63bec10b8efc801f00c406280111d22001c77a8f0303ae003c3058efc801f08840088e91001e00dc3f6400f800e3bd478181d700223a4402d8031018a4adc1108f03000e3bd4001800f050e3bec10c82eb051a1d4c952825524a63bf212ac34104a90bae0088e9104e6098477e428d80620314008806b1d210a1e11080071dea3c0c0088e9104fe095c77e83411139095eb2082219e06088477e82571e15097610b8b1884af004474880071dea0ce466d42218672001c77a8f0303ae00c406280111d22016c3058b0304f609cc77d8f111dfe08460d783b50e921d4c002806c835f00c40038ef5018a0044748800d259e4e9c90a8f050eb2322a05ec5930add001e00382111df9001e78381af252e02f4785800709fe128c8fe960d086e3c4c78485e10bce57dc7884211835e4a5c00384ff24b2178466f8f06835f001c01880111d2206bc77e92590df61d4c06280b7002e32dc65a864719163bec7829253042e0d5c58c41af8ea600c405e80c500223a440c0827b04da3c4477d8c8b274e3c120c0c031018a00440388e90817b3c1c00384ff03021d4c94b960d1e123bfc05e8efd059a00447488031018a09cc8738f131e16128c51085e11a3d06060088e911dfe02f477e82730062031403840bd9e0e001c0a38eff006203140088e91017a1d4cb2487ec817b00c400880bd02b2039a05ed297000e051c27f80bd1e1e06042f08266830312bc94b8436817b001c27f8031002232dc65a85090a1605bc1108e3f04ca128c61740078062031405b80111d22005c0e38cb7196a053c58e8f07000e3bfc05e8efd06b20d341af83571e063c041448a9b0ea61fa40c081af1df6085c58c8f05191e178492841af867200c405d80111d22071c1e38c77131a3be205ec0071dfe3c1c00b81c7029e00c406280bb00223a4413980e7041601c43a985870301001e7838017038e053c58e8339006203140088e91017a3c0c1ac83491dfa3c0413b80710ea64a9400380310176084205ec0311e0e005c0e3814f163a0ce405d80bd1dfa06bc108c5eb12563c4a0d7c031018a004474882d316063bec0728ef9039a323c1088f05274e3c4205ec03100223a4400b81c7029e0d345ee8f00806300c478340ad80720a12032c1cb1df100c678580ad00623bf416680111d2209cc51681c714860f6c2518f130e9617842f38f110186019477a80bd1136065a05ec1d71e06005c0e38cb7196a07440ec81cb1dee3c3c77c8a8501861a9c05e8723035e08162988190832f016c99140319e16019c0568a2d00223a4402d81c700623c4414686a50186127c0cb8f0705da3c4c10f84b9096e09947878f0906721a4403f82051dea0d341ac8f0125be3c0a102c507027658340028624832f3c4478385e100223a440568a2d05da3c4c25b8f09272e4e943ae965a806302b40088e91038e32dc65a8f07094649642f085fb0bfa17dc78982d10d42065c018827f05123bec7808591256a494c1a686830cfe3c0c1a28ef50c761ca436f81d71e1e220c78484b50a6e24fa018ca2d0022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384031887908d6150c2a28ac30db21edc326871f0caa4bec0ae94d09a7315242b985429a6b0aec8974d2f88122f8a696d21715e934a601a93a8951f1b7c19880f71631269e18192410dbe13c454746678cce269a58fccb1163e583268fc5530d66126406f8ce2947b197c3188a3d267e4ac23a5c2e1045a1d2a68dc5010a064092671c4992712124a31ec4cf02ea18f25f7c71f29aa18ac16086b291471c8438f88a295e712dc97445c78c2a171a574c37b1d2929ce0ba8ce2944f338c3f1c7e3196d068e0d1942e92db051c0b48a730052137407a92812b010e3653a8af286df03841ef431b8c5a4ce20d1c3ad0752068c18d8737020a49f4a158731180a04244a7431b944e068c57483b30602346c1d683a917de54dc1b7831b0f9a1f844b6838c97df1cdc0d14ae9874a2ba2513c1a3144e2f06398873715b5235e398873711ad289e39085a30b360e942bc8577144e082c0614a5d97de042452e4a3d947a175a57fc02b004204ba574cb6f034529ce0a381692c66012409741a394e62bfc0d1965d298129ce38a83a503462bfc68f8a730e420eb468d927d020a0a9c18d87cd0fc234b45e0890f15d22d9a5e0c31b0faa1e74395891116d2490c0f985a294e70bec17e82ff258e29ca574cb8f02ea2ba4b2e8bc0966718845994d1f834649f43909337160305442d14aff87524fba0d1c7210346166a51ecd51047e177a4efd33f29b51f9e0ba84cd0fcd068e2ae8d1b075a0ea41d287210b4607cc57f89df12e6068a4efcaff0e42168c0f98d1b075a0ea4153872b13bd1f9e3f3838c93bf47fc4878a3d16ce2d44550817513be34a49a541a392222bbc51f8b690afa05d40d14aff874a15e451387210b46082c2bb80c2944f051c37f80670a260f4436e935e944b347c3958a2502122bfa480ca27120204245804d2da3fe1cac577496d8e6225b23e3caa30e562a82174c0d505d21f1c0fe4d2b9d8e056c7ff47d1a43e131a3ccd195059e452a3cbc4d11bad068e0d187990f2e1f4491795150635347e39588fe9a371c846d5942e9a172f046374ce387660e3266fc6db1289336e36d830f29b5257e1be895e918b15c49a848a7914e2312669c6d10d921b5c36e8d26981f1ccc6074ba381f62e8a668d3b71d4e16820c7c18f0a892af637686e71579333e9d786f915b533269b28b8682472dc46204115822a048c0174af783922bda2f8c6ef0be133060e4961890eb00e443a4cbd895e334a2c0c0d70b011afe06b86be996f0dd47d540b1894e02c265ac64f2c4526a638789a897db09cc5f64cb189523a8222cc47d08b121e60318878993b128c55842578cc2095a443c657110d15be37d856e992b0aec91e4c938096093a0cbc3a9032d2c9e32c8b269917031cb214c7780663eca636c5012c2531a60cd960a900b152c69a41b5836a2012403c1a9100d2b563288ad4988f193c9f44c4383ca499a61fc62f270530de2a884fc985f018caf44c17861e55ca2dfc4a70b7d305632b946a93531c544d44bed85b247d25f1c54d17d92eb6372945c97531c347e8414d8dfe05325cfc28b2a89158e5cf8bad0ac62ea25eed3552b192f3e060820c96cb03746764b3b81ba4e02176c53b05d92c7602a923e95ef032495e4af583a2595a102c14706be278a0d9c1e901e606cc1024ae58a764832568c64924392a6e36793da9517195c344947e94731694309851b1471290632b8a40947328e49104a87a74a1fd2540c123083613e2535c6611a6529562d294fe948f100451c944894871b8c6ed4a418c621aca51ccfb7105528b61ff94a493bf04240d1496d988205d44a7466d94d651544b683811471199e3338c630ce631a2333c6670cda31824d3cc6718de1994636498d870a58b409092408be316a433985f08afb2d4c0848910830734bc23580c30afa060a4b7c5b30b6e0a92349c6930c99080610086b28aaf155c27a450f89a649f42b8850f02a216824b3d0ab22c1258617f831e928b4e341b349418cae176231ec451107e18f249fc175071924d62d2864292570c0ca76417f8ca205fa2b2c14724921594ab095a092370c0444048f9a4822be4090824e91cf128c26047c5807e10143fd80868f871f143e148cd8e5627d20e0c72d13ed061e46681ef03820f440c385a324b921a6251886891b7072c0fc41c1a3f60702466c54f0aaa497224dc2ff2681060632e817f0936086415d8180919717ec13348c7882e5542459c6131b5d063e0c7819503d214fa454d2a12065229606e809e913b04249a9489b8c624f7a443c6310bb1220e071930c90f303847b1487787660efc59c4875ac124ca447e4873926e49dc47b486581da1de2427c4ab1c610a1614284a3263d2086664960c8e9f1004a7b434386861d3ca7f48118606567ca59480d81e60642403c0f303ba0642402c0dd0fdb013c04d47e9845e188494847cb94f62a4a3e4cb7118a11f1676782791dbd1f0e7678edf04ee09ac76b47b78ca64cc2305c22f0c160c823d3c7a70f6e3af413690988f6f09fc1348eba8f4f424c75c827321211dd6014801d048d1d2ea8d85c487f70fec23b46a7a90a0a42348c65923c51a0e12080228cff193c98193e88cef1c2c6e0464b9bca1eda323c3a92ad60cd2321c4010b8518a634293f48c4f0c0c1c281210665189618183851ac5182e94585c68bfb051c245825f0bb6) (ReplayFast.packedGroup 6 0x429428280cb059e3a7c2549641026e434209dc0630096085c07c853300ee17840f98d8f02f2173c0dd8f330c020f0c33d825d03ee149c09d95eb11c23de489a878305c2537a33dc0eb042e494c17982c5067257bc153840d278e32cc1af8f831bca3e2a300c0f903e6012c44183b08b9f012c07c8063042e34d4299c41708120924299802f2ad6476c081425d814e035489f85051a123eea09dc0eb009603e403b817903e6363c2f083dd0a4e41d489f825d1c422b2c1d9813b228d05e60f98d8f232a4134845819b02f23e449b9914b07ba03540fb83c38f462e14541867882f3066c10b80c900760f0c0bc808507ba0a9c179914a8a4f0cec28283dd227d0ec610b8ff1201e3c847fe81c907860f741f19027256a406a07cc0f924a2343c02587ab042e018cb2095ef0b9e2f721a7c4b103bb342409c40f9842e018c025852704924ac407f81010b9e0ec407c87ab00ee0d3cb2081dd24b10cee8138505231507760ee93c717ba0cecae3434f9b3205a436f834f27f9149e2938217009608f4af782608a4f085c0318c93271e1034929898d07464792172c9f312ae0b944d143b181f2085c0f983b1271e380c13043b183e603e402580632c82149c1d887ab042e57bc0b485cf0baa105c66d92b1069e040436f870b0e1a52e405a4527ac820ce40f980f90a4e18041539027226a32cc1618f788a4f590419c81f301f20b642938acb0c02409c8c59195232603ac0e58de48c034ad40b445279bea4f1c92c425da01e452c89f91511f76141467c420596ee54bc5c540f9842e012c031815b01f1004e10b804b00c6004c293825d20a2056c102908d01f303e4958824f04920ea49208260840b012c0ab90d721d6465c0e6815b22fe0f647f287ab042e066c1e18f9501b608140b9879f03ee03549b9914e840b066c07681cd1cf205ec33d852507124964b20896f04090f0e0cd80ed019200ec93c83c3152d0976009804b042e494caf78cab24a6085c13185ff0bc218044418d4d0026149c12e84a300961eac031840d0baa105c9598cdb256255640338bdd13c63e8482490131fe6010406c87ff261e37fc69a8f249bff00ec0cf8e349b1b12e42c44d4d80262b2c655d6411a9a4962565c3f30096018c10b95950f5612dc929846f2ac2363420b8df486bf38a425b93ce84bb012c3d58063236246dc7ee904302ae43ac0ad90cd232245d406b8595039a0f640fe87a10f524c3c407825d01c60bcc16182a719563e1a12ed0cd01ae494c1af83571cba085c8a18d53237e098c56580fd04b9354e25386a10989149e293964099f312c468445278026012c10b80630672149c7f291cd236214140ff95ef0f16103420b93a52c1a47146a995948a4f496467c80630bc2149c2518e2b0f164e946ff8cbd086e141486d91d301c20bba715cd4d0bfe0ce4009804b0f56085c031878f2bde38ac0ff85051d062f748474e2b9a322f747d745279a9a17fc67c801300961eac10b8063219a46dc7ee80e102c657bc2ea85269c5312dc2388cdb00cd2f7620692b102025532293c417081a397437e81311b12336c958954d23520d9408084a11586421c82c91bb0a06149c2c68bdc99f3004c02587ab00c6072c67c964106724acc92c85e11a9a17fc71486790f162e149d287a31c5646dc49b819903423e1c15d933c9c5717842518dff197a10dc1f986490a0a553429e91d29c533f9c7ee84a31c3323d470bc5051a11380e1c281689bff128c70b4d4d802637fa67cd6412362473428280131fca3eec3c593a52c1a47140258063026f085caca83f32bde105c6a94013842e012cb208cf9061e004c73c8da304c5004e67c80f301d200ac09b80130396590419c82170096018c9678b850f4635348db90870b2a24dc57b81991f0e4cf406d87ed10fe105c1244d4d81d2072c19c92cf0f164e94187804b042e128c92c85e1086e14147418da299f3004cb208339026e085c03193dd1a9a1c3c3868e791cba02d467c84a304c6178470c4d4d80c6085c02587ab1a9a380a70cce171006485447a878f211d385e21b80410a0a471a6b4c3e316153536b2086fd24b1004eb20813702a6385c0e683b100961eac10b80631a9a41448218d690946035c92881610bc21bf4ae190212a920f649ee81fd2092004c3d14e1780961eac10b806302a63534816826306b60d4c58c8da381ee044c50e8248826f494c0ae90db219a054c800850521ae128c02587ab042e018c13183391b46178437e84371006485409b80e91c072c649588325049137fe9e38df5842e012caf74de58a0a04ea6edc1a1251d3766920871f0bad37062d181e30b3536e627892069b5f54ec2d14da5a102131c2ee4d97892233b26c9c20b01cd34a663495c11a51363e6c781d10396075c8304d8f9b1e07240e98ff69b1f3fbc7f5406780ce00bc131826109c228726c6c4b704c64ba42708aca9b1312dcb004d53ac82496437e956126064abc23b8d53031a361e270810299bb3374618489580fa22526b9c50315e9226625080d7003222626b7c1e707362ed22e3c5a5045e171a2b0c5610abe2e9a2dcc5b90b760452467c6e3119d2016a5688049ad341542ca90509acb018c024966a822304440dd4d5f809a10aa6abc1711aae357a6b1c1e10419357e07081e1041a21e469cc46b1a71355e0b88d5698fb129c63e4d578a9e)) (q (ReplayFast.packedGroup 6 0x29e031804b0026494410b826104ba4acc2fb86fd0f020dbc3d580a7202a42a4875815b06ae051c89c913122aa1b7c1ec8abc814f018c025801324a2085c130825d25660a9c05985f70dfa0dbc3d582cf1532029c875815b06ae051c8b190bb0dbe0f8c55ec66b165a2cda053c04b002601e49288063042e098412e85f70dfa1784062836f259a1eac8298f27205e4ad41a9967102d2359451283e907ea412c07c80a7192e40e254cd05721d6466a54bc5890cd62a4e2d08b9695174a0c4949670950707642838d071979004e009925894df072c0eb90b68027004c3178e6894bb01f49684a258dbe0fe46b24a198a6e12d4ac249a992f626042c091a309063e624c0d19d09063e224bdd0c509063d224b7d1a308fa47224a6c64d255d24a68f0833d10192406253805d00fa07440778c7d0e92035c85148999a1204d23eec59311310e0e06a83e313aa0a2c3d187dd0705005e8a0913d22a645248a5907708fa005a470c7f50ffe4bbc987881d186217047c64435a36610d48cf45f3906e17ca454c6ff0a264cdc36a86dd0e0d21e68d686a1228106ee281858d03751ff65af8b8f0ace2d9a3ccc2e105ce28623c3c6eb15791e0e250847f097e4dec044475b87d6173a383d4e52b9d1a8e7b490a719663f3a09dc13b21511a2e6d38e5f0b0239f212dc07d04b5180630085070a064632300d18f0a0a46621bbc60106ee2d7c1bc899486ef0ddc1ba89d08cf71ccc4d0460192f62aec1c08a928083010469545cf80c212c497945918dfa1642009c013087913e608a84f88b230c0c1c283648a67133c5a3449f833235ea206d03d202e41147fd9025201a035c1ec81cd1aa6544c0fe43c3a01e3fd42ca901086bf04444c6435b86b6033406b8f1686b7029c25f881d103e4bbc3d28433078640c478e8c9720750cf638686df056f138415b42c5a502136ca0d42b789be00ba146c28d159226041c08a98851b0a344f3837516f10a361bc8377133504de02582490b562532088c3f92b3d03e695088a91e3e120c82340a78ec61da4977880f086612fc81f85951ff5019e0e592ce8027496409b80770876085c02580632c821bf412e833d081a4ac4ab0835b04860aec009404187ba40a2009c21700c610ec19e92b101d2012cb20825d0baa103420b835f2ac217fc37e83390bc204dc3d580410026058c0b092b50222040c07c8d8f09ba029c24f8fe28027019c020821700c610ec009833d256203a4025964104ba1754206841706be55842ff86fd0672178409b80770f560d945618515058a359407c81691ec61a2c5229147227e32fc8a640678082012c10b80630876004c03b81372c821bf412e833d081a4ac4ab0835b01d2175420b835f0bfe17841ff87ab25662f74aac8d6500ce03e415b836d05160d940b48ac310f21a2c15283890cda4b2c299870703e227644e88567051914ce8e091ad21161ff48e542b781d2178410b8533056e0a9495a8ac3071245bc8bc917d0ffa41ea24fcfd91fc212a424f45338d0a39a2020d641067a018c03b81370dfa012c20695610082058c1b28f63151639a21ebc8eb06f6243a19dd54714dd07c6ad28b408083012c10b80630876004cb20825d067a17fc3d581110d460102088cbdd0e2626a49f5404180c6012c10b96410876097419e85d5081a105c1af956125621bf419c85e1026e01dc088836502d22b0c6d192c10f0e07c41eb853308fe130440e92ef170a010419d8d3a8a67365469e8e670eb639321ebccbb198633843ad8cd48223085c031843b067a4ac40889641083201dc09b86fd00960974206956106b6090c07483390bc2058495a8d8725fa51946c78f2d18aa3cbc251849f1f360f5c51283b70e5611321ebcf9b07ae240224fce17259d0f5e7cd8a5d02ea3c521e1d141214641cc7b2859515ed0ec628d851f139103e609b80f91f3d0d6e1c292c5131a044c1b2872102d22b0c2cd8d62867b018c025843b0026590412e85ff0dfa0ce42f0813700ee1eac10b824f049257bc1d48325070a4b142c8815d151e0d941f4840907e60fd438693eb272a2b0c3f69281058a1e1c19e833b1a4235146a48d251a7632ec6f78501033a24a219ec78b170a4e943d184331b22395466a8d6b033a24da19dc78f19d604e2162c70d0e16394470e8e711a82398c282870717a1097637e8217278e180c12782490b6a0ea44c641bba86630420bcc4a3094e12848d5413b8b02451209bc2170096018c0a996412bde04fc95840f9842e10ec009810501f2220c09b813b0096018c2998d35076104ee0ab8163209a403c8138179203504de03b843b01f2004c02587ab042e018c87592b524a6098c1ad83530a663504826900f02d2406caf793c707ee019c1458f630e0e2b2c4ec89b70d1627c42289046814f04ec031804b042e03e4299807701d6029c92982f3058a0ce4af793c719b610341af836502c6363c86990c71bca4342053c0770bc203e4009804b00c604dc0b180a71f223e0c7b88f670a0a06ea053c0eb042e01ec0539195235a422c3cc914b22f6075c065833d04b61d248e5849f1d19029e053833b0a0a44fc8b7817985161c1c1eb89a2814f03ac0bc80a7033e41ec83a81bb8e0e0a2c4e8417995ea257483f40a780761e0c3c5930f24ea4e94085831504860a9c04280a7019610dc89f4137a0ca434c86390b71e86) (q (ReplayFast.packedGroup 6 0x4f605980410096004c966821704c2494437e806304ba17dc1278595039a04f481890eb231104f62418b9124022ec209dc0410096004c10b82610f0201e492886fd00c609742fb80bb01720dbc3d5815302c222a47fd8595039e10348208353067a1622059c07b0096004c10b82610f0201e492886fd00c609742fb824f014e0ce4062836f0f56017409880b3219e428c6c890bd094e1a84241803f0982241c480881b03ae418c98790b5010e4ad41a99671033224a40b440b380ba01ec020804b00264b3410b82610f0201e492886fd00c609742fb824f014e0ce4062836f0f56072c2ca8597016626a409d919d0d163f7c01f954902c245dc1f18d6913aa03bc3d0879f21124c3c1da8011010e05e424f91bc8167004c966804b00f2031410b82610672029c3c092510dfa018c12e85f7049e165c02085950396017403d84a7076a1d7c3cf881913aa02cc6a98fcc8167012c009821704c21e0492886fd00c609742fb824f02c202cc1538c3122760f8c8b24041814e012c009807924a2018c10b826104ba17dc062878106de4b34020805d027a07dc44281611f0a45048649171237201ec0e583e310f2129c35192c2910b04f400992cd1f0a07dc09e8041014e012c009807924a2018c10b826104ba17dc37e8339018a0dbc3d5807b110a3ee48678d9101d6129c3a481d703b242d44a690ca910b07dc09e804100ba012c00992cd042e098403c92510dfa018c12e85f7049e029c19c80c50396165c7ef8fd3094e120c01f86a31109165e0e5807b01d632bc3a484a7130107de8d6813d8082012c00992cd042e09843c0807924a21bf4031825d0bee093c0538339018a0dbc3d5813d03ee165c1c290d31f223f8c12182a71965165e025801300f24944031821704c209743d592cd06de1e0406283390dfa17dc053824f008204f40fb8596929b0d4c19e8707244d165e098801306de05a20fbc05d02c2452c73891cf22f6434c7c88d652a9212c41f181cb00f60ed452e8dfb0f3e422c28381f7239606646bd8c7b07f9093e3d582170ba6093c12495ef19ca0ea495989a6827b0104053804b002601e492885e1018a1e041b792cd027a25344b787f525de20747cc8f450b2e354a4b7c94d00264b347be494d842e004c966804b04c20dbc3c08079018a49442f080a7008204f405d80b90f5601ec0dd84a30262017419c8063115243040e58dfb076a1d24283879f01d646847ea81610b0e45ac2c583e313a906ee3fa894d0ffe16f4987824f054e30c209ed155214e3da489e81cb00f61d6a020c0a700c6012c0099251042e098412e8781037604f480880630096494410b826104ba029c02081ba929b120c01f83eb0fea29a42034041827a0184025801300f249442fb821704c21bf4062836f259a1eac0348d451e46415c8268fff00f612c4350804102c2359480e83e3129a0d4c1ec83f7092a03e4595494d8b2240a412181cd054e4b0a020c2172bde05a42e994a5256a010459a413d80c2012c009807924a217dc10b82610dfa031405d80b90f020dbc96687ab00c643ac0a9815b06ae051c09e95ef067a174ca528589129a2a1c54b8a251f2225bc7cc4a979fd225bc7f14a87a1a625bc86e4a2580f601840d08a2523aa466c8c291cf094a4a3a512c061096225bc8bd928f232925be3508b34929b45548538f69229644dc7e7912d094e01ec6ed41bb80964944031821704c209742fb81bb0d470a9c05941bba07e004c3c0836f259a43ac0a9815b027a3f6c7c2918d21920684add40a780261e0405381bb22820b448dc41bb80261e04053804b00f24944031821704c209742fb80b3057a4acc37e80bb01720dbc3d586a3026222a41e192af129a0f6433c956108da16242d081bb05ae0b4489941bba36606ec8de46a38026029c025807924a2018c10b826104ba17dc05982bd25661bf405d80b906de1eac1e1894d07b219e41ab904505ae409233cc33d0dbe1c1c54b43d9842e012c009826124a21bf41b787ab21d64ad41a98a2502d10f0e185834f867a1b7c38381dd8cd62e5c91385a0814f012c9288063042e098412e85f7014e02ce031804b042e1eac009826100f2494437e938f06060cf496280b92566479405986df074647741d040b38096004c03c821704c24e3c1c2929f0606324c92886fd0f56586c9d68a251ab9029e05980630096004c928821704c209742f083390f020dbc95980a7069e0f0c16781dd21ba004c966804b042e098415391cf24a217dc37e85e10f56018c1ec81612a9246148cd83e306a6289458c849512de2caa1ecc3392bde174c1ec8cb30cf23e04543878a87b300147eb8cdd0fe9077605980af067214140ee43c3a15238648aa434f814e494410b8261015e178419c83c30a0a0d3a1e1c2d1014e018c025801300f2494410b826104ba0af495982a70bee1bf419c80bb01721e041b792cd0f560f0c1a99671067a1c1c3518d65144a0fd44a68495073a162400b43c385a20b5c89b40a780261e0405382d705a20f0c1ec90eb226d0f66009878120210f0e05382d105ae018c025801324a2085c130825d057a4acc15380b30bee1bf42f0878106de4b343d583d92012403c1e192b506a659c40b48d65144a0fa41fa894d01f20e741ad43d985a20b5c05780130f020dbc96690eb02a6331c89a909f1f96165401d81a118e5) (ReplayFast.packedGroup 6 0x826080820890f30404a0847ab8202227a3a4c1012cc51a8e08095948d1704044954679820255aa08cc101023119ae080956086230404188461f82025322300c101256117de0808f628bd7040477245d58202400a2e8c1011a39173e0808cfc8b2f040456145918202482a2c7c10110fd160e08091e881870404061402f820200ba2b1c1010cd504de37281368ac307cc0d345578cc2095229cc6e5075619da293cd8b2a65047608e8a6489c705d451341c3875a025c63f81c3089252ea260d54101ba338c2608098836f154c32c93510b46550406e81b719c61306010920c896716ccaeb44b188922c9a00bc01724d912b602981b688433cfc11682e1002f005c42d4395805253e20c0c6e1072a1b3c0c0439582020a6cb1c839524460e5c21084111d15127e1d1867688df0284956805102fd0e561ce9638830304042d6840f072a06021d3c3a726150e56210829b072a0cf221acb9d2a5a2ee2209c1010b05103e2a68454881b19649004347868e59021f1c40f0aad045e0808127022d0f661f5840487871964467412b8256088436e94bc870709a4644436f9f7a3a8c1398fbe86bf020c157435b8cc650121a7c615262509c630a932484c31b749e8425d8a9219da10bc0ef042d093e2518430842f14940bd41f78c0240aa080c8d7020106ee0dd90f083bb09c476641bb8bd643f20bcc65b04a9040608088b8827b09fc76e413b8c0240a209bc3a30d21040639588b481f31b7c1cf965481671b6c36886d70dba4b8c30440a78c2a475a047c0e128b213f203cc6e32a9213c458e406788fe217a003d18722ea12bc8ba90b122fe40840038eec80c7255446840419f463ec40d0819b1e51009e2a4855109c5005e3e082aa8027004c4d789ad176d004e5e489ad0c3e26c2006c2170096004c130807924a21bf42f08339018a02ec05c878106de4b343d58063001a17ec2ff846f004e010418a8303070a4b1419e87070dbe47740339227011e0e8c4c68a8f06be0fa424a8017014e382c14f8697054e02cc07c91ad219245c481f91b50b260e0a07cc5a102022f5c2b18a830ac2413407c835a8203472c47091a0816741548db8a8323a5029e56a9672811f012c03c924f0b21005e00b901080cf018c02582170f56004c3c0807901760034237826124a217fc02083030e0e1bf419e83850bf6054c4f18dd92bdd0106031804b042e1eac009826100f2494400685ff0f0202ec23782490bf604dc02086fd00ce2c5c1858c29011e2cd43998b36811f1cdc39d8bc880cf018c02582170f56004c130807924a200342ff8781017611bc12485fb026e1bf40338243054e009c19c836f259a1044ab0802f1aca5534532810102d24ad497e808f1e5a237c48c86231852245a047d05521b63e5c6598fe68083104c8af402780261e0402580790176003423792510bfe17ec10b82610dfa0dbc3d580630082090c12481370baa019c4548027056e0cf4aa68345061e42e40b484c72bc62e5a013c0630096085c3d5801304c201e492886fd001a17fc3c080bb08de17ec1b78041026e019c45482490baa090c05c8027068a0c2cab0830f02d242e4840808f172d019e1ab8147067a278a020c6fd00c60c0c1a7402783ba1b7a006c2170096004c130807924a21bf42f080c5017602e43c0836f259a1eac031825d0bee029c1278041004e22a4006806100ce128c059813b027a402c7fc8f1b0d4201ec35f89b5103240dc5d2858920460d4c19e413d8fea06ec9778f191e2e20742ca8d5282773c9c0dd90388167128c19c85810a0a2a0c21b92ef103a04ec25f80b312f504ee2c585871e8e06ec86140b39aa612fc85084831e75019e37e85e1067203140338ffd217e3d0c86c8d990a0a0fac03d84b11506173c74f90d514de4194b3883c30a71019e45486fd0bc20ce406280bb017202cc033858723d60f0c09d850511ea1e2c9d2843509624ccc6fd413b8bc2414c790903500f61d6c0e681c9204e34dc7f840678b42019c2808ba081670ce42c5858f0b0e019e82791d11f261414258807b1bf50036031804b042e1eac009826100f20104928825d004e22a405d80b906de003486380670b16163c2c391ae80cf012c0098079001a46cc1b790c71ca21e0489f806324a2085c130825d0082009c81e87ab115217dc19c80c5017602e403384b3095a46bc8d283d9231616241ee853b161603bc842406780c6012c009807924a2085c130825d0082009c006903d06de431c0e592cd1f0601ec02e80a70bee1bf419c80c50f021eac6fd83b50e9229743cf80e901d642140fc89d51fb20664293816106a62a2a006c0630096004c03c9251042e098412e8041004e4b343c080a7067203141b780b31e3a3d047c48f6500ba072c2ca95db1aa6207440c8b85076a003403340b380c6012c0099251042e098412e8041004e1e0437e85f7049e029c1b780b32062120c7fd9045027601ec2ca813d0d4231f445f88bd0cb21aba013c04b0026085c130807924a21bf42fb824f017602e41b787ab00c6054c1ab813f028e0cf40178589004e2a4a09ed00d2276054c241935b1f9904ee059804b0026085c130878124a21bf4031825d0bee093c09d95ef294a17440bc81cd027a1a8480690eb226505e6020804b002601e49288063042e098412e85f70dfa02ec05c836f0f563fec6c883570cf1)))) (q (q (ReplayFast.packedGroup 6 0x150c36e85169193062c2a245b78b6e196c30788c92bb1062646b83a9031123262db89df0c1e5354158835c89bb52b42a14189847a2c74089833482930c4c26e81490312040a435c86b119102ce36480b2835b06b45a64b2b98a6444c798905c937b51ec4de4b1d8db60c1c1848b198c02360a2dbc60f163216dc2168657158516de58c85b68bff17fc3098621133924ae266892a95fb37446418514956f106c205867887672adc5a183b315f90eaea8f9434824f0eac5b18337024e19e208bc3ab022e19e419841eb83de07ac28a4b1993be4874a6a4985930a26941bc8aa296171cdc56ec72b15452b561808640958f12ec6cf4abd822a35d254bc731174d2a4e3958735158d2a0e2089272947b024c24c49ef81fa0d924d3c73711b9234626e8a968237046c72c43b18cbe23421a2c3b1134d046e211811b0c1e0d1437e94d5155a2af230dc3ab299d108e3958a830c3639aa1a9c737294650321a2d4350236195c30783450aa242e41a98423267e261e2b187d1822a4f422eac55109f712e42cd4423a86a183c08d86570d660d141abc551135d0d4e00e8423147a183c85c86e10bae1b6436986cd09f50d1608d9521286a183c56a89ef130e046c32b860f1aee52942d596670fa22a4c6d9842d0236183c9e3868929aa1bf4983800d0dc20bc41a283530baa165c70a87130b3d0d1637e9307016a28741a2835702d527be32b86e113c64efc2a989ef15ba12dcaec93df058219da56ed20524720b1c34849ef93c61b84a5294d50d122fbc208869113de561a56ac11b2a4250d44c386e1294a535402c8ad5005610441fa83f324924ab4a238811016a565c94e4ad5a94a535402c85ab0dfa195c370860f0c122a4c335825f13c64efc68f833d0d0a1a249828ce695971b8438585ad2ab12b0e9e295d8957b183c2224aaf82860d82556c00d260d2aae5fa851d17d52a66a218924952f1bfcaea4a938cae4cb455685d8947b183c2ef85d9084621fa4c3c72b130d289605d8bce93df195c3878713279e0f44216849905862a524cdc5a92809266639b9400888f4ab48978446826f1c3c09b49698e562e0a466c5490e452216307865b0ba21aca402d49d12d117fe5ba861b1335091e0168021048d16d62da85fe8237046c2dbc5b70e5617fa358d3bb096a12ea2ffc9e90c36315a2dbc72b0b6b184c31089ee8977134c2a5818f01e61512217c0b929dd0b1632786850d55046e37e88cd0c1e046c37182c5060604941c295ed1e6a1e3492087750e2a1c8427b84fd050e25ec1b1842f15350fee371870d09a61b7a162c11b119a59741fd82c503de2af40f784ba888702fc94e42c5919a16dc08d82c50c1e2aac37e860f0d62180c21e84450b6610541f8880515250fee2db811b119a597430783fb0b6a1a2454b81ed03c637b4afa84430afe097c2ff85630e1a22122dac60f0d6212ec05c92da8977183c51e8a9687f723341fd82c58d120b12221c0750836110a1fdc5b7119a046c1fd80c1058b0b144cc43fb8dfa183c3588603087a11142d985b5082a0fc42a583fb09752216371860f087a511420588848237289446685b702362a640f78aaf157b1a2454b4999971a1cdc39a862113312a6654c825f144a23342db811b0dfa2abc3448685152e02ac1524aaf919a183c51e88cd0b6e046c512860f152e2aae05c931c9533289454c81ef0c1e23342db897b02362a5a54cc60f119a16dc4bd8a2502362a5c0f695f4952f161c2c480c304162632512c8cd144a50ba549c68909760fec3014a8f8a7e1c6436f44bb8d1212ea512c60f058a1a246bc49bdaa2e2fc24d3c9bb0a3a26f2162c3c727fe030a08dc6fd0c1e051c4d3942525024cdc26e84d9144a56cc92e934504be18940f182c500ea5554221811b098d2a361e580c295171c5c3594a878e562a0e39b89a494eb1cac4d24a6f88a22cf24efc72b0e6e26943108b7a8b6f1cdc4ef45b58b6e16d2532c58703d215122dac6d90b6a045427b4a3d81764c72513d5cb0b3d289636c860293c7196435549df9666263a4d6c60f135926be91685a2935b19649a889a98402566a27dc8df09f525ee3448606919b25ec310861d119906560798194934f183ca1285790aee030c03b8444931b15242d14981a44e0f1a4bdc7332721163e1d483032bda0e142c7832e917f136c45f496f91ca549243bc6fb0cfd156e0928d9e8aaf154c2ab41c38ab6070a1c6c38d151a0e3443b8adc871b0e341d98a7515552556180838e81570c2c0f681e901560daa296c2fd11650e3e22884cf02ea0e3c296483f907e49aa4a6c851109218fa495c17523bd24a60928f34922f245c494847f08fa3db2494d16709063dba48bcf7122f212048b449078ab24daa3a5c0df013d171e2d280830e95040694585c6814f08b479f82e110b61ee40534079820201e2480c10124112386080940891530404454433d82020cf215bc101056d1c1e080870689f3040427c42c582020b122dcc1010b71237e0808b1c822b040408a48d7820228f2451c1011145234608089de919f040466d4565820215920c1c1010305230e080898c8403040410045fd820217f2242c1010909191e080864685df040417748918202224245fc101276120460808810917b0404557400f8202003a45cc101163122d608093dc913f040446148858202553243fc1011aa1) (q (ReplayFast.packedGroup 6 0x15042a3871d29361dca3e4c72d153d115638584548e9f1c34466426184c20cc22bdc4cd0e9d08eeabf8540824f11ac2bd412396e21f24091855f184d045e09382350476045a462c1510a25204e40989f0917f503c45f802e9157078c9a247cd84da2e42259c68509651cce3e687328bcb32e4b0f80c71ee1178e2f185e50bce45da2f1d1190bc64492444ce870d5d07060e089f2827b04f498d8ed304e643a209ed111027a438a13dc27b051e446484d900722424474283886891030324455484d8e562e5213bc289050609dc86f4005806a00cc00247cda7961f3240ac0cf03f9204e4db845113b11f365de8bca8e672eec5e346b98e5626e22f8d3510cb2566c31782008a1f15446d784fc89d34aec2d1418983122c2a260c6b909d906260c49314838748d42748105038506b632c84c0831306b40c494352b364d44101820b0aee030a260c5532b3623142609350890f240435743718ac250ba0c4ce590e6e06b4a1a83710312547c2438b3508461cac40a943d06a62d0c2288b390cae18c435984471f1e4f1423a44878a9215c457e85490ae2167428a942702b24cea1b8ce590e6e06b4a1a83ab109a0624376842306e2143c395940312e628fca1e835328ca2d0c17e9635099a11443e987cd10261d142438a2d2b89143e0d6943503120eac4268797255a52e4395943d06a62d0c4b984510be10dc6395897317b9062639b8e69035a50d4211850f06e21ccc0c488e48e6739a421181ad286a143c1b8872b0dda54844268959280628fca06857d287a0bf4b1a84cd0f9a1f543a2882d2b8a28b4276437186e239a4395873314062056395940316f650345a1943d18061004266845110a221643a7922f102a49349f843718e5628fc5bd8371150d213661a857129591cce10385550b3a500c5bd8b430aba15c43a8943c8a1f50d40d687971cd252ac287865b2ca2154437181a3148652d41e780b48be30e1c7b741ad8e6e06b208ec2070239170e15d84948ac3081cacd452981a601b228ed2cd189a0b2a1e3ca53149614745264115852a0452047c55111de13f421d808e835b3964a1a81ad0a52239432b863103121acc179922d078e26349134529943e06b4a1a83ab08461bb41c385f10a522cb4384888b111e1f3c413884d0b8615845a245c3a80648841ff94a50b8658d451445298e5614a4299c533280517c632b8bd111c9023e2a888ef011e168a2e1c8dd0be2242a2b0c905145d14a63189182835b06b4275c72b130906b60d6899886e7154cacd849326a212d412641ad8a520dcc37684230b4e1ccc0d68b4f16ba2f8c265851b1116222448d8aeb16c506b61d5943506e614a40d6872b0dda108ca0185610b4e214c2e1926d0c860ffc47284eb167a146c4c841ad8e661bb421183a9035a2d3c5ae8be30a362dd20d6c72b0dda108ca0181ad0ac3222c38485338a362d820d6ca030a660ea42d3842310a6220493682fb045206b419a44eb8cb2480499e843e835b04141d4883b104e169c2118a030a66220417d832f02be566c2d0855d035a1d3c275453396aa14ca294c373286a2664092855109fa1cac1ff84230d6e21449178b39024a156c128855109ee1324a55855d287a158453785288ac350f47ce8b4286e7287c2b083ab06e628d44848b4b13f204243ea882d168d0dce2b084232856169c17e92ab045e264c1b9899493f328d448496351695158650f856091df4f440b7816b09ae080c0a7456191ca0eaca1a85510dda108c511856127a213f426483ff18160bf4a1545618aa204142b08909140e2fc42d18bf50faa07cc20a879d034e020c59f4561820a15446048bf510b2216c20a879d0fae4a1447789f91456168c041856094471ccc2a886ed17fa4f4427e84c907fe288c605c9990b4e2e6a511c5510dc60bf451194b514752ff60828bfd1332302635b83ff17e92ff642d87d7250a50aa5fac5511b5d2416b1a890497e34a1451a4bef8cbe09525f1c7090a36302a275c4eb16792f76395942b1332540450548c78c62231a5e8c6311b91288e17e8a22979f19742088be2940b4cd42ef4911839224322f8c2530be2244246bc27311ad280e386854902f126464c8822d140a149c50149919326149c4c8495192a2256c11689f894470c04511461b8e562d0a1e5c6e50c3502ae1e580aa874f1c3c1d3440f8e1a103a5e4c0d91aa52ee63758cce817b129405e4ab381ae2aca5bbc0d716ed21a6067886892f718c44bd4bb78af24ffa5d8c3f51b712a0e2d78a82974f0e646694ba386aa2e8a2fec6fb0bf90d0e37b834290f31c3c43c47e986fe1fa2408c6e510212e9602e8bfc97430754b12418389b2060a5cec0d5174900460e78010817b073c05e4b9185aa439a559c4a315652dde0e7965e95331944ab649238e560d4a28fca990a3e14744914b75911622245b1c5a7099657eca834b598cb6290a358c4bb08e603046e686b0969b0fdc02b842a89e3535473442218dbe0fdc27895dc825704ac55b8220865708a419594a70b9514ce2998b4483870ffc0e14b4796b213ac5a54b35824a49f2211c4231cb10b0e1618df095d70e8c5754b3382ba168a1b9c51b09960dca555c1710349294e28f851b14a5277e0b780f102d925ee20c94d291af0b3498b48c9a46a13ac60445b79556147c6094423823616dc30784232c8225ea2a1c18b1192) (ReplayFast.packedGroup 6 0x221c7344421989a55a4a2c43bfa45a55a21dbc5b10b5e1f9479a43958b36566c274820b05de1262132c26500461e1418283a30e1e1b840c4817f27be1944089815502420a6c35187e51aba0fdc1fa85f50e0214540d9872284cb04b40c4817f082e2392096c12d05461cdc395818913322a1c491942f1686282c132822d166a2d4c2009505254d0a8e39b872b031239a444d8b3884cb183c2da86210c4621dc62e41c18c1e4f7c211412d8546099409681c1077e23343988395149a2de2184c5490a8104b6132812d1cd22c744824265854604b436e894f17c2286c041826518be0edc1848c0508020e561e788631ea24ab487f4309824a2e3c9e8943084cb0a8c09683070db6253c5f08a1b010627dc56d83cf10c62e3c39d8c6f0cae53542ee826518ce4ab41298f5a85470c240e0839505450fee327868529110a8e39587870b6a26144cc94030e6e14cc15141c1825a1b7409281c0861304b41848307031205fc30088e4844356c4876412d825a00a414e412d825a0884b3483fb079e218c2788421077e23347a84421929e2f8450d83b701063d421fdc395025908860968335079e0884278839510c639a4a1783bf07f618bc45143fb884a10d487f43bf876e1cc44d1883d14110ede62f951d14350e560c48e69058b0b14194c62f12dd0a8e2938b42844304b42ad822109e2070426486cf1cd212cc49e8a2f28ca4c54a1e882916de05d441f42218312070436784b31cd107069e8942e825b1b9438081c10e1a0a8c0968221169a0ca41e788dd03121084431893928060ecc20090ff0e6208b450d432985461c040e0812d044239a4194839487671cc44fb439592721b94a1783bf04b90ca627583cf2cd20ecc19489231ed50ca6372832914a5088638081c1054604b437283cf0442062443185bb2b2204844a542218e020704151870d0dca16b40bf86df0442226c1ca832f0e72334469c89f2872b226c32885ad02be1ce466885a11a720e52096c70d0dca04b41fd841309750a8e0e083350ab60a8c73483b7127250bc1dfc8a30c1e1cc44a78c5f17c2286c4fb85c718cd0ede0e083350ab60a8c1e783b3285e1c8448d85368767229c1db83bf0e5610041d945378e42168c753872b0e6e51942998f7a877f229c43583bf14720eda151d42f0382156c1e785370312218c2dd9591054516ee17a868d05ca199c89c4537866a1c7c38687010dca16b436f85370ae7564414e45378b5a51342b983958a6e1a4a0e0c1c10b761c04372863d024217cc3858413072918f609285ba871f18c4a6941c18b761c0437281250c7a06240e08a2f11fe195cac8959304ca1d2c1c78a410c622b0a31ec70b102116ee2dd942e8be7062446e9403154e23fc2f987e28b770cd438a87010dca39a4150863d0b760e5636f8395053916ee15085bb053918f619a93d10db21c846e085a3245a082c65a80c285cb18f417248118ca216b451442b7856e20424a5c87f0679251e57d8451161924fe0ae84449257160c0bf4421941a2f6c4db84211681247e05c94c6923722942d148fb82c6168a42ec8eb136e020c4ab4799990e2cec0b3463d8f322e2c3cc863c90832f64616845118b120f61168b788fcb044c090802e8fb3253493642c396822e1c2288b6680a3014416146f7899a1bda3a6c08308a2521a37bc401173518f61718a088c3321048ef45f38be62b3c54488fb156a2b0430a817529c2300a2f9c5a70dee18642f983010c7a21745c087e5149517ce20085a716362c1458682530c2a09c494d875110a214042f9463d860216a448d885d0fb220f465b8b671256243a30ccafb123e2f6c5a084e317a907060c486f7154e07043f189470b52186455d8a8911f62b5c55a863d158118662d4894b06021d3442e8619127d251e5168c628e9b094c2d4874d10ba199449fc7e5127d07060c481c08df3512c5fd46f78dee2aec37a8ace8def1bdc37c8c1c928705d44ec4933822624ca49ccb79134624e45a84933847224ca3f1c18915a62e1c3f18946927328245508b8116be2bb418086f70b4a525479f4345868a27844e88519138924ce43f8b1891ff27644f888eb13a2260c4c58955136d1f8e5008b208e9724cc48f892d11fe250c47d89472a32114437a8a6e871f24e4170874b15520c0450091d90fc60e3a500cc3909c631823a5cb1b15122c3457d8b2104a61144041910f0e963d7a49cc93912ad27fe31888a2927327fc50b8a0111da138c50849279272249c28c892c94df16a456a4a29945217724a5caed0e762c9249fc94b164a342c56b893f1879294e12e942e93e725cc4f949f98d9e27e2526d52b28050e3e1c78b1a94972c6c4a18c3314e62b3a49ecbd918b22c4c49e8ac9185a255460c438f92863074619838f17b512ee35892d5097528be4878aa116822d7c5768b6712aa2e1a516c73b170118f6332863c94571694321432386460882514c3f726ed0266ac580989447489c2c48597155d27e693495b50a8127ce06182031319265625c8692932710045d7499195de0c0455146438802508432141b38a2e06cca6c49738e4248aa1dfc3bf160d1f2e010802d25aa0cf43858474877f1f2c1df8a7b15c1242e105816c92132e043988c66920b1caca9148ef933250da46ec189286d2336a3287311412020c5a043b795722a441db83bb14f1098609282608ee7))) (q (ReplayFast.packedGroup 6 0x1ae632786870d55194e4ab837b1411192e08489c48be7283c08488ec8b871f6c2f942838b8637b213ec9f50e62268213bc3030d7109ae04980e680c71cf403141dd84d609dc0ee8eca84d709f413582831db117f67df8ea31f863f143a58fbc861f0c3cae944698c9e030c45e8bc3044d0ff6234840b07f9118632980bb08c2338a2eacd150af9170e10094aa89fb114458782ff2855103e4508b5e86e729849fc8a4e84b32f842008c04838f175435741b78b7a06dcad3848b285e176c2fe9250836f192c08d836d038e569c37292c50e561cdca178e6916c219640db940304b223942f8837317060ffc51c42598e561cdc5438a0b045a39a432c942f04b21d3c98a80170fb20b6420741b7826e1964962892904c2156cacd81b709e222221b1c6e728bd0a1e2de8950838f046c14395a7258a0284114872b0e6e500c5a18b61080253c40e342878c9616f41b686e3286a15442e1830312521e3409282610eea4f4427e87150d9e0a1c6e083d106c5170ea1a864b0b7a241c12280a08287280c4c0814288cb11942e142b78e1a0ada25dc4bb02d504a63c3837d070225aa04ac0950251192ea1a85bd0c96569c175c5db0bfa28c203ac14725021b1c1758a9b284a07ac12f85771152030c03a890a8c97396437694352b4e280c1d4842504520db433e8125020a046c2c7864b0def1c2c0888c468ddb50d4ad38e59140616f44c083a9084a0db433e811b0286280c1148125020a192e38286ed0e56192a376c82b1096104e936931482870ea4212867d022604846d0841324b21bb41b0814301860ac465a46ed87a256d49ff46b9a4a20d9a353c5fb296a1882325c8c916a60e044e3462787022592310c6fd2b7e522a30ec0c10d29184e061889f0aee3554a0c86dd0e0d0dc61b882048bff0eac102458581ca2382296c9950c9913ae2758fed03b241f2275c1d103aa407a1a9c6cb189d0d3e3298585268a2e6215fc02d285108162758e69057e1b940c4870b040a0d3c3958737150e2c2ca1785570d220d4c505822d17060ebc2d2825310a2192c148883705b224f4207c66310710ebe5c189a51e7e282a1a9c6850ca6154c4d786ae869f184c0c482050e561cdc472862917050afe72c942f040a0afc19688e4857f08140c483af06a60afca1e940328561cac39b8b0b099a26941a78b8286a7194c38586850d5e006c1598690857f154c329846706a60afc24c43af8312081447286290e5614b21a9c6610a9a119c20786c70d8a14fc67887b703d228f445e432d882a143a193c66327e909662a9865308ce4da49a18ce2840b16f4a17835304b21874310820484b339a40c4870b075e0284114864f04b20ea452187370e562a1c5859403130a10042e58b3910a2216c1fd88370f721a9c5c142598312193c38583af01425204123872b1246261412c8a43064e0cb47ba808fa4fa023a12ccb0b0e562a1c39b8189280627742008f7f16720fec2ff82590c4d1a9e12986a71279189e1298f5c875f1cdc4ac80a104524fb4122818905321bb2050c1c10142266218bc1a3075d04b62b3831681430284096861b07021ae2096d4350e560284096862712524b2a313c7370e5602841b6812d02364b2c57c85db28062d844d283a90802071caf38a0a8afb100427640a181420d4e39b861a81430d4c09687370e562a1c1c284250c4e0ea40508923141608b47a74353825a1bdc08d872b0afa1b8ca1687371cd250bc2a894b514160d4c66583ff05fa23922bec12d02361caca168737280615f420089a5045e4d1a37bc737025a1bdca16811b0e562bbc5c482ff28c64aaa37bc73714ea1cac51f822f0ddb1cac5778e6905fe22cc4a68b8285fb143ca17412d950e04b41bc8b0a825b1cdc30d873715ba2a1c310872b025a0c5411782fd070e43ec45988e50bff39a43178b82825b2a1c310872b15ba1bb40c4870b147e39a4a17864f16720fec5c185a50bfe04b44c883a91406290c5b486f716a517fe372830507461e14011867702be06cc2d042058e6e06242ff820507f6263a4a6c3fb11c914b639b8b0b28562e0c2968a0a9297321c676843e928b08c40418f54927b185452a474b84e61d2a43bc62f10ed24e627f8bb887c713541f1423381ea368a0c0c70b030103e611980f891ff035c4da48dd88762ab2467c70d151d23360e88a5c8e97128c51041f18e9607c2453c30d119d14b6118852c90d7329c702827f1b8d20fe20085ca907b01dc6c9446b88d652b2408c5491b551f8e91393cc8297052c4a24783819a1e0a0e0c3ab03811e1e4ce837f146d1d2e4af9452838339a40e0897b11c91cee26884f8854713c42d141c183820994ad341c18546070435ac72b0e6e14ca151ce690546051c39d88e4838309940e086b48e774cdc44347018afa28fa35ad42b2806171ca06467b8e6e28ec1bf867a8d631b343708693027e21fa349c6d90da6337a328c72b0b6d18f62ee843b0bb117ce5638d9f1b8a0fcc35841298ab200740949556808301047978e9329862caa2e3c1090d6a505438445bb887605bc4ef84c685d30b3c1ee82e88b6b0b549da45378d5e13c6101820b117913a60b7816b03be053a25dd45901c205a2132ce5904ca2c74472426584ca0ea419784bb1cb2226c47244bb870a0622212c38515f10996a908264876f097ca4595bd15cd099613288e5076e) (q (ReplayFast.packedGroup 6 0x1c3429d8a190a5e076c32b92950d560b0456843598a9214ec2c2859e867b195c3558645096e4cb497486e111461d3a19dce870d59087636f821d01fe22d2199c0cf00e10c8e87a8eeb223a45bc8c0826d2af10c6e06e9468861f2efc5e6867317890bae3b4880f0ec61fdc97783eb0fea239c20385e10d2e16f4319428781e20fdc46f422b850e256c51a822b140d06f60de955e83bb077456f428b84320a2c14f82af8dca086433b83a305390a2e1458631277a0164155c04b087d0a2e38e86b32cfa4c3213cd3c5196909de1558d670c7d098e3988aa082030404574425f84622b32120c48323e61fd211dc4a108fa21f211cc39b1c4908ce95c92970a0e12bc8729370840700e40368915019e42720fbcd1b03ed07c64ba8976836715240d985a1100e56a20dbc6e50645059632e91e28297153c11d4143a23212bc8904113824a35fa013c113004e050c36a870f0c4a56d46aa41438286009c08983030dca0db4a868165090a16ac50e95590d1614c46b8862d0296015c0db802e82cb009c08983030dca050ca86836d0c4a122c2c7825f11f21f941d18165066504fe3178608804f044c1b681431cd2009c09f94a50c5607c4387938520be565c21641f182861bf401385ab02260c0c3728e6929aa529402c8239067a0db450e88b91762305c13b933b02cb00340b241b7860608e43c283b682972be438f8a048287044c013814b028609044b789331cd106564f689f10b520a2a0b5c137285d050e089836d004e2be4a17814302960db40898027027e05ac3c28af90e3e24a409095c90ae618da0b5c11306da2be4390871f004e052c09f8395285d052e089836d004e0c0c198942f12de050e4ff8e68827f0ea411e8af8804f009c4774129966227a2089d52106b21bb40898027032a197c370836d027e04a40d1814702960abc0a1879705ca17744b69581047e080c10586d70c25050e318865f0832105c2dd85d316ca0c3a09fc65f0dfa18b4954831b0b564cfc453841d11ba0ec409f89df06ca05ac9448232825306dc0f882f5259639a41ac81290dda044c01381950cbe1b841b6863113fe0d7499f86ab04c61d3c178866304f2050c2d084f10cda16a409641b7804e0654376811306da105c19d8631036d0abe3668692836f0bac39692ca832b06540db414ba67e197c15785df0bae08fc0a542af855e18021acc7bf14650cee32f85df0bae08fc358430fa3ee0b2a17ad5752aed050e0a195a2825304a4ac18b8085d719ec19d414b8dc21b6436985af0dfe19ac0a5802e855f098c15742e58cbe16c411b85dc857312e4a1242af8dfe0c3a13bc9ef0dbd044ead381128287265c1be8626822754840898277028639a2089c2770dc20db415786ff028e1594b2e86931cd2195c4438112855f50bc13b82af1cd21bb432b86e10b4227fc520874f056f2a549e28588855f09dc734922d14821bb2145c9d113ee26dc4ec812d13e109e62cb954b0b2109de01381b793ce299c1bd8b78834f195c361418f8a9a119c0c74195900a0e041bf8a3482871bf4a52862b29aa4c1c02c962e822723442ee8da5097500b637e862b0cfd009e0d385bd285e0bac0d392c5285e0c0c37281b706da050c013867d0752163c08281130242049457c802d04520adc5538e690dee0654113d403262a175441441958aa61a441579305277e1a9c9b04027828650bc0d385bd032a091c01382191185009e01383a32b11009e2de8775048e1bf418186e50e1616cc36f80271cd2127c2594195834e0db40a183030f0a47943104143834e50bc0db836d032a09dc33e8105024a050c734865b14062a9c1138981021e183c98686b2821f0a2c0878828844f196c1d48553026e0d4c9288226828716f40a18e6884ef06540d38277024209e2157c6910b3619643869540851f15243f182f284f316f49de4277834e0db40ca933b06060ae41984227860656fc13b4195a85e069c0db85bd06da2be41d4819504f21c844d7883909f61a520cac1a706da35c457c83a90e421e14962942f036e16f41479259032a27e45808360832b1c840ca829d005a0b9417a82270d0e0aba113c71f044e20e49e2847085eb1c84230859b1446489c179883885cb184431982e505ea3e9483c88eb1286262a157ca230b350a3e6b88af90e420c0c92c8b0106cd0a2e5ff8c6114562f7a13cc61104f1043ea01810f081d09e631982e505ea09e2144c3b3134509e6346827882cb0d640b242798cce455a0d3d42b285e547c0d3860f285e1bb413c92cb036e0db473487310cb626b445187ab13461aac0f8874f0c2a198ca88890907f601d433689fb0b4e04b20d3c6ed04f206dc1eb92cb285e1cc44d1822f0512500c22686e71cd2566c2f881f31212069c6f44289836e1cc44d1822f1cd2196c37185511bda143ca558d3307fe59741008aed0b9627ec31782ff10b61bc448487d71bc62584264810527a109e60db83d7259650bc2de82452a6a194c73486ed0512183c4d6844703e2020c13c8731134509e61458279051e3d347a58e97152a4f1403b93c88513194ca9a83d725961cc44d182892806113415786e783e2100437342afab3617c40f989091e7e069e42c94610f3a0ffc0d3808108190a262de82451bda143c19688a507fe07c42e58083128a216c21d87c11d2e0a2415746ed920a4b2a373d4610b95) (ReplayFast.packedGroup 6 0xfa46e58866815b037c88682d1224a036c76d911d01261234568911703ba02b220bc19d20e110465f68c7687ef016c40e8819264e0044001806c87e3140c88f43eb9db600cc02d807b223a1294062847f0f0612fc1b482a71032077444a80a91cea41c41ce911487bf3f241ebc2e722350e563248ba70a7a17d4976434385be07f2173c199033a41c4079937e84d335ec8384265937e4d5c1538ad121c1098e3d9911482ef322c76d40d190321e7c068859503fa0b9c9f341659a32345c39140bf8b06099202fc05f0cbe1b8490282c702c9017e36995210cbe017c54196650bae105c05f9305259a10b43b0876f0d3e1a94a9440bf817e519c94e40bf8e1a1b4c365870b00de11e425b86ab0c061ccc3be406f816a110c92992b5004e1d9a02fc7130cbe017c2e982bb0939017e387870b255e54849f58d5b0e2a1c3436b86d30d961b5423d865f054e098c20b84110a3a591c3a1874700be05dc1658741017e00f4946806f0ede1df40ea85b482ef1c3c38592af0e8e017c386847b054e019404982b5016a1db43b787610942036413482cd02ee1df42cb876b0ee20fbc42781d5164505de33186a10b7e1abc4eb817713110cbe2e4831b905a130215cc0270641098e37085dd0e221b7a065c0cb2a4a0c6c1ca810f06da0c6c065826f0b3615242aa87210e3a52ac9a886630d662904307862f27fe0e1415c8263286d0ae618294d905720642131c863121216941318adb13ee0d0c59442638b4a098c39889a306862bb2087c31b019609bc2cd85490e421c74a5593510b420f7c1f5810e857319d421f410f8662201c08286b30c5e183c520832f2b52368434a82b9154e043ca1b432f865e29041f8823507ad0fc6197833100aa091caa143eb84de1684182830707ad0f7e18d83958d52111218dc0cb04de166c39085a102ba058c0ab924106624cec9a683cf10c604ec20740cb8b360c6c38e86b301960e521ebc4f10549032e2cd855526a2028413783bb019652ac24586b4872b155410288e51482266218dd3cd26a2166c2aa930d0141032e2cd855526a202841ef859b0aaa4d44050871d0d66183c11485492956239452080cb0e5626e44f489c729e6276a065c59b0aaa4d44050871d0d660eec18d80cb07ad0c6e2cd826f0e421684070816302ba49049ff88bd0311032e2cd855526a2028438e86b30776168418d85490d2e162c0658cd907d609cc7b4839522a50fae2d093510b361554050831b0b161a5c2a480cb19b244a47b08395894a0e52065cee31d3a3bcc76e80cb059a017c03d84a5098a206444a83b51d6e0764a0b8eac87af449c8a582731de10eee2fd9250872b13141c7c81d05574c9c645426f83ee065447241f7832a549209dc1f7027506561ca83bb26a2166c2a4838f15e616842aa8b6505560284390871d29561a5c2c5819514821acc16586750876131c1c68ed5220e440c88480050952284a0cac395077616842cd855526a2082c9ff82ab0142152433186a905e617442788689088a49640b181570a2a0d940ca9187224209bc87c43958b42166c2aa9351071e2d9410593ff055602842a487210e3a52ac33183950d520bcc22285d102c6055c27886890a2a49641b28195230643dc137911e872b028452086b3059619d430784c7071a0e547a98fc721d2217422682e10be50eee9a8859b0a920e3c57985a10aaa2d9410582ab01421c8438e94ab07760fac05086970b160bcc52086b30cea10ec263838d17ae3b441eb910087d716842cd855526a20e3c5b293ff055602842a487210e3a198c16584f10d521744344844524b2058c0ab851506ca06548ba911904de43c21ddc58b0a02148c4189297046658341dd82cb0d5211140b1815706ca40621ddc20b05e629041b2838d162243ca1c7c5a10416166c2aa935105560284390871d0b160e3c21f843d12960d940b186a905960e3487890f921de43dc28083ba85570aac1efd3cd26190aaea55935114820afc4ee821905560922111cbe115f629241118b4087af001450943bb98da200c3ef8522876f14ecb1343b38db21b6c0814187a786061a1d8c7a125461e8c5c280ef15ea05ec27f85250afd0e361c689ea872b29245278a5b29e6299a1c6c38d13ca54d44fe438d93ce279450a437f9b5a32146d4844f0bf902ce05988be86f72a5c597406380c608aa1b0c18b047f18c44b74237a6fa11c432b946c82ff195c0bf823f070e0a9c11b818b02fe174c3188697143e06241bd83df05320ac41c6836086f708dc0c4865705e208821b0d159222a3b9c895803911ad0c8e3189524847f4924a368470846f062c318862b070e287c5548bcd13622cdc5df83bb2ab9088632486ae82ff062ca90862b0cae0704ac9817f25d202ec25b8c3b19da08dc14c8387143e218c1919163222a456c7738f6b044203345c842378cae564c0bf946d25d1062e32b941d031611dc35c84708317062c21641db847e08dc017418b86c23a1c1bd836103b614d419e92990cae5074a27818b0b0652b423585ad07e211146d9437d800a01b21bdc36103b614d419e9299293e0deca27887f241e29fa1bdce8706c10d960138a1e86c3195ca2b41db8cae0d942ec83650cae0d845bf81db096e4eec6d982c1152a0fc422243678a3e249a1b2c657283a1b642d694d70ee50d8632b941d265a016430f8e8683b7))))) (q (q (q (ReplayFast.packedGroup 6 0x401a10ed11d043a426c2ca80c503960a1c3c58b85101e1e8c1f093e6850f087484d84ff00122fe457a83391c5a41c210ec4ff001202ec05c85cf1eb2322c3a992b9043a401c57a9071073649a210ec00902670d54498400389fe002436d86d10dba447405d8dd31baa44540018f590266426c07085eb1db6443416781af03a641c488c8c8b0ea64a5c127960d07d2446c1db821d08f60cfa0d7cedb00b601ec06283b5068504ce88a911f02663b6c071910d07ba0b3c0e680031eb244742ca807b110222bc41e88ac826707340018f5900f613fc004911d018a016c019911f0b2a029447e87530eb24ae41da87a507722bdc9f2813920e20664803839f1905000e88e80c501b6037c06e8edb221a426c1ee81cd223e19a4052800301a102962ca95fc80134474004801989464462004c0a502663d641c7911700a6447c0048edb01ba426c88e859501be443400c80c51ba637540d788fd14261d7434b86a10d4a203c8929123097e2a1423d92130be906be05284ff071e445c0998f5901ba426c0048edb003244746e98dd5006a00dc7e490e1223221a4803850b0a120a1a052d11d2232128c0998f59223e002476d80dd2136037c8868019014a23f4199800301a206bc88a40d180b607345ce80d0814b44740998f59223e037484d859501be443400c80c50eb21e940d780a5222906be05d9227131a06ba1c7c1331eb200c400c4133883a445c09980bb00320f5c84d85eb221a002476d911d191626fc3a9875d054e0aa43f8880f21c2223490e838f2249107609980bb00320f5c84d85eb221a002476d808ba23a322c4df875d054e0aa440790e1111a01649de921d224a174c324808b0823128488d4133817600641eb909b0bd644340048edb0066447423d847f0906446c88b963b0c7604cc89284a705a21a84645875310121a043978a12826704cc88e43df883a446a1ebc0091db600cc88f8019223a165447e87550eb21d7498787a5101e2bdc83883df222e0f5c23d847f08210f5e88e80c5017235b404384bf1f9212841eb43df80123b6c88f803311fa1d744078755261e44742ca80190172120c4bc823b1ada0f7a0fdc2e71f91002688c80db1eb201ec070909b01c6443488f8019223a031421c9117001211ec23f911b07e659441db852520e206740e481fb18d205ec7e480ef088507ee25180610b2a1e543c98173101e25243cf86bf05be07ea004d11d0946038484d80db1eb2447c00c8ab3103a206c977880b261e35b47e48395001210c4223c5050887054c803439581b63d64070909b1ada3f2406280b9010e0e540cc819d0a4a110640690708873038484d80db1eb244742418ab3103a4bbc3fb96112c0a401c0a98fc8867f4434870833f27164d5a20bd0710823594c88d4395818a02e46b6808719620f7a1b4c4ff2c1900c606f910d01b63b6c88e91190946031405d803906d2323c03685e10ea61d7499387f1101e00c434b86a1224a1a3c1c7c63b08b20bb6324911a8063447494b8c9d09fe037484d80df221a128c03080c51ba637542e084c52236162c176907100fa07245ce8031222a0e54892436981b63b6c88c83ff01be443488e84a3224611047368ca10eba203ca1d8aa480334474890801905b7163488f408ba23a031489184110d4a38ba00cd11d2242129488c80191eb2022c84d80e101ca3b6c886803302ee446c23f83eb0f060b6c1b4417781c23b6c01980e502ee447425280c5071e12fc1b4881b03ba4c3c42f82a715a10e3e20e911c84830544803408b82ee01ec030911d094a03140458011103212fc099c47b08fe120c1c7911a811705dc88e84a502663b6c071910d059e4454120881d10364bbc405930f0116446c1f7847f2c1a213c22b850720e21494803839d1885022e88e80c50c9210749ab90e10432487421c82a7073a105c045441d88f6120c1c7cd8907e6445a120d11d018a02ec6e984bf098a2a9423d847f0d2e448c221911a8267073c88e84a5018a02ec155881d108e12fc262847b08fe120c88d911725d214940994177a23a1294062912502ee44340718edb0482446c23f838f097d09068928177221a038c76d80e52136018488e841d04820e3c43d424182ee4434072909b039e038c76d911d094a031405d866f0ce2090488b82ab103a211c25f856d08f61494974441d9db6426c03d911d00220d0e3a98c8a82ef01ec030911d05a21a845e488ff103a426c056d32701c205da00cd11900c2448488e80df01ba443484d80ad223601fc00c912505a21a8447f4019a2360fbc06e909b01be443406d8edb00c2447489084a5018a198c1a19117003211ec0488491097e1f7440d82cf10164454ae88c2b20e10d0e2528039047611f41b4881d10362e7c13f87f71016101c3ec84588033446c06e909b01be443406d911d00320cfc15d952125590cfe76d81dd067e438200cc1cf00c2447425280c50ea61d643ae80190f4a203c1a184c4815b037c886911d094a031405687530eba4a5c407841d097e2f241f4847b1b124492056c0df221a447425280c50176374c05684bf098a2a945e4847b0d2e448c89284438c8a36249ea85f90f95107688e80df221a2f2489284a5018a131434b80db1db6219c2f08b14815b037484d80db1db64474062881d25de0fdc06f910d01b63b6c88e80bb05a2449432480ad08e6) (q (ReplayFast.packedGroup 6 0x6d47ac406997ee322a033c15d2135013e153878280930334a6e8086807b129c25291250e924482018c4830f89002623f84be800701247ac80db1db6016c06f910d0006448401e909b039e44742c98031094a002406280b9009e0a9c15d81dd06660ba43a987590eba44543d2880f047207f443d907105be2252027c0491eb2036c76d805b01be44340019121007a426c0e7911d0b26129400486db0da21b740628dd3044a0a7407c839920e2445403e8d4e8093000c890803d2136073c88e8593094a031402484bf103e1e940fc804f1f9200f484d8031017206640ce8440809344742418049222d013e88e8003224200f484d8593094a031401d81a10116445c024950b010d0126018911d017611ec23f92e9223500f60019121001202ec05c85cf1eb200f47e480490f22013c153813320e20754112829d033e03b4479404f80921d8c05c80bb0b9e3d640708edb006600c488e80c51862019c0449117223611ec9744049817202ec2e780ad1eb100f605c80bb0b9e3d640708edb0066039401880032242002436886dd223a374c6ea80f5100e41c40ea803d0092086c19288df07d2013c7368249048616f42e982a7222e120c61887fb080d013e0048049043602e405d85cf1eb201ec0708edb00660394886911d000644842528c770bca1d5416782d1261e44548928ba707320a7432482a700ce446a024c0b90176173c7ac807b01c23b6c01980e5221a44740019121094a03140ee90e118ee1794154875505a24c3c892806707be022201ec0e5221a02e405d85cf1eb2038476d911d00aa015c0ee90e1222e31dc154938b186100c600180090dba44742928031007a41c42a0871d0e4215340248f59033a067c84d8fc901c20394886804f00aa015c0ee90e10596445c154848312a5013e0048525006200f483880491eb2067c7e480f5033a426c07280e100061b7418493bb033204bc0a8832503ba447c9a683448093000c00486dd0a4a00f49dd854720e200c40cc80dd2136066c7e480f5009e23a41828679060e11b4152403d8062066400480b9062100c688e800322420b6c01e909b01ca03840188f590006448402480af07d644640bb911a8093031488e8003224212940188f59007a426c0708edb01ca443402480090ad613fc05490071746445416781ae809300cc42388450fd64c9c987881f18ee021417184c4807b44740019121094a00240628593039e01a488a8049200e00f4054c00307e24482045c4832a1625e2034c0032242073c88e859300623d6406281f9000644840e7911d0b261294062879f0f52210c407856d10f612fc394869708fe44941768e0a806344740019121094a002406280db01be037476d910d2136016c2c98031009244541ee82cf16ee1e7c05485a1116101260e78ba309fe00f62b588350f5207e2018d11d0006448406e909b0b26031480388db0f3e08cc88c40038012447406280030116426c155803d222e012476d820300721d4c3aa875902e64c3c3d280b120e200c44bc95ff03f23d642c580df123e443429283dd02f6445407780d0806301a47ac803d0062445a058c03d222e022c0248edb04061d4c3f880b10012447405c80ff032235ec10e4069807a445c04580491db6080c3a987f10162426c004911d017206740fd9071223603fc0c8852526cd0126058803d0116426c00480b901b63d64034819d034241c47e480ff18ca06440248dc5025d01a601e9117223a036c7ac80b10012000c045909b055625e43af817300d22e8c6b79227200e085c838406981c602c4045807700d102c60cc803d222e44740588edb15c600c47ac40b1833200f488b80090006022c84d82ab223a031407180db221a3d6424189790eca1da43d2880f016244940c38262807b00f488f4069a21a426c4819114807b01a476d80db1eb20024045909b017200f40cc819d20e20c461cf8bb4807b01a476d80db1eb20024001808b21360aac88e89370f52203c188803d07e6446488d847f15650c4688e808b2136002400182ab126e1e84987859500d23b6c06d8f5901c644340628c73010e0c44186c47f07e6446a155c1cd03964454068cba3200d00f606d8f5900121b4436e8dd31baa00f401d90e11f9203d46174069811601a4068816c83f706840fd40fb8a0a21a2068c069011605bc0048003017203ec0a78303061a0c2c5d191150116426c88e92d3223e446c03f84a101a206642638ac7244d03460e6911d14ee24dc06887a3221a0aac06f8f5881170cfc88b80bb0bd6443405c85cf1eb2038476d8009223a022c23d847f22360fcc1db9071062221bc0cf8fc901ea015c112802e8623002415382a921c2086c02c831105390cfe05d85eb221a02e42e78f5901c23b6c00486d10dba44740628dd31baa120c19f907115c626fc0cf82a705523f2487080f500aa237c49083e90b7a4caa19fc0b90176173c7ac911d0906038476d8133137d0876292821c8267002436d86d10dba374c15380f88007447427f8003222e04cc76d89150ea64a5c64e9118850f201c292853b043b4d9c88d4133a232000c88b80db1eb200fc88e848309fe32743ff880b261e0e52001d11d0032447c001813300121b4436e851301c2426c06d8f59009a13fc004911d06aa44640a98fc9034200ec4d5911b07e60c4492a41338006002476d821d0266) (ReplayFast.packedGroup 6 0x162c0018151282e426c83881531db600e4067806d0eaa1d643d787a507b22bdc23d80e0807b01a400080031baa019c01e8f5924b6011480380f10aae23a2022c067000601a401e8f5924b619840008553223e006488b8505008a0dec88e8493087e03ec838815d01e635ec2d04045a23e1414098803d1eb2006488b80010a2a15c42bc804520e203ec88e4067800601a43f68f59007b447488f8019222e01a4000858b094603d4066808b097e3b6c40e815325de58448034019a23e01a4000858b000600f46cb85530a923d6488c80192236501c579911d224216840a19125019a1404403815120e213ac803825b01de019c44c88190cde131200cc069000600f46cb8f590002152488f858b09520fbc0548edb02a6401c0ae8505213610c40e580c90032200c24b819d242a1e9483888f513aa20341dc81e7222902a62548069000600f46cb8f5919161d7440780d1223900f688e9119223e01a400184a3007a207440c93270152446c0568f5919163b6c0a9815d200e426c28281cb00cd02b624687ec807b446401e80f9223e128c02b80690002162c0588edb01a602b406884bf1eb2446c23d8c8b2bba10ac3ac84450f4a1f7c2e980a10a4614042829121200e0edc0a8907115ee426a07cd11f094601a400183f3223602a440e80d11db651640ae8409213633b407c8ab281a300042c580d3015a03e425f40a9a23e01a4000858b25de4c9cb068505088e401c76d81511916426c0688f58807b446425180690002162c00180a900560fcc1f1911b19da3d64066847f007a12fc76d881d026a4bbc1b440a989ca446403480010006374c6ea8133026a3b6c06980a9103a4c9c07f8c8b2cb23d64870925b0fda0b242e984150d2218e2054c0d3223e128c000858b015a12fc7ac847b015104d62729119223e128c000858b088e0dec290843b082a20c44199123252e2074552960d086e443488d85e310022bcc0ae85748267139488c911f094600042c584ff0a4220c44199297103a583488d81350ae204ca09ad4270b4104ce25a962725d611ec7ac80cd097d00f6645875d101e1d643d28755261e031c03480010b1612fc25284a709424484892911b1af60994838910d15ee00f484d40b196660002056c069223a000c3f680010b16034c044408b80d200042c580f5122a1ec443e408988f6123420884be80d30004a9e8207000100660e588db0a0a019c3cf40119916031c56c4009878e0dca000d11d223e00042ca909b02a2401c88e911f0002165484d80112242022c88b8a7f22321414004843b1db602b43d68525242a2bd4838853b22362c7c034847b0111002688f8a7f223a00042ca893f2135000688e800902a2401c00c911f0002141488c40018012000c88c800103a202c207cc47f1eb102c605890708003447c88e800100ce1d4c07c85291db503e60ae80098116445c88f911d14fe426c004843b02a6446489190070a0a128c0e5806710321afc5528697017b07d48864067a52e4ae421880150269002688e909b01ae0044890808b222e3b6c03380d11eb2322c05e816d0eba07b440782e72236128400440d181ae000c92d87ed08f6123488d84a1097e2074993965905764382033cedb223a426c06b80112242022c88b911f033202f47ac81b120e2072449b87a50eb2596403390e0817b035c0198c8b0eaa1d6498787a5010e38e457b847b082d019e045911714fe11142e98c948023447c88e80110332019c80381531db602f484d807b0a02446205ec067048101eeb0487a50f5a4462033d11d223e019c03d8eda80cf00440cc911d223203e40334011a23a447c008909b02a2401c0bb807ba232034c0ec800104664f62008d11d0116445c53f8011223e401c28181f30b1a15740b6843b223214548918233139220c429188190c4621ea008c1cf223a035c252911f0b1a022c88b800302a63b6c02d80bd10f612fc34b847b19da3d6403d8033191602943a9801105be0be488640bd839e035c40e881f07ee4c9c3d28c8b00e2596440a8f5905ba4384982910c8117447c88e80d12242163425281872136022c80381531db6245443a875d0332203c07a887c8117073c06b84a50b1a140c09980bd0ad61494045907101de35cc48e878b0332203c07a84be811703cc04580f5032212fc0f3881d174a44545c283c50271022e0cc81b101163d62099c0d70fd620d440f87a9097e04cc46d4187a23a034489084a5223e16340a890070a06061c0ec9071100e14942b5815d108e3b6c9938914830f0344890911f223a05448038d73242a1d6448a817782ba3b6a068c177213605740bb909b02a2401c88e8edb122a1d4c95c87f1050e41c457a84ff01a105de1ff8a7f02ee401c0a9843e82ef447488f817701ea061c40e8ab32231061e88e911f25de584488c41778396447488f8199126e1e8498789791eb206c41d890708267066407a40ff9db64c9c64580711eb239b49ba87c281f734b464e40f981ae164c119879f11b503d6001847b090603863f68f5881a315fc2928edb122a1d4c3f89367223612d4a1195670b0d02c60d493f6815b1eb407d921521362bd440390708153322c3ac875d0f4a203c05485010a0a448480381512136165457b8ab320e211fc1db911a81531eb403492150fbe446c29085950b1a426c89083b720e2054457a90068113))) (q (ReplayFast.packedGroup 6 0x47e49119009e445c23e80490109013e88f911d000644842cb91252232003c88d83ef00d2448c21d804e810b11f4b0240698d3201a4704404f80f6013a034d2ef103a1afa027d2cd1eb100ee532857e8063128c9b885070f164e94558400f809e3d640188047010a448488f80011f92000c88c8501001e026c23d848d223a445c64e8a692c09003e0429121223e44642808143006200047e4803b20e203b40278f59033201a488b800f091a44742c6837b174210ec292912315e6178c3038ddf181900c60429121089200c488e408580023f240278f59223e021423d848d223a445c04e8edb122a1d543d7960522310276042804f1eb2123488b911d08f6447c0008fc9223258143f987f7252e2074b088ab301a2401a042c4b500023f2401d907101da013c7ac911f000602c488b8085013e0274897819900423b6c47b886508e21ddc051852512fd02160008fc9096a00ec838804f1eb2000c0428021008e11c476d852519820bbc84d40858162445c25a80011f9200ec83880ed009e3d6488f80030136066447b877702e6031c84d81b9017a11d4292817b014607443bc8084818f00047e4911f007641c407681c910e6447205ec3ad1ba6532a058c04f1eb2000c6e99247280e58ec67680ad875a532a042d00700cb055c76d403b8076448425a81e9010901263fb881d156500ee88e804f1eb2447c22480011f92163402480650356426c0e780d703f21e8c3d48b85101e585480381e50075021600180c28077000c43d803b01850196024804f1eb2112488e8031223e16342ae80011f92321c246848f222e3cf4273859b124901260278f5908924474018911f0b1a12940cc8c8708f6123488b8065097e2074977804880cb44740278f5903321124018933d01b20ad488640319db6034c018404f80023f2402780652135013e0008fc9009e41c40cf8014809f1124042804f224214ec88f9119096a447400a81992c0e48440569006810b446488f80011f92447400a819f20e2055c80380ad016244842c68084816314ec25a9210815b00047e480030b160324042c50509460764119808b10621cac291407b80023f24032c1a10029013e76d80c70063447c88d80011f923b6c01a911d0b1a12940368a130ea64a5c01d8031222e012663691188077446c25b869d224900c688f911d0b1a3b6c25280011f9200d4036875d101e12fc23d92e90a4a3b6c88f911d00023f2401a806d0ea6210c2c684a514264464280872d0ad100560248edb0062005402c80011f9202c4074911d0076004423f911b04321a8a024c031002a00047e480b101d6401c076907103ca02b488e803b00061e2489181572136447c2ca80490d321a94892910d1002446c02782f68093447401880b100023f2407590072232128c88f8157213600ec03d830d00910056056800321c2005415382a905ee443200ad11d019a00047e4803b010a1d8c97780bd2246019405880eb200e005400181572136447c88c859518e6128c21981cd039e178c88a8597224102f60328031000630ea032c0ad00ca21bc76d40b1806202b40008fc9007602c41f980bd1db60044645886f08f61d541539275021a042c272831500ca016412584270ba61112032c2a700060bdc03240bda23a00c488f80b100023f2401d911901aa11ec05e810d0eee1dfc0b9882301c24484280858d0a4103861f980011f920edcb2894d720e2149463492e72136074c6ab9114817b446488f80b1000602f428085052242401c25a81ed018503460ab909a817b447405680b100620fcc06a847b009a1394213843b01a2448c07086a50179038688e91190946447c06684c5103a20cc381852281a3447c001859501a1035688e91190946447c05880cd00023f2401d8003010e1da440784bf156603462c6909b01930bbc89040b1a23a03340008fc90076446c23f80870ec61dec08680011f9200ec88e911f223611fc06680870ed2203c25084bf0a3226ac88c4031a23a445c0008fc9223e25e43b1877b019a139c47b8015006102b688e80cd00023f2401d911f015a445c273897900621d8c00a8210815b447c34b911d019a00047e4803b01024464251804908f611fc88d83f300f6426c0589407076e2864b2894d720e213dc29280c91db602b41be40c987e601346ab8d5f084e18c40c540b1a23a4464251911f0d2e44842c68a13098a3b6c40c823302ae401a03dc4a300023f2401d804908fe446c23d80cd0b2a1afc40f87a503f22bdc0e79071076e4482032cedb21c244340ee8896801f12340018ced00020e4c0018001223a02c488f848d19da06641f99247022e014c27f842b0cbe003c0dc854f280e426c032912100f616b476d939b0c79003e00180010162014c24683f3085633b492380c901a2019428a82970282003a068c65f000213640c2854103b621fc0d5863d02dd0326001848d07e633b4b28818329ad02c62468ced072636da056c0011f92067c076875302e605ec00181d503a6448488a84b50bed02a606a87b2811703ac283934f26e101a663694e311ed019e280911e808b10b43c08940807b24543d8823a8003000488c40398aa22c0200cc03911f9000600c911f00d200042c5803d09ca154427a80f7008a401c282964510624a5c95c82332c1a2bd4890826922350116000803d00323714272911700d2) (q (ReplayFast.packedGroup 6 0x16b414c85510bae487c0c88a950d650096a488be0801f193c19d400ba8a23ed2002c05b000a1964386854d00d209140c0921c800b002c0c0854d0cb2002c38691e729aa01a402d8005001e52b4012400fa9aa14ec03740058a9a196400580050e1a01a426e800f006a53540c48909070e0d944638941002226c402182670001010e13681ba8023232c3548001261226c2007c00b29aa00142a6865903121c3403484dd12120e1c1b2929500b600441008267006a177465684ad001e4da422f869480231534386865900d2137400580050312231c8f38365070e0044020800b0cb2001446394d5006a250421085dc80833afc7598e99033a2462008c00b0312479c02d933d00223aca01ac8612449004602d800b23ce4cf475f8659118e535448c819b1d4a562c92d40058a9a002c8f394d500b60094005807f083e2f3c32c854d00f60c2c38692950dc2231c8f394d500d2016c292845f295a2b94246853d2bb2173421086df17520e4432c833907121a5c23d86950d5e0a7c02180e50052031421784c70b16010401a83511b1e00140fc87a30f421ea499392a3101e05f400880651d6a3a6c25184c280cb00dc1de8a9d1e5500461be8eb0800b3aac19c8041010a0044002905b220a01f40334011806e01940088f38810b3b147648ec11d523abc16b84a71199019613689a711d500d6013800100ca00d48598ebf0f9a42b201ac027067202147528eb3006a3a62042cb03015e0ef203fc00b0cb21534386929529aa01a467a85dd2a1e117ca5686cd0156562c061407b8016535492c406f8a9a0092033c067010e3d5c7a58f3705aa2442033c7630ed22e14407878f09864012032d09520da3d3c7e0803583924d6a012c6590932562c671400b8a9a1964012871b0016119c03380350a7a019402d845f0e1a0a7c91b8c490cb2153435785eb00db168ca1740258e1a0f0c2a6865900d2002c233805b00ce1c8c36480350a2e009422f80c300ca4eb4231942f053e007c014812f0cb21a5c036950f267a037c04c85e10c5e01bc39b838d11aa33ca037c22b06fd01b6214862f077e168a034c6e5262100d638680350a81019e38683970a761c8c37294ac80cb1964005846708c6153403289a9285d01963868773006b52b43639310801719649b4854d00b6196401a83a719c6196401a83a70a9a1c34391839719e2134c1d184e111d2016c99e84df24ca149406f80dd011a00bc10f85a300c6002c1a2906f1f8e425c6948ed2801704f400587a706ce066c1b74063871a1cdc11540358cb200d49b4406198ea321425e8ca6806b1b1ca9f86e30dca33c40c688e900b64cf41ce854d0cb2338c06280df01ba1b942a685a300c636d46798d7d190a36b46e18dc7006a07341ee80a480b719642a6870d074a018402d85430e46006c03282cb0126121a032c05b0cb20aec9b4405b80c20e9432c854d0e1a117c0328723074a1b2400d85170186024c02d406580c2117c1d286590626145c06185d101260b2c2a6870d252a095c9f1406180c2153438683a50cb251d429f40618532095ca56405b874a1964165950f052a22d2027c0272a71011e06080bb2742164417c40458c565294a6a85ab0d9601bc46e804480874f1454a80c2807b13340e14019934a1cac4d14015840a0a32007cee91ddd002e758906904e641aa001ce8714810006005909b223a006400080d300c90006007911b00064464b0693a50eba002c84d801900023f244d9806480070064005909b002a00f400181df041900f688c80150016426c00c800f223612a42c5911d00ca002c84d800f223600047e4803501a600f403691170eba203c25f847b08fe2d947ac4015808e3b6c0cc84ff0016426c88c911f0a0244840278207223200547ac911d00a6010c88b404fa232447c2809121008e3b6c27f800b2136081c005909b0032077c027801901fa00047e480350332002c84d800f223644641f7806100fe00547ac81ab20e2447407680d3008601b488b875307ea1cfc107802e809f0664005909b0afe00540a581ab1eb1011e005909b02ae006688c90070032401c007911b2232011cb06404989721a52023c0011f92200c90a81ff15ea257419c90711a264452021c00b2136078c007911b0952245406987530eba323c3f8880f08b24d9c2e086650a4a53ac89240198a0a447a005d11900f63d64005911d0b26035c0e7800f2236000c1f78043222e447c280824f10064bbc3d2881d003224da021c00f22360fbc005911d0b26035c255847d097e207402192ef049d010e033800b801e446c00584a12239002e0059125224207cc0008003120207b40b4400b801601ec7ac400b8016445c024911505ae447c88c8061223a0734007911b00fe000c06b85951f5a2434407801983320224676400ba23e003c88d80011f92139c00c805d0016401c021847d2239010e007911b07da00047e48043080a1fcc3fc87f10782115c08685250332066ca0b90708033447c02491150032035c88e4019801e446c03f81cd05ae006476d83ed00023f24273804325ee340c3fb879f080a11ec2408f59008e321c0cc80a92386443200cc05b019e497c00c4049a23e4484007911b00023f24001911d00f6035c2ca8f590b2e44940248edb006a00f447e8a13222e1d743508053101e443404491c28093447c88e800f2236) (ReplayFast.packedGroup 6 0x51bc1d94039810e007604c840b09a22a040448039052a007201cc1250c8d0076a17801d007249f200ed23b013202542689281157e170ca5c80a108320ffcb2e801c8113102c26887d108162af404c809508161344540923b2cba068c38e84f3011204640a082a5013628949fe409b8282068c2688a81023248ec55f965d0c3e05243cc82cb27fa17448fb4099881613445408219130e50ba00ec90910c60d941c3942b22ba204c42082c30202007204ad65d03d60f3420581eb012a102c08a409589a22a04b2e8d13174e0f5414a95ab005d024e0a0802e811b2afcb2e870f0e161c3438994bf297202d498c925703d63a3a044cd81083600ba043c1a30dc6532a042c037050901fe2d794e880fb036c21f407b99fe34043914079a75e24e46134073845e100418e87d30faa212c197406f880253c42be40698e622d6a033c0670e6e270a033c1890d6a50d4033855b024a4b141c2892927a230dc99d822909920ffc39588e50226094439b9315287a51944cc8b4315de05d4a7a40678312009c35a943508461cac472832d0e6e4c54734942b05fa2d0c001890729560ffc4cc80a10aba1adc1148851294248bc0828f9d1b3e50f2032ce871b42291202fc22f0642182c18d87d480b708bcaf24015804e005202bc4d507f901461d68094808b154c2304043804e0dda020c0cb1af1001e3748006806b009c4c2402d8e3a1aba015c561035900866258ac4803f16b4907400b8aa629aa001c0030a92007c2d140038006007c2d040038086002c31580030c3a00d4318802d0042157401580411b81002e01a80430c5618c4016855d0042000c6c6802b001601062a88aa70089002e01a8d8d0082010c3158657009a00ac48480210006539c37094b500160f4405a8bee808b24245e28b9313362eaa021c0350cae010c02080030cae030421695d905625352020c003006a195c15b80450c560102026cd8d0d5d011601a82b70859010e913859080831abc30e8d8c806b01040018035003e37b40108a452b220a7a020c0210cae000ca738035008215dc34a86ae80831beca5285ab29aa18ac2bc80210cae164435980df01c60114222804124fa42e403c404180b216ac37084271aee383c9248bad016500d62bb85790006195c2e880352ad218ac35940358aee15e4061402d8cc600ac32b86ab0c56069c001830e8057069c4724021ab36007e11f86570402195c06586aa803b251c590401186ea2cda007c9171051002e003855d00061b842c493c5096a52d402f8cc90b52103c0058be118822ca426784fc801716a4339943d025a20a2003c6ef0dea309a001c657000e14dc001922d000d000e37080030aa60acc22a4007ab36000e0018a4112dd000e2d686570dc2001c00186310d56360c3438af313e60972001c007000616b432b870b0016003c2ee83f3084e290c1598356801f0ac49cc400b800e002c0018299278a003c2a489ae8017007c00180070dc20a74159825d001e03041e883608007001c001870b001618c4008801f003a008405f892b00ae1a0c14e8bef14060f6ca0392e90606030498c814f10c604ec1bd40118006195c385801105320a3c0344011801618c432b870b000e16b474385dd07e6109c2a88bef135d002e19e80078b5a195c001870b0dc2311c6ae86870d524f7c2eb8e8724a2014415888832a42016400580c3153203941578305074615242a8828b0b1235dc90f8b17144e4f5ca6c8a7d004e0d2c003811b136209ec020400b9aba1aa49ef82b11529000e01a8003001600446ae82990d522a62008c00b00221524a58812706b100460018035053208da007c5ad0cae11c4974937d05621772005c00b0cae0882005cd5d00162edc45e400b9aba002c39082a2801702e43708657000656642d6829908de357414d800f006a1c2c52186770016039c0088365070e24c40158da52b960e8430b86d118b60704436402b803a00ac6038c1480231b3c26d807310f1003e37086570006566401a85ad0e160c2c37f86df053200b423782792216357454c829b24b21aa4383935f07222a3433b800b01ce013402585dc800716b432b800f0bba000c444400b8b3209ba001c00f0d0e000c565800b22160534061924f06c1002e2d686570bba39d4a7481da800716b432b800f0bba002c92c82290006548401a86e1062e0d941c383cf04ba05fc9cd8917109a088a007d521006a1c2c32b800f062e290a007c5ad0cae003c2ec80430382000c01a9591053a068c28e805b0af215dcb2885d11aba0b2c0298c1507ea56bc1ea8863070e0d940088ee680b7010c00785ad0cae176401a800b24b2016c3548d5d25d203041e8942502fd016e0078657006a07040fb86ae8087548401a86e1062e0972007c5d3001e1a1c0058e870379000e001889a806b00d4021823d1ce9010e2ed803500861c841d485a31b8226bc1058468808700d400585ad110e070432b89090e160f2c370825d17562cdc57889191552138c4d840358cae1c2c2d6830500d20e8c01a87850046177444381b70dfe06ca01ac70b0b5a1a2c01a86310086019402d93d680cb00d431880430e16195c03485490796505c28a405b926251042fb85a0806b1c2c2d6868b0cae0a64145803527ae24c417986b280871c2c18285ad0d160e8c2bc94d9006a239419140358e16195c03485490796)))) (q (q (ReplayFast.packedGroup 6 0x17c114824527c60eec153807105ea025c0ec805700d2005401e808b0dc230643728a570dc62fa41148e690d2e006c840892d0212227463a8cfb19ee100c46b408b80361c5c35786870d0a1b1436086c90d8e22440918089119d00f63708c190fb2308200ac6e505ea1b8460d8663007a1cac37184af03b21b945f58a590e6a022c00a403d8dc61b943958a5917a60dc403f8beb0b8e24bc363888b111e209c41d88571846356401e943c812f1b9417a8009003639a4545860f0d2e1b843718e731952381c72b8deb059a128c139874b2c3a272c4e889bb0bda149a038c01b1cd22a2c38b86af0dca1b8402f8245054e0eec004860f0d2e1b8c0388e731952381c72b8deb059a128c139874b2c3a025c2f4809b148e271204bc6e10dc61b94ad386eb0e12222c429872b138e24d44f4407180ba076428380579cd21a5c00d8e4f1bf2326c6ee8071094a0b34139805680bf0024734801b0e2e1abc545805f012e593c04f409780362a2c30786e3012e026c05289c51212169452389b7012e24244fb8e7f0dea1b8c4e284cb0dca25c400d87170d5e198c545860f0a0e159c2f789d905fe00144c540a580362a2c37286e1012e1c5c3578635032a50d204dc6e10251025e00d83291515017e02f806993a6274202fc009003621aa004c6c10d8e017c09885110dc61c642cd8e6900362a2c5cb8345002218bc37280090dc2026c307843f2cea0ffc03489630b4a182a038c01b012d017e00d807100be025e3ab80d9191901c669f8e7300e234344b185011c9d01c6372815506ca386a02fc7190b36017c65480a5103e1e94054405f80be006c7348a8b12de02ac2c680a5103a207c99387a5122a01c4b2c8c8b1366004404b80af0162057c0aa8d22816333bc0ac8ce8815f073c40a40978e321b8438d86e30e2e1b94698807b1c2236c466681510b76091415f809713b902ae6a387190b361b2437186e506ca388c1c3815906920d349af93f32739017e00d86e500be381c6a383651c460e1c0ac83491b3a0f7471d40a98dc616345a486e51466298c63c8c9102b205546408c75039e042449b40a58b1a129473486970989017e37287190b361634519801b00be31e46488159190213bc1a4959c80bf1b8c38c859b0b1a2d243728a331cd2298c252801b1516183c34b84c5103a4c9c3708071122a26cc02f8b8c8147146c4b1409f813e028c64282731b51028e13f8382813f006c6468dad04da373a04ec5e71211018e37286e1054e018a016cd431b3639bc6f38e371ca634441a080d705a6128c016409b937a1be2036ce37068e387a00dc06d003639a2028c15702ba34c47098e1f0a0a014204cc6e10dc61b940048345138208bc4de8c18812b13fc363928102b6054c02840938dca0d92036c719245a01b2047c3ff096100a614e82a10052063a046c9f7045a317a044cbc30f6901a60348c1e810f000c72c407f8e561cdc39a8b731cb2046c013807f00061cdc39583630e12019c29989070e16193c371855111ca1c8c2d1850f065a13c420d80a10d5e0b049de407f9cb2000c39b872b16f659740a388e52a3e01fc5c185a5010e28c42ed4087a85e39a4a8f873700062deca1587010fd2269203fc003250217c4a9883f513ba0282016c02d042501ce016875a80af00b4931405180ae387a027ca870511010e2a9942e802b1004117801100e61aec35e85c9283e15f2008ce6906ca1b9401a801506f20dd4013836d285e010c5a880110e1e0e8c182933b0f0a06cc391812100a1010e013836d024a098404788a2802300541ba837906ca50bc008804f00fe010c5768301004e218c1e7951f121e2e3c379803516f2132c3f3943d0a92280c2d18a0903e608b404385f1135a378c4844087802a0de41ba8b79141208b402184cb09ca243c013836d1682246c20092c901063d440828f77048e1dd46af84e880ff1574a2687fc809f00541bc8011285e547c1ba8aed06ca009c43183cf121e2e3c1b68b3510222edc5a8943d032605d43f3855d021e1c948414011802a0de40084035800650ba00ac04f006a005401380031525005602783ab002900d60278381004e1f2401a407d832e158a02bc96319fd014615e93bc807f192c4b84039a2da3dcc8b9917d186200fc24180cd05d500bea829066805b00b439b802d0e5622ea016c8b70e622362010c9090e6e25a4484401f89ae134c26a8297053201440174001801a000200ec2190595003e0468abf03461344371923b150200743cb94bf1b023714b15871d003e0084007802d0e760b9414a93fb0596349c3f686fb2b161ce2016c71d034601fc15f82cb00fa252a007c4d115022afc91d8e01003a36046e2801f004258acb2e843f02c206241b2800e8043539c21f81530a29007e268801d2c5636043cb8a8124762afcb2e82971cd221dc00f85b90e76015ca74802d05e2099c2e88365070e09240f581450002028414c851510c600841778966805b00746c082970b721ceca748649003a39a401694be803b13445408abf0816007432a80390a960a5c04380930a2a589c2689281266e14b2043c40b003a00e414b84f30caa1344540965d005e050404393fd02ce2adc21d807702061aac28a81e91179021e20584d115022afc00e80390a960a5c017814109e6154432a923b144a4ba414c80870c9a22ac28a4087a406) (q (ReplayFast.packedGroup 6 0x54181807f1116209c3308d2f287a00e498293bf0c5e56040339235180100e64b786611a5e50f420495ed020a0e1400a807f1116209c153840d2a1e1254389845d02220fe4ad795d900ce15fc91a803917ce157c5f9405f80b250b41d4837100be1094232858e80bf50b44b7840900b2163c1b840598756016202ec3ff05f90166102807f1116214c08d80590e6e1cac5058b8924de269202cc96f040a01fc44588530e6e39641fd872b075d015e1c2896f00ea0e1451886250f0a4a1a029c91311e101463db91e5016d0136004942e809708c4190403d93862d7a000c00128b500ee00080ac806f0004a65403380021d3a018c00108a900b600086908053000433b401d8002566200dc00129690056196942e802700d4734400d87fe143c4b7400b8cc6183c4f140098002002a002c60f050500060008013002a001400d87190dc21b1436087170d8e00240b181610d5e168c01e86330a26183404c800d042900064b780050dca056c0ab836511820002009c01500361c5c3578013002a001400d8e851c0a39bc350827d0022056c70f40138dc20074014802d00263a02016c029003a297a014c01500b9007600a801b0e2e1abc00a8e85003638141688d43000a1b8436286c1003a10ec7298e471cde1a8406c863304fa1784306801100e6075c036401d9d021b8430880151d0a006c7028e810d36001436286c10c0a00346e3828104f90056002800912de056c0b0801d005210ec4e680150076350c7378e471cfe03ac0184015801200140b0815b003a273436386c10a22058c38c859d002a273c5f28c10805300a400e800500121c5c38d816102b61c640b28e811a96238c74440298c1e001438b80290dc2006c00686c50d821acc3048610803b001400487170e3600a437086e5048a012c6528161003600740ad80db02c6003436086c90b2e0dac01940298052014401b8015005204144b78009000a006c370871b0e2e1b946e38e81087639bc7298e47071a0b2c06d816302b6366c6a181cb01d600c473f85972c9e00b201bc0150012001400d860f00a638146e3804d05020d1c0b180371345014e014805192c613fc0828009000a1c6447d809902b60852014c009005200ea026cde71d021b143608e530c12027201dc03b000900a600480050e321b04363815b02c233cc47d851301310056004800502c60054014810512de00cc03f888b0f9e0024002807702b60db439584b90dc61b04364871b0dca165c1b5800d0186145c0f481bf01421c04acd8037014612f45284037803638dc70283dd1b3500ce002800902b61b949fe4029801200140ad8009006e344437187190d821b1c39585a30a2616da00ac009002a00a4019403b82c23442014c04d000a1c6438d8105038a4b34026810503320054371801b0dc200a401d8e051b3639fc73780d9039e12949f98b4903f21ea440784bf08022daa026c009006e25bc00a86e30dca00a4019803b1cde4fcc5a48a63021224ea01dc6e309ce2d22019c0370dc6001436086c71a22056c288865080531b8c01489cf169200cc0518d04806f058400240338dc62d2428d800500361b0438b86c708761acc2868c0e8053001400d86e10e2e38147378e4727e610ec3598e810d4a046c2ff8c44802b1c642ce4009812600244b78001802a389c00d8df3000a1b8c70f8029068a026413a80011b6100a60028e2700361b8438b80950d66184200ac0050876384470f8e131c36006c6f987190d821c6c37187170d8e01446c285951692139c03d81530a2634c41a285810a0a0b745ab40098e32168c0288005801200140f783d30d8e56bc0144005800a00a402b86c90dca4d7c1b28014800b25bc37086e5087e001402c93fa800b015c04f86c9000a1c6c1d0802900ae4d7c0f8402980661c643638029001239a400d87170d5e12e42d1803a80671c643638005005215140048e6900361c5c35784b9049900a6734801b0e2e1abc4b786c50d82015c09f8088800b00a400480050a7607a4734801b0e2e0132014c009000a1b0436385132c0e082494c400580be1c6437086e30e2e1b9403480571cd225bc36286c1027e002400d87170d5e12e434a8e690036018402b809f0d2e00146fc8ddd1b760b3401b8063262d001600d8e690c7600240f487170d5e240425c80610eae1c6436286c70066173c02985a3069e09ac0488005005100ce02b809f001201c401983ef00d500ce0198037198901ae254806b10421d4c27f87f1244e149422d407180ae027c7348697003637f46f08dbf19ae0b3401b82a9262d014e00d8e690c7600240f487170d5e240402b809f00c21c6437086e300a62cec21585a307d210bc90c84ff0a4a01c473080851b7d01c6254921b2c19018600481e91cd21a5c38c86e10d8a1b8c38b86e51936327c25483ef00e218ec32688bd018a328c449847b08fe11f46388c9900a64e6c59d842b0b4601840d88afe80e3015c734896f0d8a1b0409f800900361c5c02486ae80d30afc9cd849913b9017e21f896e80bb006c38b86ae80af25bc734801b07922a2a01ec01b151639a200ac3871c19002600a80091a86006c01e87571cd2002434b86e51cde015c1b28e1e80af39fc252815902aa4fcc68884c50f6226ca01ec009194d005609886c10d8e144402e80091cd2006c38b86af0cc62a2c30786e10dca) (ReplayFast.packedGroup 6 0x1fc5d985a50b4e0084162931480370e2c03140118022013a009c10900dd00067348001285e011c00d4001800205c414c93151cd2004c47783a50e1e0134039800f8b4e4984a17800f10e22d64034861880f31cc404540019cd200041d283a105f64bfc00988ef05324c542d3870f285e003c0268b5900f201a403984510c81022e02894388113003c033c067285d01d6a3b835e8067004c00788ee800f554c010803300ea022c044804f080213342d287210c2a09c4321885128ca003c03b8105245e05d4003852b1326159c17d830106620e1402a408ba85e154c0394089a85e1544a014075808e50ba037c4cb09d9019e00188ee80a30144084949880cb169c03e802b00e61d34a32405d91de08bca1540578a4a1622029c5452879011e2a4943c80831c34a1e403b9b7a234a01cc4cd0b4e1d44a02860f0cc63092019cb6f00c500762e4882f0d7651ca007c96f285e39a400e85bd102250f400780332806133401d80730072008443b862f087a4c5402094450856169c2ae835b0add00e6734803328060074408943d001e00ec0398401009e00e400884ff0c2a09c442d87b9008e1574065859b0b421c7435782d90522094c02b8bc10f8d011e027840104e2216c3dc8851245e1854a7984cd0022162c34b8751161214ac98a844b0e16193c1e59465020e067c03384891066284c40e829301b2131201dc6590aa6566c4d685f126a204dc6e080210aba0f446f48851245e2c242248499016a03741e5855719c500e6a0184cd007226b42f89351004215746f4885110b248bc4168b09011e56da01cd40300e601ec03783fb0c2a0082019cb35001f39a4408943d003a50ac02380490066003c3cb803b00fa0ffc010825f10b61f5c190831f25961af439880388067500c2668032809326b42f880211bd20d94a464047820a49f4a018109007f547ca32403ba4fa37b426886fb118900e62d2825f10a2216ca4787d705721f1a01bd51f00d500cea0180730802518403d85c907f61694010401d9cd2007403e802b845a013a00ed42f102250f4019801d10b220b442882290346003ca0184cd009e08bca1580390c5e00842d2803b00b61bbc3a282fb066a041432195b700e60ffc2a98037005500eea17865b045200e43178021009e08bca158011102250f40079403099a007442d87ef10b220b442888370e6200ec3578663127a176c02a403b83460b6401d93510b4201cc0f9857d07ce04140118337070a01b201dc5790aee174201cc65b00820d742bc82f10b2100cea17860f0b7a00ca00ec5bd1cd20074307942f006701042bc8577110a01f411680870e62006200ece690066017499286b7003900cea018e69006600e4010932507fe50bc0398b27081a566c9a880dd05dd00ae9a88b270aa6566c32c853d087e055c289802b03460d4a01cc877262a1adc1ff9530806724d4601801d804221dc98a4009845e0062000d42f0072196c000835d00121abc317829900921682004c3a50e1e2d64004800300ea00041ae860f0cb6000c4778299262a520ca1f4001800207bc9ff400185e2000c01c83d3018600ec32d83a5006650f400e8009000623bc3878b59053200fc000942a807f183c02385a0807307841e9928700a600e4a178003285600ee1d28425070a019201cd287251250bc18a83a50cb6000c004801b003a00cc5ac88ef0b3250f4020860f0532000698a8089000208bc01d8039007e15ea044d31528ca500ca49807280a750bc943865b0036166406586ae8003000402940878002023201fc001007d01e60008078810b000459b407f8002096203ec0012a4d01ee000822680ef00042074075800210d2039c001105101c60008bcc80db0004431406b80021132034c0012a31019e000852280c70004576406180022d0202fc0011411016e0008b8e80b30004628405580022b6a028c00114e1010e000890e807700044db403980022712018c4d3287900b62a98030803f1c2c01683a9026e154c1c289732b364d446e088bd00ae09341e88050800350bc043899900b2007c0138000803f016401c804300761b7402d811b00fe222c42987cf003e028411485cb0b8a0ffc35d805f052e01f42b18055063230dc531405f80b6046c03f888b10a600e400f80a10452104a00fc0610076010c02c805f0cb6007c635406180b601fc44588530236010ca5b86b680bf016401d86d516fa010a02dc043007601640c4801f040900ee02c80010076010c08d807f1116214c4b7805b0072028411485cb07fe375ca1a405b8ab204ac1958df68077010c01c805f0142047c01d805b008600e402f80a100fe222c429811b297a0ffc35b8a6d045e1cdc4cf403b808600e402f80a10ab200ec02c405f80fe222c429811b008601642de8229057e172c1ff805b052e13e202dc11b00fe222c42985cb07fe010c6eb926d16d9010e02c804300030624a1a80010409010ea01811b00fe222c4298043045220fc39b80390c35010e01c83ab014100e672c803900b2010c330805f00b650d202fc70b058e00b4a1a405b8aa614dc2d1403980720dc403f888b10a6046c2094039807208bc54340439cb2010c01c837100fe222c08d950f07fe016c5434039a85a01641b8858f06e2046c03f888b10a60164a1683a9084a08a4936805f18d625bcaf681050752109411a8385258a))) (q (ReplayFast.packedGroup 5 0x174002849a8013001c0008b6e800f39a403e9465000e01cc00481f3000637b4a1740098106003c00388ef000650bc015800b0aa200c4004844900a605c40d2879b08a60ab2007c0072932492c01280830006016c477942f00561544006800b0062003c98a85a71c96521c5d9885908920f943ce8aab00a5003e4778003285e0034015808300b6003c01085a517660b84027400f8106003a005c8ef000650bc006802b0106019498a864f00160084007cc470892205ca3c400b91de000c01985a5176637b4a5582d903c6071c02b40098106000ca17800d290e16942d38021262a0fec4824007800600544b740039cd200240058007285650bca0187310026000c965882f11de1f5c0078b6f0002548403e80510095003ea17800311de2ba402740098016001ca0193ef001e018ca178013104a20bc3f087d712fa00240364013a85e022403b8013007d002600188ef001e018c00393ef004e00249ae400fa8060004019803d0996017c00393ef001650bc00188ef2a4208c40359461003a13b2005c007001e500ca17803700164fba007d5212806001ca158079001750bc00188ef12de1004477804f00e60174024400780160004008942f280600643988b6f000e4c540078041008e05e2007d42f002e01cc1d4865b001e0954a8f942f28ca4fac0ba872711f63582007d42f000623bc389855528ca05d40074007a85e000c47783a9000200a400383fb00e10066008800b2806005c039942f000623bc04480770752000402d8019262a00a400383fb0109006600188ef0cb6169c00c8255008204b44b786630ce630fc0104019808e159c01c4017a85e000c477808900ee132c1d480010aae00b408e804127d64c54a3285a7002e016c03186f10ace05d49148d61070a1f1a00bd3eb00822dbc0ba96471ac2058cacd400b8046006403e804f0e6250bc1708553000623bc043800b262a14e400d400b802e002c13b401b800623bc022804d0042029c00f80548033019c00c805f004608b400d931500860204a178659240248141ff84490076392a00dc02f00461964385801b079650ba00dc05f0032016c0268021000e3cfc230942f10a21f8400d801f0f8d0136314896e8087017c00c822d00460ab43de87bb10aa212479f863f00420c9c4b7402f82d6008e0279521006a23bca01804d00c2017c021822d011201dca1784cb005e016403d8105243a008a02cc04f2a4200d44779403009a018402f8043080208b404182c500425414138402f845a020c200802f262a193c1628021000e09c442d87c1054601d2026c7312a42013c9259499004a020c02d82e10e7a016400188ef010e) (q (ReplayFast.packedGroup 1 0x39a400383a9000650bc5ac86d52bc100060038e690cb60004001942b001200140314009800e50ac734865b00060024002d42f001a50bc4778003009e) (ReplayFast.packedGroup 0 0x1cd200d4a9080110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40022 : (runProg 6 (evenMask 217) (s40022,get4 s40022 0) p40022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h36 h64 h76 h84 h85 h87 h96 h99 h104 h108 h124 h127
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s40022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z7200,(R u1 Z3 1)⟩,⟨Z788,(R Z5233 u124 124),Z788,Z788⟩,⟨Z1729,(R Z5785 u127 127),Z1729,Z1729⟩,⟨Z2657,(R Z6514 u104 104),Z2657,Z2657⟩⟩,⟨⟨Z247,Z3835,(R Z7366 u108 108),Z247⟩,⟨Z983,Z5425,Z983,Z983⟩,⟨Z1931,Z5970,Z1931,Z1931⟩,⟨Z2849,(R Z6694 u108 108),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z431 65),(R Z4978 u127 127),(R (R Z7547 u99 99) u104 104),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5550 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6132,Z2194,Z2194⟩,⟨(R (R Z3069 u124 124) u127 127),Z6891,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z626,(R Z5096 u84 84),(R Z7762 u104 104),Z626⟩,⟨Z1412,(R (R Z5645 u96 96) u124 124),Z1412,Z1412⟩,⟨Z2449,Z6300,Z2449,Z2449⟩,⟨Z3422,Z7015,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3694,Z7255,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5326 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,(R Z5812 u124 124),Z1757,Z1757⟩,⟨Z2681,(R Z6556 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R Z298 u69 69),(R Z4154 u84 84),Z7436,(R Z298 u69 69)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u87 87),(R (R Z5441 u96 96) u124 124),(R (R u85 (R Z1073 u69 69) 85) u87 87),(R (R u85 (R Z1073 u69 69) 85) u87 87)⟩,⟨(R u7 Z1981 7),Z6008,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z6733,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z480 76),(R Z5011 u127 127),Z7594,(R u76 Z480 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5582 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6172,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 Z3209 126),(R Z6912 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z663,(R (R Z5124 u84 84) u96 96),(R Z7812 u108 108),Z663⟩,⟨Z1496,(R Z5673 u36 36),Z1496,Z1496⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6342,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3470,Z7051,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7275 u99 99),(R u1 Z43 1)⟩,⟨Z910,(R Z5353 u36 36),Z910,Z910⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5837 u124 124) u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z6600,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4506 u36 36) u124 124),(R Z7464 u108 108),(R u71 Z331 71)⟩,⟨Z1113,(R Z5486 u124 124),Z1113,Z1113⟩,⟨(R Z2053 u36 36),Z6042,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2949 121),Z6784,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z523 76),Z5048,(R (R Z7714 u99 99) u108 108),(R u76 Z523 76)⟩,⟨Z1358,(R (R Z5606 u96 96) u124 124),Z1358,Z1358⟩,⟨Z2344,(R Z6216 u104 104),Z2344,Z2344⟩,⟨Z3318,(R Z6939 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z702,(R Z5152 u84 84),(R (R Z7833 u104 104) u108 108),Z702⟩,⟨Z1568,(R (R Z5701 u36 36) u127 127),Z1568,Z1568⟩,⟨Z2576,Z6380,Z2576,Z2576⟩,⟨Z3534,Z7085,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,Z7298,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5401 u124 124),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1900,(R Z5864 u124 124),Z1900,Z1900⟩,⟨(R u126 Z2818 126),(R Z6654 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4912 u84 84),Z7491,(R u71 Z365 71)⟩,⟨Z1193,(R Z5512 u96 96),Z1193,Z1193⟩,⟨(R u121 Z2128 121),(R Z6088 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6829,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z5078 u84 84),(R Z7737 u108 108),(R u76 Z586 76)⟩,⟨Z1388,(R (R Z5624 u96 96) u127 127),Z1388,Z1388⟩,⟨Z2404,Z6256,Z2404,Z2404⟩,⟨Z3373,(R Z6967 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5176 u84 84) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u64 Z1616 64),(R (R Z5752 u124 124) u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2613,Z6426,Z2613,Z2613⟩,⟨Z3589,(R Z7158 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,Z7239,(R u1 Z7 1)⟩,⟨Z799,(R (R Z5245 u96 96) u124 124),Z799,Z799⟩,⟨Z1739,(R Z5795 u127 127),Z1739,Z1739⟩,⟨(R Z2663 u99 99),Z6524,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z270,Z3858,(R Z7382 u99 99),Z270⟩,⟨Z987,(R Z5429 u124 124),Z987,Z987⟩,⟨(R (R Z1950 u46 46) u54 54),Z5978,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2857,Z6702,Z2857,Z2857⟩⟩,⟨⟨Z459,(R Z4985 u96 96),(R Z7558 u104 104),Z459⟩,⟨(R u121 Z1271 121),Z5559,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,Z6146,Z2228,Z2228⟩,⟨(R Z3095 u58 58),Z6895,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z637,(R Z5112 u84 84),(R Z7769 u99 99),Z637⟩,⟨Z1447,(R (R Z5649 u96 96) u127 127),Z1447,Z1447⟩,⟨(R Z2453 u127 127),Z6314,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3428,(R Z7021 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7261 u108 108),(R u65 Z31 65)⟩,⟨Z864,(R (R Z5340 u36 36) u96 96),Z864,Z864⟩,⟨Z1762,(R Z5821 u124 124),Z1762,Z1762⟩,⟨(R Z2691 u36 36),Z6566,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4319 u96 96),Z7443,(R u7 Z308 7)⟩,⟨Z1088,(R (R Z5452 u36 36) u124 124),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6018,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2911,Z6749,Z2911,Z2911⟩⟩,⟨⟨Z484,Z5021,(R Z7627 u108 108),Z484⟩,⟨Z1326,(R (R Z5586 u124 124) u127 127),Z1326,Z1326⟩,⟨(R (R Z2316 u46 46) u61 61),Z6180,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3231,Z6918,Z3231,Z3231⟩⟩,⟨⟨Z679,(R (R Z5130 u36 36) u84 84),(R Z7821 u99 99),Z679⟩,⟨(R u126 Z1544 126),(R Z5680 u36 36),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),Z6350,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3475,Z7059,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,Z7281,(R u65 Z63 65)⟩,⟨(R Z914 u84 84),(R Z5371 u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1871,(R Z5842 u127 127),Z1871,Z1871⟩,⟨(R u85 Z2761 85),Z6626,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u7 Z336 7),Z4598,(R (R Z7470 u99 99) u108 108),(R u7 Z336 7)⟩,⟨Z1119,(R Z5497 u124 124),Z1119,Z1119⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6792,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z532,(R Z5053 u127 127),(R Z7719 u108 108),Z532⟩,⟨Z1373,(R Z5610 u96 96),Z1373,Z1373⟩,⟨(R u126 Z2377 126),Z6224,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3324,Z6945,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z707 7),(R Z5158 u84 84),(R Z7839 u108 108),(R u7 Z707 7)⟩,⟨Z1578,(R (R Z5705 u36 36) u124 124),Z1578,Z1578⟩,⟨(R (R Z2585 u54 54) u58 58),Z6392,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3550,Z7097,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z7307,Z141⟩,⟨Z971,(R Z5410 u124 124),Z971,Z971⟩,⟨Z1909,(R Z5869 u124 124),Z1909,Z1909⟩,⟨Z2828,Z6664,Z2828,Z2828⟩⟩,⟨⟨Z387,(R Z4918 u84 84),(R Z7518 u108 108),Z387⟩,⟨Z1203,(R Z5517 u96 96),Z1203,Z1203⟩,⟨(R (R Z2157 u46 46) u58 58),Z6102,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z6841 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5082 u84 84),(R Z7743 u104 104),(R (R u76 Z595 76) u108 108)⟩,⟨Z1392,(R (R Z5631 u96 96) u127 127),Z1392,Z1392⟩,⟨Z2422,(R Z6266 u99 99),Z2422,Z2422⟩,⟨Z3380,(R Z6988 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5182 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R Z5759 u124 124),Z1659,Z1659⟩,⟨Z2629,(R Z6436 u108 108),Z2629,Z2629⟩,⟨Z3606,(R Z7169 u108 108),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R Z7244 u108 108),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z5290 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5800 u124 124),Z1744,Z1744⟩,⟨Z2667,Z6538,Z2667,Z2667⟩⟩,⟨⟨Z288,Z3864,Z7398,Z288⟩,⟨Z992,(R Z5433 u96 96),Z992,Z992⟩,⟨Z1968,Z5990,Z1968,Z1968⟩,⟨(R (R Z2875 u87 87) u127 127),Z6713,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4990 u96 96) u127 127),(R Z7584 u108 108),(R u76 Z467 76)⟩,⟨(R u121 Z1279 121),(R Z5571 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u108 108),(R Z6154 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3197 126),Z6899,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5116 u84 84) u96 96),(R Z7780 u99 99),(R Z647 u69 69)⟩,⟨(R u85 Z1475 85),(R Z5660 u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u64 Z2462 64),(R Z6324 u99 99),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3445,(R (R Z7027 u104 104) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R Z7265 u99 99),Z35⟩,⟨Z882,(R Z5344 u96 96),Z882,Z882⟩,⟨(R Z1787 u36 36),Z5829,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2704,Z6580,Z2704,Z2704⟩⟩,⟨⟨(R u7 Z315 7),(R Z4443 u96 96),Z7451,(R u7 Z315 7)⟩,⟨(R u85 Z1103 85),Z5459,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u7 Z1996 7),Z6026,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6765,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z493,Z5031,Z7696,Z493⟩,⟨Z1337,(R (R Z5591 u36 36) u96 96),Z1337,Z1337⟩,⟨Z2325,Z6194,Z2325,Z2325⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6925 u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z683,(R (R (R Z5136 u36 36) u84 84) u124 124),(R (R Z7825 u99 99) u104 104),Z683⟩,⟨Z1553,(R Z5690 u36 36),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6362,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,Z7068,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R Z7285 u104 104),(R u65 Z67 65)⟩,⟨Z919,(R Z5381 u127 127),Z919,Z919⟩,⟨Z1879,(R (R Z5852 u124 124) u127 127),Z1879,Z1879⟩,⟨(R u126 Z2803 126),(R (R Z6636 u99 99) u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4702 u124 124),(R Z7474 u104 104),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5502 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z6070,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),(R Z6799 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5060 u84 84) u96 96),(R Z7726 u104 104),(R u76 Z573 76)⟩,⟨Z1377,(R (R Z5615 u96 96) u124 124),Z1377,Z1377⟩,⟨(R u126 Z2386 126),Z6232,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,Z6950,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5163 u84 84) u124 124),(R Z7847 u104 104),(R u7 Z716 7)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z5723 u124 124),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2599,Z6408,Z2599,Z2599⟩,⟨Z3566,(R Z7141 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3808,Z7322,(R (R Z166 u12 12) u36 36)⟩,⟨Z975,(R (R Z5417 u124 124) u127 127),Z975,Z975⟩,⟨(R Z1919 u69 69),Z5954,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2834,(R (R Z6676 u104 104) u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z415 65),(R Z4950 u124 124),(R Z7524 u99 99),(R u65 Z415 65)⟩,⟨Z1224,(R (R Z5530 u36 36) u124 124),Z1224,Z1224⟩,⟨Z2171,Z6112,Z2171,Z2171⟩,⟨(R u57 Z3030 57),(R (R Z6874 u104 104) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z599,(R (R Z5086 u84 84) u124 124),(R (R Z7750 u99 99) u108 108),Z599⟩,⟨Z1396,(R (R Z5636 u96 96) u124 124),Z1396,Z1396⟩,⟨Z2428,(R Z6276 u104 104),Z2428,Z2428⟩,⟨Z3386,(R Z6996 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z754,(R (R Z5188 u84 84) u124 124),Z754,Z754⟩,⟨(R u1 Z1674 1),Z5768,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,Z6448,Z2635,Z2635⟩,⟨Z3620,(R Z7183 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7251,(R u1 Z18 1)⟩,⟨(R u85 (R u65 Z843 65) 85),(R Z5310 u124 124),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1752,(R Z5805 u124 124),Z1752,Z1752⟩,⟨Z2673,Z6548,Z2673,Z2673⟩⟩,⟨⟨(R Z294 u69 69),Z3881,Z7412,(R Z294 u69 69)⟩,⟨(R u85 Z1058 85),(R Z5437 u96 96),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R Z1974 u104 104),Z5998,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2884,Z6721,Z2884,Z2884⟩⟩,⟨⟨Z476,(R (R Z5000 u36 36) u124 124),(R Z7590 u99 99),Z476⟩,⟨(R (R Z1310 u30 30) u58 58),Z5578,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2243,Z6164,Z2243,Z2243⟩,⟨(R u126 Z3205 126),Z6906,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z652,(R (R Z5120 u84 84) u96 96),(R Z7791 u108 108),Z652⟩,⟨(R u85 Z1484 85),(R Z5665 u36 36),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2484,(R Z6332 u104 104),Z2484,Z2484⟩,⟨Z3454,(R Z7033 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,Z7271,(R u1 Z39 1)⟩,⟨Z899,(R Z5348 u96 96),Z899,Z899⟩,⟨Z1791,(R Z5833 u124 124),Z1791,Z1791⟩,⟨(R (R Z2718 u84 84) u124 124),(R Z6588 u108 108),(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4466 u96 96) u127 127),(R Z7457 u108 108),(R u71 Z320 71)⟩,⟨(R u85 Z1107 85),(R Z5472 u127 127),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u71 Z2023 71),Z6034,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6779,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z5040 u124 124),Z7704,(R Z518 u12 12)⟩,⟨Z1341,(R (R (R Z5597 u36 36) u96 96) u127 127),Z1341,Z1341⟩,⟨Z2334,(R Z6206 u99 99),Z2334,Z2334⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6933,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z693,(R (R Z5147 u84 84) u127 127),(R (R Z7829 u99 99) u108 108),Z693⟩,⟨Z1558,(R (R Z5696 u36 36) u124 124),Z1558,Z1558⟩,⟨(R u121 Z2550 121),Z6370,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3515,(R Z7075 u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,Z7290,(R u65 Z71 65)⟩,⟨Z941,(R Z5389 u127 127),Z941,Z941⟩,⟨Z1894,(R Z5858 u124 124),Z1894,Z1894⟩,⟨(R u126 Z2812 126),(R Z6644 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4731 u124 124) u127 127),(R Z7482 u104 104),(R u7 Z344 7)⟩,⟨Z1182,(R Z5507 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6080,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),Z6807,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5073 u84 84),Z7733,(R u76 Z578 76)⟩,⟨Z1384,(R Z5619 u96 96),Z1384,Z1384⟩,⟨(R u126 Z2393 126),Z6240,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z6961,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5170 u84 84) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1612,(R Z5741 u124 124),Z1612,Z1612⟩,⟨Z2608,Z6418,Z2608,Z2608⟩,⟨Z3574,(R (R Z7153 u99 99) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3824,Z7351,(R Z190 u84 84)⟩,⟨Z979,Z5421,Z979,Z979⟩,⟨(R Z1923 u69 69),Z5962,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2839,(R Z6684 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z424 65),Z4959,Z7528,(R u65 Z424 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5538,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R Z2186 u108 108),Z6120,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3034 57),Z6886,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,(R Z5091 u84 84),(R Z7754 u104 104),Z620⟩,⟨Z1403,(R (R Z5641 u96 96) u124 124),Z1403,Z1403⟩,⟨Z2434,Z6288,Z2434,Z2434⟩,⟨Z3413,(R Z7004 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z780 u12 12),(R Z5195 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z5776,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R Z6506 u99 99),Z2644,Z2644⟩,⟨Z3637,Z7194,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7209,(R u1 Z4 1)⟩,⟨(R u76 Z791 76),(R Z5236 u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1732,(R Z5786 u124 124),Z1732,Z1732⟩,⟨(R Z2660 u99 99),(R Z6516 u104 104),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z267,Z3837,Z7369,Z267⟩,⟨Z984,Z5426,Z984,Z984⟩,⟨Z1937,Z5972,Z1937,Z1937⟩,⟨Z2850,(R Z6696 u108 108),Z2850,Z2850⟩⟩,⟨⟨Z436,(R (R Z4979 u36 36) u96 96),(R Z7549 u99 99),Z436⟩,⟨(R u121 Z1265 121),Z5551,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z6136,Z2196,Z2196⟩,⟨(R u64 Z3088 64),Z6892,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z629,(R (R Z5100 u84 84) u124 124),(R Z7764 u108 108),Z629⟩,⟨(R Z1415 u12 12),(R (R Z5646 u96 96) u127 127),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2450 u127 127),Z6308,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3424,(R (R Z7017 u99 99) u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,Z7257,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z5327 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,(R Z5813 u127 127),Z1758,Z1758⟩,⟨Z2684,Z6558,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z304 7),(R Z4162 u84 84),(R Z7437 u99 99),(R u7 Z304 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5442 u96 96) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u7 Z1984 7),(R Z6010 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 Z2895 64),Z6734,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u76 Z481 76),Z5012,Z7595,(R u76 Z481 76)⟩,⟨Z1317,(R Z5583 u127 127),Z1317,Z1317⟩,⟨(R (R Z2267 u12 12) u36 36),Z6174,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6913 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5125 u84 84) u96 96) u124 124),(R Z7814 u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),(R Z5674 u36 36),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6344,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3471,Z7054,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R Z7276 u99 99),(R u1 Z44 1)⟩,⟨(R Z911 u84 84),(R Z5356 u36 36),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5838,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2748,Z6606,Z2748,Z2748⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z4566,Z7465,(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1114,(R Z5487 u127 127),Z1114,Z1114⟩,⟨Z2054,Z6044,Z2054,Z2054⟩,⟨(R u121 Z2950 121),(R Z6786 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5049 u124 124),(R Z7716 u99 99),(R u76 Z525 76)⟩,⟨Z1363,(R (R Z5607 u96 96) u127 127),Z1363,Z1363⟩,⟨Z2345,(R Z6218 u108 108),Z2345,Z2345⟩,⟨Z3319,(R Z6941 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z703,(R Z5154 u84 84),(R Z7834 u104 104),Z703⟩,⟨Z1569,(R Z5702 u36 36),Z1569,Z1569⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6382 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3545,(R Z7088 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3792,(R Z7300 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5402 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1902,(R Z5866 u124 124),Z1902,Z1902⟩,⟨Z2825,(R Z6656 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),(R Z4914 u84 84),(R Z7497 u108 108),(R u71 Z366 71)⟩,⟨Z1195,(R Z5513 u96 96),Z1195,Z1195⟩,⟨Z2131,Z6090,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6835 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5079 u84 84),Z7740,(R u76 Z589 76)⟩,⟨Z1389,(R Z5625 u96 96),Z1389,Z1389⟩,⟨Z2407,Z6260,Z2407,Z2407⟩,⟨Z3375,Z6983,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),(R Z5178 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1623,Z5754,Z1623,Z1623⟩,⟨Z2619,Z6428,Z2619,Z2619⟩,⟨Z3591,(R (R Z7163 u104 104) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,Z7240,(R u1 Z9 1)⟩,⟨(R u76 Z802 76),(R (R Z5246 u96 96) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1740,Z5796,Z1740,Z1740⟩,⟨(R Z2664 u99 99),Z6532,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z271,Z3859,(R (R Z7388 u104 104) u108 108),Z271⟩,⟨Z988,(R Z5430 u127 127),Z988,Z988⟩,⟨Z1955,Z5980,Z1955,Z1955⟩,⟨Z2863,Z6704,Z2863,Z2863⟩⟩,⟨⟨(R Z461 u12 12),(R Z4986 u96 96),(R Z7560 u104 104),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),Z5561,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2234,Z6148,Z2234,Z2234⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6896 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z641,(R (R Z5113 u84 84) u124 124),(R (R Z7777 u99 99) u104 104),Z641⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R Z5650 u96 96) u124 124),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2454,Z6316,Z2454,Z2454⟩,⟨Z3430,(R Z7022 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,Z7262,(R u65 Z32 65)⟩,⟨Z875,(R Z5341 u96 96),Z875,Z875⟩,⟨Z1763,(R Z5822 u127 127),Z1763,Z1763⟩,⟨Z2693,Z6568,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z309 7),(R Z4371 u96 96),Z7444,(R u7 Z309 7)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R Z5453 u36 36) u127 127),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6020,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z6757 u99 99),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z485,Z5022,Z7688,Z485⟩,⟨Z1328,(R (R Z5587 u36 36) u96 96),Z1328,Z1328⟩,⟨(R (R Z2318 u46 46) u61 61),Z6182,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6919,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z680,(R (R Z5131 u36 36) u84 84),(R Z7822 u99 99),Z680⟩,⟨(R u126 Z1545 126),(R (R Z5685 u36 36) u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2535 121),Z6352,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3489,(R Z7061 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7282,(R u65 Z64 65)⟩,⟨Z915,Z5373,Z915,Z915⟩,⟨Z1873,(R Z5845 u124 124),Z1873,Z1873⟩,⟨(R u85 Z2764 85),Z6628,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4614 u124 124),(R Z7471 u99 99),(R u7 Z337 7)⟩,⟨Z1128,(R Z5498 u127 127),Z1128,Z1128⟩,⟨(R u57 Z2086 57),Z6060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6793,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z535,(R Z5054 u124 124),(R (R Z7723 u104 104) u108 108),Z535⟩,⟨Z1374,(R Z5611 u96 96),Z1374,Z1374⟩,⟨(R u126 Z2380 126),Z6226,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3326,Z6946,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),(R Z5159 u84 84),(R (R Z7843 u104 104) u108 108),(R u7 Z710 7)⟩,⟨Z1591,(R (R Z5706 u36 36) u127 127),Z1591,Z1591⟩,⟨(R (R Z2586 u54 54) u58 58),Z6396,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3551,Z7119,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3801,Z7309,(R Z162 u12 12)⟩,⟨Z972,(R Z5413 u124 124),Z972,Z972⟩,⟨Z1911,(R Z5870 u127 127),Z1911,Z1911⟩,⟨Z2829,Z6668,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4919 u84 84) u124 124),Z7520,(R u1 Z389 1)⟩,⟨Z1205,(R Z5518 u96 96),Z1205,Z1205⟩,⟨(R (R Z2159 u46 46) u58 58),Z6104,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z6843 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5083 u84 84),(R Z7744 u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1393,(R Z5632 u96 96),Z1393,Z1393⟩,⟨Z2423,(R Z6268 u99 99),Z2423,Z2423⟩,⟨Z3382,Z6992,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),(R Z5184 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5760 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6438,Z2632,Z2632⟩,⟨Z3609,Z7173,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7246,(R u1 Z15 1)⟩,⟨(R u1 Z819 1),Z5292,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1746,(R Z5801 u127 127),Z1746,Z1746⟩,⟨Z2668,(R Z6542 u99 99),Z2668,Z2668⟩⟩,⟨⟨Z289,Z3866,Z7400,Z289⟩,⟨Z996,(R Z5434 u96 96),Z996,Z996⟩,⟨(R Z1971 u104 104),Z5992,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6715,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4995 u36 36),Z7586,(R u76 Z469 76)⟩,⟨(R u121 Z1280 121),(R Z5575 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6156 u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u126 Z3198 126),Z6900,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5117 u84 84) u96 96),(R Z7782 u104 104),(R Z649 u69 69)⟩,⟨Z1476,(R (R Z5661 u36 36) u124 124),Z1476,Z1476⟩,⟨Z2463,Z6326,Z2463,Z2463⟩,⟨Z3446,(R Z7028 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3727,Z7266,(R u1 Z36 1)⟩,⟨Z885,(R Z5345 u96 96),Z885,Z885⟩,⟨(R Z1788 u36 36),(R Z5830 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z6582 u104 104),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4451 u96 96),Z7452,(R u7 Z316 7)⟩,⟨(R u85 Z1104 85),Z5460,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u7 Z1997 7),Z6028,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6769,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5034 u124 124),(R Z7698 u99 99),(R Z514 u12 12)⟩,⟨Z1338,(R (R Z5592 u36 36) u96 96),Z1338,Z1338⟩,⟨Z2326,Z6196,Z2326,Z2326⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6927 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z685,(R (R (R Z5137 u36 36) u84 84) u127 127),(R (R Z7826 u99 99) u104 104),Z685⟩,⟨Z1554,(R (R Z5691 u36 36) u124 124),Z1554,Z1554⟩,⟨(R u121 Z2544 121),Z6364,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3505,Z7069,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R Z7286 u104 104),(R u65 Z68 65)⟩,⟨Z926,Z5383,Z926,Z926⟩,⟨Z1885,Z5854,Z1885,Z1885⟩,⟨(R u126 Z2806 126),(R (R Z6638 u99 99) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4707 u127 127),(R (R Z7479 u104 104) u108 108),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5504 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z6074 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2958 121),(R Z6802 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5062 u84 84),(R Z7727 u108 108),(R u76 Z574 76)⟩,⟨Z1378,(R (R Z5616 u96 96) u127 127),Z1378,Z1378⟩,⟨(R u126 Z2388 126),Z6234,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,(R Z6955 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5164 u84 84) u127 127),(R Z7849 u108 108),(R u7 Z719 7)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5724 u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2602,Z6410,Z2602,Z2602⟩,⟨Z3568,(R Z7145 u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3818,(R Z7346 u99 99),(R u76 Z178 76)⟩,⟨Z976,(R Z5418 u96 96),Z976,Z976⟩,⟨(R Z1920 u69 69),Z5956,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2836,(R Z6678 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z418 65),Z4952,Z7525,(R u65 Z418 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z5531 u36 36) u127 127),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2180,Z6114,Z2180,Z2180⟩,⟨(R u57 Z3031 57),(R Z6878 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z606,(R (R Z5087 u84 84) u127 127),(R Z7751 u99 99),Z606⟩,⟨Z1398,(R (R Z5637 u96 96) u127 127),Z1398,Z1398⟩,⟨Z2429,(R Z6278 u108 108),Z2429,Z2429⟩,⟨Z3388,Z6998,Z3388,Z3388⟩⟩,⟨⟨Z758,(R (R Z5190 u84 84) u124 124),Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5772 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,Z6494,Z2637,Z2637⟩,⟨Z3632,Z7186,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R Z7252 u104 104),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z5312 u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,(R Z5806 u127 127),Z1753,Z1753⟩,⟨Z2675,(R Z6550 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R Z295 u69 69),(R Z3903 u84 84),Z7413,(R Z295 u69 69)⟩,⟨(R u85 Z1067 85),(R Z5438 u96 96),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1975,(R Z6002 u99 99),Z1975,Z1975⟩,⟨Z2885,(R Z6724 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z477 76),Z5005,Z7591,(R u76 Z477 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5579 u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2245,Z6166,Z2245,Z2245⟩,⟨(R u126 Z3206 126),Z6909,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z653,(R (R Z5121 u84 84) u96 96),(R Z7793 u108 108),Z653⟩,⟨Z1485,(R Z5666 u36 36),Z1485,Z1485⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6334 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3455,Z7037,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z7272 u99 99),(R u1 Z40 1)⟩,⟨Z907,(R Z5349 u96 96),Z907,Z907⟩,⟨Z1860,(R Z5834 u127 127),Z1860,Z1860⟩,⟨Z2719,Z6590,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4467 u96 96) u127 127),Z7460,(R u71 Z322 71)⟩,⟨(R u85 Z1108 85),(R Z5479 u124 124),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6036,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z2946 57),Z6780,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,(R Z5041 u127 127),(R Z7705 u99 99),Z519⟩,⟨Z1346,(R Z5598 u96 96),Z1346,Z1346⟩,⟨Z2336,(R Z6208 u99 99),Z2336,Z2336⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6935,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z699,(R Z5148 u84 84),(R Z7830 u99 99),Z699⟩,⟨Z1560,(R Z5698 u36 36),Z1560,Z1560⟩,⟨(R u121 Z2551 121),(R Z6374 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3527,(R Z7078 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,Z7293,(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R Z5395 u124 124),Z942,Z942⟩,⟨Z1897,(R Z5860 u124 124),Z1897,Z1897⟩,⟨(R u126 Z2813 126),(R Z6646 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4905 u84 84),(R Z7484 u108 108),(R u71 Z361 71)⟩,⟨Z1183,(R (R Z5508 u124 124) u127 127),Z1183,Z1183⟩,⟨(R u121 Z2123 121),(R Z6082 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z6808,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5075 u84 84) u96 96),(R Z7734 u99 99),(R u76 Z580 76)⟩,⟨Z1385,(R Z5620 u96 96),Z1385,Z1385⟩,⟨(R u126 Z2394 126),Z6244,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3357,Z6962,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5171 u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u64 Z1613 64),(R Z5745 u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2610,Z6420,Z2610,Z2610⟩,⟨Z3579,(R (R Z7154 u99 99) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R Z7357 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,Z5422,Z980,Z980⟩,⟨Z1924,Z5964,Z1924,Z1924⟩,⟨Z2842,(R Z6686 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z427 65),(R Z4964 u124 124),Z7529,(R u65 Z427 65)⟩,⟨Z1235,(R Z5540 u124 124),Z1235,Z1235⟩,⟨Z2187,Z6126,Z2187,Z2187⟩,⟨(R u121 Z3058 121),Z6887,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z621,(R Z5093 u84 84),(R (R Z7759 u104 104) u108 108),Z621⟩,⟨Z1405,(R (R Z5642 u96 96) u127 127),Z1405,Z1405⟩,⟨Z2438,Z6292,Z2438,Z2438⟩,⟨Z3415,(R Z7005 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z782,Z5201,Z782,Z782⟩,⟨(R u65 Z1704 65),(R Z5777 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R Z6508 u99 99),Z2646,Z2646⟩,⟨Z3641,(R Z7195 u99 99),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z7210 u104 104),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),(R Z5237 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1734 u36 36),(R (R Z5788 u124 124) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2661,(R Z6518 u108 108),Z2661,Z2661⟩⟩,⟨⟨Z268,Z3840,(R (R Z7378 u99 99) u104 104),Z268⟩,⟨Z985,Z5427,Z985,Z985⟩,⟨(R (R Z1945 u46 46) u54 54),Z5974,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2852,(R Z6698 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z440,(R Z4982 u96 96),(R Z7551 u99 99),Z440⟩,⟨(R u121 Z1268 121),(R Z5557 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6138,Z2198,Z2198⟩,⟨(R u64 Z3090 64),Z6893,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z632,(R (R Z5101 u84 84) u127 127),(R Z7765 u108 108),Z632⟩,⟨(R u76 Z1423 76),(R Z5647 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2451 u127 127),Z6310,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3425,(R (R Z7018 u99 99) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,(R Z7258 u99 99),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z5338 u124 124),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1759,(R Z5814 u124 124),Z1759,Z1759⟩,⟨(R Z2687 u36 36),Z6560,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4170 u84 84),(R Z7439 u104 104),(R u7 Z305 7)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u87 87),(R Z5444 u36 36),(R (R u85 (R Z1075 u69 69) 85) u87 87),(R (R u85 (R Z1075 u69 69) 85) u87 87)⟩,⟨(R u7 Z1986 7),(R Z6012 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2897,Z6738,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z482 76),Z5014,Z7596,(R u76 Z482 76)⟩,⟨Z1322,(R Z5584 u124 124),Z1322,Z1322⟩,⟨Z2295,Z6176,Z2295,Z2295⟩,⟨(R u64 Z3219 64),Z6915,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5126 u84 84) u96 96) u127 127),(R (R Z7818 u99 99) u104 104),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R (R Z5678 u36 36) u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),Z6346,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,Z7055,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R Z7277 u99 99),(R u1 Z45 1)⟩,⟨(R Z912 u84 84),(R Z5357 u36 36),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5840,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2757,(R Z6610 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z334,(R Z4582 u124 124),Z7467,Z334⟩,⟨Z1115,(R Z5492 u124 124),Z1115,Z1115⟩,⟨(R Z2055 u36 36),Z6046,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2951 121),(R Z6788 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z5050 u127 127),(R Z7717 u99 99),(R u76 Z526 76)⟩,⟨Z1369,(R Z5608 u96 96),Z1369,Z1369⟩,⟨Z2346,(R Z6220 u108 108),Z2346,Z2346⟩,⟨Z3321,(R Z6942 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z704,(R (R Z5155 u84 84) u124 124),(R Z7835 u104 104),Z704⟩,⟨Z1571,(R (R Z5703 u36 36) u124 124),Z1571,Z1571⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6384 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3547,(R Z7090 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3793,(R Z7302 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),Z5405,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1903,(R Z5867 u127 127),Z1903,Z1903⟩,⟨Z2826,(R Z6658 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z368 71),(R Z4915 u84 84),Z7499,(R u71 Z368 71)⟩,⟨Z1197,(R Z5515 u96 96),Z1197,Z1197⟩,⟨Z2136,Z6092,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6837,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5080 u84 84),(R Z7741 u99 99),(R u76 Z593 76)⟩,⟨Z1390,(R Z5627 u96 96),Z1390,Z1390⟩,⟨Z2408,Z6262,Z2408,Z2408⟩,⟨Z3376,(R Z6985 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z742 71),(R Z5180 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u64 Z1626 64),Z5755,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2620,(R Z6432 u104 104),Z2620,Z2620⟩,⟨Z3593,(R Z7165 u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R Z7241 u99 99),(R u1 Z12 1)⟩,⟨(R Z808 u96 96),(R Z5266 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1741,Z5797,Z1741,Z1741⟩,⟨(R Z2665 u99 99),Z6534,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z286,Z3861,(R Z7390 u104 104),Z286⟩,⟨Z989,(R (R Z5431 u36 36) u96 96),Z989,Z989⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R (R Z2873 u87 87) u127 127),Z6708,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4987 u96 96),Z7578,(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5564 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6150 u104 104),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6897 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z644,(R (R Z5114 u84 84) u127 127),(R (R Z7778 u99 99) u108 108),Z644⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5651 u96 96) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2459,Z6318,Z2459,Z2459⟩,⟨Z3441,Z7024,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,Z7263,(R u65 Z33 65)⟩,⟨Z877,(R Z5342 u96 96),Z877,Z877⟩,⟨Z1764,(R Z5826 u124 124),Z1764,Z1764⟩,⟨Z2695,Z6572,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4421 u36 36) u96 96),(R Z7446 u99 99),(R u7 Z312 7)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5455,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6022,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2926 u128 128),(R Z6760 u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z486,(R Z5027 u124 124),(R Z7693 u108 108),Z486⟩,⟨Z1331,(R (R Z5588 u36 36) u96 96),Z1331,Z1331⟩,⟨(R (R Z2320 u46 46) u61 61),Z6184,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6922,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z681,(R (R Z5132 u36 36) u84 84),(R (R (R Z7823 u99 99) u104 104) u108 108),Z681⟩,⟨(R u126 Z1546 126),(R (R Z5686 u36 36) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2538 121),Z6358,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3498,(R Z7064 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R (R Z7283 u104 104) u108 108),(R u65 Z65 65)⟩,⟨(R Z916 u84 84),Z5375,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1876,(R Z5846 u127 127),Z1876,Z1876⟩,⟨Z2766,(R Z6632 u99 99),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z338 7),Z4630,(R Z7472 u99 99),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5499,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6062,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6795,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z538,(R Z5055 u127 127),(R Z7724 u104 104),Z538⟩,⟨Z1375,(R Z5613 u96 96),Z1375,Z1375⟩,⟨(R u126 Z2382 126),Z6228,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3328,Z6948,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z713 7),(R Z5160 u84 84),(R (R Z7844 u104 104) u108 108),(R u7 Z713 7)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R (R Z5707 u36 36) u124 124) u127 127),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2589,Z6400,Z2589,Z2589⟩,⟨Z3563,(R Z7121 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3805,Z7310,(R (R Z163 u12 12) u36 36)⟩,⟨Z973,(R Z5414 u127 127),Z973,Z973⟩,⟨Z1914,(R (R Z5871 u124 124) u127 127),Z1914,Z1914⟩,⟨Z2830,Z6672,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z392 1),(R Z4935 u124 124),Z7522,(R u1 Z392 1)⟩,⟨Z1206,(R (R Z5519 u96 96) u124 124),Z1206,Z1206⟩,⟨(R (R Z2161 u46 46) u58 58),Z6108,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6846,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5084 u84 84),Z7745,(R (R u76 Z597 76) u108 108)⟩,⟨Z1394,(R Z5634 u96 96),Z1394,Z1394⟩,⟨Z2425,Z6272,Z2425,Z2425⟩,⟨Z3384,Z6993,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5185 u84 84) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5766 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2633,Z6440,Z2633,Z2633⟩,⟨Z3613,Z7178,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z7247,(R u1 Z16 1)⟩,⟨(R u1 Z821 1),(R Z5301 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1749,Z5802,Z1749,Z1749⟩,⟨Z2670,(R Z6544 u99 99),Z2670,Z2670⟩⟩,⟨⟨Z290,Z3868,Z7401,Z290⟩,⟨(R u85 Z1054 85),(R Z5435 u96 96),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z1972 u104 104),Z5994,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6716,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4996 u36 36),Z7588,(R u76 Z470 76)⟩,⟨Z1288,(R Z5576 u127 127),Z1288,Z1288⟩,⟨(R (R Z2240 u99 99) u108 108),Z6160,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u126 Z3199 126),Z6901,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5118 u84 84) u96 96),(R (R Z7787 u104 104) u108 108),(R Z650 u69 69)⟩,⟨(R u85 Z1478 85),(R (R Z5662 u36 36) u127 127),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2472,Z6328,Z2472,Z2472⟩,⟨Z3449,(R Z7029 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R Z7267 u104 104),(R u1 Z37 1)⟩,⟨Z895,(R Z5346 u96 96),Z895,Z895⟩,⟨(R Z1789 u36 36),(R Z5831 u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6584 u104 104),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4462 u96 96) u124 124),(R Z7454 u99 99),(R u7 Z317 7)⟩,⟨(R u85 Z1105 85),(R Z5462 u124 124),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u71 Z2018 71),Z6030,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z6774 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5035 u127 127),(R Z7700 u104 104),(R Z515 u12 12)⟩,⟨Z1339,(R (R Z5595 u36 36) u96 96),Z1339,Z1339⟩,⟨Z2330,Z6200,Z2330,Z2330⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6928 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z689,(R Z5140 u84 84),(R (R Z7827 u99 99) u108 108),Z689⟩,⟨Z1555,(R (R Z5692 u36 36) u127 127),Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z6366,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3506,Z7072,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R Z7288 u108 108),(R u65 Z69 65)⟩,⟨Z938,Z5385,Z938,Z938⟩,⟨Z1888,(R Z5855 u124 124),Z1888,Z1888⟩,⟨(R u126 Z2807 126),(R (R Z6640 u99 99) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4722 u124 124),(R Z7480 u104 104),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5505 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z6076 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),Z6803,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z5066 u84 84),(R Z7729 u108 108),(R u76 Z575 76)⟩,⟨Z1379,(R Z5617 u96 96),Z1379,Z1379⟩,⟨(R u126 Z2390 126),Z6236,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z6957,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R Z5165 u84 84),(R Z7850 u108 108),(R u7 Z720 7)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5730 u124 124),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2605,Z6412,Z2605,Z2605⟩,⟨Z3569,(R Z7148 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3821,(R Z7348 u104 104),(R u76 Z182 76)⟩,⟨Z977,(R Z5419 u36 36),Z977,Z977⟩,⟨(R Z1921 u69 69),Z5958,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2837,(R Z6680 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z421 65),(R Z4953 u96 96),(R Z7526 u104 104),(R u65 Z421 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5534,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R Z2183 u108 108),Z6116,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3032 57),Z6884,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z609,(R Z5088 u84 84),(R Z7752 u99 99),Z609⟩,⟨Z1399,(R Z5638 u96 96),Z1399,Z1399⟩,⟨Z2431,(R Z6280 u108 108),Z2431,Z2431⟩,⟨Z3390,Z6999,Z3390,Z3390⟩⟩,⟨⟨Z774,(R (R Z5191 u84 84) u127 127),Z774,Z774⟩,⟨(R u65 Z1694 65),(R Z5773 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,Z6496,Z2640,Z2640⟩,⟨Z3633,Z7191,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7253 u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z5314 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R Z5809 u124 124),Z1754,Z1754⟩,⟨Z2677,(R Z6552 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R Z296 u69 69),(R Z4131 u84 84),(R Z7418 u104 104),(R Z296 u69 69)⟩,⟨(R (R u85 (R Z1070 u69 69) 85) u87 87),(R Z5439 u96 96),(R (R u85 (R Z1070 u69 69) 85) u87 87),(R (R u85 (R Z1070 u69 69) 85) u87 87)⟩,⟨(R Z1976 u104 104),(R Z6004 u99 99),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u64 Z2886 64),(R Z6727 u108 108),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u76 Z478 76),Z5007,(R Z7592 u104 104),(R u76 Z478 76)⟩,⟨(R Z1312 u58 58),(R Z5580 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2248,Z6168,Z2248,Z2248⟩,⟨(R u126 Z3207 126),(R Z6910 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z654,(R (R Z5122 u84 84) u96 96),(R Z7802 u99 99),Z654⟩,⟨(R u85 Z1487 85),(R (R Z5670 u36 36) u124 124),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6338,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3456,Z7038,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R (R Z7273 u99 99) u104 104),(R u1 Z41 1)⟩,⟨Z908,(R (R Z5350 u96 96) u124 124),Z908,Z908⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z5835 u124 124),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6592,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4469 u36 36),(R Z7461 u99 99),(R u71 Z327 71)⟩,⟨(R u85 Z1109 85),(R Z5480 u127 127),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z2051 u36 36),Z6038,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u57 Z2947 57),Z6782,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z5045 u124 124),(R Z7708 u108 108),(R u76 Z520 76)⟩,⟨Z1347,(R Z5599 u96 96),Z1347,Z1347⟩,⟨Z2339,Z6212,Z2339,Z2339⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6936,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z700,(R Z5150 u84 84),(R Z7831 u99 99),Z700⟩,⟨Z1564,(R Z5699 u36 36),Z1564,Z1564⟩,⟨Z2560,(R Z6376 u99 99),Z2560,Z2560⟩,⟨Z3530,Z7082,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,Z7294,(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z5396 u127 127),Z943,Z943⟩,⟨Z1898,(R Z5861 u127 127),Z1898,Z1898⟩,⟨(R u126 Z2815 126),(R Z6648 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4908 u84 84) u96 96),(R Z7485 u108 108),(R u71 Z362 71)⟩,⟨Z1187,(R (R Z5509 u36 36) u96 96),Z1187,Z1187⟩,⟨(R u121 Z2125 121),(R Z6084 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),(R Z6814 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5076 u36 36) u84 84),Z7735,(R u76 Z583 76)⟩,⟨Z1386,(R Z5622 u96 96),Z1386,Z1386⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3359,Z6963,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z733 71),(R Z5172 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R Z5746 u127 127),Z1614,Z1614⟩,⟨Z2611,(R Z6422 u99 99),Z2611,Z2611⟩,⟨Z3583,(R Z7156 u99 99),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,Z7359,(R u7 (R u1 Z205 1) 7)⟩,⟨Z981,Z5423,Z981,Z981⟩,⟨Z1925,Z5966,Z1925,Z1925⟩,⟨Z2846,(R Z6688 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z428 65),(R Z4965 u127 127),Z7530,(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5541 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u108 108),Z6128,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z3059 121),Z6888,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z623,(R Z5094 u84 84),(R Z7760 u104 104),Z623⟩,⟨Z1407,(R Z5643 u96 96),Z1407,Z1407⟩,⟨Z2440,Z6294,Z2440,Z2440⟩,⟨Z3417,(R Z7012 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z783 u12 12),(R Z5206 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1706 u99 99),(R Z5781 u124 124),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2648,Z6510,Z2648,Z2648⟩,⟨Z3642,(R Z7197 u104 104),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7217,(R u1 Z6 1)⟩,⟨(R u76 Z797 76),(R Z5241 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1735 u36 36),(R Z5794 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2662 u99 99),Z6522,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z269,Z3854,(R Z7381 u99 99),Z269⟩,⟨Z986,Z5428,Z986,Z986⟩,⟨(R (R Z1949 u46 46) u54 54),Z5976,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2854,(R Z6700 u108 108),Z2854,Z2854⟩⟩,⟨⟨Z458,(R Z4983 u96 96),Z7554,Z458⟩,⟨(R u121 Z1270 121),(R Z5558 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R Z6142 u99 99),Z2207,Z2207⟩,⟨Z3091,(R Z6894 u99 99),Z3091,Z3091⟩⟩,⟨⟨Z635,(R (R Z5102 u84 84) u96 96),Z7766,Z635⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5648 u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R Z2452 u127 127),Z6312,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3427,(R Z7020 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R Z7260 u104 104),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z5339 u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1760,(R (R Z5816 u124 124) u127 127),Z1760,Z1760⟩,⟨(R Z2689 u36 36),Z6562,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4182 u84 84) u124 124),(R Z7440 u108 108),(R u7 Z306 7)⟩,⟨Z1076,(R Z5447 u36 36),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z6014 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2905,(R Z6741 u99 99),Z2905,Z2905⟩⟩,⟨⟨Z483,(R Z5019 u124 124),(R (R Z7623 u104 104) u108 108),Z483⟩,⟨Z1325,(R Z5585 u127 127),Z1325,Z1325⟩,⟨Z2310,Z6178,Z2310,Z2310⟩,⟨(R u64 Z3220 64),Z6916,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5128 u36 36) u84 84),(R Z7820 u99 99),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R (R Z5679 u36 36) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2512 57),Z6348,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3473,Z7058,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R Z7278 u104 104),(R u65 Z62 65)⟩,⟨(R Z913 u84 84),(R (R Z5361 u36 36) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5841 u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u85 Z2758 85),(R Z6614 u108 108),(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R u7 Z335 7),Z4595,(R (R Z7469 u99 99) u104 104),(R u7 Z335 7)⟩,⟨Z1116,(R Z5493 u127 127),Z1116,Z1116⟩,⟨(R Z2056 u36 36),Z6048,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2952 121),(R Z6789 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z5052 u124 124),(R Z7718 u104 104),(R u76 Z529 76)⟩,⟨Z1372,(R Z5609 u96 96),Z1372,Z1372⟩,⟨Z2347,Z6222,Z2347,Z2347⟩,⟨Z3322,Z6943,Z3322,Z3322⟩⟩,⟨⟨Z705,(R (R Z5156 u84 84) u127 127),(R Z7838 u108 108),Z705⟩,⟨Z1574,(R (R Z5704 u36 36) u127 127),Z1574,Z1574⟩,⟨(R Z2584 u58 58),(R Z6386 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3548,(R Z7091 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3795,(R Z7303 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z969 u87 87),(R Z5406 u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1905,(R (R Z5868 u124 124) u127 127),Z1905,Z1905⟩,⟨Z2827,(R Z6660 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R Z386 u104 104),(R Z4916 u84 84),Z7512,(R Z386 u104 104)⟩,⟨Z1200,(R Z5516 u96 96),Z1200,Z1200⟩,⟨Z2151,Z6100,Z2151,Z2151⟩,⟨(R u57 Z3019 57),Z6839,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5081 u84 84),Z7742,(R (R u76 Z594 76) u108 108)⟩,⟨Z1391,(R (R Z5630 u96 96) u124 124),Z1391,Z1391⟩,⟨Z2413,Z6264,Z2413,Z2413⟩,⟨Z3378,(R Z6987 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5181 u84 84) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1627 u30 30),Z5757,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2623,(R Z6434 u108 108),Z2623,Z2623⟩,⟨Z3595,(R Z7168 u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R Z7243 u104 104),(R u1 Z13 1)⟩,⟨Z811,(R Z5275 u124 124),Z811,Z811⟩,⟨Z1743,Z5799,Z1743,Z1743⟩,⟨Z2666,Z6536,Z2666,Z2666⟩⟩,⟨⟨Z287,Z3862,(R Z7393 u108 108),Z287⟩,⟨Z990,(R Z5432 u96 96),Z990,Z990⟩,⟨Z1959,Z5988,Z1959,Z1959⟩,⟨(R Z2874 u87 87),Z6712,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4989 u96 96) u124 124),Z7582,(R Z464 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5565 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6152 u104 104),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6898,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5115 u36 36) u84 84) u96 96),(R Z7779 u99 99),(R Z646 u69 69)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z5652 u96 96) u124 124) u127 127),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2461,(R Z6322 u99 99),Z2461,Z2461⟩,⟨Z3443,Z7025,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3715,Z7264,(R (R u65 Z34 65) u69 69)⟩,⟨Z879,(R Z5343 u96 96),Z879,Z879⟩,⟨Z1779,Z5828,Z1779,Z1779⟩,⟨Z2698,(R Z6576 u99 99),Z2698,Z2698⟩⟩,⟨⟨(R u7 Z314 7),(R Z4441 u96 96),(R Z7449 u108 108),(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5456,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6024,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6764,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z491,(R Z5028 u127 127),Z7695,Z491⟩,⟨Z1336,(R (R Z5589 u36 36) u96 96),Z1336,Z1336⟩,⟨Z2323,Z6192,Z2323,Z2323⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6923,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z682,(R (R Z5135 u36 36) u84 84),(R (R Z7824 u99 99) u104 104),Z682⟩,⟨(R Z1547 u96 96),(R Z5687 u36 36),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2541 121),Z6360,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,Z7066,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R Z7284 u104 104),(R u65 Z66 65)⟩,⟨Z917,(R Z5380 u124 124),Z917,Z917⟩,⟨Z1877,(R Z5851 u127 127),Z1877,Z1877⟩,⟨(R u126 Z2800 126),(R (R Z6634 u99 99) u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4646 u127 127),(R Z7473 u99 99),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5501 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z6068,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z6796,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z545,(R (R Z5056 u124 124) u127 127),(R Z7725 u104 104),Z545⟩,⟨Z1376,(R Z5614 u96 96),Z1376,Z1376⟩,⟨(R u126 Z2384 126),Z6230,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3339,Z6949,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z714 7),(R Z5162 u84 84),(R (R Z7845 u104 104) u108 108),(R u7 Z714 7)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5717,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2596,Z6406,Z2596,Z2596⟩,⟨Z3564,(R Z7124 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3806,(R Z7316 u108 108),(R Z164 u36 36)⟩,⟨Z974,(R Z5415 u124 124),Z974,Z974⟩,⟨Z1918,(R (R Z5872 u124 124) u127 127),Z1918,Z1918⟩,⟨Z2832,(R (R Z6674 u104 104) u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),(R Z4939 u96 96),Z7523,(R u1 Z398 1)⟩,⟨Z1207,(R (R Z5520 u96 96) u127 127),Z1207,Z1207⟩,⟨(R (R Z2162 u46 46) u58 58),Z6110,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6847,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5085 u84 84),(R (R Z7749 u99 99) u104 104),(R (R u76 Z598 76) u108 108)⟩,⟨Z1395,(R Z5635 u96 96),Z1395,Z1395⟩,⟨Z2426,(R Z6274 u104 104),Z2426,Z2426⟩,⟨Z3385,Z6995,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5186 u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z5767 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,Z6444,Z2634,Z2634⟩,⟨Z3619,Z7179,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3679,(R Z7250 u99 99),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z5305 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,Z5804,Z1750,Z1750⟩,⟨Z2671,Z6546,Z2671,Z2671⟩⟩,⟨⟨Z293,Z3875,(R Z7407 u108 108),Z293⟩,⟨(R u85 Z1056 85),(R Z5436 u96 96),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z1973 u104 104),Z5996,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,Z6717,Z2878,Z2878⟩⟩,⟨⟨Z472,(R Z4999 u36 36),Z7589,Z472⟩,⟨Z1302,Z5577,Z1302,Z1302⟩,⟨(R Z2241 u99 99),Z6162,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3204 126),Z6902,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5119 u84 84) u96 96),(R Z7789 u104 104),(R Z651 u69 69)⟩,⟨(R u85 Z1481 85),(R Z5663 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u64 Z2474 64),(R Z6330 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3451,(R Z7032 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,Z7269,(R u1 Z38 1)⟩,⟨Z897,(R Z5347 u96 96),Z897,Z897⟩,⟨(R Z1790 u36 36),Z5832,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2717 u84 84) u124 124),(R Z6586 u108 108),(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4463 u96 96) u124 124),(R Z7456 u104 104),(R u71 Z319 71)⟩,⟨(R u85 Z1106 85),(R Z5463 u127 127),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u71 Z2019 71),Z6032,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R Z6775 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z517 u12 12),Z5037,(R Z7701 u108 108),(R Z517 u12 12)⟩,⟨Z1340,(R (R (R Z5596 u36 36) u96 96) u124 124),Z1340,Z1340⟩,⟨Z2332,Z6202,Z2332,Z2332⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6932,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z692,(R (R Z5146 u84 84) u124 124),(R (R Z7828 u99 99) u108 108),Z692⟩,⟨Z1557,(R Z5695 u36 36),Z1557,Z1557⟩,⟨(R u121 Z2548 121),Z6368,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3509,Z7073,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R Z7289 u108 108),(R u65 Z70 65)⟩,⟨Z940,(R Z5388 u124 124),Z940,Z940⟩,⟨Z1893,(R Z5856 u127 127),Z1893,Z1893⟩,⟨(R u126 Z2809 126),(R Z6642 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4730 u124 124) u127 127),(R Z7481 u104 104),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5506 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6078,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z6804,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5071 u84 84) u124 124),Z7732,(R u76 Z577 76)⟩,⟨Z1381,(R Z5618 u96 96),Z1381,Z1381⟩,⟨(R u126 Z2391 126),Z6238,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z6958,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),(R Z5169 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1611,(R Z5731 u127 127),Z1611,Z1611⟩,⟨Z2607,Z6416,Z2607,Z2607⟩,⟨Z3570,Z7151,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3823,(R Z7349 u108 108),(R u76 Z185 76)⟩,⟨Z978,Z5420,Z978,Z978⟩,⟨(R Z1922 u69 69),Z5960,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2838,(R Z6682 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z422 65),Z4955,(R Z7527 u108 108),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5537,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2185 u108 108),Z6118,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3033 57),Z6885,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,(R (R Z5089 u84 84) u96 96),(R Z7753 u99 99),Z615⟩,⟨Z1401,(R Z5640 u96 96),Z1401,Z1401⟩,⟨Z2432,Z6284,Z2432,Z2432⟩,⟨Z3412,Z7001,Z3412,Z3412⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5192 u84 84) u124 124) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),Z5774,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,Z6500,Z2643,Z2643⟩,⟨Z3635,Z7193,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,Z7254,(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5325 u124 124),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1755,(R Z5810 u127 127),Z1755,Z1755⟩,⟨Z2679,(R Z6554 u108 108),Z2679,Z2679⟩⟩,⟨⟨(R Z297 u69 69),(R Z4150 u84 84),Z7435,(R Z297 u69 69)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u87 87),(R Z5440 u96 96),(R (R u85 (R Z1072 u69 69) 85) u87 87),(R (R u85 (R Z1072 u69 69) 85) u87 87)⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R u64 Z2887 64),Z6732,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5010 u124 124),(R Z7593 u108 108),(R u76 Z479 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5581,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2254,Z6170,Z2254,Z2254⟩,⟨(R u126 Z3208 126),Z6911,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z657,(R (R Z5123 u84 84) u96 96),(R Z7811 u104 104),Z657⟩,⟨(R u85 Z1490 85),(R Z5672 u36 36),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6340,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3469,(R Z7048 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R (R Z7274 u99 99) u108 108),(R u1 Z42 1)⟩,⟨Z909,(R (R Z5351 u96 96) u127 127),Z909,Z909⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5836 u127 127),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6596,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4501 u36 36),(R Z7463 u104 104),(R u71 Z329 71)⟩,⟨(R u85 Z1110 85),Z5483,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R Z2052 u36 36),Z6040,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6783,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z522 76),Z5047,(R (R Z7713 u99 99) u104 104),(R u76 Z522 76)⟩,⟨Z1349,(R Z5602 u96 96),Z1349,Z1349⟩,⟨Z2342,(R Z6214 u104 104),Z2342,Z2342⟩,⟨Z3317,Z6937,Z3317,Z3317⟩⟩,⟨⟨Z701,(R Z5151 u84 84),(R Z7832 u99 99),Z701⟩,⟨Z1566,(R (R Z5700 u36 36) u124 124),Z1566,Z1566⟩,⟨Z2563,Z6378,Z2563,Z2563⟩,⟨Z3531,Z7084,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,Z7297,(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z5397,Z958,Z958⟩,⟨Z1899,(R (R Z5862 u124 124) u127 127),Z1899,Z1899⟩,⟨(R u126 Z2816 126),(R Z6652 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4909 u36 36) u84 84),Z7490,(R u71 Z363 71)⟩,⟨Z1191,(R Z5511 u96 96),Z1191,Z1191⟩,⟨(R u121 Z2126 121),(R Z6086 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),Z6816,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5077 u84 84),(R Z7736 u104 104),(R u76 Z584 76)⟩,⟨Z1387,(R (R Z5623 u96 96) u124 124),Z1387,Z1387⟩,⟨Z2402,Z6254,Z2402,Z2402⟩,⟨Z3372,Z6965,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),(R Z5173 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u64 Z1615 64),(R Z5748 u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2612,(R Z6424 u99 99),Z2612,Z2612⟩,⟨Z3585,(R Z7157 u99 99),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R Z7365 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,Z5424,Z982,Z982⟩,⟨Z1928,Z5968,Z1928,Z1928⟩,⟨Z2848,(R Z6690 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),(R Z4977 u124 124),Z7531,(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5549 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R u121 Z3060 121),Z6890,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z625,(R Z5095 u84 84),(R Z7761 u104 104),Z625⟩,⟨Z1409,(R Z5644 u96 96),Z1409,Z1409⟩,⟨(R Z2448 u127 127),Z6296,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3420,Z7014,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z785 76),(R Z5220 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,(R Z5784 u124 124),Z1712,Z1712⟩,⟨Z2652,Z6512,Z2652,Z2652⟩,⟨Z3644,(R Z7198 u108 108),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40022 ok40022)
