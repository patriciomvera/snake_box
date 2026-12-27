import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s37969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 7453286321284087955464) (lf 57349)) (node (lf 86322065875085) (lf 878301994170105896) (lf 7453376416366379712562) (lf 86322065875085)) (node (lf 16980123837) (lf 9298239960631389061144) (lf 16980123837) (lf 16980123837)) (node (lf 1908965) (lf 8855401042256591503444) (lf 1908965) (lf 1908965))) (node (node (lf 22541666230281) (lf 3424567) (lf 846753699786588172) (lf 22541666230281)) (node (lf 1466531) (lf 107215269232704) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 837761893560320040) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 1004392886789505044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723143) (lf 3490145) (lf 8707709960891962720276) (lf 5301723143)) (node (lf 837765199679471754) (lf 702640711807500304) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206032956583854226) (lf 1116994970222805036) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 1004413778987139114) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295474325) (lf 963859940119330832) (lf 127554489745446) (lf 14295474325)) (node (lf 65424633258007) (lf 819738698689380376) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675162) (lf 7896161326730020814902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227422780) (lf 1004413780731969604) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1204359) (lf 3375377) (lf 6051198665889813790732) (lf 1204359)) (node (lf 8117414157133615939724) (lf 13086851116) (lf 990899676335603768) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 954848888547016732) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 1004392885984198664) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001391241) (lf 3506497) (lf 8117450174931155845132) (lf 92919001391241)) (node (lf 88859811084653856798556166) (lf 116559171977292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 9150404808059149271080) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 909832138022010900) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10035172900632860393480) (lf 3408241) (lf 93469494558756) (lf 10035172900632860393480)) (node (lf 11068532865973856059404) (lf 927820693310373904) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295916741) (lf 1117005965339246636) (lf 14295916741) (lf 14295916741)) (node (lf 2072805) (lf 14094426194) (lf 2072805) (lf 2072805))) (node (node (lf 14429642887) (lf 89620398571544) (lf 1062942977796014122) (lf 14429642887)) (node (lf 35737953558553) (lf 7895990173451506008088) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 8855392020763685584954) (lf 8389369885) (lf 8389369885)) (node (lf 16980353213) (lf 1004418179181199434) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 7748371178268217606156) (lf 4630618117)) (node (lf 1564827) (lf 878307492130979886) (lf 8707755018878469062716) (lf 1564827)) (node (lf 1728707) (lf 7822257242551085383708) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 945860934235734024) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476885643) (lf 3195211) (lf 90169885884436) (lf 11476885643)) (node (lf 22542605918217) (lf 1080980469741125716) (lf 22542605918217) (lf 22542605918217)) (node (lf 1504245711217672206) (lf 1116985074618302504) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16040911055) (lf 105014366765092) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 3473789) (lf 7305712384087305895972) (lf 10134659219)) (node (lf 1466419) (lf 7896161305839299887120) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 7822257252446690033710) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 1004413779524010034) (lf 16577781943) (lf 16577781943))) (node (node (lf 87971199107220) (lf 981891931351760920) (lf 15838576696) (lf 87971199107220)) (node (lf 94902964506261946789871642) (lf 8855274908481676066840) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 8855392024062220468288) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 630578718380752904) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3195179) (lf 7453250294686092181516) (lf 4764803079)) (node (lf 532513) (lf 954863187500105782) (lf 8560280150977884684358) (lf 532513)) (node (lf 14430101703) (lf 1116978477548535836) (lf 14430101703) (lf 14430101703)) (node (lf 16712016041) (lf 105012756152332) (lf 16712016041) (lf 16712016041))) (node (node (lf 86321394720907) (lf 3277139) (lf 115458653700116) (lf 86321394720907)) (node (lf 1044928033423917192) (lf 1135043456478969976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 50033483997203) (lf 9298275998224501112872) (lf 50033483997203) (lf 50033483997203)) (node (lf 141303419347177) (lf 14966636582) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182981046450943836164) (lf 756694357259911184) (lf 8560172045895129923620) (lf 10182981046450943836164)) (node (lf 12685041813) (lf 8855139800492854706200) (lf 12685041813) (lf 12685041813)) (node (lf 991257) (lf 9298276001523035996206) (lf 991257) (lf 991257)) (node (lf 8255135803) (lf 122609640030264) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 927831143905607708) (lf 120959567364166) (lf 12550627467)) (node (lf 68723839311931) (lf 1116976278525280280) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 1135023662652096588) (lf 1990887) (lf 1990887)) (node (lf 1056881) (lf 8707610875103090622472) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 846751500763332616) (lf 548869)) (node (lf 121506572230797) (lf 92369916100648) (lf 7748542335944778924082) (lf 121506572230797)) (node (lf 532543) (lf 6862945485923151052828) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 9298239993616737894484) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740061028098481635332) (lf 3277113) (lf 990868890009927692) (lf 9740061028098481635332)) (node (lf 10773096719422698307588) (lf 963877535526600768) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233316286277107722) (lf 954855485616783400) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722662957) (lf 12819005460) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11745239183) (lf 3195235) (lf 8117450179329202356244) (lf 11745239183)) (node (lf 8633913991695749628042) (lf 756683905188560912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933445) (lf 954868679756480556) (lf 5704933445) (lf 5704933445)) (node (lf 16712098005) (lf 1044940128319766570) (lf 16712098005) (lf 16712098005))) (node (node (lf 3691192343) (lf 1080953530431176720) (lf 8117414160427787976742) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 927825091356885016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869909) (lf 9298140897932261146678) (lf 6241869909) (lf 6241869909)) (node (lf 16980599021) (lf 1044942878508122180) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1335435) (lf 3522833) (lf 7453151215494289850380) (lf 1335435)) (node (lf 270351) (lf 116561319460908) (lf 1062960569982206008) (lf 270351)) (node (lf 140750441922748) (lf 1134992876326191132) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 14966390792) (lf 15638257831) (lf 15638257831))) (node (node (lf 6198790635083801870468) (lf 3195205) (lf 7748524300655548481548) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 131954482479180) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710733) (lf 8855274917277769089064) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 990896931314827284) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971768328) (lf 3506545) (lf 8117333094534983532580) (lf 1224996691971768328)) (node (lf 61026049810471) (lf 1116971880478507024) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330671253) (lf 1117009263874179116) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 15570821224) (lf 2023543) (lf 2023543))) (node (node (lf 1677910025) (lf 819744752580083736) (lf 103366038880306) (lf 1677910025)) (node (lf 66524279136281) (lf 7084369463003828371480) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718491165) (lf 9298276008120105762874) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 990907379560972370) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 6272640659568023879692) (lf 9463472261)) (node (lf 1826967) (lf 954858789453594670) (lf 8117513251714218213436) (lf 1826967)) (node (lf 11953940561512599404548) (lf 864776895462899740) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803303) (lf 1044940126038065160) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3342667) (lf 7748371182666264117268) (lf 1155085)) (node (lf 57727112241161) (lf 981902379597906006) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714443) (lf 9298086847040151207976) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 891817740586237988) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 3383707) (lf 8560090981101837107236) (lf 12013723795)) (node (lf 63225878437907) (lf 9150548910053085855760) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951382) (lf 9150449847353957941294) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440295481) (lf 1004423675128807474) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269787) (lf 1134996726496591896) (lf 115461338054716) (lf 1269787)) (node (lf 103916399648939) (lf 7600923333064909127704) (lf 103916399648939) (lf 103916399648939)) (node (lf 827427) (lf 9150566950839874437184) (lf 827427) (lf 827427)) (node (lf 2023615) (lf 8707493781512778776584) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 97865930522636) (lf 10134560903)) (node (lf 10805780625) (lf 878307492936286266) (lf 8707908148962381332554) (lf 10805780625)) (node (lf 1630405) (lf 8855392004271011168284) (lf 1630405) (lf 1630405)) (node (lf 7315742763) (lf 1004410478438940684) (lf 7315742763) (lf 7315742763))) (node (node (lf 79174300680324) (lf 3178841) (lf 7231925398996240449556) (lf 79174300680324)) (node (lf 1400875) (lf 684626311150501904) (lf 1400875) (lf 1400875)) (node (lf 63228026183699) (lf 1116988373152940076) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153054011731837160) (lf 1004413778718703654) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235091) (lf 783715955024183312) (lf 8560280132286187012132) (lf 117108257235091)) (node (lf 1466517) (lf 6715371531134182948888) (lf 1466517) (lf 1466517)) (node (lf 67626206978123) (lf 9297996782744185028662) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 129755190755384) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 981891931620196380) (lf 127556905664586) (lf 1286173)) (node (lf 35738221912093) (lf 9150512885654113337368) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925315) (lf 1117012562409111628) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 97865662087176) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 8560136001704948105224) (lf 155659)) (node (lf 121506840682637) (lf 1116999921246863400) (lf 8560280139982768406578) (lf 121506840682637)) (node (lf 1581247) (lf 7822176177757792567324) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 9298276023513268551766) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454791) (lf 3506491) (lf 7305757406889440149516) (lf 92918464454791)) (node (lf 10773348923200854310916) (lf 1080971125838446656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206509461643) (lf 1116985074618040360) (lf 129206509461643) (lf 129206509461643)) (node (lf 68726792233005) (lf 1004400583371014164) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 3178857) (lf 8117513229723985657876) (lf 11745222791)) (node (lf 33538124898317) (lf 7822176171160722800656) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734814781461) (lf 113254932774956) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990869) (lf 1826872) (lf 1990869) (lf 1990869))) (node (node (lf 5838921751) (lf 1134996725959720976) (lf 103365502009386) (lf 5838921751)) (node (lf 135801968418967) (lf 1080947480969183256) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605901) (lf 7822284280641524072506) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067180221) (lf 1004413780866187334) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 6272631652368769122316) (lf 7158066364012550996100)) (node (lf 10551816850932691550222) (lf 131952334995500) (lf 1062977062656868408) (lf 10551816850932691550222)) (node (lf 1597507) (lf 9297942725255005323292) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 122604673761288) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885902347) (lf 3342661) (lf 7748542315054057996300) (lf 2885902347)) (node (lf 127005875364007) (lf 954876383787122766) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468941) (lf 7822284270745919422504) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 1062972117538930708) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940489) (lf 3424633) (lf 107763145932836) (lf 9731940489)) (node (lf 96218744414351) (lf 7084369458605781860368) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1135024762163740716) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 105015306289202) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 878307490654584856) (lf 129754318340146) (lf 3825410069)) (node (lf 66524279021593) (lf 7896026202248525037592) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053717661) (lf 981890277923455040) (lf 139103053717661) (lf 139103053717661)) (node (lf 14093889000144529899582) (lf 1062972121699680338) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 8560036924712169029644) (lf 10000375941)) (node (lf 2214830097) (lf 981880387217866798) (lf 7453376426261984362564) (lf 2214830097)) (node (lf 14295801989) (lf 8855301932278463594524) (lf 14295801989) (lf 14295801989)) (node (lf 15638257833) (lf 860277698176778252) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957921293) (lf 3490125) (lf 6567806583544469602324) (lf 24740957921293)) (node (lf 57728185999369) (lf 1135024766928781398) (lf 57728185999369) (lf 57728185999369)) (node (lf 1974479) (lf 9298113868637915480104) (lf 1974479) (lf 1974479)) (node (lf 13577380161132323242088) (lf 945860936114782244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161436819) (lf 3539327) (lf 990882084149461028) (lf 14161436819)) (node (lf 12550856883) (lf 6420169582758764707864) (lf 12550856883) (lf 12550856883)) (node (lf 8120885333) (lf 7822347324439237607470) (lf 8120885333) (lf 8120885333)) (node (lf 16712130793) (lf 122608163455032) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107127827) (lf 107212853051420) (lf 108864805060676) (lf 6107127827)) (node (lf 7010609527555859234970) (lf 8855301930079440338968) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942115) (lf 9298276011418640646208) (lf 942115) (lf 942115)) (node (lf 2105473) (lf 8707529810309797806088) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3408175) (lf 108861046964236) (lf 11208417415)) (node (lf 1335331) (lf 963877535123947578) (lf 1335331) (lf 1335331)) (node (lf 1630345) (lf 9150548916650155622428) (lf 1630345) (lf 1630345)) (node (lf 16846266603) (lf 945860934504169484) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3391835) (lf 8117369114535909539860) (lf 1171471)) (node (lf 32438747488267) (lf 7822104113566684741648) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953392339) (lf 100060658843692) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 12819185706) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657349) (lf 878304191582781456) (lf 6567806593440074252326) (lf 86321931657349)) (node (lf 1351829) (lf 7600815246673852039192) (lf 1351829) (lf 1351829)) (node (lf 121510733439179) (lf 8855301946572114755638) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 891817742196850748) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 1116999920441557020) (lf 129756465823826) (lf 51131384569877)) (node (lf 11658900734477227884572) (lf 9298113859841822457880) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 8929278100447367282850) (lf 1135043453861691468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 108860778528776) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 8707773004689676255240) (lf 1204357)) (node (lf 121508719730829) (lf 102265520603180) (lf 1044938474622779448) (lf 121508719730829)) (node (lf 1581121) (lf 9297915703657241051164) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1004379691844468744) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 3375425) (lf 8707709956493916209164) (lf 9731907717)) (node (lf 1368103) (lf 1135014321366990912) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 6863008542915004121128) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 882810540257738772) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 3244397) (lf 8707908119275567382548) (lf 1187857)) (node (lf 59927477723173) (lf 783705503087034384) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995510293) (lf 131948912148524) (lf 51132995510293) (lf 51132995510293)) (node (lf 16711983317) (lf 13289119814) (lf 16711983317) (lf 16711983317))) (node (node (lf 14429659287) (lf 702645109250031640) (lf 129753781469226) (lf 14429659287)) (node (lf 1107989974220161174) (lf 6862972505321892069400) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369941) (lf 1080966172667117626) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 1004423676470984774) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 6936714439023520940044) (lf 2483101701)) (node (lf 1564833) (lf 138551552344108) (lf 8117450201319434911804) (lf 1564833)) (node (lf 680003) (lf 9150404801462079504412) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 891817738707189768) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3260743) (lf 8707809035685718540300) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 1117005970372755534) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285601103884) (lf 954855485617045544) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194319) (lf 12819136548) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3219847) (lf 120957285662756) (lf 3422724115)) (node (lf 1071961176664260774) (lf 9150449830861283524624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839052823) (lf 1135043453861691436) (lf 5839052823) (lf 5839052823)) (node (lf 16712130743) (lf 1004410480989077554) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 927848735823216664) (lf 13556596792) (lf 84122774184073)) (node (lf 33539064487979) (lf 7084387477402337886232) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944732) (lf 7822347334334842257472) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105567) (lf 6051162634893771505672) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 765688906225369100) (lf 13221666949)) (node (lf 4362346521) (lf 1135002774548742190) (lf 8560280149878373056580) (lf 4362346521)) (node (lf 12027736550504854511682) (lf 954848888547278876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241449) (lf 12818939916) (lf 15638241449) (lf 15638241449))) (node (node (lf 42334217805837) (lf 3490127) (lf 103364025614356) (lf 42334217805837)) (node (lf 128104447402121) (lf 1135026965952036954) (lf 128104447402121) (lf 128104447402121)) (node (lf 16107815056) (lf 8855419032465845207080) (lf 16107815056) (lf 16107815056)) (node (lf 1657395039200706664) (lf 1044940127917113380) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 46731190542357) (lf 734170311808974864) (lf 8560136017098110894116) (lf 46731190542357)) (node (lf 16308986035) (lf 702645109854011416) (lf 16308986035) (lf 16308986035)) (node (lf 8120885273) (lf 9150539919346505515054) (lf 8120885273) (lf 8120885273)) (node (lf 8389615707) (lf 122608834625592) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 864780749122306076) (lf 127556503011396) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 954846689524023320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 963886874261880908) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 738665109437841416) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122313) (lf 3162419) (lf 127552744914956) (lf 1122313)) (node (lf 417827) (lf 1135009371618508858) (lf 417827) (lf 417827)) (node (lf 15637979273) (lf 9298239962830412316700) (lf 15637979273) (lf 15637979273)) (node (lf 16040943787) (lf 1044940126306500620) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3375457) (lf 945837291111645204) (lf 5301739535)) (node (lf 102816082649227) (lf 9297843639466133225488) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410819158163) (lf 864793387331960876) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990867) (lf 882810541734133802) (lf 1990867) (lf 1990867))) (node (node (lf 117108257235077) (lf 927831143100301328) (lf 11140530214) (lf 117108257235077)) (node (lf 31339772796951) (lf 8855193843688383250456) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410684874907) (lf 1116992771199696950) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019261) (lf 1044940129527726140) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736280084) (lf 92369915838504) (lf 846774590507515954) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 9298122867041077215256) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 9298113889528636407886) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 127552476479496) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 7748434226463977652232) (lf 90117)) (node (lf 103914386186389) (lf 837761900606865448) (lf 7748524321546269409330) (lf 103914386186389)) (node (lf 139101174472861) (lf 9298275989428408090648) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241477) (lf 9150548947436481200212) (lf 15638241477) (lf 15638241477))) (node (node (lf 79790579942186610048679940) (lf 3506487) (lf 882782497342423052) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 927847087293972544) (lf 1351717) (lf 1351717)) (node (lf 43435877294091) (lf 864783491727196200) (lf 43435877294091) (lf 43435877294091)) (node (lf 1941613) (lf 1004393986301149204) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3514795) (lf 7305793440084505690132) (lf 5301985295)) (node (lf 1053944579064422562) (lf 7822122127965194256400) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056095482002) (lf 1135009369000722476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 945860936517435434) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 963877532305375248) (lf 129753513033766) (lf 14295408773)) (node (lf 65424633159703) (lf 837753097467297816) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 8855392018564662329398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 945863686705791044) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335431) (lf 3408145) (lf 81373255860236) (lf 1335431)) (node (lf 8117414155484147122316) (lf 113260637044780) (lf 1044942872669356088) (lf 8117414155484147122316)) (node (lf 11806492703664705601568) (lf 963856087935975452) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 1004393985495842824) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268844169) (lf 3522881) (lf 8560172032700990390284) (lf 10268844169)) (node (lf 88859811120682653817520134) (lf 116561319460940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 9297978760649094119464) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573168874) (lf 1004413777510744084) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1224988445433233416) (lf 3441009) (lf 765702100364902436) (lf 1224988445433233416)) (node (lf 11068532865973856010252) (lf 954842291477250064) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 117112149942421) (lf 1135020364117164076) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072789) (lf 14966997074) (lf 2072789) (lf 2072789))) (node (node (lf 14429905047) (lf 107212584615960) (lf 8117414162626811232298) (lf 14429905047)) (node (lf 66524816023607) (lf 9150368770466037219352) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556749) (lf 9150539925943575281722) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104127525053) (lf 1004423676739420234) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 8117306059743079727116) (lf 2483200005)) (node (lf 1826971) (lf 95668450983982) (lf 7748542341442337062972) (lf 1826971)) (node (lf 1613893) (lf 8855274910680699322396) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 1004418174752014344) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624369291) (lf 3244363) (lf 6567779561946705330196) (lf 13624369291)) (node (lf 57727112241189) (lf 1080980471888609364) (lf 57727112241189) (lf 57727112241189)) (node (lf 1504262753983479822) (lf 1134999473396219944) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16040911023) (lf 122606552809508) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 3506557) (lf 7453286336677250744356) (lf 10403094675)) (node (lf 32439284424723) (lf 8855391997673941401616) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116066455) (lf 9297996778346138517550) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 945860937054306354) (lf 16577650871) (lf 16577650871))) (node (node (lf 84122707067016) (lf 1080971123154092056) (lf 107764756545596) (lf 84122707067016)) (node (lf 94905178124558541550665770) (lf 9150422813661565763608) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193522637176864) (lf 9150539929242110165056) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056383) (lf 7231754255613330292744) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 7748398199865981878284) (lf 4764852231)) (node (lf 10805813401) (lf 1116999922186387510) (lf 8707809069770579001418) (lf 10805813401)) (node (lf 15503909063) (lf 1134992876326453276) (lf 15503909063) (lf 15503909063)) (node (lf 9150666052579048063144) (lf 122604942196748) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 86321394720901) (lf 3293523) (lf 120956211920916) (lf 86321394720901)) (node (lf 1044928033423917192) (lf 1135043458626453624) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 63227623530515) (lf 864786790262095916) (lf 63227623530515) (lf 63227623530515)) (node (lf 16175177961) (lf 1004400584578973734) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182981046451145187332) (lf 878294295977984016) (lf 8707745998485074772004) (lf 10182981046451145187332)) (node (lf 1548467) (lf 9150287705672744402968) (lf 1548467) (lf 1548467)) (node (lf 1549304248285167640) (lf 7084387493895012302902) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980599027) (lf 120959097602104) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 954870333855924252) (lf 127556637229126) (lf 14698111115)) (node (lf 33539064438813) (lf 1134990677303197720) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892547) (lf 981902372551442508) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 93467615510536) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 90119) (lf 3482023) (lf 882780298319167496) (lf 90119)) (node (lf 88521223348365) (lf 963877533915988008) (lf 8560199075189475590194) (lf 88521223348365)) (node (lf 516155) (lf 7084306414808068325404) (lf 516155) (lf 516155)) (node (lf 15906676901) (lf 9150566962934502342742) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740061028098951421958) (lf 3359035) (lf 1044912086343680012) (lf 9740061028098951421958)) (node (lf 10773348923201055662114) (lf 981890282822516800) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 99740291233317385788735498) (lf 963862685005742120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 14966489108) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892722831) (lf 3260771) (lf 8560172037099036901396) (lf 13892722831)) (node (lf 33538124898341) (lf 6715371526736136437776) (lf 33538124898341) (lf 33538124898341)) (node (lf 5704933397) (lf 1080969471201902636) (lf 5704933397) (lf 5704933397)) (node (lf 2040051) (lf 1062972119015325738) (lf 2040051) (lf 2040051))) (node (node (lf 5838675991) (lf 1080971122617221136) (lf 8707908129171172032550) (lf 5838675991)) (node (lf 93696104730988573316399126) (lf 954846689523761176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241869901) (lf 9150666024534118629430) (lf 6241869901) (lf 6241869901)) (node (lf 16980599005) (lf 1062957277017636932) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1597579) (lf 3391763) (lf 8117234002149041668108) (lf 1597579)) (node (lf 221199) (lf 117658683621420) (lf 990907372917112888) (lf 221199)) (node (lf 1153027620231151776) (lf 783712102170083356) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911047) (lf 860285394489851912) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3227973) (lf 8117459182130410602508) (lf 1138699)) (node (lf 100616656707719) (lf 136352529055820) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625468997) (lf 9150422822457658785832) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 1004423673115541524) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956877) (lf 3539313) (lf 97867541135396) (lf 9731956877)) (node (lf 11142112669538808283150) (lf 1134986279256424464) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832803989) (lf 1135023662652096556) (lf 14832803989) (lf 14832803989)) (node (lf 8121147479) (lf 15571083368) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797333) (lf 878301993096364056) (lf 107764085456946) (lf 2214797333)) (node (lf 35737953443865) (lf 819738700165857304) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766869) (lf 927847081589702720) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 1004423677276291154) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 91268860657676) (lf 10000343173)) (node (lf 1826959) (lf 954870335063883822) (lf 8707809062073997606972) (lf 1826959)) (node (lf 11953940565910645915652) (lf 7600923335263932383260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 1062954524547579912) (lf 16175145191) (lf 16175145191))) (node (node (lf 15944059559947) (lf 3375437) (lf 91269397528596) (lf 15944059559947)) (node (lf 31338833158153) (lf 1080981571400237142) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197967) (lf 7896161319033439420456) (lf 13893197967) (lf 13893197967)) (node (lf 62129856946281) (lf 1004411579561197604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 3408255) (lf 846766893926121508) (lf 14161207443)) (node (lf 11289668611578869858322) (lf 9298275985030361579536) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108007568553853078) (lf 927837185985052718) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147449) (lf 1044940128856637490) (lf 8121147449) (lf 8121147449))) (node (node (lf 3959660571) (lf 1135014318682636312) (lf 120958896275516) (lf 3959660571)) (node (lf 138001394393259) (lf 7822284261949826400280) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 9298140903429819285568) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 81372987424776) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 9395699724) (lf 11208302727)) (node (lf 12953329817) (lf 102265520750650) (lf 8560280157574954451026) (lf 12953329817)) (node (lf 15637995717) (lf 9150539909450900865052) (lf 15637995717) (lf 15637995717)) (node (lf 8255266891) (lf 891817738975625228) (lf 8255266891) (lf 8255266891))) (node (node (lf 85771571798154) (lf 3211609) (lf 7305712375291212873748) (lf 85771571798154)) (node (lf 32438747504683) (lf 6715299469142098378768) (lf 32438747504683) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 1135002771930857516) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 1004418176765280294) (lf 1990771) (lf 1990771))) (node (node (lf 10537312403) (lf 819744752043212816) (lf 8707854084876131860516) (lf 10537312403)) (node (lf 12684927125) (lf 6862945483724127797272) (lf 12684927125) (lf 12684927125)) (node (lf 12765561280206010400794) (lf 864791189114060854) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846315739) (lf 129757338239032) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 1080953531236483100) (lf 129755928952906) (lf 15944730714125)) (node (lf 68723839311917) (lf 7896161310237346398232) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925283) (lf 1135026961187029068) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 9127264264) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 8707709954294892953608) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 1134999476013858856) (lf 8707854092572713254962) (lf 103914386137229)) (node (lf 1564859) (lf 8043537106642709839900) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 9298276025712291807322) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325703) (lf 3522875) (lf 7453331359479384997900) (lf 92919001325703)) (node (lf 11342749829) (lf 1116998271643877440) (lf 11342749829) (lf 11342749829)) (node (lf 129207314768011) (lf 1134999473395957800) (lf 129207314768011) (lf 129207314768011)) (node (lf 110016824881924623630630988) (lf 105013293023252) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892706439) (lf 3211625) (lf 8707809040083765051412) (lf 13892706439)) (node (lf 59927477723179) (lf 8855193839290336739344) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241820741) (lf 116553870311468) (lf 6241820741) (lf 6241820741)) (node (lf 16980582629) (lf 12819333180) (lf 16980582629) (lf 16980582629))) (node (node (lf 10268893331) (lf 1135014318145765392) (lf 107763548586026) (lf 10268893331)) (node (lf 135801968320663) (lf 1116976278525018136) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398229021) (lf 9150449853951027707962) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050861) (lf 945864786217418822) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1089541) (lf 3293461) (lf 90169349013516) (lf 1089541)) (node (lf 1319067) (lf 136350381572140) (lf 7305793462074738245692) (lf 1319067)) (node (lf 565315) (lf 6863008536317934354460) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 860290892048072712) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3162439) (lf 8117477196528920117260) (lf 5033517067)) (node (lf 6715398561535624495238) (lf 963883583041880142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249052438445024641036) (lf 8855301938875533361192) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449731119) (lf 1004393987374891044) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 3449251) (lf 108862657576996) (lf 10805715085)) (node (lf 131403384971431) (lf 9150404794865009737744) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839151175) (lf 1080983764853276716) (lf 5839151175) (lf 5839151175)) (node (lf 16712130803) (lf 122607492333618) (lf 16712130803) (lf 16712130803))) (node (node (lf 3825475609) (lf 83567984271384) (lf 12616958008) (lf 3825475609)) (node (lf 11511308765289750265880) (lf 8855256894083166552088) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138553297944788) (lf 1080969471202000960) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105595) (lf 1062972122370768988) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 8707610877302113878028) (lf 11074117765)) (node (lf 4362346525) (lf 1080959579020197934) (lf 8707755023276515573828) (lf 4362346525)) (node (lf 1026937276495052932) (lf 9150449837458353291292) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145189) (lf 1004392886252634124) (lf 16175145189) (lf 16175145189))) (node (node (lf 42333143965709) (lf 3359055) (lf 765693304271880212) (lf 42333143965709)) (node (lf 10920724715757726105608) (lf 1080983768276009050) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695889) (lf 8855401018067335692328) (lf 1695889) (lf 1695889)) (node (lf 1657386792662171752) (lf 1004418176631062564) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7748434236364146507923) (lf 89619861889040) (lf 1044925280483213348) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 6715317487938654404632) (lf 12282388627) (lf 12282388627)) (node (lf 5839167513) (lf 7896161322331974303790) (lf 5839167513) (lf 5839167513)) (node (lf 17249018089) (lf 107764957872184) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107389979) (lf 783715955829489692) (lf 111063828348996) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 9150449835259330035736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 954876376337989708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 6272631650169745866760) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 111060070252556) (lf 13355901063)) (node (lf 303139) (lf 981886984287633466) (lf 303139) (lf 303139)) (node (lf 15637995657) (lf 9150566931048665137180) (lf 15637995657) (lf 15637995657)) (node (lf 15906726091) (lf 1004418175020449804) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973579) (lf 3473755) (lf 8560090972305744085012) (lf 1140973579)) (node (lf 90068884478223274941366282) (lf 7895891089861657165840) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092925651) (lf 954863182198259756) (lf 133605092925651) (lf 133605092925651)) (node (lf 13651140118578511626290) (lf 14966669354) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 10537345173) (lf 864780748316999696) (lf 765703199876530214) (lf 10537345173)) (node (lf 103366039732372) (lf 7822176175558769311768) (lf 103366039732372) (lf 103366039732372)) (node (lf 138003542139083) (lf 9150449851752004452406) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 1004413780195098684) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 1134996726765027356) (lf 127558113624156) (lf 51131384569869)) (node (lf 12953559227) (lf 8043744270026546003992) (lf 12953559227) (lf 12953559227)) (node (lf 7315726437) (lf 7896161339924160348238) (lf 7315726437) (lf 7315726437)) (node (lf 1157563659344281792) (lf 111059801817096) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 8560280116893024223240) (lf 1335429)) (node (lf 6936696433977169445004) (lf 105564055535660) (lf 1062952873400696888) (lf 6936696433977169445004)) (node (lf 35738222010401) (lf 864776894657429532) (lf 35738222010401) (lf 35738222010401)) (node (lf 7047274535) (lf 860268901815189512) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 3408193) (lf 7305793435686459179020) (lf 92919001325701)) (node (lf 30239724216359) (lf 113260637044812) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 7084369471799921393704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091621) (lf 1004410478975811604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9346855575561) (lf 3342701) (lf 6272640672762163413028) (lf 9346855575561)) (node (lf 59926403915789) (lf 819734300642869264) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785989) (lf 136347495530540) (lf 121510330785989) (lf 121510330785989)) (node (lf 2040037) (lf 14966898758) (lf 2040037) (lf 2040037))) (node (node (lf 12282159251) (lf 878287699444989976) (lf 801734195918815274) (lf 12282159251)) (node (lf 1107989974220062870) (lf 7084333434206809341976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820701) (lf 1116994970222952506) (lf 6241820701) (lf 6241820701)) (node (lf 141304224653501) (lf 1044943978019749958) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 7231862344203410636812) (lf 4630585349)) (node (lf 1826977) (lf 819750800632234030) (lf 8707746011679214305340) (lf 1826977)) (node (lf 1614019) (lf 9297978754052024352796) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 1004411577682149384) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3293511) (lf 8560280119092047478796) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 1135020368882270286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 963862685006004264) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 14966620196) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3375485) (lf 127554355527716) (lf 5570207763)) (node (lf 1071961176664260750) (lf 954842291477512208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104419007622332438) (lf 7084369475098456277038) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577880279) (lf 891817741525762098) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520954912905) (lf 954870333587488792) (lf 14093533240) (lf 88520954912905)) (node (lf 67624059232307) (lf 837753098675372056) (lf 67624059232307) (lf 67624059232307)) (node (lf 138553297895580) (lf 9150512907644345892928) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105535) (lf 6124949611188743929864) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 6936741460621285212172) (lf 13221798021)) (node (lf 270361) (lf 837769597188259894) (lf 8707854102468317904964) (lf 270361)) (node (lf 12027664488512300269574) (lf 963856087936237596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081641) (lf 14966423564) (lf 16712081641) (lf 16712081641))) (node (node (lf 81000833945388945089052676) (lf 3539279) (lf 107762072190996) (lf 81000833945388945089052676)) (node (lf 128104447385737) (lf 1117024662070427760) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 9298140890235679752232) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1062954526426628132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83418980732527781374738436) (lf 878285499884830736) (lf 8707709969688055742500) (lf 83418980732527781374738436)) (node (lf 133603213598867) (lf 7822122132363240767512) (lf 133603213598867) (lf 133603213598867)) (node (lf 991317) (lf 9298113871936450363438) (lf 991317) (lf 991317)) (node (lf 8389615675) (lf 111063492804664) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 878307490923020316) (lf 129755526299716) (lf 14698127515)) (node (lf 1548349) (lf 963853888912982040) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 981901273039798348) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 6936714436824497684488) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 22541129293831) (lf 3195187) (lf 129751768203276) (lf 22541129293831)) (node (lf 1351843) (lf 105558217064483) (lf 1351843) (lf 1351843)) (node (lf 1908873) (lf 9298275991627431346204) (lf 1908873) (lf 1908873)) (node (lf 16846250187) (lf 1062954524816015372) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239499) (lf 3408225) (lf 990873288056438804) (lf 3154239499)) (node (lf 129205167055019) (lf 6198808649475800924176) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056162730178) (lf 102259682132012) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990835) (lf 1004410480452206634) (lf 1990835) (lf 1990835))) (node (node (lf 14295441557) (lf 927848735286345744) (lf 103365233573926) (lf 14295441557)) (node (lf 31339772698647) (lf 9150341748868272947224) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003407790235) (lf 1135007169977614390) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 891820491177246788) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 92363473387560) (lf 7748479285549995622450) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 9150566928849641881624) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 9150548944137946316878) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 129751499767816) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 8117369107938839773192) (lf 155653)) (node (lf 121506572230805) (lf 864783498371137576) (lf 8117459203021131530290) (lf 121506572230805)) (node (lf 16980091037) (lf 756690502258327580) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 9298122900026426048596) (lf 15638241445) (lf 15638241445))) (node (node (lf 9739988966106397196292) (lf 3178809) (lf 909804095509299212) (lf 9739988966106397196292)) (node (lf 24741763391493) (lf 927848738507571264) (lf 24741763391493) (lf 24741763391493)) (node (lf 50032947060747) (lf 92364077367336) (lf 50032947060747) (lf 50032947060747)) (node (lf 62129722712141) (lf 860280997248581652) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731956875) (lf 3539297) (lf 7453367392674450538516) (lf 9731956875)) (node (lf 1053937981793255562) (lf 9150287701274697891856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1744981) (lf 105558217064492) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 1004418177033715754) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822122132367603810436) (lf 981874338628845584) (lf 846767993437749286) (lf 7822122132367603810436)) (node (lf 93694038668630720082395158) (lf 864774695634173976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 9150539923744552026166) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050138345532) (lf 1004418178778546244) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597575) (lf 3457297) (lf 666609714423037964) (lf 1597575)) (node (lf 8117414157133615890572) (lf 113262784528428) (lf 1062957271447273528) (lf 8117414157133615890572)) (node (lf 11806492703664705568800) (lf 1080949679992438812) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 860280996443275272) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342585993) (lf 3547567) (lf 8707745985290935238668) (lf 11342585993)) (node (lf 100617059377319) (lf 117660831105100) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625469003) (lf 7084387486198430908456) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 945860935041040404) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1224996691971784716) (lf 3457393) (lf 6936741473815424745508) (lf 1224996691971784716)) (node (lf 1433647) (lf 963849490866208784) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 963886874261880876) (lf 14295916693) (lf 14295916693)) (node (lf 1876181) (lf 14765514844) (lf 1876181) (lf 1876181))) (node (node (lf 7896026202252887867526) (lf 783715955561054232) (lf 8707709972986590625834) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 9297942723055982067736) (lf 31339772715033) (lf 31339772715033)) (node (lf 51132995575837) (lf 9298113878533520130106) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445872513899808129212) (lf 1062960575552520266) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 8560027917512914272268) (lf 4630683653)) (node (lf 1237135) (lf 927837191689322542) (lf 8117477222917199183932) (lf 1237135)) (node (lf 11953940565911115702338) (lf 9150422815860589019164) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13282196222757368004648) (lf 990896930509520904) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624500363) (lf 3260747) (lf 738671706507608084) (lf 13624500363)) (node (lf 31338833174537) (lf 1117009268907638868) (lf 31338833174537) (lf 31338833174537)) (node (lf 1504262753983447054) (lf 7822347321140702724136) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16040714415) (lf 882810541331480612) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 3539325) (lf 7748434241857140441124) (lf 12013707411)) (node (lf 63225878470707) (lf 9298113855443775946768) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951430) (lf 864786791067549742) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 1004418177570586674) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 87971199107208) (lf 1116982327987077144) (lf 108864268189756) (lf 87971199107208)) (node (lf 94905178124558541550665754) (lf 9297996766251510611992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 9298113881832055013440) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 7453115184498247565320) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 8117333081340843999244) (lf 4765048839)) (node (lf 10805813393) (lf 1135007172595253302) (lf 8560280153176907939914) (lf 10805813393)) (node (lf 14430036103) (lf 7896161312436369653788) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 860290892316508172) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 3342675) (lf 127553281785876) (lf 702640716170477700)) (node (lf 127554691580040) (lf 5756068777307456864272) (lf 127554691580040) (lf 127554691580040)) (node (lf 63228026216531) (lf 95662612267052) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952557) (lf 122606687027238) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321931657363) (lf 89619861700624) (lf 8117477209723059650596) (lf 86321931657363)) (node (lf 12013838485) (lf 9297861658262689251352) (lf 12013838485) (lf 12013838485)) (node (lf 1794139) (lf 837769591349788726) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 122610311200824) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 963877533110681628) (lf 129755660517446) (lf 14698373275)) (node (lf 68723570860077) (lf 7822347312344609701912) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 1117010363385823308) (lf 1892515) (lf 1892515)) (node (lf 1056833) (lf 765686707202113544) (lf 1056833) (lf 1056833))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 1044909887320424456) (lf 155655)) (node (lf 121506840682645) (lf 981877088682983464) (lf 8117513246216660074546) (lf 121506840682645)) (node (lf 516151) (lf 756690504405811228) (lf 516151) (lf 516151)) (node (lf 1876165) (lf 9298140915524447191126) (lf 1876165) (lf 1876165))) (node (node (lf 9740061028098951421956) (lf 3391803) (lf 1062926485121597452) (lf 9740061028098951421956)) (node (lf 88255274378863047984037892) (lf 981891934036115520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 981877083783659560) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 801722101760671764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 3309923) (lf 8707745989688981749780) (lf 11745222795)) (node (lf 24741897609229) (lf 7084306408210998558736) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995625029) (lf 1116998268757737516) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980533461) (lf 12819251250) (lf 16980533461) (lf 16980533461))) (node (node (lf 3691175955) (lf 1116982327450206224) (lf 97867943788586) (lf 3691175955)) (node (lf 100617327796375) (lf 963853888912719896) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 9298239977124063477814) (lf 8389369947) (lf 8389369947)) (node (lf 16980598973) (lf 1062972120760156228) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1335443) (lf 3178773) (lf 8559955859918876213260) (lf 1335443)) (node (lf 188431) (lf 117660831105068) (lf 1062964968028782648) (lf 188431)) (node (lf 1153027620231151776) (lf 7822203199355556839452) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 1004400582565707784) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3260741) (lf 8560181039900245147660) (lf 2885787659)) (node (lf 127005875314855) (lf 138549404860492) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458639373) (lf 9297996775047603634216) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 1044940126843371540) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956873) (lf 3424627) (lf 11006312484) (lf 9731956873)) (node (lf 11142328850567594852366) (lf 7822203192758487072784) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14295802005) (lf 1080981565829988396) (lf 14295802005) (lf 14295802005)) (node (lf 8121147447) (lf 15839256684) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 837759151089598488) (lf 115460666966066) (lf 31337759285257)) (node (lf 66524816023593) (lf 7600878297068635340824) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733455517) (lf 954868679756578880) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 1044950575089516626) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 747674507715854348) (lf 11074084997)) (node (lf 8191210140627507527822) (lf 963865988708352046) (lf 8707854098070271393852) (lf 8191210140627507527822)) (node (lf 97926681115943859833552900) (lf 7822284264148849655836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016103) (lf 1062972116733624328) (lf 16712016103) (lf 16712016103))) (node (node (lf 42332338626571) (lf 3391821) (lf 747678905762365460) (lf 42332338626571)) (node (lf 57728185999397) (lf 1117010366271782998) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040714439) (lf 8855392010868080934952) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186217) (lf 909832139095752740) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013756563) (lf 3473791) (lf 882795691481956388) (lf 12013756563)) (node (lf 11289920813158002606098) (lf 6198808653873847435288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798001593970114710) (lf 954858784151928878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 1062954527366152242) (lf 8121032761) (lf 8121032761))) (node (node (lf 6107144219) (lf 756694358065217564) (lf 127555966140476) (lf 6107144219)) (node (lf 102816351084699) (lf 7896071238244798824472) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 9150666030031676768320) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 6567707497755597504520) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 103363488743436) (lf 11208351879)) (node (lf 12953329809) (lf 927848738104918074) (lf 8707908158857985982556) (lf 12953329809)) (node (lf 13356277897) (lf 9298113862040845713436) (lf 13356277897) (lf 13356277897)) (node (lf 7181262891) (lf 1004411577950584844) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771370446980) (lf 3293529) (lf 7453286327881157722132) (lf 85771370446980)) (node (lf 32438613270539) (lf 7084234350616960499728) (lf 32438613270539) (lf 32438613270539)) (node (lf 102158438002440724053245970) (lf 837769590141796396) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 1004423674323501094) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108525670547) (lf 878301992559493136) (lf 8707908128071660404772) (lf 117108525670547)) (node (lf 1548453) (lf 7084306412609045069848) (lf 1548453) (lf 1548453)) (node (lf 12765696388745191374874) (lf 7600923349557583544374) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846315707) (lf 882810542942093372) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 1080971123422527516) (lf 120960372670546) (lf 33537050976269)) (node (lf 68723839311901) (lf 8855392002071987912728) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 1117024657037197388) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 103363220307976) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 7453367386077380771848) (lf 1106053)) (node (lf 121506572181645) (lf 95668450738220) (lf 882808885621522488) (lf 121506572181645)) (node (lf 1564855) (lf 8855193845887406506012) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 9298276037806919712880) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778631) (lf 3277117) (lf 7748479264659274694668) (lf 10268778631)) (node (lf 15369314469) (lf 1116999922857476160) (lf 15369314469) (lf 15369314469)) (node (lf 1053962173398212802) (lf 7822203205952626606120) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016382146554406048989228) (lf 122605479067668) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892968591) (lf 3309929) (lf 8560280123490093989908) (lf 13892968591)) (node (lf 59926403964941) (lf 9150341744470226436112) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820693) (lf 117653516156972) (lf 6241820693) (lf 6241820693)) (node (lf 16980582613) (lf 13154902084) (lf 16980582613) (lf 16980582613))) (node (node (lf 10268893319) (lf 702645107102547992) (lf 120957688315946) (lf 10268893319)) (node (lf 855784546461073558) (lf 1134990677302935576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718605853) (lf 9298023806540972556346) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 1004418178912763974) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 872488965) (lf 3326229) (lf 6567779557548658819084) (lf 872488965)) (node (lf 1319063) (lf 136352529055788) (lf 7453367414664683094076) (lf 1319063)) (node (lf 581699) (lf 7084369465202851627036) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 882810539452432392) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3211591) (lf 8707773006888699510796) (lf 9597722763)) (node (lf 8486322024707362447522) (lf 1080977171206242382) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249124496039062568972) (lf 9150449844055423057960) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194347) (lf 860280998322323492) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 3539321) (lf 111061680865316) (lf 720655664502898824)) (node (lf 131403384938639) (lf 864770298393133072) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151127) (lf 1117024657037197356) (lf 5839151127) (lf 5839151127)) (node (lf 16712130791) (lf 1004406082942500914) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410057) (lf 89620398833688) (lf 13153894456) (lf 3825410057)) (node (lf 11511308769138242289688) (lf 9150404799263056248856) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 121510666338460) (lf 1116998268757835840) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105591) (lf 1062977068226936936) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 93467883945996) (lf 13221601413)) (node (lf 270365) (lf 1116988376039227438) (lf 7748542345840383574084) (lf 270365)) (node (lf 1630279) (lf 9298023790048298139676) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 1004393985764278284) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217707533) (lf 3408207) (lf 97866467393556) (lf 42334217707533)) (node (lf 92919941079177) (lf 1117012567442522202) (lf 92919941079177) (lf 92919941079177)) (node (lf 16174932113) (lf 9150548923247225389096) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723052) (lf 990896932388569124) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1220629) (lf 10939293740) (lf 1062939679261130788) (lf 1220629)) (node (lf 16308953267) (lf 6862891440528599253016) (lf 16308953267) (lf 16308953267)) (node (lf 991319) (lf 8043735274921919152174) (lf 991319) (lf 991319)) (node (lf 140754200477928) (lf 122608700391480) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537361555) (lf 819744752848519196) (lf 115461874925636) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 9298023787849274884120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 1117005965339246668) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 90169080578056) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 115458116829196) (lf 13356032135)) (node (lf 319523) (lf 1080966176089964602) (lf 319523) (lf 319523)) (node (lf 1908933) (lf 9298140883638609985564) (lf 1908933) (lf 1908933)) (node (lf 15906726059) (lf 990896930777956364) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973575) (lf 3490139) (lf 846758097833099284) (lf 1140973575)) (node (lf 90068884532266470469812234) (lf 8855121781696298680336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 118211795902611) (lf 1116992771199516716) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023667) (lf 1004400584847409194) (lf 2023667) (lf 2023667))) (node (node (lf 117108525703317) (lf 878307490117713936) (lf 8707628905994274553894) (lf 117108525703317)) (node (lf 1499191) (lf 7895963151853741735960) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 9298023804341949300790) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 1004418178241675324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85835946946058649289785356) (lf 1135014318951071772) (lf 129757136912476) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 8855401009271242670104) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258181) (lf 8855392031758801862734) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 115457848393736) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 8707854069482969071624) (lf 1597573)) (node (lf 8117288054694580748428) (lf 107215269134380) (lf 909834881834975288) (lf 8117288054694580748428)) (node (lf 11806208975238779568160) (lf 85767007600668) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798663) (lf 1004384089891045384) (lf 7986798663) (lf 7986798663))) (node (node (lf 10268778629) (lf 3440961) (lf 7453367388276404027404) (lf 10268778629)) (node (lf 30239321546759) (lf 113262784528460) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058124478159274122) (lf 819747496258879528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 891817739512496148) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 18143082815497) (lf 3285391) (lf 91270471270436) (lf 18143082815497)) (node (lf 59927477723149) (lf 864770297587662864) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804051) (lf 138546787221548) (lf 14832804051) (lf 14832804051)) (node (lf 2040021) (lf 13557555274) (lf 2040021) (lf 2040021))) (node (node (lf 14429642899) (lf 756694357796782104) (lf 846770192461004842) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 783709903146827800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 1135009369000869946) (lf 8389369933) (lf 8389369933)) (node (lf 16980484317) (lf 1062958376529264710) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 7305649320498383061004) (lf 1409392645)) (node (lf 1269911) (lf 837765199141748782) (lf 7453376421863937851452) (lf 1269911)) (node (lf 1630403) (lf 7084387479601361141788) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 909832137216704520) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3342663) (lf 8707854071681992327180) (lf 11476787339)) (node (lf 1384489) (lf 963886881576763476) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 981877083783921704) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 860285396368900132) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3391869) (lf 129753378816036) (lf 5570453523)) (node (lf 1071961176664227982) (lf 1116971880478769168) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 7822239238048180518958) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 1004411580500721714) (lf 16577880247) (lf 16577880247))) (node (node (lf 720660063086346376) (lf 963859940656201752) (lf 14764703800) (lf 720660063086346376)) (node (lf 32439015923739) (lf 7822257240352062128152) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 9298086860234290741312) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 6272523563778688778248) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3424553) (lf 7231889365801174908940) (lf 1105927)) (node (lf 4362346513) (lf 864791194952532022) (lf 8707908145663846449220) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 981870486714155036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803241) (lf 860285394758287372) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 3162451) (lf 108861583835156) (lf 81000834017446539126980612)) (node (lf 92919873962120) (lf 1135039058432458864) (lf 92919873962120) (lf 92919873962120)) (node (lf 63227757764691) (lf 9150666016837537234984) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194349) (lf 1062972118612672548) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182981046451145187346) (lf 734172510832263184) (lf 7453367401470543560740) (lf 10182981046451145187346)) (node (lf 8929061901273685835922) (lf 7895909108658213191704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696345) (lf 9150548926545760272430) (lf 696345) (lf 696345)) (node (lf 8255332443) (lf 122609103093816) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627475) (lf 89620667269148) (lf 111063962566726) (lf 12550627475)) (node (lf 35738222026797) (lf 981868287690899480) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876131) (lf 1080980466318344268) (lf 1876131) (lf 1876131)) (node (lf 1056889) (lf 8707601867903835865096) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13745036271621) (lf 3277107) (lf 6936777489418304241676) (lf 13745036271621)) (node (lf 1368227) (lf 105564055633984) (lf 1368227) (lf 1368227)) (node (lf 127556637982856) (lf 783718697226567720) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250155) (lf 1062972117002059788) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3440993) (lf 1062930883168108564) (lf 5301723147)) (node (lf 129204361715851) (lf 702640709660016656) (lf 129204361715851) (lf 129204361715851)) (node (lf 8043744303020015894674) (lf 954865381221548076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 891817740988891178) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 954852740864573456) (lf 107763280150566) (lf 10537312389)) (node (lf 30239992635415) (lf 9297915701458217795608) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 7822347328837284118582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227553884) (lf 1004411581708681284) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85837127663780156267462668) (lf 783718705078321192) (lf 8117414167024857743410) (lf 85837127663780156267462668)) (node (lf 139100906021021) (lf 9298140881439586730008) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 9298276019115222040654) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 6936777487219280986120) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 8560090965708674318344) (lf 286725)) (node (lf 103914386186381) (lf 878307491728326696) (lf 8560181060790966075442) (lf 103914386186381)) (node (lf 1135012671898730652) (lf 6715371533333206204444) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1941733) (lf 9150666041026793046100) (lf 1941733) (lf 1941733))) (node (node (lf 9740061023700435124228) (lf 3211577) (lf 945832893065134092) (lf 9740061023700435124228)) (node (lf 55528357437477) (lf 954870336271843392) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 927833887449907240) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722662989) (lf 1004396185324437524) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9731956871) (lf 3162467) (lf 7748515297854340235284) (lf 9731956871)) (node (lf 1053944578863022218) (lf 9297861653864642740240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241820755) (lf 927847081589604396) (lf 6241820755) (lf 6241820755)) (node (lf 16980582643) (lf 1004423674591936554) (lf 16980582643) (lf 16980582643))) (node (node (lf 1237015) (lf 981891930814890000) (lf 1062940778772758566) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 83567984345112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 9298113876334496874550) (lf 1810525) (lf 1810525)) (node (lf 14020102025498287898684) (lf 1004423676336767044) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 1204363) (lf 3490065) (lf 7231790286609372577804) (lf 1204363)) (node (lf 270363) (lf 116559171977260) (lf 990902974870536248) (lf 270363)) (node (lf 106115624304800) (lf 1116978477548273692) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257863) (lf 12818907144) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342651529) (lf 3178821) (lf 7453376395475658784780) (lf 11342651529)) (node (lf 96218610196615) (lf 131952334995532) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132458688525) (lf 7822257249148155150376) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168868) (lf 1004418175557320724) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1224996691971784712) (lf 3482023) (lf 7231889378995314442276) (lf 1224996691971784712)) (node (lf 25841409253391) (lf 1080943082922672144) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832804037) (lf 1080980466318344236) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461781422292) (lf 14967079004) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 1253401) (lf 878297595049787416) (lf 11945836594) (lf 1253401)) (node (lf 66524279136297) (lf 6863008534118911098904) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 9150666026733141884986) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 1062972121162809418) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 8707601870102859120652) (lf 4630814725)) (node (lf 1564823) (lf 927848737299611694) (lf 8707773033276978577468) (lf 1564823)) (node (lf 11953868503918561476612) (lf 9297996768450533867548) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196226605860044840) (lf 1004423672310235144) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 7305649324896429572116) (lf 7453250302387237781643)) (node (lf 57728185999399) (lf 1135023667417153620) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893198023) (lf 9150512894450206359592) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 1004410480049553444) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 3359103) (lf 8117369123332002562084) (lf 14161191059)) (node (lf 63225610002451) (lf 8043744265628499492880) (lf 63225610002451) (lf 63225610002451)) (node (lf 999917328870719638) (lf 7822284274044454305838) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 990896933328093234) (lf 2039929) (lf 2039929))) (node (node (lf 87971199090824) (lf 1116999920173121560) (lf 111063291478076) (lf 87971199090824)) (node (lf 94905178124558541550600218) (lf 864774696439644184) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 9150548936441364922432) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 8559919828922833928200) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 8707628891700623392780) (lf 9597689991)) (node (lf 12953329821) (lf 864793393975787578) (lf 8707854105766852788298) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 8043735265026314502172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 882810539720867852) (lf 7315742795) (lf 7315742795))) (node (node (lf 702640716170477700) (lf 3424599) (lf 129752305074196) (lf 702640716170477700)) (node (lf 127554691563656) (lf 6198790635077291409424) (lf 127554691563656) (lf 127554691563656)) (node (lf 50033618214931) (lf 954858784151683116) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952553) (lf 1004410480183771174) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268876947) (lf 107212047745040) (lf 8707773020082839044132) (lf 10268876947)) (node (lf 1466533) (lf 756688303235072024) (lf 1466533) (lf 1466533)) (node (lf 51133398278219) (lf 7822257256844736544822) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 127556167467064) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 981874339434151964) (lf 120959835799626) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 7896134288639582126104) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 1135024762163740748) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 8707628889501600137224) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 286727) (lf 3178761) (lf 1062924286098341896) (lf 286727)) (node (lf 103914654638221) (lf 1080956280485314600) (lf 8560235103986494619698) (lf 103914654638221)) (node (lf 516143) (lf 7600815248872875294748) (lf 516143) (lf 516143)) (node (lf 1876133) (lf 9150666042126304673878) (lf 1876133) (lf 1876133))) (node (node (lf 84122371432583) (lf 3473723) (lf 7231970430594467725324) (lf 84122371432583)) (node (lf 10773348921001831055364) (lf 1080969474624847936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410416439435) (lf 1080956277062205480) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722466349) (lf 860285395295158292) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892706443) (lf 3342691) (lf 8707773011286746021908) (lf 13892706443)) (node (lf 59926403964965) (lf 756683907336044560) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 1135012667535654956) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072819) (lf 1564728) (lf 2072819) (lf 2072819))) (node (node (lf 5838659603) (lf 1116999919636250640) (lf 11408965674) (lf 5838659603)) (node (lf 135801968418983) (lf 981868287690637336) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869853) (lf 864793388137316410) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180253) (lf 909835989198389318) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597587) (lf 3195157) (lf 8707529812508821061644) (lf 1597587)) (node (lf 516111) (lf 119857706909740) (lf 1062970465587003448) (lf 516111)) (node (lf 140750441922720) (lf 9150368772665060474908) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781959) (lf 105012487716872) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3293509) (lf 8707754992490189996044) (lf 5033271307)) (node (lf 100617059360903) (lf 138551552344140) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 864783492532666408) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 1062954525352886292) (lf 7584211023) (lf 7584211023))) (node (node (lf 88520417976457) (lf 3252619) (lf 103365099356196) (lf 88520417976457)) (node (lf 11142328850567594819598) (lf 9150368766067990708240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990909030104334484) (lf 1117010363385823276) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798647) (lf 15839518828) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677893641) (lf 864780748853870616) (lf 127555295051826) (lf 1677893641)) (node (lf 66524816023577) (lf 7822239225953552613400) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 963875879145537600) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 1062964973599031378) (lf 974959) (lf 974959)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 6936723446222775697420) (lf 13221568645)) (node (lf 2214830105) (lf 963877534318641198) (lf 8707908141265799938108) (lf 2214830105)) (node (lf 15369674949) (lf 8043645193033766928412) (lf 15369674949) (lf 15369674949)) (node (lf 136904835915945) (lf 860268902083624972) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 15944059559941) (lf 3457357) (lf 93468420816916) (lf 15944059559941)) (node (lf 57727112224777) (lf 1117010368419266646) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 9150539916047970631720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 1004413778584485924) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161240211) (lf 3506559) (lf 945846087204667428) (lf 14161240211)) (node (lf 11289920815357025861650) (lf 702645107706527768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 712789) (lf 1116988373153185838) (lf 712789) (lf 712789)) (node (lf 13872528070710259417144) (lf 1062972119552196658) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959644179) (lf 89620667007004) (lf 129754989428796) (lf 3959644179)) (node (lf 138001260044443) (lf 8043645190834743672856) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 9298239982621621616704) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 6936642379230459625480) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 107761535320076) (lf 13355835527)) (node (lf 864779649611399312) (lf 954870335869190202) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1908935) (lf 8043744272225569259548) (lf 1908935) (lf 1908935)) (node (lf 16040960235) (lf 909832137485139980) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771571798148) (lf 3359067) (lf 7748434233061047418900) (lf 85771571798148)) (node (lf 58827831877675) (lf 684626313297985552) (lf 58827831877675) (lf 58827831877675)) (node (lf 102158438020455122562727954) (lf 864791188308672556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 1062972118746890278) (lf 8255332435) (lf 8255332435))) (node (node (lf 14295408787) (lf 837759150552727568) (lf 93469628776486) (lf 14295408787)) (node (lf 1548437) (lf 756688305382555672) (lf 1548437) (lf 1548437)) (node (lf 12765696388745191309338) (lf 7822284278442500816950) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250203) (lf 1004410481660166204) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 1116982328255512604) (lf 127557442535506) (lf 51129237020685)) (node (lf 68723570745373) (lf 9150539907251877609496) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990819) (lf 1135039055815114828) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 107761266884616) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 8707745983091911983112) (lf 1138821)) (node (lf 121508719730837) (lf 100066497314860) (lf 990895278289027128) (lf 121508719730837)) (node (lf 1564847) (lf 9150341751067296202780) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 860264503768612872) (lf 7986815079) (lf 7986815079))) (node (node (lf 11342520455) (lf 3350935) (lf 8117414146134136815628) (lf 11342520455)) (node (lf 1026913085091496068) (lf 1135012670153392192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 981897982089117834) (lf 9150368779262130241576) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824868412175078228012) (lf 1004406080929234964) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7600842263877932630150) (lf 3342697) (lf 8707854076080038838292) (lf 7600842263877932630150)) (node (lf 33538124849165) (lf 9297915697060171284496) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704818709) (lf 119852807847980) (lf 5704818709) (lf 5704818709)) (node (lf 2072825) (lf 14966882372) (lf 2072825) (lf 2072825))) (node (node (lf 12282175639) (lf 734172511369134104) (lf 127554758180906) (lf 12282175639)) (node (lf 1107989974220161190) (lf 6715398552731947221016) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820749) (lf 954865381221695546) (lf 6241820749) (lf 6241820749)) (node (lf 17249050813) (lf 990900782491205702) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1409359877) (lf 3408153) (lf 738667308461096972) (lf 1409359877)) (node (lf 1319055) (lf 138549404860460) (lf 7748515319844572790844) (lf 1319055)) (node (lf 614467) (lf 819740899189112860) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1004410478170505224) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3227975) (lf 8117513225325939146764) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 1080977173353726030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124504285601153036) (lf 9298023796645367906344) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194343) (lf 1004396186398179364) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3187075) (lf 115459727441956) (lf 1204243)) (node (lf 855780147877691534) (lf 7896071233846752313360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7986667591) (lf 1135039055815114796) (lf 7986667591) (lf 7986667591)) (node (lf 16712130775) (lf 882810542271004722) (lf 16712130775) (lf 16712130775))) (node (node (lf 84626873552489231146975240) (lf 107212584878104) (lf 13288128568) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 9297978751853001097240) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 1135012667535753280) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 5460866824533992112136) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 6567806579146423091212) (lf 11074183301)) (node (lf 2214797329) (lf 1116999921649516590) (lf 8707809066472044118084) (lf 2214797329)) (node (lf 47834057990151) (lf 927827290380402716) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835899561) (lf 860280996711710732) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 24740957888517) (lf 3457359) (lf 9932570644) (lf 24740957888517)) (node (lf 128104447402149) (lf 1135026963804553306) (lf 128104447402149) (lf 128104447402149)) (node (lf 1974417) (lf 9298122875837170237480) (lf 1974417) (lf 1974417)) (node (lf 1657395039200723048) (lf 1004423674189283364) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 15944596496403) (lf 95668450910254) (lf 8117414159328276348964) (lf 15944596496403)) (node (lf 12550824083) (lf 7084252369413516525592) (lf 12550824083) (lf 12550824083)) (node (lf 712729) (lf 8855392014166615818286) (lf 712729) (lf 712729)) (node (lf 2056315) (lf 108864469516344) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 837759151358033948) (lf 120959433146436) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 927825091357147160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 1135020364117164108) (lf 1925349) (lf 1925349)) (node (lf 1056893) (lf 6567779555349635563528) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7305658333200028598407) (lf 3522863) (lf 120955675049996) (lf 7305658333200028598407)) (node (lf 352291) (lf 1116999922454822970) (lf 352291) (lf 352291)) (node (lf 1613961) (lf 9150666010240467468316) (lf 1613961) (lf 1613961)) (node (lf 16040943819) (lf 1004423672578670604) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3318163) (lf 882786895388934164) (lf 3154255887)) (node (lf 90068884532267569981440010) (lf 9150269686876188377104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605361361107) (lf 1135007169977434156) (lf 133605361361107) (lf 133605361361107)) (node (lf 2056435) (lf 105014769418282) (lf 2056435) (lf 2056435))) (node (node (lf 10268876933) (lf 107212048007184) (lf 97867675353126) (lf 10268876933)) (node (lf 31339772796967) (lf 8043537104443686584344) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 954863182198439990) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 1004423675799896124) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 92361929850915) (lf 129757942218856) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 9150548914451132366872) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258149) (lf 9150539936938691559502) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 120955406614536) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 8707908112678497615880) (lf 1138823)) (node (lf 8117414157133615939732) (lf 10939367468) (lf 945863679390810168) (lf 8117414157133615939732)) (node (lf 11806492703664705601592) (lf 927827290380140572) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798631) (lf 860277697908342792) (lf 7986798631) (lf 7986798631))) (node (node (lf 11342520453) (lf 3473729) (lf 7748515293456293724172) (lf 11342520453)) (node (lf 56628540153895) (lf 116553870311459) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688581) (lf 7822239234749645635624) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416036) (lf 1004411578487455764) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035172900632860393480) (lf 3375473) (lf 8707610890496253411364) (lf 10035172900632860393480)) (node (lf 11068532857727317475340) (lf 79169937834000) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510330785941) (lf 1080977167783411756) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980418773) (lf 14966931530) (lf 16980418773) (lf 16980418773))) (node (node (lf 12282159239) (lf 878294296514854936) (lf 1044928579018096682) (lf 12282159239)) (node (lf 35737953558569) (lf 7822203197156533583896) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241755165) (lf 8043735281518988918842) (lf 6241755165) (lf 6241755165)) (node (lf 16980484285) (lf 1062972120894373958) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 7453223273088327909388) (lf 2483134469)) (node (lf 1269903) (lf 864786796906020910) (lf 8117459208518689669180) (lf 1269903)) (node (lf 1663171) (lf 837755297698627612) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 1004413776705437704) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3162443) (lf 8707908114877520871436) (lf 13624270987)) (node (lf 31338833174565) (lf 981901280086278228) (lf 31338833174565) (lf 31338833174565)) (node (lf 1504262753983479878) (lf 1080956277062467624) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16040943791) (lf 1004400584444756004) (lf 16040943791) (lf 16040943791))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 801730897383931940) (lf 82814444134824463330082835)) (node (lf 8781505959233624260750) (lf 1134986279256686608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 9150404811357684154414) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 909832140035276850) (lf 16577781975) (lf 16577781975))) (node (node (lf 720660063086346376) (lf 963877532842246168) (lf 15570108472) (lf 720660063086346376)) (node (lf 67623924949035) (lf 7896044216647034552344) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 7896161332227578953792) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 76974940848136) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 7305676342096147333132) (lf 2617319431)) (node (lf 270353) (lf 878307492667850806) (lf 8707773038774536716358) (lf 270353)) (node (lf 12027736550504384708614) (lf 1080949679992700956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145129) (lf 1004400582834143244) (lf 16175145129) (lf 16175145129))) (node (node (lf 81000834017453136196747268) (lf 3195219) (lf 111060607123476) (lf 81000834017453136196747268)) (node (lf 127554691580068) (lf 1135039060579942512) (lf 127554691580068) (lf 127554691580068)) (node (lf 63228026200147) (lf 9298239969427482083368) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194345) (lf 12819152934) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981044251920580612) (lf 878287698908119056) (lf 8117450188125295378468) (lf 10182981044251920580612)) (node (lf 12685041829) (lf 8043483061248158040088) (lf 12685041829) (lf 12685041829)) (node (lf 8120868889) (lf 9150666020136072118318) (lf 8120868889) (lf 8120868889)) (node (lf 8255332411) (lf 115461539381304) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698111123) (lf 107212853313564) (lf 115462009143366) (lf 14698111123)) (node (lf 35738222026781) (lf 1080947480969445400) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 1117009263874179148) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 91268592222216) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 22541129293829) (lf 3309875) (lf 8707664920497642422284) (lf 22541129293829)) (node (lf 1400995) (lf 105558217089088) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 819747494782402600) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 860277698713649172) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239495) (lf 3473761) (lf 7748479269057321205780) (lf 3154239495)) (node (lf 129205167022219) (lf 7084252365015470014480) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929188018558074372242) (lf 1080966172666970156) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 909832139498405930) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 954870333050617872) (lf 108862791794726) (lf 117108525670533)) (node (lf 65424633258023) (lf 783709901133545496) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 9150512902146787754038) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227553852) (lf 909834889686761540) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85837127663781805736230924) (lf 819747502097350696) (lf 7748515314347014651954) (lf 85837127663781805736230924)) (node (lf 12953559197) (lf 9150666008041444212760) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 8043744303011894837332) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 7305712368694143107080) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p37969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f0e5e98bc307ba2e4a9ccc7e925ca4e142f8539794222a541d589c6a72b10fc33f85f0a7034e0468683df1a010f5620983d49ae7013403580a890cf225c4334ca19ae60eac1d08ca09ae732d41d28d72a727016c2295391976a2dec1cf8bd2a71f4e0c131823d043d4e360a38500a7174e149c4c06b05714e1e2de85bf09f54e16318862d0f9d0d3613c834ca707098c0de538187c60fa46c9537f863a40ca9bec441028e13fa9bdc76907a94b963f492e4a6f3110427f53778c1603ba9bac61900c219140449373922a205e47b8816a6e309f431482b488571044135840108554afe07b840d0d621f8497c86d710df4afc43746ed81ee0cba30fc61f0dda0dfc2e982a31012243a1ebc41307ad4dbe209876907ad4db633f80c5060d0cf620b833ca6d710441338426a6d34154836831320f54d9e2fa8644a6cb0ce49b1c6c30d7e17c29b0c5330ac5111e2198446a6bf09dc05682f4899b11f4266846690bf0c5442f5359836a06bc8125357a6ae4d6485084a121794d669ab9359093e42929aec5f508954d6e13d839905754d662529357a16a42cc255909ca6ab435c0d78feaa6a71ef43d98754a6a31f543c0534f833215229a6c4a70946496a9a5c04126894d26119823d037d4d1e13b80b305e94d162fc844c90bf12bc2fc8669086609dc056804105ea217c22648af91ee22ba9a1c233047a07129a0c8b302bd20ce47b8832a67f22c441ac89710694cf602d80eea53318cc94c533b8d62103c07b832ca6731f543ac868b0b221e0c36a893d127e248299bc403266b1fac21644238fae102413083eb08454cce358868d0da94cc63f085c2a65f09b421642f38bf619a413b80ad258a0bcc95b8848a65b10f42e085bf08cd21e605982f2838f24dc43c41c3838608d40e3532b82a2140a1c3c40d070d4ca640888a8a64f153c2ab8bd8a64b181407752eb88124baa991c03b08914c8621e806f022a119a98fc54f0aae2fc298ec6052637014c07753198176125a98bc1db03ae125a98ac5bf0d4e00c40ea824ca6272264988c94910dd07de2e181f7261f23ec41cc93f10714c36135930b83320712984c7e10d5e131436b9307a57e234a982c7650ec617c2981c58f1a2d0a5e33b86c681df09ec14b40eb81d6005c07742b784fa0ada980c0bb09314a6613e9298885f10443f7842ea5ff104421752fd839a15ba97dc6b10dad4be6358829b065d4bde05d849aa5eb1dac27b8580a5e717fc33986a0a5e3098497592ef8b862284480c90312014bb6206839f25d7098421252e980a2002401852e7832e09ac0e252e58d6a1f3a112c10904da04d2111c22304660892971c3ab074a35aa147c5f7051d4b86310806508bd4b7e13481c4a5bb0b0414692db810e4b6642588119272204296bc273051d4b5648c884ca5a70b3c14652c584e600fc96252d184c60702967c0e50402082c12652cd88921a5c958c8ab123324bc48c412f841e04bc072485fa562217a962c31b05214b0e3a181a307314ac649b88a6a55b06ec0dc824ca0431d0c0d18548916b0584459c84f1063247441848858ea21d4c3e74861846e08d419e87c50735216e35d833c8ff71d9c2c047f7817203920a1c43f0285191e33384a50d2d050e33f80c5093101f63b883d28013050c0a0824c8007046407c807d00fe03dc9589021001200e400180370066231c8604009a042000c95640078a861d12001c0372586216c01986110876114c003800301de03a405c80bb0302439c86f90cf08d219b486e8619001222cc45a87f70ff62214488886121ae0bdc179874d076a191c1ee86c921b24ae63cf86a290b700cc308843b08a603bc0c0885a90ab4ae442a52b180fe03e401c8037258a430496292b125594b2e20b833aa593170436284cea58b00dc96292c3256217cc23490dd0c32002445990d70fee1d344888644a58f065c0de52c5806e4b0c42d92b1258700ec01b837121b5216e23a90e49013202442d52b18066231a45dc8f71175408601d8039006a00dc01992b12042231c81d52c18f621b5c4a392bf9292247a45fc937117d4af63fb88b2a57722cc95cc9371221233e49388ce918f10ec46352b7926e217a95ac4a523ad23860cc824c90032004470400980120004959c61908b94ac601a803706e2408a489c7fb122521f6400887ca55f1fec45a52ad807600e489848579272215a463c60d0a5a114a19bc417066d201640288c6a55724dc42a52a990aa24dc4424863925e218a953c129254b23fc412c92710491a9e0ce81a100611a8e35385d70d454a8e0cf819b00614a860ca8193006110b6208842ca53f1d9c0ed8580a53b03dc093529b8d22035425b529980ea0ae2117c22f04561d6c1e38783252f222c4a4893a901b1024211480b8d621f8407b825f0b8623e447f880d101623bc41289250ade049425486d4a52b034408f5293a0aa0c6c8cc5291a06644f418a9120a51f09f41988300a51b15742ad854f17ed4a2e11a823d04414a2694492210946489a944c4a7095a4872943cbe10aae3792942c263032e0712941c1d703b6126a940d281245212bc90e52818952128c912527f846e08fc110428d84e60a3293ec74d036a2f8293dc7bb0f6607641ea52798f761ee493bc06d00e2093293ac05508a544462848513222149ce2198517088d49c618e831320a949be18983192241) (ReplayFast.packedGroup 6 0x505e08493f2a82b1f94977880ca827065c0e0541181f2130aa07c825024d503649286d6a817072c0fd54098092501e05d80eca80b07ec98785c2a8071e9c4065401914624aa41bc839106d4ffe1d5841ca7fb08ac1e353fb8d4a4f3a9fcc5c327ef240449453f591a620829f9c6bb25954fc636292caa7df1acc19753ed824e4fae9a586d6a7d3209441d53e7900222b29f2c7590ad94f8e12281c4a7c31e0c9efc91d11f54f569ed92a5024d4ebe164913aa74702040688fb6a737099c97f539984be0354953d2a70b85019e033806904994e5e4018840a71717fc331537f84d64bfa9b2d2a727b54d76118890aa69b049436a934b905224aa9a2c01f01514cce230854aa64703e409352f1a0f247dc18a9196a5db249436a52e58d760ce296ec3c71127224c48252cf9ff617e47f752cd84fa4e6219ac41706694ace02892cea52b10cc966480b8b16202a19dc27d067549ce13e93d48c3f09d430f4ca1882e4d924cfc27d271507de12a81f692a300e496e494f84fa4e6a4a6c7d52665252e20492f09293094494a49478b7a4eba49fc4a9269924f6257934a927300ec9ae47658eca4b9249bc99f272d24ce18c937e8ddb103c376492fa7463282496c43326890bce18d82f2924f10cc99148798cda21e2430c23910c1240e21a92b2851f09cc14748f78fca4bb2097c049025d0d2e13c834a851309cc144442588121092196c40f06590bd613b82f485ef09dc17b448b886e122a47ac25d2539116621a845888bf10d422f4389881a0e22151c27505450a8613a82a0865f103c197432b881e0caa1c5c40d07150e1620683848787102c1e1428b84e60a2a148c27305210d3e13c834e88431024210441f8812107a20ec409083911262198448914b0114939444588661112226c433089913b621c84ec88b710d422d445d886a1172275c43909d520ae452882a914722944514893914a224a43bc8a510ed20a645288288463240c118483d920620f2468c90311a1236648188d8912f240c47a48279206209a009c8970025214e44b8852903f225c40f4819912e2062401c8f7100523b647b88ec903b23dc40e48e391ee238a492c9271249235e49388d690e7249c439486d924e21b2379c9330de5239e49988e6827f24fc09f491d927e24f2478c93f11e1233649f88cc911b24fc446486b927e21aa484c9491211201e4a4880691df252447748d39292234a445c9491115225648e88949113247444448c3925e230a40dc92f103523ae49c88ea910f24e44434847926e211a3fac9370fe9237649b88dc8f6325343d8490f92a21ec2486c94b0f61242e4a787b09213251c3d846f3925a1bca2e9c90b0ba5241e48485d2908f241c2e94845921e174a420c90d0ba508c642282309057211c1184807908208c209fc82b027d004e40380129007200c00947ff8ffe004a3fec7fd00251fe63fc80128feb1fd400953dd80b214a422943c188160f021e2c40b07890f1e20583c6891310dc24444ef887213ba888c51722214f2621d93c8a76b0b549da53b385ae4eca9d4c41327511fee2de87fa9ae70b546b9538984fa4e2293ac43b24e94e4e21d9392a69f16fc9a7539584fe4e529bdc41326f54e36220938ca7b7097c99852eb8fca4baa9a3c66d268d4c5e21f9316a63310fc98c532b8e0a4caa97bc43f25ed4b162fd92c4a60310fc98052e1886a4b8297ac5bd25e9216e20b885a80fb104c03e529f8b5e4a7a19cc41706710cfe20b833e899f1704267430184fe0c02182c27f06090c0e13f83028afb16f42be44538876114a24ec43f0939125e21f8496892b10fc24a4397882a0e5a1cdc41507350e7620a839c89f7110427d43d988260f621e9c41307a50f4620983d0857309f415c42b584fa0ad215dc27d05750c1e13f8306a51f02f494745038882140a27ec44109f90ace13e82b28a9b16fc2a6454b8b7e152a2a4c5bf0a910e5620a8394873310541cc435d85020d72184c27f0611119e21e8466893310fc24c449b887e126a280c4410a0115162df85448a8f16fc2a34429882210a2213c411084d16162de85848b0316f42c0457f8b7a15fa2c1c5bd0b054a0e21f9282a78710f49e153d98c164c6a9c3c441270d4db613f936ca66f099c99b50218b7e4082961c4152585231e02c88c6a7af0bac890433b85660ae4316833aa7ab4a6415c862908f9210e4218230a7a7011422553d182c2217699f844a85a72274169893310b922064998880a79f1aec37453cd82724e429e5c26b08594f263048452a78f1a6434d85f0a78b01ac03a847c866b1f3c19a824ca78701d43198466a78304440868030a77f01ac03881c4889710cc22553bd803a176c07753bb882a1ce40cb8398a773438c8e581ed20ed13fe22084fea76f06649ce53b584f601349c485d501dd4ece13d8629264a005415c53b1839607e29d7c1e3020a09329d6c255120a07e441fc8a5107d4eae051826903794ea63b483d2a74f1adc35a85f0a74b10540cb8394926324cc49853a3a7464e945b683a316d14e961d783a919354e8e1d883a7075a2ea24cfd3a3133e0ebc50353a387620eb44d853a18c52198a9cfc06b009602a299ec61126794e46219804502be4cfc22544ff8e0a13fa650cca127214e069c08c53188a0f74613539d8b7e1cfc231854aa73716fc94c93890e7e152a27fc15109fd)) (q (ReplayFast.packedGroup 6 0x6b49e6493f80a60b9a112c225014a24fa96ecb83169e2e540e58255290e1d6c96e556791165202ab2d079063644eaab1d06b063644b2ab0c0d920f5557e3468786aab3068c2a655558b1a2d92638c7592879251e2b092868297053c0a5824c927f089408495490f6e1fc43f787b30f6a1f4413695412a7e104449f955307fe0fcc051936d07b6042419e82e9128e11dcaaa95590b0e31c444889010b86095412d8b6329ce50962aa8b5c98e311dcaaa8c7124ce51fca739424a8ff089c12a8b5528fe2d92a12d55d284a2fd42aa8bfeaabb300c2aa8bf8a84b170c47f89250d165094a1e4c7188ee5554a7385610aae49947078c7125da3842aadc68f0d1634e2aacc583047a0d8c1cc55558b7255642b0955498eb16742cf858b18e95566351955124ce47d4aa29557972a1a2c5c85545aa8a1a3c6005267aaa22d645dd9557170d251e9b686a300d64e242ef89470b7211dcaaa85612aa2499caa38b591776555e5f182550eb65514a1e55558d46551c6308df10b424992aa9c26d084d54062788544928f4db418380270182251ca808584aaa355442ce85a116b155465f1859f16c9499e3518b87172a499c5c8554f8302086a49fc93f2a9b0ffc9b555458d221a345ef52659a3637b46cd8be11be21a343ad83e504b650f249fc26d0212550449f84d3028524fe11284772a921fc43f7953f24ca54fcaa485bb044a1fc423d80a3127d4d5ea2a819706c20702932c5bb0d46551c68d8ded1bbe31846f8868d0b3647d249fc6a3127e1584aa2493fa6ae24fc940954b0e9a4992aa5c59d0b3e165c636554984da4bfaaa3d49726ad55162ad8bd8a4cf4d5c345893f24cd550e346868b1a35550696587b725fd54fe20094bcaa7b005400f80ecaa7707641fc821aaa73104c0ec824caa6f07641eb553582ea06faa99c7e10d1a1d642c68782a83b098444c941caa630c3475c552fa25e41b41869190a88f0baca23552d85d60f743b081d3283a0f1c446889aaa5702e433a830490d31ac41ee82eb064221a44369311113e0cb41149426a6df0ff49b7552984c25072a93c2eb07ba0c84434886d2622227c19687a9101954960ec937aaa47034481954efa9de07ea976c5a90d161f5412a948725da50f2a63c2510faa034ca63551f81a6547aa90c0f92a3f0944a8ed4872a374a94092551982d205e4018551780920392a8ac4f10a91544e02f82a2a9fb1b14a7e551184aa521aa87c7590f0554362d0859d18c1542e46b88feaa13068c2a555078b324f82117c2eb045d50f63eb943caa0b4f0419e5503888210fc2bf550189e20692a7fc5571c1553f608a833ca9f7076410f534d8faa094434680d1269953e641588daa9ef01e409354f5a7ea049aa79d2ff29e31ed43db94eaa9df20f4448494583961d6c4a281faa7c31a343eb93db27c24bb647f87ad25d91fde02887f6a9db066499954e9854a0ce419b87c529d153ae152833d29d309141cd54e789e24082a72c1cf07894fc608a93f0a9c7207c45854e18c8a537e48988a8a9bb1f0c3d254db80aa4f22a6cc04b00ce00c2a6bc26128295236a4684c2a9ab170c9529488a9a7098c11054d191e223eaa67d42325d5533640681fb107a2282a65c0f902495326a35844aa98f1a2ca4854c59202170a997c7f1265d4c560719314a97f072ca5f54c383aa075c01854c18332152aa5fc3e728fd52f61369334a97723c446a536f83b24dbaa5cc4550989527e35880f711f223fc9888825124a4ceca4f8124a96f1ed43de87a4a96b1a5c48dc81f123552ce3ec83eb28ed52c683b906f093e41caa57c2eb232152b625191daa9571cec3e754a98902529e35984c28dff1bfc3e754a584ce528e3f8842ca9431acc196549f862a1b52a4ec6451226212aa4dc7b70679526602080dea92f525c25684a723a5525e8eb84a323cd525613181c4a92713c42c087bd0a91524607b86b12699523e1f687d9101952369fa8124a9170944a43945987ce5162a44c0f70249521e2d094858fae170aa41c8ff124a209447c931101ee1ac497d86ed0592049aa40c1cb28ff1d6c1e3547d8cea0c0a470c5bf11c151ee3ec880d0f0651e648e889aa8ef097406a944ea8eb05c40b28030a8e70bac1e3547182ea070a9f0c7e127c24f6aa34c0d128d1512e3f1944aa8df0cdc19e86bf060d51b6115944ea8d7214c458546981ee0bac092933b28cf4c4441054658ec212042b75463a5460e6aa30c4f90ff5517e08184c4a8bb1684a0c545b8ee61612a0cc25501a24f6ca0c88ff0456209409254598eb616843eb88fb123a1e02a2bc269026951560cb8398a8231abca08545381ee513aa28c05101cd513e406942302490d6e3b681dd06b60f62a26c6b1289750a4a24d4010da925163c1883f907e2512a23c1d30ec20f1a08fc2c1023d511611b8245037d510e0cb839aa88301ac15b543f8fae1674348943da7c2170aa1dc629056d50e6a11880ca86f076c2c1543584561abc2615433912e250aa18c31b258a4b5434b541984aa5062a17c26302ea08729fec75b129a1ac4175891f2622222c9fe832c845f1d6c3c1822f12764c44196542d83ca1dcc2c146d98f8a152a369c6d90f521b4aa15c2550b8550a612994278fc62032a12c7ad0da9508e41388a0a84316fc278929ea83f0424965541d8fca2032a0dc6a9099d50669ed930f03f5) (q (ReplayFast.packedGroup 6 0xc2477f8499093612ec26985650a9606fc9bc80cd1c9e39c47358e17035e14cc2858bea819b1f24123854b26f2104c20a835d1f1e10d40668ead1c3639fc7428e8f1d4a17dc0308273061a02b409e95c50519033621a9379019a02b475e95c71c3d033621a93791c4a3c0c75e85330a1603345a055c7886a0c3405682891d7a212472092bd0a6611627c7cf9b1dfa3a747648f3b1f2617dc18681390de2142c14684ef11c6214277fc413082a0d7412387c92b8e3bfc21b80af1f1e572475e8f9b1dfa3b2479d85f704ee19b4186828d0a9621249bc88470de23e4aae4c437082610541ae82470f92387c7128e491c5609cc336830d0bee152c146937910923d0c7204f8f886e104c20a835d048e1f247568e7f1d0a3a3c2fb82730cda0c342a5828d26f221247528f438de2211a75ec061082610541ae8f431d6a3af413b81390fea06bc40780889e870184209841506ba09cc7c792bd0fea117c09d81390a624de47a14f8f901e212404380d52ad53bfe7508f8f1dfe38f47668f3f086a09dc18680ad00c204e4ae2956aab8f39e47278e6b1cba39bc70b8e511cae10d413c813900c202cc14795c590062142ae1c7c3048214842938580ab83105420b95bf8c6601d415d55bd882a105caddc495092e56e62ef801f05754bde33992f6ab6f007c07355b5836a0222ad9d4c9052156c62b892f6ab5f02cc3368488ab5b214441995ab8362057aad4c219082610443d08406ab4b1834ad24cf987ce33e269dcd3b07522e6aad3c6f90e4d56962939274ab47104c20a81510e0a0d72ad0c6730d3935c66e683a91ae1567e43b890eab3b104c20b841117722e6c1758b84ab37104c20b9592ab3334341d08cf4ab2f104c20b947cab2b02b406f559381720c02459c15f11660a3aac8c6192b1f018422f558d814e0712ac5c04302be562645992d6ab0f1eec3e48754ab0b18649b355838de2560609e84ecaaff1be49c6557d82f60702abdc415082e55e603582b2aaef1ac436a440b88161d6c484544f84ba513aabac047088a55cea35828caae309fc13e83388e071fc49bf46ff8e061bfaab7c75b0f0555ae0218288a9ef18dca7b847caacf19d434e54a78206529a2e9c8010ba5550e0cc81beaa831ed43e286e8a9971df4a628942a90f240444b85c3044e15baa40c26b084d508e04492d925ad4efe0f287730b014b7608281070061499ea118424878b072c3ad83c498ef1f5c2c685c28e63097ca6541918e6206441c44c1384da10ba41dc3ef05d65202112c26d02120894aa047498b522512367c58b23e90896136842f18ee135c08482250172499c41d82e904fe54fc97f84270f6a1ee41ed83ff07e60c1c2ef85e92ade1b3c60992dd277e1d2296ed2dd16fa1a345bc4c138d9e089413f80b9107609b4084926725fe1ed421383f3060e177c2f4956f085e135c2eb93a126360ffc1ed87b918ee0ba4a9f956918261d2403892de98274b74a43868d18262d82a43cc03180218f47fc8dfd859644ea609c255290e1a3447c956717811b3e112827f017220ec136810924ce4bfc3da842707e60c1c2ef85e92ade10bc26b85d727424c6c33a86cf181f55b4ab446cf8d9e0954136842707e64bfc3e8842f18ee20ec11280c92a7e303c5be8b6b0b422512607c22504fe02e441d826d0212499c97f87b5084e0fcc18385df0bd255bc1ff87b91bfa1d22486c5fd08951d262089265258e0ae2367c22504fe02e441d826d0212499c97f87b5084e0fcc18385df0bd255bc21784d70bae4e8498d867526da0ffc1ed87b30fa231dc174953f2a864704ab68c191812301460a8b4d08161d6c60989212ad61b3c60787490d5e2432ab7c04900d651fc9c446cf84da109c1ff883b09ae305497f87d12ad61b3c3578c0eaad70fcc9b683ff04da042411280b924ce0ccc41d84cf01da4a6402892c698271d6c446891d078e1e0ca9981c90b0e160c6095543982e369eab691c0928b0f9c4a24c7798ee089405c8da72a860c1c33a91c0aa8709b4a77c3f3084d40762c68de89b4f135c2b0901d2a8634d43488dec98ef158480e825b04da042411280b924ce20ec17480c925fe109c3f787f107b60ffc1f983070bae19d498d93a12ad655b4aa18c771b4e1684a4081cb29dd55b689e82cd23ed55ae3eb8c911956305c66e85a10d1a2512ab4cfeb237e0b3c896501daa9a09b4a9f901d085e109c1b192c31c2315842ab8e10a8ff4a8c01883530731499e19e87b7085a0fcca37501d90760424136901d085a1edc19e82250172499a974c6a70a95499e09880ed002a0154939525b8d5e1b5280ec83b044a02e408483f328de0c1c2ef82b91bfb0054076483b844a0324a9f826d25fe109c3e887ef0fe20f6c1ff83f3014a134c80e825b24b6484c02982e70c6e158463d8e151b5237f46f8955b03961abc2cf81fb0d9e249441d5265817209fc974525b84b6069c1ed85612a1a170c93288fb123a1e043c3875b0d223402909c0b901d94076052822504da109c1f9810925fe1edc19e83ff07b61fc43f787b50fa253cca9f9213203a0b9a909c0b907fe0a4c076501d81720c1c33a85e70bae0ba416b847508de03b400c805106ba070c96e955124ce1c9caa28505203a14742a292130f0e5572909c94312762404445947f0b8545ae80781af21f940768b5925b222e407491792130bfa) (ReplayFast.packedGroup 6 0x3bf470b8e9d06d20dbc7128f3b1ee23e5c1dc830b0b4a168c1f84e178c0e144428c8f931f2e1be470b49038c32190c76f80cd028a3ae430c804725ae214445784490896205c42492bd1c821b2420a8417120601ac15d8e458baa177c35049039c4a391424f82e71205390603089070aa6117a71ec673260138963038415082e1e7439385e1056a0aec03582e69c37181c70bc79d0e4d1546023855125ad241e03080888d971be40a3852526f1154642589132b090d1ea6492d6828b104c20a83471c2e3c340a2802109bb1bec1ae41459e1a3c542098415082e0aec2f0835d028a0acc15e95a32b821b2c26e8ec91f26154474e46cb9db63ebc7578551808e0a3c28894c889bb104c20a8417057617841ae80270c26177c15982bd1d7210cc1398047051e2124428884b0d964af445789130aa2386c22584490c863c743428499120e211c25d84dd08b1385e7c48ed91f6a3d2c02395a306d23eb41b18ead1ef2144418c95b2868f0d1c794430981720c22422c4bb08b90d1e1a38eb91e2a570402388451c963e74abd82bd1ed20a3c42589130e9a5612422ce6b1e3a392442286691de121167358f1d108a1bac3788047082a105c48382bd05660ad4abd8903003e177c72092bd0936229c2b8844909563912483ce49008e105420b89071c4a3904187828d10a222bc224844b095612bc2828e451d4a385a483c047082a105c03582bb0bbe15441468851115e3c8422484ab095e3c94ad88e58908b39ac02384331d6a09e44838845255e214c48182bd051d240eae08415082e0acc15a957b00ba007c2ef8e391c7a126425d89029cd711fc7358e1a9d6b570420a84170c26186415d806b1c7139ae3e184130f9a105420b85510bbe1a0415d801f0601386e25080470522245642888af089115462098417061e0c0c778434784f257042098415082e154415e82cf05660ad47628ec91db6017400f85df0bc2184c219803b06123ad433483471d9a126425d8903257a4abc4538907124e1bc476a8ed0868f19a421982790826105425080b30892229c42387f506920d1c6b245519d7a386c7628edb0aa2245476645518076186403084a10892229c45888a9257a20642a8491580761864030843504f2392475a86691cd6245442086450dd61bc47688ed50892229c45892bd1032117c2ac80889dab105420b84ab095e3b54728851d1d4b15c405d85010936008473fc5df057539ae01d861900c222ec40b88af08be02242a9844a8d9700ec42888af124e12bc25086ca9c37186403080391c360a3a365c61900c22124428884b257a205c48989030112021c321825701f21b2ca464e498826105c719c67f018a0c2270dc84910a2212c95e88170aa3244c22f80890ab21912066c60d019a15424d9ce2b128e2f6a2a8c4771c4d0bc6715856117b503360668edf0aa20bc245ccbe11167386c6bc4551918e01e423a88b90aa24e4c29095c10f761f24ae388b30eaa49f47cd48b38a663eb438e927c8aa311d4ae08e330aa2568c4d981af116614cc7248fad059e3b42459d5a31f363b247c9850b0df622ca724d5a300c214cc0448fad1cd63b424d9cea50a663a722a8ce3313661542719c039006e39fa4d9c07908ea22e4ae08415082e104415e8f19056606bc00a8bc71756114c1cf85212b8d1546ae0847500f222e471985330a6226cc7568e7f0c3217dc2a885592939154678193750aa22f624d9c061086a104c20b81af17762e744d980891022212c7248ed91e9604e414487f905d602ac1808f089c930a3c76886f90a424de400c84529c671eec3e48f9b1d3a3b2479d8037035e0b3c5a085510eaa2f82715c5310aaa4a1a70dc3a1075236d2178c07905e222e61238239037e0164ae5845285e303343e48edf2b82091c2a58bdb035e06d44638e92819b3b7cae0824708261eec20a87c9082e1044066847708ea152cae58e1b05660ad402e801f0042177c2f086130eaa0c241ae892f1dee3cc47ab8e2f0a423d7cae386f1086a141422f88bd117220041788e930a4656047af42f184ee104c20b8037027206bc0098bbf05e22e8270dcedf019a11dc23a95cb0f925704123854b0a0a231cae88fa91c92148429395c31c821c7470d813b0a66391430c8e331c561bc427688df255e116425d95bd1c7a159c5f985611c1538ce7228e1b047209041b18e2f1c66087c3a681b103e22d8a7d4c0cd08ee231c7d455c58272057a7d4c4750e3a0af4ae585050a42149cae195c5006e01840d78089101e4af446e8fa91f5a14cc09d845f0b9a13b27d4c61908be14cc7d485552b9d57163e495c1048e152c7568ea50a6657143a68e92abab200445c55d38bee5276a4e828eaba33b7cae087bb0f923e6c71c8e9d0eaa57042938f972b8606bcae7874d1ead573e2c58bfa9017074c3b0880aab9b00e414755c588225712ae5c247047205ec0df55c9803e03a2ae3cf570a663d7aae2cbf71b8e382c0da87e50b16252a5a4cb490aae2bda7c7d2d905193c6675682d11d253c0e03086190112203c95e845f0a6614847524eff820608c275ed5c11e313a1657583a315d939ae408884b051d393e0d7808891670b3c2098415035e2d0479d835d026e22ca5a0c13911650336ae08247082608e420a87c9082e4e4c2298015002e00640198059009e015415982bb057a177c2f086130ca2)))) (q (q (ReplayFast.packedGroup 6 0x31ca7afd46b1ebd568e2df85bd0b82125c24a80270bce140aac4c7b90f8e1d5224ec5bd0b82031433f849cab031e842db55598b7a170424b8495002e175c2295555898a53363d485c2a99324743bf4f938b7e16f47c954b1895a1132a50cb5f0b162d62a4ec39907360d54a4bc2ad0be13d8e7b1858f0b422ff2a46c103294151b62c58dd8a81b12046ec4fe79fce170a9f3d33f02b523ae47588a8a6bf085407553479036204a96ac7e30d5e0974943cfb5084949f63f093db1fcf4fdc36b47fd90361ff27dad40d113d3ebea3c87809f5b3e3c0464fa98a0a14247ce8e729f4b1e742d94f9d8b7e16f427e4f9b8df24e1a7cbc21b0b6913f60a384fc9f2711049954e559cda4f0c72a4f8b8b7a17047c4c67309293e0e2d480d304a21f541f6946d29993dfe3b981e507ad3b5633385f91da93deea4b94b09ef3408c86f84a321b53dc613e827b05bd3da61fd937a9ec755545af4f5b8fda1d527abc4451e9b537c3214f478bea3cfe3a682c70c892d262b08b489e6f01941504eaf815e129c7574f31861a3f9a74ec3171d393c661e4936c916b22d496248e391c621fa77ec00d08bd3b3626d85871d993be63b3857c9d9b15f42b384a71bb53b262b38dda9d5319d43524ea18cea1a8274ec1ed116a0a42749c673093139ee2b08bd89cf3177c15b4e758cfe126a738c5b303b616ea737c5b30b7639960ed85849cc30b3cae6445d8c32018422e4e5d8cd20c549af4e578c321912724c8570ff1386e9a092c48f8712bc224434f8e865562008c02701d9002e72e800b06de3992005cf19008e17f41488849256e071c42888af069e3a4c7378e571c9209fc74e88bf255603343e187bb04821f247308377057e00441a685cf0b9a1bac37882a31ce2002c220938d0aca160c24484a11cf6181c33a879d1c3617c434e86490ea9004613f80cd0022003409e82a31ce2172c309861b08821be49c68e790aca180424485f1094219d473d4e6f87724d1c73785130a1239d473886f90ae24e32749c0470bfa3c64ad94d67808e24321a7c5050a4a14ac2268e711cea1bc409e849f069e0ee474e429f9e2a0a7c75c8d670bfa3b226b3c5fd008e1414a64429f9e2a3cdc75c83091ace396214ec275053a0a7c9cb4d679ace144c6b385172b523aa2747c2532999359e77e8ea11d9a3a3c0668d6706ee3a4a766c5fd008e033420984111df23b3409c8d6706ee3da43cf840703d208640b08f631062127c456844c9acf104c20a84171ace34f41758cf29d9b17f402380cd082610447a6879f080e08647988f47057e127c76692d69df317f4023830f1df13c2622688b110a60a42750cf090bfa011c79f8ea102723d5c7d2830f2b653d5e2fe8047019a104c208879f080e07a47b88f5a9e133d5c7848f2c9ee3058415f95889e131e7c7844f3b827a3cea7b6c5fd1ebf011c1484f57861e3d4e2fe8f4b808e56ca79dc6f109dd3cde18483729e43128433386969e330c2c18c8e572b2e39ea784c6071e0719cc3524efdab363bc277cc29109423b3642888af089924d645189349a070fb46814e998bae179c39344dd8b9a0d32184c30906ce3ae2184d5a3019a3b342fe85fb1cce3e0c7c5836306d20c247a98f6d1d323be415f804309ba0c2cab5885110663bde28595aa9dbf19a434a4ec9808e3b2496b4edb804e00640744ec99d92033276ac44d25621a52768c44b27ce13b2766c3691d123c3c78a851709ba033402382bf2b5a4b5a26ec13709b9020e02f81ad01053b2615f8f0e972f0e8c1d78b969d8b53241474ebd8a2e112a184c413082e19d41844eb586360a32757c56709113ab696a86949d4b037c2ca86469d3b395c7248e6e9cff1864321486590ca2074aca4e4b8df24de270fc13b02bd24561d08b1a828b245496b40cd9dbe105420b80cd028a4dc416b82d91e1e3c5472580470076387a725c415082e4dc416b8e4b1d7139ae37192f29c9717f420a84170c520aec02e9371057a0b6496b8851102e56d47134e41836a241a26ec413082a137271cd329089538d602394c905190fc601d844b2652021a1a3c047068d05160668edf028a0fc4ae0847c9c4b0ea41d78cee9207177c35248958826105420b8641860656e41804551902e241a1f8c2d52af50516066814507e217dc2fa8ec487e33e242fe8ed8828b3ca476f80cd1d7205141f887470c0e1c5c44a8903112a105420b804725ae154442589130c8201e4712861305ce0ad2320d5c1082a105c75a8e390c8201ac36482bb1c5f177c34e4e25808e4b5c425891326cd385e489864087e33b7c0668eb9028a105420b83f10a0a385c023844b1162214c96b82bd056a17542ef87230d49385e0668edf0c0e1c8c48182bd059e55ec71a49039dbe57040668f7b0c32240c42589130c861b243514903882a105c96b80391c6a1a940358e7e87e33b7c0668eb9028a22541f8891710a64b5c145804700863a64acb836f1df20c2c7b64895857a0b34167957b1c5d0fc676f80cd2b820fc47bd86190c863b7c0668eb9028a181c36485a50e1e1e743cf8f6d0d4257047bd843504e61f0c2098241082a105c2ef86730cea0aec7bf85831df20174010806b01660c2c280835d1c6a0a2c7c18f370072212409e87f48b4b181c39385e70d390fc676f80cd1d720514ae0804725ae214442788af112a112c22489032b2e) (q (ReplayFast.packedGroup 6 0x4bdc46395b11d9e3b1c76b85f5093e14347b784449b3f02e4182487d859e38a243dd2bd1df9215e40c88bc8a535624294484f8a1a127c76445299d2214a46cf8e8b1e56231c2fb8e871dd23e147738f5506d23ce4378813d06ee0d3443d887d10ae213c151800125ad3a5e02f94228a533a2c7438e910a52231c7c245298b8216fc9e18e911d16115c29488c71eaa231c7be85bd25ee3e0479595b11f0e159c2df85bd0e9a14cc7054e919b3e3cac2fb8e8b1d0e115c2de80471cb64b5c97b8851115e112422595b10a123eac24f8fa09d0f14947ce4d9f9e560b3478845cf84be4d922dbc3711d1514a64638e6889cf159c6cf44578b9e3e2c2e7849d0a523a1c79584e70be6115c4268ea71d22556474d80410a1216dc2254e91893a3a1c3348315015a17cc2938ea51d35213628e8f9a88af115c2948e8109ce173c24e8e87087e16fc2de8e971d4e4cac7cd8e910a0a148474d885f0772213274bc4e70a523aac25880c90476090c10e84db1d2e14bc2df85bd08d23a7c2998de30b1e316a74bc4e70962115c2948e810b9e12747438669062a3cac2f995591d36010494a877b109b0db474b452989ce115c2e7849d1e560dc475b85291dae3bcc4268ec69de701042588669062a02b42f99295089222c440f85a101bd14a624e8eb70cd20c5405685f30a523b1c752c041095e4a543bb8f988b6f19a418a80ad095e01042db4d17a9be11224a8c03526e92136296955889cf3ac47cb84578b9e3cac42684571d62254427395a31f6125462df85c10c3618647a444e792a217dc13985bd0b82139c332849492a3127478588491d49139e21c88470de23d3a22bc4571d15139602f895088af3bcc33480ad0b9e12744268f0b007e3cac2fb82730b7a1704ad18497092a3c8c00f85df0bae4cb478d861908ae12c42578f2727ba3c5a22bc4390b7e16f42e08d171a223454273845709ca4e5a294c5292ab13bce2e7849d1de53c2e18d830d1e1521367c585cf8b9e3a2c7c895b1007e3cac2fb8f1f1e5e0c6c96284a90cce02bc295884ca5a718449c94fb3a9be112a7ccc5bd0b6616e428281e9089a538c06f4f9786e23b727c8ce8b06e23aea2dbc5bd116222ac40f85b690032004454484d8b7a2144426881d0b6f246406f869703d21ddc2db4f738bee4b4a7afc5f705193d267cf93c31ddd3d0610b85bd0a56560279ac675060d3c1e28f8f9c9e0b186c30c8eb39d664f0c7654f01a9c6112277dc5bd0a4e571c7cb44e98fea13a44234ef58b1e3182776d4f909853ba62df85c10c361864766cee727863df2757d3c308f93a8e36484d898cf16fc2de85c11c1637ec2408de4953f11dc723466d80b24f22309c5bf0b82186c30c8eed27863e622e7cf2b0b9e319c4638eaf0cda3e1c25180411e5617d47cd8fab015e10dc2df85bd0b823a8c6ec8ddb1ba62a7c22684e509ce121c45387f5108e017422b86129d473e6c2848faa8cdb3abc3e08ee90bea3b3428984a71f3603243368ea31f613b362868ecc9dd3129c7cd80c90f8208ec12185bd1f0a159c76685990b3637ac62e82210f3e3e3468b837106363b1a757cf9b01923e847d18f81095a14347578fa71d4708ec12185bd1bb616342c78de11d463162757cf9b1f423e8c7c0850d095a3ecc6894ea38f3e0882633cf9b019208ec12185bd1d563a8c10e8ea70ace3abc2838c669d5f3a8c7558f9b1d4e1f042cd8ecc9d4b17dc148c03f0521173e2e78e8a918b159c79d4801922618fa336c4b10082113445388b1115622fc40f89191d49173e79585050a5a14944628ef5015a09dc2e78fab1f463e1c21c866d0bea0104251844d114e22c446e83691e9204f437884ed0026211c299805d0c27184c9968f988b9f3cac282852d0a4a231477a80ad04ee20047d08f810bea0104256844d114e22c446e8eaf0b9e3ba41b48f409dd314947d084390a0a16fc2e0813d09da004c2998f9127863ba402f84711c7d3abe46e8439015a09dc1b48f41027a1bc42768013108e14cc02e8613265a3e42400c66d1d5e3e142b388009d5f19b425385f50082113445388bf1d5e3c8a77acefb1e023c1478385f50082159cad688a711ba3cec1b48ef4918b149429685051e6a3dcc7af8f851f023e1c2b3866710033abc46288011e760da479c4f5f9e5652c47af83711dad3d7e219893d06363d7aa58c433127a22ac48c88b1103e229c45f84af00823cac2f98ea51e3d3ece18d83711d9d3a9605786671d5e1224752831b1eef0dc47694ea5815e3a927b9cf2b1f4e3ecc7d88f8d0946159c2fa8041089a229c46e8f3b1e9f0da47a74f358a4a14b42828f2b1e6a0dc47638ed71da63b3c2fa804129623dbe2b388a711ba3cec1b48ebe9e6b181c79595d90a0a14b42928f35019216fc11d82430b7a08847b98f851f023e1c7b7856703e631bc38e95a89ee700fc2fb95b29ebf17dc7af4f35807e17dc18b95db1ede3ddc7ba8f730ace52c445388dd1e760da479a55db8c0e57663cf8ea8abaf5654a71892caba316f42e09318ab9b4af446e84ed09d617342408458ab9715842df85571c053e5ead2823b048616f44638f96ab8f1e842d955c38ac237eaae0c1a70b7e251a3ffc8010ffd56f62908f9a920717544814fa58b7a3e92adcc15f106222b422355b18f3a16f429585b2ab5b128c22655ab8aaa37a2ad4c5bd0aaa) (ReplayFast.packedGroup 6 0x342c687868b1a0954d60848336aa13158469a54f9a9f24574254903aa9f312bc250903ea9c702e407454b19a3a33ec1f08d04a95308cc11f8134a94304c4a47c04901d151b6132821aa8cb323c65f869119bd51762649300a8a7337c1f58cb2a89b3d3422453ff8bae17549ff5423996e0fbc605541584ca04d2a06cc93180a0fb464153ff86660adc00f8304a7fb0ccc18148b5807e22d270dc03f1c35002e184800a9d8b17d47624083858a020a3e1c0410f853a7601f8e9c9dab128476a4c718b1a31c25a0c04316814f76ab291f6a7a71f54aaf53938fc651329b3c3e527f94d9612e9452933f55ec4cf4ee784be3b9a767c5fd1d9d378e2c78de29d6b00fc75a532b80864b5a97cc5f527a53d1e30d8f469e4317e47904eff881e3bfa94fc10329514a560e994649f570974a444fa987de51727d1c25f28293e8612b93fe9f3b103c97c4f878bfa3e1a7cdc7f125fd3bde0cf8ef69f330fa4a144e478a0a391a7b9c0391ee50f161f383c4927b094ca474433886624f249cc433127121e613b88789de701347794f9782aa16da7c9c5252afd10ae3f5842a9f2316f494f4f87808e11227b7c5f5124d3d9e2b8849a9ecb51bc1804f4f8e8654227a4c6230c4a1f3a785c5ad1e153d1639683869e870b7430282e49e7b02e405a92ca9e67170ca8584c49e1713c4784c1db0b013c1613195349dfb08f411a821c80df01bc1264ef785560e6a6fec2d11bf9130607c84c09de70b6c9924e67819a0b0c15f8f668017002c73349bf819a0b0471349bd937a26fc2f842f18e8e0bc2566c55715993bae77584ab09424912775d239094a48d2774c67f018a16bc24d46bd8d7a17c2773c0f72a364f6a4a5c7e512953b8634687d50da93b7607c86af09893b4637d87268aeb030c2ba849a9d9f011c7844ebf81720c1a743c7ef26fd39de2c593da9cbf099c2164e538d5e49f2723c50b1dd1378e0e68486953f09540fc461384be31da243c25503f5003e00795bd0c26121c77d8faa890f184c7728487001e14a429982490b7e08ec1218efb118e3a2c10e8de3153e11dc0df8e47035e2d726f1ce8b049216fc11d8477037e391c0d78bda953f39dc01e80d3153e01840d7845f10ae0212309cee5090e003c11d82430b0e184c29988c7043a31be4628c678b7e16f42cf858f1bc523162df85bd18b6162c63746138b0e121c00795bd0476090c31b8e7308ae055410e815503de092411d85bd08ee06fc7758e428ba716345f14487801e3b94ade8f230c1a56f4ad288c7090e3a2c02a84532ba214cc23b88c7049216fc11d85bd037e174c71f81af17b6162c5f945d38b7e16f42b38de317e616742b08e0d0e2a319a243ce8b2ba209242df823b0b7a17047d58fa30a6611dc0df8e47035e2f6c5f9848117cd036e29985071bfd003e06d8637001e3a2c74385b708ae3c5c2fa8ee5090e397c7398e531f521bc409e8533008e3b42243c0db0c6e003c7458e871dca14342db8f170bea10d429495d10ba609cc0238613114e22c445488dd10a6244c75f8487059a3d847ae8f331ed6199c7a144879d0e14a49b3855b090e1d342958f611eba3ccc4628f649d7f0af496b45d3886a3afc7698edd1d9e09e429986f1027a142433385d29bcf2374276475d8a66560a309c5bd0896141430985090a263eaa06dc00f06d23a2a007cf170bea3b9c022844b1162214c00780db1f260d9c3ae813b1da60a3c1668f608ebb3b9c2fa939081b7003c78b8ee70bea4e4409b80db027604e47a244878a5216fc9b381ab8aaa332a06dc5bf0b7a018e37c8502801f3b847798f171dce17d4022844b1152244c458881f0b7e16f4007884d0df2140c00c8063023204c4ad18f271cb63dec78f81ef015e036a031c1a700d614a405482bd0ac24d9a007cee51dee3bf47798f171dce3b942fa8045089622a448981ab114e4af4294845908be018c782800d001e158431f86af0fc2170c47c88fb11a6247426186c902aa14bc46e84350b7e16f47858131090e378c27584a31ce5121e2df823b048616f42438481108e1d74ae087151bce16e49a88f1187b6086a785c5c109b13c162fa85290b7e16f42b08dff0c7e1f8435785c311f2234ca0684c29dfb3b9c0aa85bf0b7a161c2978efd28da37fa77ecee51def14cc7914ef39dca115431b847c8ba7174c2764eeb835e5282773c50b1dce1414774cf9b0a2e3e12773cefb0a0a3e6c28a850b1f553ace2df85c11d653b962df85c11e364f0c7704ecd8b7e17047664ee38a0a183493a4ed785aa01340774ec982763bda75bc811105d395638a85b897f722ac48c86928c2708542da45298c32186c31b8bfb08ae39547648eb70a52141c28486132b4a3ba2294c61b0c323a9431b8bfb0b6e14a41668e8b0e9a1f1c3dc87550b8a3b147748249047614b4ae58bef2b1a333a762c0471d893b265fd8e871d152fee30d86191d4a1d343e386370f721d5412485bf047616f42e08155036207044e38bfb027604e475b932b1e7a4f0c7714bfb849208ec0aa81c10c32186c75281b10f8e18dc3dc87550e9a16fc5fb854f0b7a2fec2e293911dd238ac2c58efb0c253ade2df85c11dd64f0c7ca4eab8b7e170471d93c31c453a962df85c11eb24f0c7724e558b7e170472a4e918bce176435245298b7e1704782450d9d1616dc22b8f2b0b7a3a1c2948ed31ca6))) (q (ReplayFast.packedGroup 6 0x297eb7b83af14bd5cce7f591b5225a46dc2fe8061251a0fc2af7d5ef0cde1aecb98c7210d415cbe3f093f9a7f21b52b1dd63b16c55cb63f186d4ae5746d4762912cabdf1b74af753f7a7ee1b4aaf7c66f2bde1a824d7ca930ac226bab94c3fb06b25a7ab93c55b17951b463f186d0ae4b06bc87a57239c06155c5f757218fc61b44b8fd401284d5b1e2b0855b2d8d5276b45949ca92f5a2c0d1961d2cd6525ab4fd3a92d3e4deab8ec43d087611f241fc75b039620fc3c14c3998720e845b1571ba52a3722b8cc70f26c5224ea888893297d13e60ef84f8adeb5bd44e34c45ae320f841f68c44ae3331ec1ef8da8ae2f4b4c23e57158b3a170ab89c0a705c95c4611e8245018e4a82b87c15503855c3605382dca80b097c069859f28095c2e03282a2ae1306041115707906a245a4a2c68312895c162b0895a824304842e15703a5420712b80c4611e9d5bfe0a88500adcf065cb7356c386a25b0c1ea4e85adfe3a141d783a916615bfe59c8af707422ccab7ec7d71e653e3e7c78088adf7155c6ae4b49834e2d225a9cb5707462d4ab7ccbb907462e9ab7bca5f074626aab7aca950742298a911d231211612bc91156f38bca17ac36344218fbe1082b78c58f1b615bbe0a38184870b06241c24e0f9c1e15842aa8bf4addb128c88656eb8d1631c227cc4f90b095ba6345943c89f3160c27c85baac732ecc1d18bd09ae358e46b856e780e25b42b72c26104aa096c5ab4ef79dee51faad9c2352b655b862ea96e0adc7008c00f801505564a8c03b52e9ab324ba2266c4cd0c5611f2987c255261d5b862eb86c6ad2b178cb4a56d18f9a1efc3e587b72da15b7e33b8498adbb1f343e596db816e02d412656d980b2148c22956d78cf20c12b6ac59f19715b4e060824cada34e1415d56a9a5425aa401856cf86da1e92b66c6230c5a0b92b65c26302e64e3c10f809b012607540eb803104f60a041b956c9840203b2b63c55517d55b161a88f692d8708f41cc56c180a203b4b5fc02703095af613f82811516580453356bb8b3a3532b5cc18707395ade33c8302ad6b1aec36056b38b3e07dab58c3f906b2560227bc5ad09ed297e4d883a914bd5abe1529672ad5b029cb3b56ab8f3a1a92b54c16703795a9e13e827b05b95a962f085e70d8d5a8e11a8548ad270764b4956a187320e5c0cf82b6ad3f0784182569d8b3e3462b37c23308595896b37962517255a6e0b981c2ad331514b4bc52108f95a562f486c6ad271efc1fc95372d12086ab48c4610a895a3e337869ead1b07641fc835107a95a2e13e8281072d5a2633c8d9ead0f188c33146c18cde1a8235ec6c10d795a162aa8d2cad070d641ea5681984a0fb469b5113a2261424886567f803a00ac0764cf7874233da27bc4f71e1159ceb398396acfb0fe41ea567b83b23da2b3ac2a52ce959e60288184acef05ec0e1567586aa0e5aa85d50b097d5666220843d0a8938967129598ace70d541a89363005651baa79d4f310c30a944305671880210a2b37c55b2c4a2e2ab36c9a1134617c251aca33146a17c2b35c355073159a60cb92deaccf0d54a2a5665991215745b3566388ce11f2b30c27f04fa54d2b2fc4f30a8959762f884f32041596e05382e6acb3045c1264aff84aa2bfab2bc5970b323472b1bc54b2c6e1512b2ac0bd060935862b08d60aca7158467054bba52a52ec94f56518eb207343c0883f907e07e2b27c29905bd0f0e3ad83c2ac9b1584660564b89021d64a879487128559266cf8305017a04d2b23c561170d59160ac81fc906f16bca1b47fd8ffa037a0dbc837036d0f261e48302ac870d44961564183460e72b1fc3ff294958f603c82e0a75b4eb42e1563b8aba31aa79bc55719a9215e030959110ae021a45dc8bb1e6d58e61d783a11b1558de0ce8500ac6b0a9416f56338ac22de2b18c23d07391fe640887f8a81709541f1940aac5f160c2be81df26f107fe3f281feac5b15845c255d38c32574aaf7c5d70baa57ba700c5571c0158ae023844cac530f3412656279a56167468956258aba15846944fad80723eb2940d281211a420c2509084ac47338c1d78b7eac4307940ee8500ac3f00e47b9806125b558760d1839aaae7011c96b52a5808e55ca090d2a502413cde3108f36ac37098c07556198ac257a2934d269217e128c92e5573aae63e1aa84d50917214bbe7438c26844f156c69a41ffa5de10820fec1fd044e07fab0bc0d319094f7e5b3856119214f4e2d0951127be4f4a987c5a12a224c3c0ff5615a7864c8419b4e0f97fe155c707561387622f42b08c0710571579605b95e4ac1f02ec0745167abf2381a823d163208e128c8b3560d96f21574666560b9bba1a346f056098d1a36dab03d5f92c0b2ffc2ae8e06ac072f4c2ae8dc2ac0307941ec55ff80ea0adaafed329011957ee346868f198557e62b0855b17d957de3db87c50ea957d628e8544abe711c42a555f18e5a06249ae55ef89a61b1aadbc0152b6d57b69e282b8abd715545c655e99726155c69755e7842603aaaf2c20701c922ee42c88bb25c1578e25484c2abc302dc10380ecabbf3d3c69755dd9a520ebc68455db87462e02aecc559114e4af422f55cb88aa11f2ae3d2ff04ce03aaae0c5b101d556ce1228134ab5b086407555a9854a0e6aac6cd390ac22e52ac4d329124d56060ec83d4aaff324c3458c84aabf) (q (ReplayFast.packedGroup 6 0xdc4363933d051254fc266877702321f14ad9871727560e6488f892f21ae46fc8358feb2ec246d401e85f3059212bc8bc918701b937f66418c91074631fa19accc1195e0e8c64e42978e2e54fcb9884cd0d8e04643e295b3052e19e48c3839b25b624bc13481350212592214bc4cd2b661c5c269953f2e621b1c08c87c5052e54d41cd92db2e8e5bcc49782692756059c0bb92dd02690a5e266973105121c5c89284d32a7e1b1c3bb862d052e0cd4b7097330cc6041c09a8269140224de6fe96fe866b09f426687172b6652a4a9f86c70f7e1f2c3db87c5066a09a449b93689403320c5b383af19210a5e8c7912d20d619a42fd82f328620c94254829723710a26b98828906e20d9c5004fe1a316407c1638fe0a3170b44162918aa23f1814b434a01aa7e133436387c52b661c5c9d58399125e4702144d53f2e62133436387c5051209fc33c9187223e56cc1cd8717238224bc500826926d259228c3c27f0d8e18b49ff83332e8e5812144d731099a0a2288fd18722aa447c7ee5187a30e447c15f8fe0a30f403c1609186a23f0b2c162911eaec74554846830d23410a2608c919920f63fec89e91c105960c340da8288aec35d8cbb0868f129632ca892d291061e4a4a7e9c315063a44927dccfd31f715d8e4a58c82aec3252c6574fd3862a0c6c7e9575fab664b7abaec2692b6606fa368d4010da15d6ea139759a8025cb2893d127062240eababcd0918420f7c67e4dfd9bfa55a2a5ac40126690a2601c94b525b20a22baaccbb0aae2dbaba9cb6f19820ebc657574b875a0e9c677573d85963f7ab50c30f2319133626b84ccad1304ec2889390940f3db4a358f86899b1efc3db9731099a5d2cad287a4899b1edcb9887210d8e4c6c3e687bf0f965a84ba587a50e461c5cb43971d09a604ac099953f099a038c0708209140e0934b4496f325424fe69379624899b5c743db87bf0f4a161c38b87230e1e1aa4a9e9739099a4d8cb44973d26164fe2ba5c7212e625a84363931b02321f14200871706c60dbc1cb81c3125e4b6ab50c6c726361efc3db96a12e961e92b50c6c70e1e1c5c1b196872e3a1f1413e862d26c65a8415a5751858a4472503d53f0e2e1b1c08c87bf2cc251bc9b4968d25b628049d78fdf057e3f52500ca1114020e8c503516d8bf217d48b6574f8bee17ec2fe925cae971b1c3e687cb0c5a5d2c1328215041204ac12696112e9b0e341b9574b84fa59fca9e93692e6718b415b5729861e433ab93c00d27215c66028851f2ddd5b769d78ff92dba3f529d7d719275e4472b8cc2cf05824602b7fcff9059a3f52b7ac1af21c55b9e86f90e321b6213c870401180320042b6ec2cf05863f7ab66cffb1faa0c3c7f152dba38245e47f5912d05824b6ab57cfdf1faa0afc7f556a583ca3da2b4ac0b701d958ee390870f274d3ef63f08fe69f733ef41878fb8975b0e8c5d64f319f923cc47ee56058cf20c0cb9485f0a5b7017c96d55fd86665b5a96dc5fb00724b6c96b55f9924e00ecafe40dda31e037483547058e0a5bfaa92c5fb25ad52d601c808ca7031e841b940dd8cd20c5405694b501b91b1e26b95ef0d8e09a405084d3038a56cc98581c5038605dc0b993432cee5ce407680bb2702064c3df96a52dce4de416e85850b6a5b3a9c0c1732cfe4da2363c0a50e2e1b1c08496612bde1f343df87cb0f6e1f149c08265080a04d43d2872126d20824012802f2b320934b5781a4a7031c8c9c086590d8e598436295ef0f7e5494b6782d70b6a54d40a1870f26c61104b3f94a90b0954969c086590d8e59843db95492bde0af408c87bf0f8a1c3c9b18441087e10f421d967f2b3252a4ad985850b6a1e941b197330732297a9c0c6c72cc25c749b4c7212e3149be635974a9b47464c18791308d8f029438b87b72bde1efc36384050f4a161c39182652a9254946d1960298d749bc8cc830b22791b1e3db95492bde1b1c1fd87230f4231acb0146c789a65b84b4a96a50f6e57bc3df87a50e4616d436396b72d9a0a5c9c0962524e34da49389191062a473a938c31124e246629c0c5b50b0e1edcaa487bf0d5204ccad293f9052603b401396dd016e16149bc853f08fa18dcafc93812c7658148e78fb52de957e6b7295f92e4e1f7c7f353f9adca5894ba5938124de57e4b9387df27f15d2e8c891cf061e44bab67c7bf0f6e5b3aba4ce2517095d1e26996949f6b1f8c7da9428ae8b0e8c94046c787f61b1aba1c58f1bb55d0613d829300615cf63df87b707f63dfc3d295db8e4616d2635c7bf0f6e1e941ed836306de31aa6b6c3a91ad9366e71295db172530e61fd83d696a72d4c61c4c6ba9ae31acb5b89b32e7a4b0c2cd8e7b1b3531ae2cf859718d615845ad562dac5a3432b9fc68f2e59591eb238d1a9b475894b9f94d717860f742ae8da2ae7f535c2ad856107ba2ef2b49c88f10e65232a92d69306d25492b01d6032e4f1584b9351a5a1324694186915aae7b31642ae8b58ada30f7c1f48cfa8d8f1c3c3e687bf0f961edc3e28f7f2d8a07947b4827f2dae19e41b386bd003e1b1cb688f4905c55cee1f18d8e89cb17ec2724b53875e2d4ab9cc01b005203b2869c2eb2919366e6ef8be118c235e46cd8d1b1a9e05641d082eb21a55bd66da8dcd0d1e343252fca5f2de95cde2ff86a0ae6b1f8c21252a58bfa4a92b98c66f2e615bde1d183af1755) (ReplayFast.packedGroup 6 0x4fde9fb93daa98b1f84a6256d3860202f4b69581b8ac2167c5ec5819875a4baac0bc29b01ee1ac43769467024d605615f82c11fd55cf6b9e9178b0271ce43aa546984a251a2c08ca8114fa00c24dbc9b7136a00c2378c13d0de10a2e2fb828a9ca31f14a18839a8caf193c32b85f08017002c728580f8bd61774352580d863a40dac05d80b1a3a0f8467d580b87d60f746ce57499b365d22c04c27f2522287ac03c5ff30021a72b09c3ad2c2537365ff83ab1b99601634786911c11600eaad8d350d223852c00c5df0bae198abffc5e30bb6198abfec5e50bba198abfdc5e90bb61a72bfccd051a360ebc5c3576984fe5da2bfbcf4f2bde57fabfac65d1eb55fce39c8398afe30d4c1ca57efa986086abf6c0a7038539269d386e8854339241504ead8bf63ab475a4d9b8832366a889d1130a2e142c92b57eb873e0a6c8bc46978cd21a5ab8cd719204607c483657e998b216846f057e792365652bf2c05726493ade75b8088afc711d479557e18a665642bbec0b9294105763ec868d2efa0572befc047008a430abeec7f10dd15f6e11a92feafb31cdc2a247098e321c242f857d786de0702beac36325855f4e37c85210e4d078e37c934e83bf078c0ef57b380925ecabe8c7370fde1d529c1c19927055f3e1b383d4af9b1dacbdc8582af971fb43f48726af934b0c382902088431e04a3c8420af8f08dc7cd5341aad6010c09c9340af8b07943b983d4af871cdc9994935926a1d3abe0c5dd0bde1c9abdfc6010e4d5ee621f86072f715ef6bc586f90dea091c2a441df83be00c2249c4f12cbe54042a387bd0e7e08f435385f109261612a2dc7670b091dbe0f2945a8ed71dac3b785f088b7575422d57bb803600b40c256bf802e5afa39dc6250e7617c2bdcc6730be15ede1fc8f7eaf6b214c73057b3817600c2bd8c2cf1cfd5ebe166932aaf5b051c01857ab8e6e4d3a058d2b701620bd40e787f48de31bc41a657a98fd610a2bd3c73b2981023e04792deaf4b199c24449119092244273fc8bd257a214c488c9111ee61a3c73f57a38b420fb47d15449820651220ffc26103fd5e8620a87390f9d0e2639487c507120a6419e4e75818a39d2bcfc01b005203a293bd27705755e7639f854aaf235e4419c579b803e043415c885aaf33050cbc98498af2f47d48f384a920ed5e5638086fd0f9d153639d87cf0e021532bc9c10d25955e4608683069edf12b47b7578f80da5e3631482b8a97f1f4c3ad94bf252f4a5c3c0578b8dee1bd43e7578984a20fbc06881faaf0f0974406c3eb10195e160b5817d27815e0e12e83dd10194fbe08193eeaf031acc14d86ecaeff1cd439985f0aefb1eb43bf577b8fde4e6a933c25d24cd5de612e80f90fc61abc9f657778cb63d6abbac25d0102499e9338126aee71d9c3b187bd0e2a1c4cb1b846326093e7624784ce90df18f43ed80f725f621bc7ce577188064cba046c52108a5022e39b854a80030234000808aaedf0fe4a9b55d7895e575a161c2c32bd357a416682c722395db631787ceaed705c40b28417278209340eb9474aed309f419f576784ba5d6a031c0630a5d5d9612e880ca8931acca539449065d567e20786b32b3e0cbabb0d26702495d6637c84faa87350e40944e2f8baa38ba161d1bf058644b2ba9d1d723da144487157478cf61252b99c7bf0f661ba2b98d48d294e512646c887482c7003c795415d8fc6512420f400582c600140ae4fe78fc209547f34c0987c23022b8cc1ef03e64362b68c43d2da132966058cb707ce3292b79c7e10fae373ab58d1d920f2128c8f44ebd806e3af2041c03701051f0e2fc87c2aa5b0984a96516d8bfa45b2b3ac2152e3130e63b48c38ace71facb38566b8e7a59aab33c73d2ce9597e39d965ea8bf1acca2f4eb58bf63ad2b0ec73d2ccd13de3b584f6ac331db4b5848378ece20daaffc7432c3957be31995fea8bb19dca2e44e9887213a219ac3352c3257bc6da5619873e0eb46bc55ef874e35aaaf4d181057e44ea9fec79f06e50b0e16191788d8f0eac1d68bee81bb57a4b0c95ea8133026423b80dc8133037404c86c727fa1c8407753fd81ba04c409687170d8e57bc051953f0e421f14b79892f2d165b14b7f92910cf24ff4b3996b6adff1c8cb1256f3a5265b868e091b5095e41aab68c62b0be13bd677a8deca52747048da906b225a17e4949946b25894696ba996d1234a36d2b68c3ad07622f1a949c4491f0e010481b4ef58ac22f7a6f4cef51bd146961d58be0959b01349bb49c5a34a2b344e251a58ac215544de4fd39fa64692948d291224a4a4c186907aad9f2e2c2ab8d24ad0f153c2ae8b8ca07317c4b36855714553f4e81c8fd2ac9319dc24a505b9a0a5b4460e5039863a0c4c18c90309fa73f4c81c830f20b53f4e18d8fd2ac0b0b0c762543180d65cca2c0c23d0b0115e6061857903cd05162fe80470289449e6d683e918b14176893830b062e41729ffcb6d0aba32c29b4d0790586412a266c4cd2ec5037626b80dca5b7042409a518b8e5a1d3a316c62d05691b4636897349c032f1c2ab8dae97eb38045f6854f17e938062ae8e009933146c9694c0799320f7c6034f379e6e2dec2aa8b749e6f158479b5187aeb25cd27ddc351275132767f591bf059245e2266d123062a40da14bcfc7058e3eea144cb6f195e0e8464e40ddae620a5cb67858706ce))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec21f86cf150e2a8c51483070b160f74a968eeb249a292c9f986a08d9f529436754678e62519ca4646cf9586596411f86cf12fe076453781db157e10f421f8aa309b2202cb2046cfacb2076c55f85db0bd24cbc5618aa314521a8434786ceacbb15842ab965d158a1cdc55e565d8aae566455e5659ac9a26eca8185ed087a59645628557157a1cdcb1b5659ac9a15844dd52c9822a4b22b26c26302e6087ab20d2c9149558ce2ea85e10c923922b14c1d502d6087ab0fc26707fe087aa7cc68b2e5d411ea7c9046aaab31ec1d88b648f3306640e045778f9e15dcaaa478f8f321e3c3e755b58c0e4802aaad7950a014d5e12a858f27594b160cc957ca423168412a943ca13b427481f804122b9427601f80472139483e2ce859719a1483633786710f9d482eb198cdca413040c3598f32a40f16646615205adb6596271ac5fd1c692446488826b24071ed497f5201a6c617c433a92caa2db0e34b1451498ab645228b1c7e70ea945863378675283d45265b991478ac2333a8a2d4fd2dbe050c19c51418a2e0d1a879c6f90a0143c6ba7916d22c617cc8b050ed8e0e1c4c2f850eb82ce0702868c7ef3025430e131976b0381401e11b81c0a00b53f40a14cd58ab6153c66a5003ac9a2dba800c305060219f41ea4f4d888a186c7a64b37966e155459c4fff89f216e273cc6751cf13ff621e84632cb93f5e2ad8dac9f9b15546d74fad86a64b0a79fc17325a13a3676883728217042c08284989cff3cf40764b0d8f6a5a8a585cb0d07462c2a5e5d671179539e679a8303017a0cf21a3c5fd068d386eaf7929927e24b0c9e14933a67e0012488c26b26ae5202476c7370ea9237e084833c916b09542c785c290cb1a3c2cf972e90bb23bc115856c908719d475f483381f25552377c7e9279d1bae206872d12151b360cb96108c8b2174002463f926644f418b907a8ba31d0cb2045cd90ca39722b9c3672585154630d8f3e89d7017c275403d8a1600f2058c4af016246aa275c2c52b69116e28e984c88b34dcc32241eb8c1e03ba0c7c49b1cf2056e73a93f1092d04fe2b99746823b0ae49b8806d259502c60ad84a90162231c87640b188ee11d40f5815b0962231c87990f11f9a17cc05890ef2fc260d402d97b1218502c60f58061006a17cc0ad84b121e23a3421a84db0a3615c49698e7521864344139831b059e02b4334961f122239fc3fa811d023602c4ac8818f027e210a0f5c15b08d2231c875415b83d6149c0f584b10a42116422d920c807b06bc09d8439007a056a22dc1af027610e4282803d08d213ac0adc0610a66116c2e885cd08be22f441a88190026056c065808489d7149c902445b835e04ec01e80610a6613b42a888e488b311dc80241eb83d60064c1941eb89d6116c0f592d308ea11a422c920f229206bc09d8e1a88b300f40d784592282451403085332b2204ec45e8551906a20640ad80d30109116e31f845b03d64b4c2549379309614c42a8463f88b607ac25886cd241a4de4298863e8d9b18fc2998469240913ae22d81eb25a600f425484b1035e142c27593790a6218fcc258551a28617ec23a846924161544900463fa5a6451c2fd847508d248449028551859e39fcac844eba5a6451418d847508d2483c9018f73059e1544428445b83d64b4c25484b10bce1764229801708b6142c234863f08ea126c27592110ae2483a31fc6f9241113ae2f3849909761be42f9914524060b3c73f845c88b7176422980170bce1bac0f584a9096213ac23a84692422482c9038f670932126c030920f0976159409d853308b613ba275c1eb035e176422980170bce1bac96984a9096211648a39143093611a42b2914109d63d9c8a244eb827613bcaea97e088b317cc01e831b1ee60b3c4288fad1066205c0698089001a056a0f5d2d3095212c4c2784771fae4014800847508d2401c7ff86190c1a60d400b8019309a400c09d853303d61bac2f384ed0932237c25d92af08b107ae25890050bf612a4800984d200604ec74e8ffd0f421c9c3a392c51096244c42888ed1092237495e8619086a17ec13984a9200212c4802863f0d0a1b3442386eb3096400c09d853326c21bbc45a845909d6093c0f5981ab09f11dc8029001306a00642859003309b1be4c25c5710a016126152833cb08f1ce4a21543984ba0fa40689438a8530f7ca14584583960f9c0fd53cb8fde4f2ab0fc2cf2c3d610e10f95a50435610605781f3094e037ac1fc5711f2552ae2df94aab07b197c9e7583b87e610a2c1cc6ff06b91a762ec869cb06f181c350422989021d840e9929529a223cc11488d7098560d629398338c1a114ac18c4a3088d60be8c791a7077246cac16c265043d60ae6b88bfeaf5b012cbd64123824608a409458298472091c0df581d847a0f52747c7d9039a1654747581b8b161204a6854f581f253d476e54d18b8653442b752b589424ad2b38d81b17de1fbcb38981d15e22e2caa68b5b01a22fc42d080eb304f16ec83b582581f24c22c0dd81d15e2606c5f68b8b2a9a2d6c7d4967317e1606ec0e954d15e22d6c5c580d104a2606c47f88250e6213445f2581b8fba606c2e158238fe210a2b41c76d2d05608606c86910645607e035833ab03b6074a9f8bf0b03b2e2cc0e8bed0d1a55345ad83ef0faa09b41128b9f084e1ac41f985a1045e2ef2c0ec7f12a91) (ReplayFast.packedGroup 6 0x25144bd88cb09aa2a424bdc2550fae2a042d48487148210fc2208a850b8623e447d88d31072247494f94a7151a1dbc53498450952616a4a2c2550fae2a042d481e90eee00ac21d801d087e11044ba80e72a8e170c2dc88fb0ede20e454a8a6891972a042438a41298e134c4ba44c391962b644fa4487890e089426189db30262a142438255143a2a042cf84d715221abc347972e8987604c2438225150a04242ed802b0bd210fc2208a1d0986289454c897b0d76505cc24830715021a949de876f0d2225142ce87d7151a0f6cb25497b890e089450e8a2515322a443469813150a176c2f4869f087e11044bd876f13d925ee50e8a9915221f543578a6907ca2a04770933912422a3448e96590b0e25ea512c5db0bd228943508487021242d4261802b0bd228e2512c487021242d4261802b0bd2289451cd4172d1a0c1a512d813090e08945428a81143a289454844c3890e135c2438225143a604c54285db0bd22a442618a810d422896347843f106e27b65468a81090247aa261d813090e08945428a910986287401780250bb600ac2f4801d087e110454c869f0d1a473c8f583e514d21dbcc2a8a8c928b287401585e9087e110493791eb060e1dbcc2b8a8c8987121c08480250056178c26182b907f251ba261c02b0bd2130c1fc8306919f10ec21f95471501130e2438225143a0424a0b8337098609942ed85e9043204d416a92910f461a7a261c487044a10fc220941f0f7e39945469417152228742ed85e901322a6434f868d30cd121e26188cf128a121a4e8c0e52521121e5129673090e161c51c954d13ea27b42b089f10fde27442144a6d84ae02040934a39ace6121c2c3954d133627d44f6826b084e27461ed93e113a125c63ed8970944b00ac2f486bb30463e6c1f98237216525c607c86af0c7a4fb24a2c4c3119e25c44a24a218ac2155c55c976b1565262e330971c930f09ac0cb9203073125162438945130e034c5104987b0262894a908a38928b121cc098987277a03440f4802b003a039412885870bd2262c55d83ef0fae41b41f9830714da2514948498b81a2176c2f4843b087e41cc8379521155e1a94250907a930f261c3f885db0bd2197c9fd4987890e03440f4802b003a0394c0985db0bd21a7c4c3907b0d1a61a24c3c0d1156e548456f497783d216e24b8d6730985259e9f48de292bf15544c74487890e262c3f8802b0bd22aa4243898b0dd70fccc114487b0b2257c12a85870fc2170c47d88390dd6263c3f7896712ee25c424383db0851121e220843f0ede261c0e68587090d25de2c3897692f71a34ab746eb92ce1bac4b887e10b0e61644af82550b8623ec41c897792ee502a375c7e10b0e61644af8255302625ec2e189010d5e5c14c32896329e61bac4b658658c7a3f9ab82c441087e1dbc4c387592e0a264a243c48712ef03644bb570588565c12c2cd77b30b1233e26188cf30b23a1c4ad855d0e3a25fac2cc98f0aaa260cba79704919f130c467986530b161a63478aaeb0cf47ac8f8856723e9619621d844130c7060429758618d1a5d8ac2cc267266e10bc2f685db0e4d233e261802b003a039c46754cd81a2548294dc7b308592b662c78ad8a16f209c09350b5805617a43df876921670c1c96548cf919e176c2f489e90d421fac85983f7304542ce01585e915530c1c9f9823725fd2a7621f84411df127a62ed85e90d49277e069843b087a10fc220859f280a42cc85b90a121561f743eb84810a6614245718ad915a22b1c39b9500919f10ec21f9547119e277c21d843f2a8e604c54e93bd144218fc068952120da100455748cf887610fc46789e90bb617a4b3986a493d3551c55487f13079233e46786c90bb617a4350843b087e551cb398aae919f1b24c0985db0bd210ec21f87770d3e551c5108a9d13be03e4357934c919716842c689e88987130c35d9858898725d454085ed0bb610fc220825f30c6161c2618a8d0ede29a44658a990fae170c47d8839119e2a544ed85ad0e4d2a560699844919f616432d985930c6161c4ba825f11962a643eb85c311f62474220843f09862a343b78a690fda233c34193ce919f1d6c3be48cb888210fc2618a8d0ede29a42de98630b0e25d412f9813150a2a04c2c80f9082e1fa47c887670b56276c3e78585150e034c0e58233047a232c54a87dd024207dc03c815502b206fc4d848cb8e6e153c54444c3b0c6161c4ba825f30262a1454080f9090242d434184c330ca12da261c8cb119e234c47f94cd098542d6c098a8515021204c31858712ea097cc2c80f9087e619cc3485c311f223ec47f88d311de233441284c3252a287494d87ad14d2035454c92fd216a276cc3083fd212561a63e887dd279e196c54a586780560074074586392ea2a04c2c802b003a03a4c098a85087e618c546858b090242ccc32c0d51439618e21f84410ede5964a81857d14d2276c11f876727e62a641748892b0c30c74398585f8a8e2a22c2ec91d0ef9616e1f3956eb0b3604c26c5857805e0094015801d30ab1204c085853950e1c5454a585181a6173ac09c6c53025613e5348759309b1dbc5465813887a10fc08a84ceaf6308f411a821eaed71cdcacc574f887a1104b51c1990a8d59c61759466acb3076ca8146cf8d9e278ab20c43b087e551c55146cfacb2076c55f81d914de08fc2ed802b0bd2)) (q (ReplayFast.packedGroup 6 0x23fc46988ef104a24945378a4b156250d44784a4b83660984561933111fe209421d843d3026134c525897f0d6203dca7b927c94df1204558981309a6292c4bf957709523eaa534c54f0aaa278c38e89f0945326ec9e581b307d628a246ac43d087e1104931853324bd1226244855514d1225e44b8f4509462352534c4890716156c3ee8abd03d2161c21f84410e462b442dc876f14e20f9c1e2875b252d19ae1f6871715a114d638e8aaa89130e2c5548441091219ac53488971e8a23542518aa30a6a14248fd836921fd29a60f4843f0882153c562965d13764f2c0d983df14d229ba335c1e90b0e17b42ed85e90bc610fc2208abd159e15744de93cb036619ac1ef8a7114d31dbc2da466b8bd2178c2ed85ed0aba26f49e581b30fca14d43358ac9039a4d5a335c255087e11043b78a7103964eb229ac43b0882142c28b923689130e2c2c3843f088214d42448ac90ede16ac5388ad10eb60f143eb83e7252d122629a8505155212247a2802b0bd210ec220866b0a66410484f8f5307d20c2c243830520c519ae01585e9087610f484d903d1ea60c2c1f48a6920bd122633584889567495429992508cd707b4282843b087a2acc299852b218e19ac8814ab38a0a14ac0f6843b0882441c864866b862e3d4a244c2550a0a161c44b80af11aa01042518447114e22fc24497a50cd650f45558715155d235621d843d088248dc29992328a6b2aa41c585650a6a2354559856503d239527a2c43d08824244299909495671f9412a85871572134cc09898f14ae2aac06994d491ab07a42c3848703662acc2ab88d5138e09ac99a85b891ab00bc012802b003a4f2c4d389b909a6235426889b71356270a559c487149e2acc269898309a22a9456589ab81a63b9a46ac98f2796256a29ac56503d20e2c55485870a6a16e244bc43d087e110491e8533248514d60e682551356235429a8715155514d612a81cd112e06cc78893cb0a6a2b3a44bc48104aa07343f285c311f223bc44b88d311e13c4624381b32796295a478c56f0ad61eb429984be91ab17b401780250bb600ac2f485e3003a26f44db84810a6a269c24387e50b86534447c87ad11a623bc25f85330ad514d6240840f253e1acc08188d51dda23c429a856a9357155c44bc715159d0e2e5548587087a10fc220834f2b32151cbb5974f0e521ed43de87c5030e08f411a82450b0a133c52f88bb070e220c1c58ad5157226ac4f88aab0902225a4d5d76b087a11042a3843f2b3208f43de858515aa5d3c4e38729030e22ec1c388831202233e2ae825b2cba16c463b8ae287172aa421e84412e9e151c11a823d0ac2156c4dd838b2a9e266a1c5c58703d20e2a45dc43d08825d3cbb5834f1356158453148979202225c467438b8ac210f42208547048a10fcacc87c5099e08f43de8585030e1ca4ba7976b069e14c40178025005600744e089ab138e26e44cd89b704aa07343ee84810b86606c47e88f90f5a22044698f4507164a7c25f83a71175378e538876f15912b663ac87d90f012ade2ab89c095532aa41b78363087646ac55b97df21aa10fc09d8ad9227e40d48a18ec9267e60c256cc5fd272206c48d34ab7888246b2554c4411552142428b836f06c643ba554c43b08820dbc1b190e90a1647fa54ec2430f9d2a662fe957295231ce41cb4a8d83b20f42544c0131192122a52fc42d14bd2a1e2fe9574950b05ec2974a819d0e06ca534c4870609290604c941e94731fbc21446958cce128434a4a2585ae0ae250ec351072e0e543de981c93eb1ce4bfa49db8bfa0a324d8c6b10d5e2ae4c098a5692f717e418a86952562249a4bad58901111886310970a929b0db41b88222928b035409148e98d064492405c58b297506ce405802f004a00ac00e84d3302223a454681b3153225ec11e8a9d0b562a1c21e84410a9e617a474ca8503662a642438a41005617a42c58481253e52ec46a88d314d223c447c88cf13b60c149b748cfa5fa1e9c45a480b83662a644678a9d151a202c064848711d22a445208975005e0094015801d1dce162cc0848cf901603244748a9112ea121c52085871dcd202e4748a9112ea121c52088cf0b0e3b9c4ba81b3153211044058a8d1f222512405c975129a15942438a4111d22a444ba858727b623e4988933b05d206cc54c8a810b6a202c9b78a68929b06cc54c85b1128b2a0406989da919f23a454881b315322a744678a8d0d0627d42c4894530a523a6017802500560074c08894d11d125ee21f844128b525364ba825f090e290421f8441143a0354a44946710420bac4698a69253e61320d9c1b315021a4450e48e989a22a120d9ca8103662a444a6859d0fae23a42e1494d8b3a1f5c4bd985d11f523a612f84d712e9232e0b9821a845f0f9411741b38d921ddc54097fb11d22874512858713ea232c4ed8265090e290435887d712f625349b394f9124229a412d891d03b226c40d9878302ea3c42474c7770d925fec5408a250b0e121c52086b11196276c21d843d087e110410a94f921ce47948f591f104b6251488993610a6604ecae688e8944b1b2446589db0eee5964546858d2ff647d24fac48714821ac44ba89ed84be5cba0d9ca871196276c21d843f0882444c10a8173250206cc4d8497b887e11043ad984e928b15542b08a892e9e26c2465c77711965fec268897a9197) (q (ReplayFast.packedGroup 6 0x5cc07e44218a9e009417181e90d9e1014171802503d21b3c1ed9659157e28a421084878fae1634012843b087a196c26b847d12fe01e4268825f18e22ac434180f92c820324090442185c62a8c0129659157e28a42c6977b11e10e2607e82e311ca233a171c025087611040ba852e8253141c88340fd917603f438e889681fb22ec2f685db0bd2178c4de85610e3a2b3a017c65d05c5009609484870712153c2aa802515861c7456d4025890e0e242aa802f01fa03242c3843b087a009429a847d00f2028c2e78488804b1f842c387ff0842028cb8e812b0c6e3a1c01281b30dae0984354d4c5125110860648587005600740738219042a10849e581b304c24cc448281c3114601e42e7896311ee25b229ac487071200bc09497ff2d5a2392012c0a309a600942f186a90d5e1ac44d88a470ffe59a415c833c805f04a4243838901fa00bc012802b003a155c4e188d509a61dbc4db8535134523564e180c90b0e256c77384d93026269a29ac4870712292c07e85db005617a400e868f01da1a8446a85ad09022ada094c487071204a429a88978aaa155c4e3476f944226e229ac487071204a429a4489890e257c1c44129805603f400e84d701ce04a410c8211294606cc3f28215038601e438e8487071203f4064858712be09749534129890e0e2407e80c90b0e00ac21d801d087a039c10c8211294606cc244897f04c21f9447285c30cb623fc23e882500f204a2244c4870a9e0e22243d5990f6a03f42448219087a11042a38235069e5dacba7842d0366297c2c3894a888f44b495291b48713122407e8211042a08641c48487149e06cc06485870bda176c2f485e3088e2b3c2b089bd27361fc40e18acb01463b9c4c144478fde10b21c4c389088e1c7445d4489acfe03f2223c5e90bc6176c2f68389137a15845674421842a0844a094389871203f421088cf0e2e161c2f6802f087e1104568899b13ca086410a821106e6504c1ae876f0b6510863f282610b0e10fc220871d159e1c8cb568ad114160eb422389e507da10843ad87591bc5111e1d687e504c2161c2d68ac90eb228b4210438981fa176c1c496ad26350e2607e85db119e1ffc98d40fd8bda176c2f485e30712111c48580fd0aaa15844de848913ca225c3bb897707da52040d9448981fa15543a3890b088e0e2424440fd9216111c1c480fd13162b3c2ab89c72d5a05ec50883670386028c4c78987137639544f8498784be01e40d98f113046261c56d981714c526ee4c584470e462b8c2c3899b87da535a4c5c71d088d242eacc87bd087e110421e8547047a16141c48235088e553c441c7230b71111e22388e5119e5d3c44188ebacba26ea472c54f0aaa2b12467cabd0ab62b3a223d76b088e22ee2f685db0bd2178c5258abd0aba26f23ffc0a71315111e07e837101fa5fb49de438b91d6111a1c4c36d01fb03f41c583890f3a27a41c445358e3a292a218c3db07da4f2c0d9440d8fc61b5a1c5c53501f90e2621d843d08820e2c1c4840d095210c484f438b887a11041c588d5094642e429990ae886314cc84d440d887610f421f844115650e2625784a107110e2e21d843d0882495c2999252871310f421f8441214e14cc85840fd94d25dacba780fd005e0094015801d136e15845554101ae9e5dac44140fd871629a41c481e9087a56643e2843f0882151c12284cf047a1ef42c288bb081a061cba7976b0b0e10c421d85b50a0a1ffc127856115aa2ae4240909d01fa23cc47788d711f2529c2e18a570fca121a07ec1cd04f24bf42b587ad027a560c77688e501fa040400947ff84f210c421d843f138e27044dc87dd04aa073424088b5213a23e447788070ad603f4080813d0ffe560a1c4d74f2ed60e24441c55d0ab6271a1c4c43d2b321f1421f84410a8e0914267823d0f7a161445d840d030e1ca4ba7976b0b0e233c4cd89bb138e27044dc87dd0b6212044e58759290e220c48586b3134e121c1d18388919f0d042b0843d2b321f1421f84410a8e0914267823d0f7a1614bb5858713e22b5455c88cf11f223bc94a967d14ed29a65348abd0b0e17b42ed85e90bc615742ad89bd159e29c44f2866b29ae2a02335c3db279619ac0d94a7194d22af42f485e30bb617b42ae89bd07160d0453883db154b05cc1b94a7194d22af42ad8acf0b0e5deca6b81b294d3161c2f685db0bd2178c53483db0f422b4438e8acf0fa615844de897713ca16b4564875907fe5ab40d98a0b04c20eb4210497795a21f4c2c3843f088209544bb876f14e22a940e5875b280a260c26b943d0d162b2a534c71d159e0e2c1a085ed0bb617a42f188cb0ac226f2465c17b06e5225e3918ad0891317b42ed85e90bc62b1a1c5c5ed0bb617a42f18aa90716122444b89e5119629a4563cacf0ac23d144de4a698e3a232a516c3eb1459232e55e85ed0bb617a42f1855d137a098c5348e71119529a62d88abd0ab61c5c5674897912e14d653485550a6929a62a78aa29497153c2ab89ba9453153c56348978a9e292c55488970aaa155c5348ac714522b12534caa9091229a42aa85570e3a271c7a2c1751cab098c10d8a6f847a0702525c555087e2aa42448a69106e16c42c3854f087610f45628abf0aae26ec9e581b304c21f94478865b08fa135c26880790b8625fc55888ff01f2503a478c1b30fca0984561933111f2) (ReplayFast.packedGroup 6 0x10b20e4c9c904ae28e4570802501ee0a0413f83a9039260bc53c41c98fb60094358840f050209fc1e983d10eae0724af849e3850209f49d2459193ae03444b74285af3e603c2c84025804a09f413f95350509277e01485eb09322a9c2c5859f0b3a2b4c4f5883715b9274ebbd89d291970a0413d842b11965f024e9c28104f64f2c1b9871d2f75265e4cb856113dd2746140827d0ba217bc2ee85eb0bca4e9454889c49397066404549c38fc21abc9f58730938309ec014827f003627424ddc53713010a160128285137613624dec3bf06fa0dfc9ae49bb84fa09fc97249a587b659324b4c4052c990e76394839c92af1f64bc3493b81f2499a44bc5a129ad1fe6130972e8bc70f8450c45a38b46273c1ef8a188b470f741f489d68b2309ec13f85e2878b28c454783dd14e90d161d6863d112d0b8e1d59774850b04543629768804b0a0413d85dd005217ac138827d04fe255c50a82851486009452986a10d1e0b8cb9c821304320d140f48a5923ea44f48cc91832362439c2c885a3008604e4528816103ca20b451e82ed0fea017ca508ffa85c7285401285eb0bba1a841714345850a1014b9c42878bd61774350827b04fe5e7c948402594860a1c0128a3f068a535c2c3859f0b3a165c2c589d314b22924528942103b62934a17855713490d161438025147e535cb9c979f148600a42f5859d0b16296452884d5093220da177c6af2e590b8e13d827f25210a161438a1504f609fc14e828524dd0a7613d827f2a5d0a162ee85eb050a1a82143ca15004a28fc1ee83eb147a26e452c4285804a28fc14080290bd60a144e98a43301e5e7cb4f84d5147a291424c87e504c220dc52881d30ec2606a142c1e92e71093e2ca8ad8836f167ca6b4025942a0f144d280250ac22952012c93b147626f4140802904fa006c3f78c1312d2009472f89d301ca0344827908106ee41f2012c02513fa304c4b4827b04fa1fe4529893b14760a042ee80290bd6006c0db84012ef6296434f89d301ca1a34068905306ee41fa0dbc27b04fa00944fe87f914a6304c2ee80290bd609fc00d84012ef6296434f80e530c100961e289a5127628ec4de89bb147a255c1d281b7138224ec51d83c5134a0e94127977b13a6100452c8189137628f413e836f0e3a29240ac85a7219a0b04012424faef6274c1e289a504f60dbc38e90c502b229220dbc2bd078a26944de802304f6006c1718285036e4cbc1278968850b0b8c4de827f23220a141438957137628f44de893b14760b8c17782ed1386271c1a283430539271e14091a8938726f413e917a93830a0413d827d04fe452c8fc919d13824612171c93b14760f144d283a504f600a413f801b07fe270c13682e292770a0413e8397072a1ed4bed43c5850209f41e293a514750f1674389bd14aa09ac7cd8a530fb626ec51e842b14b21d6c50a868d0efe24ec44585dd0bd61a7c4e383c52381271e140827b02e60ffc1b943c5937628f413e89d3078a0ddc8c149c384f609f415e8f9b2ffa0b0a4e0c2ef05da0d141a18287050a0a724dec9bb147a28541f283e314b24cdc4e9424f815202047ed41b793fa295413d8a532ffa18f48ac4025849e06dc01249bb850209fc1f983d104664a6c1e948d5b01e4a420f2c1e511a926e6140827f07f64ea24dbc6bf067d26c64d885090a1643da4d8d0f90a2e487a4d3c7df24cd1e1e3f292668f0b1e1c3d3878493471ef43da83f32cde0f524c9c3f51efd223e436888e931f18a416c938893170f541e889878cfa367a4c1c2610d5e225a4bfc215017651424bbc5cb17f525b629393c892c71b74372978a8357156c0d5495f8a321444915495b8bfa17d489d48f1808a23c2485c7350c6923de022813b11e34f9c22548eb8fb23ebc20f48e5ae324ee246ac28104fe1dcc1ec48cf84a609444b947838b421e0a45dd07323a612bc8f548978fc64a1a443c7170b651ffe12f94908ff3197416f476f913e1072367c0d5024919ae33082e48bdb034417590548bd36054b9e45e39f723cc22edc887109514d601d897489874a248444487a3ea4ad48f34441a6d6554c073443fa11e127c849443d9dd6491c91d849f249910ee3fc808888630964b9a4421a576395a1c4c09911bd0b8e07281008367463c896830f238104068c7912d061a41aa07ed203288500ae1fc94fa804b0f9c9d8401d887610f421f8441004a00741a795990a8e5dacba787b50f7a08d42be802b11d614bc07e872306de0dc4261810114be485c910842d22a217f40d983eb1e95040600e974f2ed6272c2b08ae281fb1104012843b003a5d3c015986311d500ae080801d871203f4012843b0882153c2aa801d150a2b1200ec3890a9e0b8c00e871d13c5007607e801d08621c5c1c4871d145100762108025088210ec243852f02aa12242c781cd153e20e447d871704aa0b8c015801d26622b7c26b899309a2039c55789df157512262c782550fae5942243c4210e2e09541c4854f1452121c56196eb154510861c4854f01fa009421f84410e3a2afca81857d268611ec9a9438981fa009421d844107122a1455e43898a0a0b8c4f280fd004a1104467859b071210841b7866b24911086171850513ca166c1c488cf01fa009421d850906de19ac91c4389804a10ec220975285c703f4012843b08825964171838908422b2455e85892ea6)))) (q (q (ReplayFast.packedGroup 6 0x5aa2524c01d2d951af600e86bc948f007496e4a45803a51fa521c01d28e928fe00e9518947b00749324a3b803a4d8a51ac01d29b128b600e93c6945700749d34a27803a4b32510c01d1941284600e930493d3007495149c5803a4a82353c01d0d4d00c600e80308be300742f84785a8f21e120adc14302b65924bc945ef8bde17742f585e5138927962008a3693b717bc2ee85eb0bca285c4f1966c899b09ec13f84cc93a724bc08049c78082410a4dfc0cd1db20b1c76049bd8cb626be39b8f5a934b090454e424f87da093a206c6b1081926861f68e8e92ab09ecc0449478b7e5ef2465c04713b521ce4df8eb8907f1aecc2447b18bee5eba047c195011d1a1612e97348c3f066cbf845e38fca5bca272c3fb1f75135600e8325004a4f021e2c3e7107d048612f8120877f10645a943bb87de4f4a1cec1a7128d0ca69f8961485c317a488e912d058a3f5214eca11152d074e1ff8a1a83930074140827d0ba228ac2f785dd0bd6179481c85551459062e2fc86928313145c322402d804a09fc0c4818b295e00740168189065207242f785dd0bd617940e984d5143e5e7ca528a1b29ae161c2cb858b0446289c517942102ea40e20e9c1c9065217ac0148499106e062450f8a23145e12048e3402d878a074c1948a3103120a7450d95291142240413081c9143e4cc42cb858b144e28bca108329039217bc0168f910b5e076c9bc852530590a7646581d38652072499b8189138e074c0c58025081e0a0413e827f12ca28c450d80f70d6209743f19427232245ec44c83bd077e201c4de8909030e0e7450b41d383160624012827f295d062e140827f03924ea40c58a1903125e7c14e418b804a0a0413f81c92752062c53a88cb14ce1ac4535818904c25d6c3478a1883170a0413f81c9275229ac0c48329005217ac26a97710932299c41b8a730b16535a0c4c7b112aa0a0413f81c92752286401281d30d621b240c48329081e09ec2ee85eb04fa1a8450f84e507760ee40c58131266e286c3f185e31fc644848cc805f058217ec34289f90c3e0b8431b92c083170a0413f81c927521ec450c8a1f0bd617740e986c90d420ca40c4826503160092272c7b1143e17ac2ee81d30d921a84140827f03924ea450c83290312099401284e50317062c2c385af145e52ec2698a2289cb17ac2ee81d30d921a84140827f03924ea43d88a190312046413d8131236244ac2f184e51fd11ec60e986c9078b09ec2ee85eb04fe0f12395c27b04fe44821e2c6a124dd074e0c48329050209fc0e493a9266e135c1e2418b8446088494188c72a8d06264e989e510e60f744d281d304ba009407b840f050209f43d8872b134228cc3ef83af084a228411881890316285c2e88a2a934b274c43983dd03920ca451785af03b6269439596fe90e721cc3d8872b135d279643989d312e60f744b249d3850209fc0e493a912de09ec50c8a6b2f3e03544cbd055061640ca439c1c9266e0ca23ffc7e10ffd1ec6194828104f62a92395c71703910e0643a887304620e043d846d1aa524c4c19745a394ce072c4ec43298da20a0413f81c92752009413e89971432273c0e582550b46271c8bd83bf06520c9c3958a17142a279450d472b804a0c9c194840f137a1f9439545a3850209fc0e493a90b46286c21589d313d12856012840f050209f43f29529114222641188a151211265e368828104fe07249d4802505d6275c13d80290036265c1f4830b0622299ca9f80e52065265eb9c829c8e5759cc50d46d1839200a400d872b0da252f44b280e5139e09fc82a877981a6287a368c72b050209fc0e493a90da2286a395c28104fe07249d48779132e1cac5334997850209fc0e493a90052006c46580e50b2241523bcc27f0ef20f8c8c848cba97a07223bcc7790392232c1ee953f13b1232e13f91908ef30724014801b01ca1cac3bc89d90856274c4cb477987c60a72395c28104fe07249d486d18b4646420e4c1c904f609fcc07926e883f1d5c3ac875b2d790e0e44c93111142103c07b825d0dda0e0c118437f8fb25d9449e895c8393072451b87d9083e0094207828104fa3dc431b872b134209644658a910cba285c51883a10d625cd48d986d122f2469c44c877906fe2422465c72b134228dc0e4828104f628cc1d791b306e60fb4be08181139d1cae20f827d04f65c320e4c1c91435107e0e4841f1435178e140827d04fe45bc1dc9176883f00944fc88cb039217bc140827b0bba17ac13e85e504fe28dc50c85e30fb245ec897919105360ca415f8a17083e174445088991456288420582590e5659b4516d8471469178e2f18a1a9453076c2d6942e94430094207828104fa09fc8bd919123520a6c1948327077a285c2058231142b1ca4b5c4a118b3a29f2475d51b0b85164e2c98aac919723ac50988cb14ca00940e48a9704fa5faa475c28104fe0f440ec88eb139d282e020959491d7072447583ed143523ae47588cb142d23ae140827f07a207641e9875703ca072447549fd84a651ea475ca1b13f228bc4e7839f0b2a23aa4f8c28104fa2a42465c28104fa09fc1e983d10f7a58c20e4d55304f60a041b989d32f82060446598230392177401485eb04fe006c34f80e513d23f4c1f7899693d328cc2b089a0839326444f28a651472608c56e88cb03912796140827d072e0e543da89c9846a) (q (ReplayFast.packedGroup 6 0xffc54b838310422094988889f065a1ea4bc14383804a0e0ca44429d804a0bac07b837b004a103c140827d0462061c14e839514c90a7613e827f053a0de61bc837d22e50dee01282eb005a0f6c43a8891065a1eb4a39429d805a0f6c012840f050209f413f83c122e22244143c23106f6466a0e9c02d13ca286a0e8c1d3005907260e484d1118600b4012861d0d620744143825f156e0ffc4ee4287804a1ac401683db050e286c14e8a1e83a3074401248c38eee09ec13f89652f3e2352446c0d12a3921c64b08871133a095c4468a13039200942688a0f141222de3588ab690e327e4012802d050209f413f89e313fe21c44e683f914060bac8b7918d06ee463a438c9e313fe223450989f912c200b40128281005209f413f801b03d20344072887107e6280c175905720920ddc82c488d93f22584012802d005209fc00d89b9080a280c07285ed139921c60f48777005a281420389a103ca283240fc02512c20a6c4b548098962476a396c59d29ad188634f89c08c3b0a1c518461384be04922b4c7e10dad14e612885a91529117ec07895483933a8c0e443f78b3e26aa1c0c4f10a8d0a76345976683a31ac407b94c7269a287a0e4c025053a03dc0e481d1005a0f6c1fb8381139e27643f2841fa8ee27721c0c25f005a0f6c012838108160344a44882511fe227ca889529152e299c3b496bc870300b41ed858f0702535c50d43fd90725e221fbc02903a2006c072829d039200b41ed827b04fe097c1fe89cf13ae07941fb89e713e623a463843fd84be00b401283fd08160344a44882511fe544420f840114f1107e01681e507ee2b5a205ca1903ca28ba1fec02d07020fcc50c438184be00b41ed802501a2259ca44429d83920744016895d12de07944c2858f07e600b41ed94d712e5072601481d1003603944c4838103920ff4012829d05d6522c4e7429d804a224ca46829d10e90e060e8802d07b600944ae897912ca09540e582eb2e62523423f887510e2240446c8eff111a517ca3987a70eae1d842e189850b0e166c29c857d12fa13c44c041c9804a03dc01481d10036039401683db081607244f08a8314461f9456541c9805a0f6c012841f139e286c0e587e52a52535c9b294050392228444c858f019e285c41388d926220e0447a441f805a0f6c01282eb28ce52340689311283a2762205c02d004a10041fe89f316a628da1fec02504fe27842f68a228707035455641d1805a0ffc0e8429d804a1acc3ad87d704be03dc2078901104e236430985c30e624c8ca53945f0b3a00d4030829d07fa14dc487887707050ff6970845f0c3a567a14ec437015e00b41ed802504e222f445b881f0026230c06f81cf2b5e5a4ca3941d1931200b41ed802503a225e44b986b30fca54a4a6b88a11132161c46c94a728be11fc14e89910b3216344be898503b607942bf896f09e226ec205429d805a00941fe883712de2594a96898483a30a74310802501ee00b41ed87e503a2288ca3b8a9a83a3009401683db0fca4d94a9488a1104e23d401a889926222364a6b81e90d66529ca2f948d27de129c05781d10ad20e0e1c0841e83a3018421b8079005a0f6ca9488a311321f9412f802501ee103c138890f0a6e4b8445e88b70026230cad781d10b12201c50a8383030e06a45308f051351188601683db004a2a0c54b83fd14ce286c1759731291a11fc4388837111a511c545429d853a18844e88a5c8c431f5c0f4802d07b60094a9494d726ca228444c859d0b1a209c46c931111ea2a6c20fc0350192009413d827d04fe529ca2f948d27de02ccad788c91012207c31080df275e0ef63719290853b009401683db0fae0a74a9494d726ca228444c859d0b1a209c46c931111ea00d454d8381a94e517ca4693ef2f0256bc46488c110324abc483855725c10a7612f802d07b60094541829d14ce079450d8a8b18ee31c447c88ff26222094a4683150e610a7601286b3083e1f5c12f80f7081e0a0413e827f0e5a2a4c14e8a0505365e048b79177077a0e02396c0250d66107c3eb840f0e5a243c43b90d314350a763eb825f0eee19744ef829d0b85277e13d827d11fe2094b1e9322931326244f5802d13be0ffc54749df805a0f6c4ef498993122ad401683db15c62b7453a8a8f13bf277ca6b4a75805a00941fb8a3114ea2d4e068967095c754840688a3095bf551c4aa4adb938a06fa56cd6872d9d2b56b63928d2e4501be039806e95a7195432685f095a31f84a154acf8b3a4cc2565c0d1289d2b26539821c958f031433f8304958b1abc347975a8227044c0184ac387d2535a55fc0e101c6271255ec25f27a913be09d84ee95771ee43db8299019a093493c8197138a3cf415d4ab9816e5b22432c25510c9147e28f937c956f1674a7c4ab38c5209f43008753110a5e2c33e85f0956300dc727462b8c565db200ec01d21852abe00e920095570074ada4aa9803a43b2552c01d2c652a8e00e9504953f0074bd64657803a195a384c01d0e112a7600e97cc950b0074bd9476b803a1daa249c01d09251cee00e873a9503007472441df803a077a53ec01d2fdd29de00e931494e70074a614a71803a5dca535c01d2efd29a600e978494c70074a314a5f803a5c0a52cc01d2c75295e00e971094ab0074a4e4a53803a525a528c01d2e81293e00e96e2949b007477b4a4b803a) (ReplayFast.packedGroup 6 0xb2413a8061086e170426c8119010e203c95e845d09061fd409d8f22869b093c78f84a51e5d0a1640b8ab0849f16f42e08f8b049e1252138c2850b8216f413884951e3d0d0e02f80611dc90a161a184d705090d0e24f84a50f961ee47c684750dd10a1624f84a704e21b242c386e306863cac72d8285069a21f475d434d9e5614a47148ebb0bee190cbda8916868711dc78b42858476090c7cb860b0d4a03ac202821e84e309c433982851e3d0a7600a95c8850f135c0754285894e396c13885df0bce17ac51685bf0b7a0a1426b8edb08d2140c78d8f230ace14cc2ce8e0c850b127c78b42718f72093c13882851f4e127c7c64285895612947c042718bae17ac2f384751501093e2ef85bd0b82568c98c8497049e007caac932d049e161c11d82430a5a08741388eb11f6239f47cf853303de2312138c587048608ec10e84b11cda39cc2998c6e849f093c7c684b11cd1093e25584ad1cf908c62ce894a83f7162c99841e59cce26fa0e9d635054a599c14982950c3e28ec55141d18faa0fbc34687828397268cb6183990f6627220e4c36d2f9d061e38d870b0be103ee07d8b9f023f15846ac40fb8ab615745d140e5a292333c2ae8b7a81af035c5f4855517cd035e2ab95c2805f04ec28884ec80470d741b18f7e8037047c01780fb005a09ec014827d04fe006c0c3802307e60ffc4eb80e50b22072ca914023830e03ec06b80230192035422f40238046061c08f802f005a09ec014827d04fe006c0e483f901ca40cc0e5d04b057e04020e4c02504fa299c4d689e32fd6296a011c187005e03ec06b82bd0046006c0d3808101520a120c3c11f01ae00b41ed8a371432102c1fc83f3139e286c1bf889b123a093a08fc02f004a03ec13d802904fa09fc00d811f03d203942f681c900f202044ed829b030d072613f8025005e03ec08f8029003607a407285ed005a035c1db8407057a008c13e81c905363f7c0548e8722f20e9c51941c984fe009401780fb023e00a400d81e901ca17b415e802304f609f44ed81a701525aba08fc02f004a09ec13e827f023e0724175916f22420afc8c741c983a2273a08fc02f01f6047c012827b04fe01e404081c905360b049eb89da839309ec13e8187ae7a447208fc02f004a0af4011827d04fe006c08f916f1fbe0bac05481a72fd6276a08fc02f004a0af4011827b04fe006c14d811f22423f5417580a9034e276a08fc02f01f6097401683db057e107408f88a081ff1ac4b9040fb81f6035c4c8802d07b6009413d802904fe006c4b282eb12de07941fc83f3130a257407289730eb2165447489fc81f700bc15e802304f609f413f801b030d035e06b802f057a00b4012802304f609f413f801b137210144e789d705d645bc890829b058203fc4ea40d7805e00b41ed827b005209f400d81e9080226e407288cf01ae072c2d1896f1432164407d95232096209415f876e81af00bc15e8025004609ec13e827f003626e406b896512de0bac0c3d16f2242207c16080ff93c602a47f140d78eee00b420089b901ae209c01481e900360394017802504f609f413f80f701f617b43bc80fe823f009407b88270582049a07fd033023e412a07dc02501ee00a40f4801b01ca00bc13d827d14321644a9189490582412a06bc02903d2006c072802f005a0f6c012827b04fa228406b80f701f6548c068837b2096299c15f841c81f700b41ed81d31f4210741cf89da81af2284448802d07b600944b2897301f625ba017c02d07b600940e4802f132210044dc840512e625bc4ae896504a6072c06b8891114203eea01947281af00bc0e48991137225bc140827d107a03ec06b834312d617444f189f1130225642ac898c81f700bc0e4899112ca00944dc896f05d60a0413f918c81af09c401781c9132200b44b2840512ba09fc13d828107b6254c014801b01ca10044b98253004a26e44b782eb0396061c07f80fb03f6035c401887f10b21fd4424827d04620a1c96b85c7069a0a74bb1837722e90a76017802d03921e7c4c84287805e07244c88965004a26e44b782eb0e5508c613d827d04fe1a0c18d911b099a0ddc26e82a283f740c482b81f502aa010c09c93fd0fea419c4249524830f00bc01681c9132210144ae89b912de072c200896506f60094175897304a6103c140827d04fe061c4b581fb050e45c20fdc025081e09f413f83790461061e017802d03922644202895d137225bc0e5840112ca0dec4b98253004a103c140827d072a061c118402f8392009407b802d07b600a400d802f080226e420280e503f60a744e7841f005a10143ef871713dd0a760e4802d005e10044dc84050052006c07281fb053a26e450c81cb005a0f6c3f29405143d0a760e4802d005e10044dc84050052006c07281fb06fa0a74450437d805a0f6ca94429d81a200944138faa83f707ec01280f7081e0a0413e827f03a6168c4ec8a6701a20bac1bd9057209208c41be8187072a29720fdc25d04a22762017c1c9005a00bc12e8251152e0ffc4f9402f839228dc438802d0bba17ac14e8a7903ca0fe41f9862115ae27cc0e68a3701a22a5c01280f7005a0f6c1c1894900f200bc450883d03f500be01683db04f609f4bb287df005e2b821c1cad713e6073451b80d1005a0f6c411883903f7164c0fd429d839228dc01280f7005a0bac14e81cb13e6))) (q (ReplayFast.packedGroup 6 0x3cac1a18e8b08ae3c1c242874d076e029c2848cd50b12058a242cf5d2ba2398a1dbc5bf02f6380a1a1c87d0bea14a42218e4725f24e4443d88a68493003c3dc87c708f61d5211dc06b05b250ea090c5bf0b8204841db8be70aba1c746f941218b7e1704124823b1bf60d0c2ad957d1be500be2df84bd024200bc4d982490b7e08ec6f2855b2afa3762241c3ed03fd0de643e844301b63c9c2848e47109a0de2017c4bd02420edc2df871d1bb221f422180db1e4e1424723884d1d4e3d047ba802f1ec10ede06d8f27049208ec2de8482824321f406d8f27049216fc11d85bd094612040908e0b076e2fcc241d57d110d0ede2df85bd0aba1c746ff41218b7e16f4007807901b61f742b0812117e6028c5a343438b7e170406b424388f6003a017c7b90476036c7938f41085a1f042df8243005e15745e683690e2e0f545fc83e1177d00be3dc823b01b63c9c7a0842d049216fc3e38dbf17d60da41d083991b01003e0178621001e011c01783b706860afc75580db1e4e21347218509121a229c45888dd106a1d747648e2d06d238721a1c02f001e036c79384831c32121471b9141103e0d0c70e448581b63bec7934483805e036c79395d11c7e120cad28e36890700bc00780db1e4e45040a28e1d09420d0ead88e4c805f036c793884d076e003c1658039005e0d0c2828527068e3e14241887f1d3500be124823b038a036c79385bf0b7a00ba241c4eb1c823b32007c00f01b63c9c12485bf047616f40e284831d0200be295802e8907036c793884d001e38841db81b509de12147958e471d8e00dc0aa8ed30b4604ecb448483105a171c30e8de689df003c7108037076e06d4124823b038a036c79385bf09de3b4c2858ec9105e2044275861d0a4e2faa266c84d1f29121606d8f271d8e17d4b44884d1da510e62ec8662876f10e4718800f1d860edc01c84851eaa133440a883109de3d8409d850b02bd13be06d884d1e4d133601c872b1d4a241c16797e2890b036c79385fd2d1221347b0443988723a52160c03905823a5a22cc8031cc110e606d8f271e0e3d840078ec304921ee42df823b0f8e071421c8ad50eaa3d047a884751eaa142406d8f271ea60c647d28f6a8873036c2958f26801f003c1a1c0db1e4e09242df823b0b7a0714017c88715a9003e0078f2b01b63c9c426852b0a4e17440178e311c3a38dc72181b11d9211644168299257a13342378e3a805f036c79385270a561744282884d0b7a17041a18f611eaa3a5421c83b70276057c9c8882d106217242e385f911ba22b401784ef1ed622942998f891d4a3d7402f84850fe90d0e06d8f27109a3c8c0078f2b01b63c9c293852b0ba20d0c241c4eb101e205495e883109063b242378e9e8687036c793852b0a4e174400783430a0a16fc2e081b50ba6116440788191d064af445893c308963a7c2e285332b1d174e11d824901b63c9c29581c1068616fc2e081b508b23a0c9e18e9f1c8214cc2e9871d17ed174e3dc85bf04760eb42e98bcc88b31414795813b272217e411d824901b63c9c29581c10f721f1c38e872306da0d9c2168399125e0b5c32f86a31ddd0d0e06d8f270a4e14ac2828e9b1d9220b441788dd102213ac766875d06ce3ce2007c0db1e4e213400785b71f2e116432285271eaa174471b8f8503623b2416383431d6d19162db8f9708b2036c79386451df63d52322cf970b6e116432280db1e4e213446192d31f09230e00782c90b6e06b41a18037011221fe40a88311d9119162db8f9708b2188606d86451e4d116600780db1e4e2134310887f0bea18dc16484588c43003c06d8f27109a141443f834312720b24310489190322ac243fc0451c62390c7a397071d9121f606d8f271df63c5a438d6830be1216601c890d26521caa40fc31b095e4a92401d2d90e551e0e303845e8ef3538422544599e560d0c29482490b7e08ec74581bf15625b1c22c476f8a1238d2395c03900be0b0404446459df638da310d3291561187e579855515ed187676985331d6517b618a95d68ba70db421645d18ba2011401d8e1c8ba33a6c01b8e368b473b4c70f8e808b2718a45124591808a56e22c7c1b12721162615f8f768a1b14cc24195d52b0513b60228644899b388c72184838a664b8222fc6750f3e1a7a22ec0270a05107654c85fd28d658aa1dbc1af036238c21bcc4571ce509c6b788c4881b709c41bc841d01b616f422e871d076d102e0c0961e86f3036c13885bf05e109c606d8587048616f4138837904e2161c121942f02ea16f412485bf1e0a028c76d847700c50ede80e8df0870736c42c68db686ff330c2c68cbc86f325a4205427186f2231406d827106fe1c541db437981b616f40f483790b1e319c1c1827088bb036c2de840a883f4c9c5ed855d1bb1107606d85bf0e2e26ca205c40b0b3216246f5440b9bc216346ed43c18ba62f721dbc55518c10e0e38a95aa86ff036c2de837d86f2318c2c68c5c86f3163c2d08dea869b0984bad427181b616f4138859b2e8509c662e858918b1093e2f385d90d41036e06d824f1e3d036e24f8379069a11bc7be84a51f1a17fc13885bf0b7a1a842f3837d270e3e142b380da86fb129424f83791f1a09c41bdc7230d450de623a834d849e3c7c24f8f17069a11a478d434d869a11dc714434d869a093c78f8f2b04e2058c28695bd006e) (q (ReplayFast.packedGroup 6 0x6c40da8fca941f091480349f3941e27ca5f9c46f1e9d2fae3f895c697cf1a042f845298a520b725dfcf3701ca2dd627a85468f231e44c034b538ee21db456947918f224e2a5a4c1c3168f05ec0b14b1b80a2070a50cc3d90eda2862579c0bb099d14a63148528949705dc5254ae38ba21a8255cc05115712b8650a916a95bb084cb60433386660b722cac68d0b29195e3b687710cad2b5e313979c956b1db41ec4a9b8f7a2a6a559c2df00d60b7c7ad87c912b12ab62e8869e94ef038453b4a9b8d0227aa3b9c7732c012a6612185d10ee92a5e3f486e881db16dc0764a958d6a1c22549c71d01b5278600f89e0801f003c2334a8fa78a0aea545c5a326f106ae1ec840682c706ac0b141e794f216dc0f34a83849a14a253ac895046e29d253cc133025608a227dd62f09f529d6b2a85df0a51299e4f5824294cb105c19c92cb00da28c2530c06d05712976a7e84d8831301140c44a5ba67a11f251ec73922c528de26b86a2946b0e846514a33aca62df2518c24d057128be338876d0be1289ea55873f0be104860908bcb0aae36fa4dfc9bf1ba128962318634824315740904a2388fa13449e14a1f84b62bb250dd41f0f6e552250cc7710be1187620b861d2641285e3a690ba942b06d40d88fd0941f4d640d88fb6941b423484284a52111282617e85f0940b014ca714a0382964de24f9d3591f81217e42f89f293ff5bb488749fda04e40bc250902893e70ea46b549ef9b822fb41d08d8293d71d0439e85f08c3f2d2430f49e78ed6160e0ef85828cf719ec12149e59cf20ce24f1c6750be1278601381a48183030479a49df8b4617c24edcf3507f61a8a4ecc3ef17a91afe35f8a3b2c320c1a4d4c1b51351045e05e811693af098c10d49d59a7e0e845d147638d4a1d8c2f8408d811a486a4e8c427085208dca4d45c98ba2172435249cfa95251b24e6c46f00ed272605c898b060127069d4807d109926fe6ba83a917a926ee016823f046e29a410d49b98c16559a4d6c3712fd926ae38e92d2935306c47e749a3ae4a402224ec299019a12741c785d10be10236046924e92df182c4b749a180a6484a438c02d052a21c24cfc23f046e087a4cec211041208a2037c13300dd264640a88310009224628b81af1d7a23c4458800d1121262605c898928a12636a1183e907d63062037c05100de2ae43b2498981720df4105807108ad261630396aa9303181c4a986a492fb098c47049538d361fa42f7878912a525e630c896292e7133c26c496fa2c21a824b5c05501d1259e02a94e292cb0aec29481d92a79258e2fa944c92c30054a71495d8092538a4acc65d0fda4d4c4fa824d057525562db80e892a709342f849499eb6181c535491794e608a2487c9c525a1243658e8b1b07462ca21e5c41307f60f2c3f984bc91d3030c11447918f2212f246ec13b1d9214cc6f3882c91ab05240d248cf9ae258e4c1548c59b760e846bf48c3aac64702443c6a70a8d221639d8544899b030c05f84cc90ff1dac2c1487d83c21ee60ee803081cf01440dc81bb0b6e1ee4073820100cd21ee2ff95a090bf0e841d78d78909b0a543524803882a065c11447cf8fda19749e747cb82ce05dc26a47c784d2042411441cb86a20fcc0e547c18aaa15845f94595839a1f541f785952a1e50cc9f247b9803616dc0288a4301cd1ec626a833e8f1f131c9e1476580e201b4114408da202404c9208765101e206440892bd1162212c3d8915b011a49343c7923b2fc23264925478fa02617d475e408da0261d9440c88b10f1e4264046923b0a324be2046c7651022212c3d8915b00a6203c95e86112fc20234925478f8b0e404c3b288191162203c95e81ad02aa03240f78f6f044648ec0e185152fc22d6c290924a8ecb018416881ad006e02221e6c3cd04511d762fe93cc8e5701340f546ffa58656fa322c0c1045118ae13381d907ea086a037c13308ad003e007806e8c43003c559461d801e18aa2f7c00f12c5174e00792048ba3003c9064577801e15da2e4c00f0f1d0076007801c8b83003c8b645bf801e5b4a2dec00f30711536007854c8b6f003cb6d45a3801e5e522c4c00f2f1514a6007927689df003cbd044cd801e4ab225ec00f1e91127600786fe890b003ca9c4457801e28f20a5c00f02950ede0078a3480cf003c033437d801e4aca1bcc00f0ec90d0e0078a26849b003c9c2424b801e267a124c00f1109002600780088487003c3e74229801e09320b1ccd5199d04862a78bcc81b7036c2ae85571995036e5b9854f16e900be63a837c801f003c23d8243045221f4090802f0a66110c00780db1e4e04c407582151d16391c0b14243824200bc299822906f2058e79580db1e4e21340b182491da508a67958121005e14cc43e844301b63c9c2db8e4725f222a4489884d02c63d1c7b0412190fa090c79585f51dca092c09082491d9616dc0228228849711c40074249ac0a21f2114c44b1152244c7a38f58824321f406d8f270a121332017c121005e3c7c2df82490686090c2f7800f0f7216f42e08f8b092a175c2f38229014a2a0426c42298b8216f443e85bf04920d0c12180db092e007c00b89b32ba23e2c24e8f2b251a0484017800f0f96092c79b80a909ae4b2c70787e10d5e18f47058d5d04525cc4797885f1cb50d0e1248121005e003c23d81a710fa003c06d8f270b7e) (ReplayFast.packedGroup 6 0x289693880dc84cf3d6469484d709a211dc23d84711efa3924161900327be274c94887f125fe039474986dd046a099cb2f8f7b144a0e0454485b89eb334a426b847b08e23df47a78e49009a2b34aa08f589c93135c06e861f1e6e26cc06a8e489f2f46e483584a3236934a626b8d7300d613442388f7d1f2e126474985df252234a415c4f9789ae35cc035957b1f2e4e2419d8631046e0914af98f9b13a603727cbc4d708e23d3c6b9847708f60374080861f1e6e26ccb5880d5059a40ca7cac2350435262644a898892df135c4b74acb87d22b2a47bc51111ed2abe7c88aae95573e44555497b895e25ea53ec02d14f9001e31780069ddb1ed47764a958d6e2a5253ac33114e9008e37d8022954755c45514f5187de60822f6c0410bd9294e3a18a5294433e445104f319ea23c3a3b6c76d1e613d267a48f0e9f23598400d45018ae2146c2eb849b004e17642804f8d813e025c052801b00612a2634d869909ae006c2f8424d85320932150c437151109d613a82a092f719a44bd415d87d605723fcc6af0ff11b563f086d48b8310542e0483384be20ca2e6c3150b993e2e2cf8fe69d5b0c6c7564f8587ce52fa522d68b14890c3686090cf061a408a7c0c5611bbd3b2e765912c9efb005c9a24f7782f63492504ca452c3a2822759ceb319213dd689891db063641ba79dd0c121ce0c6c8114ea7809257240544a019d4e28025f3c4d700362f9a77bcfcd1b691f2e3e58a0e9aeb1bec77b4baba5c62eaa471cdd1074e35d2378cf3b11c61bc27b8cdb70b4231227b7c7dd0fae37427b5c7f5114e112a7b0c01f056d3d766678cb1075e2dca28fc5850a3e21fa7acd68b14c52e6e2c2851b10fd202e5e78bb91736202c5e44d879b8a2fc41d08d869eab1284913414d829a08a27a8c0cd058a389a7a5cbbb17c6224c5ac4c9f993e2dca324c649030d2eae5e3839f17553d2606682bf1d713d1679684af1cb13d061d5839f175d3ce66ec85551bbd291e0168a469cd312a49134ca5a2f60b1c8e64c09994a3022656ce6917a928d651a8b7c994b32941f683df1959302660c8c0918153cc61ac83d29bcf179c33e8de704853cbe35385489dd73bac9a74f2b89e215fa5f3ca2b17cd3c9e12d8bc69553364cb8d8dba954b1fa455286e90d6a2aa2791cf231f8a12847e44f23895e128c80c4f1faa965fa42cc859b18c531562ce859f18a93c6e3eb94ca9e2f16742cb8df89e231ce4bbb44739396066423981c49e0f1cdc8b14a2d8d361fa45168a11295536fe3f48299019a09f46df4a27944e090a782c7ed15493bfe0cc83809d833b045c241ff970a3b040ff47c78d9a09a43b287c7056d3bee2f4912c9def1be40a94eefaea23f52776c27d0f7a27ac1254eeb8f7a289a772ca6b0f12090a24bc0c3092d3b6607080e300613b4e68d85551a293b3674f8b849d97281c8da4ec98ac22dfa5c0c3ab073e2e020ffcec303fd340e1ef8d029d8f1efc3d24ec3972a16745c34ec1972a0f845c14ebb82d605f40184e9f972a0fb45a74d2f9a5e3a7c8ac82cb20213a7e16682d11fb534be90c914b059e4022694cf4f01b934966928e9f0a9e34ba692cd251a513ade0bb816700613ace2aa8c8a99eb5d2c686839f19e93ac62aa97f719153aae4f586349d4f3a9c68683ab17253a9e1d683b1170938fe5398e3e9d4b320c5b383a118fd3a8e35a86b7030d3a6e38f8e9a849b03341264e9f8ab634962aa8d249d371c345154e97acae589a74acd9107c63132747c02d0442088c0258a729d17410c18891289d070c5c18590649d0308f406389e8987f0f741f48c3e9cfb0d441e84e7b875e0fac5be4e738c0e1c9a738d1a3212e0c348ab400b80160a7a736c1032b3d39a665b83a51ae9327e65883a1193d399e66b855716f90a6e14d93ee9cc70d44a2a4e5b9cb630342cb8c109cb7166cb6a4937926e55a2727c5890e4d15362a6979d0be120068cf908b061a454a222c5f5100211125bac19d16e9289639f8a2483c3031c53981e1080d393635d94309c934da48194e47a0de44c418691928357084c0d5430fa33a452c187921a9c8739ec6ef4361880e0d441ec41ab86c206aa71fc87d080d38ee82c8313210138de2ea85e10e4d2c6e58d8a5e9c631a9c4f48de68da31acc3684ddba3420c2c90d4d95938a00c400481c0987b36546ed8c3d07ca3152716c67d048538a618b908c9c470c6418d90809c4346cc89683192381387e3f68aa50dd21ad40c34e1d860227842df4e199cb23cb418d8eb89c1b383418e83112341383690d831523391dce1af87729c170c0c18085d7002e03ba651cca3196e0e8c6704e038b3e252a6ffd49501d937ee8c791c1062646ca6f9c35f073137ae83591c1063a46ca6d1cda323b5379e31287449bc75e6c1814ddb87ba0fac6234d8fb016363c1f28db69b2b0fa41f783e31b2936fe1568a669b073bc41898f2c9b0341e418891969aff41e418e91f69af3197c1734d719de20c2c75c4d5da25a0c2c8c74997aa5e265c18b831122413266acb8c989a7f46cc83583172259299e34c869b1422299a66ac63f225e41b418d91ce999755047ad4ca1af3a0aea64ccef12a62396263ac5f50be6476a638d18f23820c548354c6f808a4302633d07b094241ba5fdc94b1b5922e6b7a8ff6816341a405891b0916722e442f96f7178d217e42f88b297ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x583439b87550fde3df40ae93fe930718dc237898320a62de45b7868f27ee165c2ce8b730e462df2829d0530e2e519482ac6a32381414e2ae90530d1e4fdc2c5859d20ae1cdc38b920f2a02336a829d75519721cdc38b95012bf60dfc9fb4983a0a6134c82a8b7916de2dc4357898310ca413a82ad05520b31c74b0650558aba096c82a868f0da624a448093310e2e1c74907505781b61c8c73350558e3a32e2829cb1315ce2c3c347825b0da624a44808717159e2c5a827cb6d2ef62d32825c05701dd412659490478ac22ba2821d7f726e140ae815938a8d531aa43695041913e2494804503f956e321281ec6fb147540ee3588f8aa0731a345f150358f5a53220aed2eb113624740ae5031a5325844045502fa0424a642a285470c625842815c6291df540a64518422a0131a3436941a1afee0accaf782b503425e727fec68d17a12ede5d9868d176d3f66840914b0636486a6e8d5fb28c936967ec9009062e3f023dcc3d307aa0be43dc4d939ffa364c1f38dd082534444ba9851502513646257902a989b36946268dc507ce36426d2cc4d07da0f7c6d24dc98e6e02643f38a710485125e0ef84969b7736ec6a48dc92976364a80ec94b1a1140662ef9389136d404e477856aa0234c7c702500799a21cb46584ffd988a314a7e2c0d906412f365e6855517a515ae0e6856a9f2b08f47ca4e359f8a46d23cdc1df0b091e46c0085ff0f221e6c34f48b784b622da103c20f040e08a254dc7c5153527fe71a912c80d301a409889fe9fb701149e8414da4de03720a4c14902993f161618ea7868e44b231ac6b70c6927fe753806889871da425e42d3a512130c169849f210927f64fe89ff095212bc8824f838c0e17443c4869e9efb33442ae8b7c892b19dc24a4f679ece179cc2548099efa41bc40491d69efb3df425584ad20f53df68fa84af20ed3bb62f6918e9b9b050c45dcdcd1175345e2fa95850082345a772d1b50cf7145c86b46778cee19ea752c04f306928c62778a3095c76004b9b46d9882a1ce42e8454d95c61a8a034c47700d1132e36c854c85a74a2484142678f5a51ea096c74d03622dea034cea505a610440348dcd2dc211ec23888bb1dca099c112812d158e1cac7e2426784ce11ec772847109b2132c7764ee58fde43449a9871d11da092c3958ee49ddb3df4395841100d2099c7c187251f8a2b1c73a867f26da45141f98eed19aa540406e4fc5a52203747a793df303e0b0a7c1d6252c0e0394347956c85a71cac1698ea500d23734b70847111761c747e284d302864a447c14fc585a63a94034871d0e36373445d84712dc23df47e24fd387560e7c5db4fc58e163e0c9488cd5158e4e541b791451fb60ac464f4f8397023d3c56c42d39d4a01a46e688bb2dc23e0c16984d302864a445004f8399aa2802169cea500d25b8413382d31b9a22ec23d8a0125224f747e2868f26da1d34ab683fb19c2305c58a8f8319693e861a896a49eb358dc56a4dcd9b9a52b483d4dcd89423732694c8bb1a5237348ed4ea580d2099c3518e2b0f3a3dea715c673306d3736254906e946b28d46564bb1a7e24db49644b8197023a925d5c0471f4126163a0944086772ec464f42d385a62de47ac8cb285a7584c6e6406988ee11ec169833b00d21fbc868935308521d54125871d06da1cdc7e9929280d30b4c4c2806901530db4aa94069930a01341698267015201a426c89b326661ed41b68428930b0b4cb39833b04ce4a4c4c2874d1a363bd48018df10d1a55b2169c33b04ce01e423d847105a61c747158bab1e9e107a5d5cc9f175615745b74e2b8e564a4a169d1a52006470483591b5252646fc8db80411dea38ac2fc8449050618f44538db5257a4bac97082d29fb73dd428b8f3a9fa757a406d4bb18242036c1d5839f0a9e2ec25c0cb8119de0e945c24fc5a52233541fc936c9f7734743bd894a9f73152c2a2819d08b53ede06e8b752c493ec65639290930b4f744c244398bc210e27a0cb6b07c22df264fcc9f1e8235bc1d28bca994f329c65883e119a10a265d582889dcb0b0c06d4c6d8fce3b92626cc4118da0f846264c6598ca155c5ad4a638e2e1a8a19dc33b0e2e298a19dc26706763ebeb3986a29f4f305c670889319553e9651d833c9f4301048194f9fa25e05148e14f59875e3372571c6070f262b8a531c2670d45276e6ef8cb90c7a37724c2d1d9140e44ea19dc47b159a276c133898506760b0c801433baaf601acabc938902121754750833a93b711dc7be8267234a46d4566912d140e34fc4ed81008d3b179c34e46339e9e40847fe95a6865318cc1944985936611c47a74267930a099c23d8f5909ae1344133814308ee11ec4c28ccb1f3e4a04aa084711efa006c4978f4f251a187c79b8c671f42411c0268d7314c53e861668f5323b1319e06a8c6711753e7e4c2826708f61cac7ac91a51186591a7acc7f108525f749e783f32d6d3926ae6882c9a533d4c6949134930b099c33a84d708f6006c4a48267159a13440a1847708f6565c33a84d7003626044c282c31ef6400a694cf53094640ca549ca931a52457c253903a9a53127c2519042952740fc8ae84ad22c9099e395826708f61fb43aa873926a6092c16189bd152531c638e8ad884cf34a426b847b08e23df400d8267009a2b34aa092e901ba187c79b89b325e231c406a82c72095) (ReplayFast.packedGroup 6 0x1b8419d89de8bd319d433f856389ae187c23a8c6713650f2eaff885b2f8e24ba1d2c4d717d50cee35d86e10ce219d42e8874314c9036e0c183a50e3a036c1b683cb1eb61cdc39c98230675036e38e818301b60f2e32d8182874b060c78783a5267a0db40f58595002a0f2c7ad87350e6e10e623e84d108cd0f2e3f684d700361d4432485d10f2238321d2c1830e3a0e9406dcf5b0e6e24dc06d43a58306135c00d8f0f0fda1d4432485d10f2206ca0c1c183079610e452d83a50bd22b54b038563267a0db42ca83670ae6327c49796730b4a18aa2f4c3a514b610e41e5818326a61c5c2b1836d0b2a0d9c2f490d10e7215ccbf996c3024208f411a83ab085a086caa894d68bd3158c0f580150b2a0db499e8439074a0f2c0c18f3124e617a4bbd833b0e6e15344f945e983060f2c21c93530ac64cf40f5801524e60d9c2ca836d0e2e17a439b87550fde22444dc89f3994a35fc16882c71fbd22461e988908bd30f2c1d2856306da28e419d442d87d60f745e243a594b610e41e581830e3a1c8c1d28563267a0db42ca83670ae6383c35189f30bd228741cb83950f6a08d42168aac8bd311f49e184d31366187c34780d51f920b4485f43a58e461c7452d84390796060c1d285e92dba0db42ca86a30c5718ac4f9c1b503622b844f9831d1f9d296e21c8e28912330f4652462b97663f822f4d2990872296c2b1ccc708730f2c0c186371122158cc0084390c024e843318625176e17a4992931d2fca0d9c00b8397125e34bc3919271074a0c1c18297c50c560894575868d176655542b081b127462d2a575cae11ec62baa5d9c68d176534be56a97bf15ae08d499a4b5596aa4d9c5a845e983060f2c2b18601274217a25dbc60127420db42f44bb3976e0e9c60143a5976615841d28d8a97672ffc1d38bb295d72b849fb8af7074e2baa311c9eb072d158e1e581830ac64c742f4870b0c022244311802d0ac64c740c18f310c5217c43c8926e8c47158c98e88910796060c79885e904fa18a41b783630e3a1c5c0c38bf70f225b3470d82cb1c7644f45fa868d263e2fe22b1c89103063cc4311802d24e21c2c7ec438b8716158a569d1db23860c748374aada4e24db445d8be31b1e2f7c34691ce8bd317a4777462386da224455686230c021c2c948827f0cf217c2556c18311223cc4326929104fe092433e8186810b00ec042489183063cc45568ae2900319d44cb43cb830622441e589370b2b183c98d442386260c6489143cb900222441e584231a5e325c99e859512463b9456949238bea17e491848019122060c40093d9126d20060c183cb11222004303802d1a5e11f4531837b15aa169423184610e1e248c2f848018c0e4cf43518ea10e46536c4004ad3a1ae46cc83581ed09d9248eb0386830ce61364a9f960304c2252c8c385870d5e0b4c5eb48918796108c69781831e6218044488923267a4c9498e8367002e38342ca8ad3300210e433183070c4a189cbe28f590a0a1646b7090d7234e04e42c84ad38f221c2c0168ad2924722441e58e20912318041e5802d03063cc44488aad3002447c4919806955b18043a9c7510ea61c5c5564595a106485418e922487970db4663836d0795117e81c8bde8797060c7988fdd08be02e41e585951df50f2ec008ebf07e60f2c815c6010cc5117e22f81b2a0131a346014fdd88be230a7eccad30f2319e433e824888bf0db42ff818308be108c69781011e621e447e891b521ae3b94896875d8eba0d8c8d34fd18e3a536a71dcf4f20610b268458fc105924132706ce0d1c764232211c4231c5318cc0c14423afca108a6edcddb22a9325e64b8fd91c524552697cd2f26a93df6b048db29b4b08fc19f4d2f86e2060c7be8936900334bc4008da5059e40dc18891229efb108c9aa4e2382920d72211c4231123298c4484cc7926e060a64fcad508fa4b0c94c4c979fb2388cc064983801259e2491c7230f121e4c5138ad4912340ac0c1463386e224da2cad5fd0c41108e1b78e208307108c0728723084616545bd8183241603942828b7d0d1a400c351859d07762d340c086330e9a4fdc80f9119110b26440004633a462403c91790fd0c76149c44892248b2b108c90580e51e6e15844918ce10c661a3480186a3110a165450a49238e460392442c68f0b3e219406c8ad10d5e1ac447d8cc7192e233423092c908fe12da319c25b0ac2108c90580e519c21a3480186a3159e2adc80788fb0f5a06bc48e90fd03a216560c08c168307108c0728183110a1c8c90580e51e6e2df4bfe98010c02198c39d86330c4e4e742a29501125e08f426d851d0a4a2ddcb0f85951699221621180e50e46108c0c18b7b0c6e482c3f08f3716fa402423789231e9e24c48c58b68830718dc211920b01ca158412d8183036a06c457190030d1e3f4436981811252305c480859f2661060e21197fd3002060c9054785a4b64c1c76e418381ca3cdc57190030d1e141480781af21fa060c9929155068e4894301846b0a462212211c98320b23f7438e871701b63df439b868d0eaa1fbc64f8b7316da166421183eb0f09327e38b871d1efa15740da81b1193e414c6584fdda0b21c5c32a8637130657ec35184750da624a4495890111463f745be95110846413a7eec55d036a285480b834720963f72829d2c32faa0fac1b48fce9307260c38e871701b6)) (q (ReplayFast.packedGroup 6 0x1dc31981c2815301dc05480cf01cb4eec1b481c2819f0394054865504fa4dc4067870b1475033e7988621023902a6072818300ee039431486cd04fa194c05486bb145659ac15a40a98dc601dc07286290d9a071413193431e621f1c0f395b700ea070c0548f4f03423dda054c1e709a201dc07286290d9a071413193431e621f1cadb81c32fca02a408e811b19ea11d436481432502346c60e8b1f20d647048da91b9019e156c76a41e780ee039431486cd038a08dc13e81c32f1a50ec0f393bb0caa40f439c862904fa4b2c13cc1771411079e072862920560394a1d978d00ee18a436681c5046e194c13c847503cd09e635d862904fa1b84557849d0e7a51520f3c07726863cc407286290f8e1b340e28237038650ec35d92cb13125e340f3846f09a23d3c0a188bb1da5079e03b93431e62039431487c70d9a071411b81c328761aec965898903435f9408dc36f19a9039603b81c32fca0b82054c077038618cc03b826b038a065497381c32fca5e34170407781ca01dc054811b0e3a2b64b328937267a15cc23e8b812532327208dc0a904f2039403b80dd2c4a4f7c5008f310236591c49b8c9d04f64cf40d0902f278a49cc23e810912de13d4278853f2e024b0c1a8815b250204cc53b81e682372804a8493df20923fac8df80810c7a2e4a054c0e500ee02a43f7871d05da1d52054c27901ca01dc9ef8937267a11f405480dd08c21154a849049067e0d0c8068081052e2e2408d9308867f1154230833f0c7a0ec4c128b88868718f419fcb931a42020412b94f484f3039403b833f01ba58949ef89372c8e4cf423e84d1025a280464e95ef205e165427984f104f2056c940433f9eb61c74176c73715b1039607282ed14c62b8c07242ed8dc60392164d3c30c3a26da14bcb9115d2270c5c440e580ee039463880e50c9a0a5c2378e3a852f14c414b932500665f9498e933d01ca1d1c03b95ff08de022c11a842f17025b848da93551dca0e2a14bc0e500ee31c4072864d00ee1c5c237808b1e9e5f6471d823505c210bc649966519062e042788c8d0b1a252a072c07701ba589407298012ffa0a5c99e931d264a181400b86630e76189ca809647093622ea14bc0e500ee4f7c17081838c024e82072c47500ee589428293df01ba11bc7a7965f0dbe591c072931d025a2804b7040e58ca6192c26b82e124e6047400a939529c634a206dd4d71a0901fe06c80d515f501ee3628115067d01de03b933d00f6060c23e807f144615cc94c407f830601ec03b933d01b6135c364829701ca24bc8d295ff1e6e187c06a807f26360a742ea843881cb45e47f58c9d237e46d430d80e50bea00ec32185051f650a5e0c18077025b0db4c11407f85920a5c16882c520a101de03d80db030624dc79b80e5200601dc81784f109e601fc096852104f10ac65fb935484f30a64066902f09ae006c23e86e50dba118c94c853d0ba2090c51696430ee904b69ee88c3252204b473a8f3b0a4622ea03fd02f09e613c414c80cd126e135c075954d030201fc97b82792fee590c3a182b10d762a243728a9884f324bc9aa91b909a22ddc2408b7080ff135c07581812a9a40bc27984f10532033449b954109a21c94b999319068601fcbfb8f4f03460ac42348be70662081c7108bf70a3a2dec5b68e7b087901fe94c892f08fa259c0d9407780f624dc06d818301ca3cdc26b801b2bfe09e407582ed00fe113c22887230d4a19d433989d30fe24bfc1198235046e11a40638077177e00c203fc18309ae036c03d893701ca3cdcaff827901d60bb464c8505003611f471a84d10dba118c4978a2d30460fcc03f8e79036a391c19dc3471fa90bb69ee88c319aa4a443a6892f08020ba41f98fa684f355340c0892f22f23fac896935508b246fa03dc18300f64c7413c836d0dc649c213cc07b264a005498e860501b6060c176827928760cc43258ad50e222aac9ca856284f3060c06d807b05da4a3499280172fca4c7499e836d06ce09e450e8395048a3d92176c2ed17e64eca176d7e5263a4cf4aff82ed1dca09e6371827885db57fc1e5892f0dd6382a13cc36d06ce608c569892f26aa164203fcae7169a2df4a668b7080f7036c0c184d700361804315862900f601fc56a8711077a17a42f8407f85320334300862909ae006c81790430df20cec2f888c319aa4a441b797d505d24e5417d8bf7125e1fc49cd967308ea22ec7a5407b8c56180406d818309ae006c1d28f3715aa187c94687111456192408e83750dc606cc93796cd06de0d8c0da82cb00fe01ec70d90c1225644848998279027210d40af882d038e1fd4176834a823b18a408e464989ae006c31485f114560a64066867d0c921b9c12180eb071e0e4c0c0968d06e64a3c1034649853203343738de6874b0a6406686290c0240bc82186bb06760e9493792cb2faa5e3a1d2c60109ae006c314902f0df217c414c80cd20860cec33e833113120e94ad383430e862584bc643a58a0a0e94290864917e624ba324d12d1c424d5486b875d236918ae30080db0306135c00d82e11e6e039432595ff0e2217c431583bd01ca1c8c174867511863354497836f0fe24e6c1f98bf716f62d345be8b6b2aa23e12315c0db05c23cdcaff818301ca0e94315892f01721b8c0d9462babfe135c28283a512d624bc77d8ea723690cee35d84d70036) (q (ReplayFast.packedGroup 6 0x1ed426543d19efe1c141e983d10e025882495c63d0da5245631e92fa8aff076c2bf476d805a1db41e88a3b1b4915e63de87c5144d053e0a7857891ab034c0914891a8021b4a446c7bd0f8a1f2451345d38532033410882090eca174a444c59d0b16372c1d78e1290b703ac0be820b12a9174e10882090ba521663b58584902b0dc40e14633a38218cc8da47f58076017c4ba47c7a40e32e23bacc3f2e7631223aec25f11191d4e8e091b5225a207c835475181ee52ca39dc48d0b69191616e8076817b02f432247338b6e514234ec7330d3a2d5a399c3e913b11c368da906b095a46f2375c2e500ed1b9e6c283a11b851b861d483af1add1b7e5ca8cf71a1d1b6e6db8d7b07422f8a331c66315d11b1e68283a119e11a761f58b648cc7245458e41a18e6a068203fc07f181a03445874655816a2bca324c145206518fe835918f062246ca319cfeb20d625ec8c7462bab3638b475f43bf877e30d45ab83a918a5189e1cb839513d609143398e808c430914740461d87de0fa44df4603963a2ca41d78ae8886b10d42f4c5e9095a12bc91745e9a11a12ac84445a39836034c58e4591aa6e3dfcba343cd91aa0f322b1d5dd171515066c794b08873150421c84ab1ea91506912922f093e48a229fc44912ee258a211d221028a4542187cddb08460c3a292c0770a47197c17244f5885a2f541f28bb889e7390c244c55d0ab62f8222ccdb50ac22f1a21ec70d0e3e17c221cd221094a487221ad225244212c484143cb93fe46d21d8cf5d0d8e2f2c1d88dc2877b31342ad83bc878b17e49e643bd988a364a1dac79d0d450e9646382b0871733d46fe437daafe323a1a1cd1b190a0e9c67842ed86da37aa160ccad1fa628d2157c2af01b2035458142af98b2034459d42978c06114a13cc36d2521078e24f91ea818b150450140a99aba46ca03bc0770386055405482790d060a5c0f1836f018a320c3f282610e2e324c0b98c0507da168424483c5191a0da4be28c80818b078c38b82af00ee070c1b78077038605cc13c80c503c6181c03b81c306e257dc0f382c100360bb463642c18686006c13c80c503c6181c03b81c306e21d1c14b811b01524d0c0d3898d239a3fb489780390bee4dd48e2838b06fa38bc34e8aaf2bde0b048bd437d8036252433980eb0cda16ec7bd837c8717181c39b97ab1eb63e4c37c8e2f0b762a721a1c077038603140f18371052e09e405481a70a0a149438a852d2f5626347f6912f238621648bd8a230d45078e0f180a9192201dc1c581c283c702a41a1807703c64b7c0cc816283c709e41d2879f00ee070c0b9801b074a0d0c13c807703ce02a40e183710f261e2430382ed02c6066451384cb0f8a078cb6843a5868609e403b80a90c0e569c39386f5269e058a1a1d67700ed0bb633a80eb132d0abe26b82ae852f01dc13594b5052e0abe3518278852f1c0c03b427980ee070c0b9807703860dbc03b83431d0e0bb49a18297018a4d4c0e1836907b20dc4054802d04f230146418c8107be0aba176c07703860dbc03b83431d0e006c0e18371015209e438b82ec84f349bc13c8cd4868701dc0e1836f015201dc0e18343074a0dc4937434380ee00b405481c304f20d0c1d2cc91071705ec2ad8c8886870dc466a42798236070c13c80b904d22c6a157c1b71909060e0cc8f4f2f3a0ae20bac46f099d031606285ff055e060c03b81e70ea50316157818300ee070cbf28637023602a49a180c51d0e05d49f8834328ae4a446478b09190631f412f86b1081a49f4494892b0b0e209c4518fab284e0f6c0f994d318090d0e0ba84d300ee070c19fc17301d505d603b81831d0e031415781c32fca18dc08d80a902ea515c9488c8f1612321c641838b0fc2097c35780f925aa5de472980350dae4c24494892b11b2228ca0894271c824d1cc20417580ee060c06282af03865f9431b80a9034e05d496f834302320e946478c05190e0cfc64243a58e8e5b3463581b300022054444871d1cb6535c1da417580ee03140e197e503ce046c054934301d625f40ba821324de0d2a1c5cc8f1612270c6434343842600b455f433f8d5e3e2a062c18300ee070c08d80a904fe0cfc14b82790686098c0ba817114be031432a845311760df665d854f19710d2e645854f19110d0e03b829703060abc0f384d906862b1ca7e86c50c410d0e03b81c30152060c1578297023609e426c8e872fca11d431b88bb190a303465f8caf0c7e3ed4237941a867f060c03b846f13950bb66418b09180a5e8c64942af8cb6060a0f3c239048e07120d0c7bd0e662f9a0c1c18315c61b8c0c1c1e7034201dc0e197e5023602a49f98183055e4a447588c90855f01dc0c19285050d060e26b8183034201dc36481c32fca02a45a3930b055e098c9488c051922320c63f8b0907464704896906b231e034c3348eac855f01dc26b961b26150a5e13f811b0386515c96f8051017227120d0c1a103cf01dc0f393b7205506860d081e684f309fc02880b92b3627141be41e781522d2403b41a18ca6192c26b827f030601dc0e197e501524c2c11c82630fee06840f395ff2fee1d0c157827883cf11d4268814303ce32446418c7f2e8a32120f3c8c311760cd20d0c6530c9609fc33a86e10db617c42d18eea830701dc0e180a9261a2d1a08ec46f12e5046e11b93e2819f2c2c58a40a98152) (ReplayFast.packedGroup 6 0x104420a892e85eb19a417a4d6f80823c04a4c4d29ae3e103267cc2611e4d2b7e8da8a8722592afe1d78d0e94971edc7634a47a042152469495be945b0b5c16d8524943700e47c744c38be2130c75f49fd8dba28b22f2d0331f7e0b3c83c45bf9efa1a442f24135ab6604d408485be86fb37441be4087810e4dcc72b467d8fba27f2110c00f2c8d081618283010cfa56020b5c265044205ac0be820493fb1f8469a49d9828a476a4e4c9c903b2564a039c07303492616c02960a8bcb1a3c6e7445f8a36114a22bc02706ae3cd21ded8031be21a346f64329801e135caa2800f09ae117a134c347218105c6b408d0a82cb33e4687410b893606bc4fe40a389a6598a050c61b0545023e29e862f0dfa1d12007c08f02e6003c12393aa801f003c04780a3014200b410981c28143028c047800f01c609a455f8dfe801f003c0518076801f0284007808f09ae5054ad98105020e0ca423a817102ca081452185eb2e6e042c56f432981425d72007c0a3001d081610b8a470409003e047817309a6023c6e58269037e5d740718abf0bca1774229800e838b064c87541ab872a2614a2a408f8146023c12392de811f028cbaf80772d4e070c134808f1b96046c52580bb038a014422b832908ea065c98593430cb2194433088150a52286c73f87bf013216ec0d589e713b2213c1eb83bc865301dc13481c5032e4c2c0e1811b011e372cbaf845705ca35bc19495be9adf01dcb8b82e6818333540608996934b017c042449b9e4635ba061c4c90186126c4d245db815e5e92147c5db051d14a629482e6909f47248e591c3109e471a6f4c59b0b3230a26f3cd771bbe0e8c6d64ddba442257c87d4dcd818612622bdc6af2895126e2bd849a94330d8c50c4dcb814659da6ddc7bb29b936962558a86879706cc1e54085810a00ec71c4d939b26428c85f84ab2175364e6c9925d095a49b26c9c4b1095e49623d9c7bd0f663e0a6c7c47505cd3136358886495f72bec6f4427184e2167c6264a1f84c2287a6c5d1db068e44f26c2cff723ea475c83b897b232935ee1f183ef1b3935c66e692909adf405c80a84a91f8535b64ad91310bee476227fd13b068e47620cdc4ff26f2066c1cc4d5d81d608444aa49538d361a6475589529a9735c47894ca7854a53f2324c64920dd0e0e1c1859d194d287e12f8a1e88bb117424d4d499a92475a19dc33b1fdd35261a3913895131b744858a8894c34fcc53083389793181c7274bad975a2f22287c50f243d34be9618ad494a7294c56a4d298f8a4b2a639d50d18e637c267bc09515b52cfe2d0859f167d2c1e580859d160d33d617382df012e33c612682ba998f11d423b82e699770b7c23d82dc8cdb4b4c3368372995b0b348974ca78706162c6e54ca58b3a167c60c4c9f94ca054a638c12918e1319e14c80cd0dca1b7463385bc993350945b14c73aa1a167c63d4c71a3fa492491f850d2311319e156828086630ac44728b5a822f0cc408b4c559972329c8034c5394d61d543268708989f25bc2a34c4d8b16313a0ebc9c303ad254e20a895297ab27c40c348dd8d32237235fc27f0d7d23165ea88c48b23050c2c84c459f223e920e9cf9103a52b8e39f8ae2901b1f644064c419932386253ac23f14e92e6e2f28f049583161caa349e384fe278a553c01b09ae2a9a55dc01b09ae2b020f0c01f03c12ace13e8aba8a3f1dac28f49818cba2aca44ac27d130101be44a806e92cb104c4b24a9d8ed62e6a533c6791bcd254e3f48a6691bb09f44a946bf8d7e5b5a24ec50b11b90a06140849c8b1f145c2c747b98c0e2a721acc3590f7130fe75782e4986b19442f84bf3abe60b9c237854a97d715845a7461d8c3a0efa5eac3af1ad927564ea8d4896d72dac7458e7092df08f4122896e977f0f7462041f383de07cc0f89024867b0cf44f2823f26f52ee647283be82ff05fc0b6803083df43d490b81ef2101003ec14800e949f1d1411f8a4e8eeb1dd482d430b862e4174185849f20c104760698b22822705f40b584d9022604725dbc6752d3e51f25d9c54304512e8676d80eb26de0d725bbc347063d003e9a4847d2a86003a5b8d005158d2dae7418e7096af11849644b4d854a57fa5a5c4d5169328ec9654b478b162ff2598c09d161f0254018488d8f6a2232585c59f30a10b8649b93a105c12bfe12f8afe95f7167c2c58c7295e711944434a5593d62952310c62107292bae74280d3077d0e9e1d683a716612b9e4b392ca95c7118c2a241d783ae031a316d299259218b24c8c1af13212b862348f4e92e711a44b94ad3a38a45ec8e4850d23512ad60a388869443288419b823f15692ab60ef885895335afcb778f2e814b029452fc0a300d10d6e510835b14bd299628e95a6941329945048ba294cb1584b7d4a63a00a38ca4c8c9910111297e26a833694b733842d08c16946b48e42519244941315542b08ba093ff41b48e184a3238d27ce9f88e752591277e62a8f7093b34df427e85e110fd274e95291d0938708fc11b821a8a0f141c8ea49b78d5e352a4c4c4d5259525de0d796888c5b57bc159862d00da133a405c94b1b7615844054113821e044a4bac1490b7908360df8205841a0814114496f818e1a9a4b3c70f1475258625e938a9123129c25692348e0b1abc6fc470191225cd22bcc7b50af1132e8108ad487a70a6494c80cd0a96)))) (q (q (ReplayFast.packedGroup 6 0xcba526c47100ed221e2f0961d0571146e23491e28a03140428d8453002e00647b3415f8d06057c141888727ba47a425084a9110e428c0af85fb149a231c8164a4d850611dc2348fc7215a06bc03085e51435221e8f484a123b256948f484a523e5057e44391e9094a128492c916908d2498423b901b25a6293488a815f0a4249aa0afd2d30a0a057a526c4a50942231c92c4887a3d212848ec91e90952569452640b7acbe151481088870a8e2dd43da87bd016e02e411a8b4b1505057e09d8037035e14cc724815e949b411429392d293e306bc52643298652003c26b955692931b8c4a4466d93e219b234ac5f90d29326e12c8e0a90b7079442d40c5846a0312087c10f1f39045e03681169693135c64d42b38572178413e85d516920aca57fc2612dca003c57f41e1802e0782185c28306152b9e7c88ae68a7f17cc29f42e1857a0b8254cd7bb15310f4e13e83d294ef099453b406f825601ba5a5cf9116951cce0f28732818b09140624de98d3a3b3261ac4d7193601f49d4869e98372d9c0078b08949b145c2fc9727010919b639c8a4c80ff01fc57e9617161107ce32c8c3483df07cc0f7908903da43ea07fc79f01fd044e23784d90236133a07fcde91b76198437197370bd617fc3608ea125e60af431b86832f5237b403e866d02260b5c0ee8c1b01fd044ebd483731f3e044c3ba4ded9b761b8c6f487930f3a5ea42ff86c11d42391412786370d060d9c1b4845701d62e849b794e9050203fc6dd86610dc617fc750973718360d9c65d4c1b8f3a0af403e866d18361dd452484f298373e7c8e191cb06e2146486c40ff9b5a37746898d4d1676306c12e80fe9bd336ec007866109e536ee23d8076995b46cc65691cc9593098c5644d898c123c0a2b4c127269615a2650d3532bee1a0264dc6071d4128b6168874d036a4dd2077c0530c0a28b40774c078092583a5fec299019a56dc03680711339115e111845697672bf42cf93029763088c57e4b47a7860e5a586c427161a10a2587d5bf19412b5e5878bfc833f067c1ca41e38956078a4a3d1bd2372127c8da480b89ea3b023e0d3671a990f061e0859d168d141e28985068a9345ec7f6805f1fda473c8e1852d8bf214d219fc9b30f82202a073c0e703cb0dc478785490a5a0cfc1b481e510e70dbc0b980cd082610542088f0d1e260ddc6038c9a8a933c3c19f852d2b0e24ba296c33f082a0da4066847b10e6079c7878f0d1c4e0ddc0da8b68867f2ec4330836f0a5a2ec42a4800f067d152601682470f9a1eec12087c915aa251c2a48ad72f7e3e4cb3a87b91b7514b615e85050a5a3c541a38eb89763593c0664b0f9c260ea46c449c5a27241dc18d91f48ebf1d7c1a494e482c307c428c804502c24cfc226416b939e52a4ad9816a9217070c4ae8e548697145c28990e283ab098c007801b043e088c9a480b703aa01245874195838611c400797ed04c6504c5a981952af22ec426c419597665fb460281c308e2003c00d8263038202744e281930332065412295f712160b0c5518de9099e38ac54284911f621c241a54de9801e13625d9c47b2d352d4e5d9817304c6003c00d81c32a760124a718b532edd2ece131817326a65dbc0e1953b12bb003c4ae437f8b160dfa1f8c5f907e11bc65d982428acf159c37848e9abfe03721e6c02d1c3a37a443e83cd20010d6e11483d706b6090a0a4c27d02920e344748030869b1abc1a64de993c202f26d2d3532bee28c2613c24510b6255402494448af315e42a247638ce21d8a612d6ad25a5308e2898da4984317dc16780611435218ead687a3146d206e2b88e74831306bc0c445cb9d6a3ab442585cb1c2d037e05688631036246472e80df07ce1a5a517c00f1bf1246e3ad83e724210f6651789e305020f6224cc4d906f21262057c0af1e42246ca4c4c1faf922b523e0c58b0f8253fcae74c1b9b2e0f746d64a0b9236282a510d1c120d63bb48da49e585be01a24dcc2bd00d224da3b6c7f1279d047608e8d1288af265c4728afc8723012c0e0435b872225d219ec2e700ed077630581dd2d6a27920eec60b03ba013419e835f07f614944dc8a20867b0774026860b1f2214941b3876d2ace1c3c51d833c83bb182c1ad867503ba1aec35041dd8c160d6c33a93771546077422b8f6910990e263058f9127b2014c60f8c1b108619d405c876907f60d641c480e886b30a9c15483590be1307e029860b183e3cf435184d701d1307e35d968e9837014c3058a411db65ad44c44c058e5601da5f5c21513052d3e07b90b695fb308438e8c2717d6306c6ff8b4f183e2bf460291be95fb1c746138afd184a37fc5a7863d1bd9307e6ff8b4f02f6307623d81c2980b0eb46f64afd95fa30146ff96ad169d2bf660e8beb1836308c6ff8b4f001e2bf43f2893b09a2307a60ecbeb18361c741d68c2697d737fc5a792ef183a37fc5f58b4e985301e40e14c239bfe2d3c03c81c3184237fc0bd8b4e984330846ff8b4f001e2bf412f855b0a9e309c611873713960664be18455183e03e438b8c291bd25bf435797771849295634c869b14a937fe2b08c270aba37fa705c3ab084937fe38e8c209bfb461c450882711b2578c0924dedad5a30125f5cbeb001e37b42158c2897d730943818bea9bf301a403b4ded95fa167412f8dd18d162adc3d68f1a9b97003c0488068925f) (q (ReplayFast.packedGroup 6 0x28c173428f9a5615745ca420583b20722051c1e706ce02e4029828f0cda0dc41b682e514ea0c142ef89a1040a0a9c502800b04fe079c1328a770602028a182c27f060a0aa40c3428f83ce02e413f8e371d323afc18282e7052a0a4c1b68871079e0d6417241e7801601dc13f81e70f22193c0c341e7af7e1bd437b86011da23a6403b828f0c56002c13f8ebf2d065864b618233047e260c74693b30526079a315c00b00ee197cbdf86f50dee3a6405c836d1d7e0c1419983f30fe6090a147c0b9001e03ac131827f01d2012458d423baf223112072ce872c3a4eec1a9984701ca0a3c314823b0016003c00d871b030e02743c88b4a851f18ac39c8e63032e4eec1ba81a70e8e458c1b3836925a205948d991cd21b232b489783b300860a3a0b2cc3d02c918ae1b193ba83bb0b540ee460b8c160b9a2b8c25d0d5e03e46fe868482cb2bf46818164895b473c83684af2385128e8d294430669127e38e85ba890728eca0f443f93722cc449b441b864e347220bc0a50665105638787210be1104e33088ec8823181c35243d58016098c48b43b99d6e070a1b2c19700390c9e2d08482862318c43aa424999aa23945d841f1801612f412682e4831707c42c383111fda1a0c1b696cd07f602e41b680450a3212ac49688ab123222c442985f90eee0c1c33285d703161b241248fd505c24caa124c00b0cf21e34124833c86231a0c1ed8313063a292c3d294b71fc63efc3b4862a83e31ddc3c987950f2e3fec7fb8fed06223f2c1938fef259e12ac0f883191faa0d9c0b081391fd107c67fb8fcb0a3212ac022844d1156246445888531fda07c457e8f6d0c8e1a5c7ea8ff31fc60d9c93d936c864f1e547fb87971fda0c447e581f10f263fec391832715fa0c649698fd4864f183493a822286231e5c7f687951fee1e4c7fd87e70fd20dc43908fd505c20c644638c231fdd063e0c791e906224764b58849f001647cc1578bfd057a03ac1088209126e26e4bbe8c2710060aca0c7c18f23b20c4623b8936831f0abc0c791f7001619cc44a8e2a831f256c15782bd095e12ac83c91f317fa02ec4bf818f21ca15c48f7831112ee3fe2188c0bb00d2545c0d381e911ed0b0e07b8abc855f0abc161430b82723f6a157c2bd0e560aba184c00b12a90c065399842858b098c53e42af855e327416882c523010abe7ef8ff9058e327214fc509068d079e1ea887d047a08fc0f342478dc60ed2120d5bf20424f0a11cca19080d087e16b93a084372a4c5b5830b112210fa08ec2af023a2bf20f3c47b1399079616b931c837b4704189918e819b03343708baf07462f2a066c6e717dd02be4628bad17d1002e78780af1e52002c0668413082a10440de821b1e92079423c8e2703ce06d45b48b6d0e2e0ddc7a08f0d06c63c4a0f2c21b015e3ca400580cd0532079210dc0af1e5206f400580cd0532105423c83671e62389c0f38f0d036a0ddc3358b68837b02bc794800b019a104c20a8411037a11e41b38e2703ce3c340da837717522e9c1b68d9b07ba3c4a0f2c47905b906f600580cd053211e416e81e7125d02be00580cd0532091c20982390482104431b82c7015e3c341b4836706c60b7c789984318121c5c0e0892e815f18dcac380af019a0d04163863705320dc416f8873125d02be06683771d1218dc12387bb047210543e4875503821d340d88bb4801703342098239048210542088f0f015e0c2472c800b1e1a0794acd83771de20db478983b91ac633b46c183e907d630cc6b4879d043d02be0de83711e1e06f41b38f0d015e3c542fa8e8903db04e42c741bd9e2a010406480af019a3c3c1638eb918823d7c42589131e8d02be2568f13015e033414c84130f9a07b473c8f2904360c240668247082608e420a8ef11cb23c340f283b9053e3a247798f0f037a389c1bb81ad174d086e78a84a31cd63c720f6c413082e07b406495930612360c0668413082a3bc43d18f0c83db02bc7a28f14815f07b42568f15019a104c20a84171e263bc47198f1d28fa566c18183011e5a39642f3802706ba3c3405783771e1d02be18e8413082a10446768cef07be0f8405741ed895a086c1b281ed1e523c4c7448f0f048e08e47798e27037a06b4ace841b103a2e1c06683271e26104c188952717752076209841716fe0f745cc41ed86ca0ba4256823904820a7c6a581ec86cb0ba42568f15082207941b28f491a963ae472c88cb015a214440e949903d228d21b2c4ad06ca07940668413082a3c4c72c8f0d06221e8e1dc8f0f06ee33b210dc21b06e2086c0f28f491e2a386475c421b8d060ba4256823904821e8c14f926f03db032410d8afd03da3a223d1c4ad1e1e1e8c1b38f0c8f473c4c0668413082a0ee41bb8d64895b1e8c7948e0b14163c540648f450dc612b2705c7a3141603247448f1506da3ae46208e0b1d9d282e1b6829e90f717e418a8a0b1dbd1e8e79481e51cb2386c79686e31c3a12b678a84ad09463c9478e87a310f538760f28f1506d63ae47a48c412549386e78a836b1d723d240f28e19903e3962005c00b03ca0a7a4c8c0371321385e25e87549c27145c7ed4e0d84a2170a059c313077202cc17a4e0b8a2e3c5251ac4130eea3c4a448c891146907b60f68f129bff17d47a6408780c2021a6f6c053280d2a0e86c8313219d1f066cb8de11bba1f04689432f8d62) (ReplayFast.packedGroup 6 0x44444a41219fa2135c075977b1db60a7437186dd0fda25fc029838906da0d9c50289c12c1e1c5c38e8f5b26a618ac39b82e50f7639944d684711cde0dc4094884f2dce143456c8121036210b24bfc4d71db61b744bf80492efa26244c0497f8dc60b9a3c8c7ed05ce1e44292497d801e039a4bbc0a5180d1af639086bc92eb035457e49458af25f6474c492d8926114a495c5f5089523de18d8f7291a31b743604861911a54023bfc41f137a13ca382c47b055d1b3e04e80951486243a144d1a51e220a22342c2bd145d197623a87528aef4534257915489df005400f8cf6823f0974bb0409bafda3012049c00f0036026c04983d481f70664af9930a804b03ec342811f0c6e00946ab8261165a15dc6a38ce72082255a08fc5771a8e00946ab87e30d9e047c5cf83a11a7a0984596825701f628f46ad8ce707d6255c346889b206a5d6a012cce70aee351c07d811f173e1b3c1d08d3d0756325432e8a3d1ab61f643f680251d4613bc3ab8261165a0fac4ab889b123a1dfc3488d4c8aef59cc6ad87050aee356a382c261165a58fc61684d11aa203e4a8f8d4c8d9f35343828c2d0d9e351cbbd80fa8e0b1b3c6a381e90b3e59cc2dd91bc8d9f1b3c07d86850e5a3532367c0fb19ce0fac34243918332098c1ea83912615047e07d811f0d0b1c5c6ad464f8cc201da08fc11f1aae0984596825f01f6339c7d48c2d16a635041f2875b287e35321d8c69b0d321b9a08fc261165a13446a68d5101f21c0c6a387e519ce03ec1308b2d28ee2b2c1ee8c2d16a6350207dc0fb1a8e0ec408f8703173d0fc693a847c81f703ec1308b2d04ba0fc46ac92eb1142209c6a6894b0b3e162c2aa8c2d1aaa354c0ed864f01e21b3c67344b582e65fb21f8c3b11ab209841f88b9f075e351cb1f967301d6047478f982687e335346ac83f11a8e0eb41d18c951a7a029c9428c2d0b3e2b0c67343f18e060ec66ac83f11a8e339c1d883af075a0e8c5cf8c951a7a029c9428c2d07d21c121d8c0fb1a9a069c6ab83f11a8e09845968685113e249445088d1104e339c12e8d592e7e0354347857107621aac09286d3125603d407980030112203c40c88bf116224e425c84b50b16122a382c1b71a990fc61f880fa8af7133454f43f19aae0fc42158d5b2d76356464a863d04c22cb447b93f68aef355c1308b2d19ce55347d48c2c87e309ac6ac80a7261615546a943b184c22cb44a28ce6866f18dc1574261866e15dc007857b04c22dcc1d88cd10e2e451a1d8c4d7199a0fac346834d09a63312130c3b10aee15ec430892d04c2134c4ba83eb0e0a0fc24bad4d7069a3c5c6e9492d89ae24b21f8c4d7001e0fac5f883ab125a461a1d8c717001e15dc19b857b10c210641d892eb12ea227c49283f1125525d6975889f124a377c34782ef09a637da496c68f2c15218626b8577001e2fb41d5960710c21c5c704486189ae08c46ee457b8aee0cdc26b8d270fc6003c5c58c891936228448082590af634ac5678d128af71c5c0079624866f15dc01283371259105e00784d72c0e58941f8c68f09e50cde052857b02120af408c8feb10c20cdc20b917916924b4c02f91c107e246d2430c0a50af60a9415388610b2611d48968961857a256a430cfeb057a046417391bf06e24b4c8da89391162206415880008af71064007857b0666256406683eb0e2e361a2bdc1090832003c26b80a512ea505496d84d312c221844ac857b13dd25d61998419001e0334385871b0e2e028c241457b8d1e15ec12c83a1158a35f22bdcb5b0af62f924b0c00f17b20e841998d7692b70d1c8da495999e60e845c5495588325d5c1f48bbe882f042446f8417066d24b6673892d12aa3532496c57707d624b46ad495589ae355c2bb800f173e096456284d31aa124b638b800f01f5245e121876709291d263ea87488aef009448b85771826003c09084d30f6624b46dc492f8d1a5cba496c4d71b821abc6e2800f1796096c55b8dac922f003c2b08bca91ef1a2c6a6433382120a94b3381d311be0cdc62280a50c0a0cca2bbcdc3044a35620cec7370d8a4ccc23092c9033a15dcbec450da34e46ec8db850d22f1094e1268cf10be228ec340423b855208ea128cafd04a6094458e48e190123ba445d400b8016385a05bc00b016d23760058e2286b7002c1ad43cd80160f32378c00b0de10526005814882d7002c0b544cd80161332465c00b17d502f600580bc918b002c6134579801615e244ac00b1b49126600584989123002c4fe44c38016130a09ac00b02690836005820c8a53002c294487380163572438c00b1791207600589608f9b002c4ba47c980162672062c00b01891eee0058a8a8f67002c6e447a5801629da3d1c00b0f651e5e0058a02840f002c1034677801619da24ac00b09291e460058a308a9b002c2a6478d8016299a3b2c00b144d1b9e0058c6c8dc3002c727469780163652076c00b01d919e60058a788ccb002c46e464f801625f2323c00b112918ae00589588bdf002c3b245c9801617222e8c00b0bdd16f600585d08aef002c2bb45b7801616f22c4c00b0b6d16060058588897b002c470443d801612f20a5c00b02950ede00583b680cf002c03343cf80164d6a004c00b0011090e00582428453002c1144379814a4e7a1acd51509e21602182c00b09ae006c1bc843c83cf11dc03b40a383ce))) (q (ReplayFast.packedGroup 6 0x29c3828471030511ce13584732fa11c160538705181901ee0538c0d00f60eb43c2cc61137a1e1203dc00f1602025405380790332218c62b97c329da118463087c50306003c580825d10c6315c3f284251142209c0cc878711ea156c0788c2b18b2133c03d83811ce9130663087df001e2c0412e842511422364480845508c2315c43184c1106601e42ad847f0b0e31640bd93490e463cac017478598be1dee0cc800f1602272c22a877b2f86315a3bdc25d0fc603e43578edd0f0a4c2479988db0c6e228cbb2877b1e0e318a431c25d01f224ec99189a70f52208463088d32972272a42dd1db256a474a427c23314dd210e7798076906f3ce42ad854f1bc91f365a4941e8f2309aca094721afb21be4b1b43f188fa18341f846fb8cb6387a37ac65b0de3039c66546c19942061a35ec4d708a5191e1a5851521b516de268846f08e214949e185b7016a02e49f995bf25860d9c19e45b788e211bc26b80e9127e01da2d7c1b1101516166f183068a871c8c748450d929a0db45dc44e7835e286a261c1af2681114e00380ea88672cfc5834413926610ca202c43502c3230c56f413da37a46d48e091a72376435c8d984ab0bf204f40b0430f992e0c3c05c951687ab442488684b1204d0e6e23a833c8713093415b4309871e18c415c80210b6d069626b801b145501cec1980191c95001e03980071bf104c686090e706324362003c3890e1e10140d2800704c605cc1b98309073604c44858ba0873705cc1318405296e5ec44cf802b271e162446e8049148a01ac1cd4309880a05cc1318389000e1e74bd8938f00920c221c4c405071205cc72a438980e637e20d2cc0500e7001c99b80730f3a1e243cf81a506e2088c029838907aa1c5c391820506ce583c41b8c1f0f3a1e7ca6d952b0b0a08ee09480cd237a60bc8dc84e72375069622981a50e2e5bfa0d2c0730f3e1e740d28223132e0da403986070f3e1e243c98007003659ec5db823b12ce090a11dc6750c0e1f1437a823b13c506960398607000e006c229841300a2583c261829d1db6216c12281a50a1a150c3e2888d099e1a6426c44c3882601cc00380512c1e181c00d885b098614363c487930a9a296412144c3848a006c3e289eb0d32130a209c0730c0e1e7c3ce8007133e104c3608e2b09873b6c26c86f102ea0cf2209c41300e61e243c980070dc60a742618cf105bd130e039879d0f3e5ec4003801b14a9104e20980730f3e1e74261899f27e61432261c413098601ca286c607133e1b0496544c38c0e001c00d8a6915cd114e039879f0f3a2922049d38f2f62267c049441380e6181c3c98007003654ac42186752cf61bec4f184c305520b7a039c72300e50d5e5e685570ac2371a100c41315b101ce100871700e658920c5d0e70a3247d20bec5ef05b901ce229817d00e61014a5b87210e2e1c3c1008007266e062c3b4967b26de5b141ab820506d23884066812921e620dc9ca8c070ca20b9a0c5c17d00e61014a5b850d031653acac9926f06e20d9cbd883988317114c0be8717080a01cc00393370402006c0f485af0316472c8d991c30a2603320c5d4b707ba2b543238dfb1c4246d48e091bd01720dc402985f90d4e435caf981890315191e06686470aba2f0a323c5612df116be38b8201266e580a229c17d0e4249d20bec073080a52dc390871704024cdc4a68223251633541b4817d07325d242298717086a591a039c2010b621e8403987170b5e3354b1245af840216c43d080730e2e4b4cb1284f311c249c2039c0070f421e2c1088209040214342d787951db6191c03986bd0e421c5c14e82430b62006c9fc805314a20c24b0786550a862a6c4f046f19f1a11c432a46bda9c6281402486bc80e70824108811513e6329c3e486f100e51af6ac9968d0a51191e003850d0c8e2a5c26c46478cbe1362286c0070036296428684d88b0b3b6c879450d8e1e1af221ec9b11441010e0218c6f2261010e023804321b50806202820114910f561b68a48837f05cc0df4253b06604a2100c17304a61e841318f9513860802129c00726be094c1ea8ef303850f56003935f04c604c43ca878b04a610f430082091db6006c9c086fb17420d742f894e305f60124294425384a6012449f4253800e4d7c1318131053a1e2c3ca801b29c603a405d965b0c1e1c3c1299712842f436c86f84a121cd08369f8815a837f3bf413181bf043a08fc049420181260832060c20103b20302098d2c7032e01244394091832e0f52003c007080a04c4c1681db012200b413296291db2038407187170e4643cc016800f15e62b52098c091080a00b41008265000e58a476c85ef026201dc1b882dc800f024407080e3043200b409587c90b6202644f481310f2a1e2c2c087170e42090c718800707e102462c28091042e02940b5409181221434a0a409184ca003c0348091080a3a3a2c2c0a5080a273a286c40524fd07760ee8acc885b18648bf43118aba306a090c1db286e16142d68e4a81cf04840f3812101ce01a421640e789ae0c44073842d8a4a199409093d90dc61b7430384d7053a1a94338879086231c0c28681210dc61b742e887ed09ae10b40e1847113960c441579847151203ac76d826316a623143e693d90e3a0dcc3dd8c5510c604a2188c1210dc61fb418894408a1b5df433a86470a4910b63f692cb25ca) (q (ReplayFast.packedGroup 6 0x7496981dd08f9007600e87ed279e1aec38e83b10bbe19d42eb85e7155e08dc21784d700360bfc11f80e704721f2c2de8737132e2b6200ec71d0fda4f3c35d83b10bbe175c2f38aaf021a044412286750db229840f480e709ae006c00e8ebb13760db438243b189ae006c4a4439984be15a21c9c0f7024e4fd4a53438f9d0e01a21c6c3ed112d0dd658a8b39073e2cca1a9d7e71dbd0a16ac58851001a0a121a7c4530d450c363918d8886071084bf04301ab2604d217fc3b115490ad617389ab08f9095e15e865b17364f3c15a82ae841f0af47438df883df07bc03d419f8bce08f412286a711ba0bfc1eb412184ba095c5c240cda586119c3178b4680c716bcb1f860b09ae033403197491d0a0484b9986e90fa2287c26880af01f2001c45980d50e62209447f85c30b0e162c2ce89bf15ae51dca1b83db0b220c0c27a412189a2001c48184d70036181c3b18e9113c65dbc2d78e7300c616bcb1f88b309ae3a1405780f92e92035400389031d22278c00d87630d4a1a0c6fc860b0dca16f43a28f0b0c26208441188ef10d60484141832310160c0c4448561155104861738cf5013e11c45ba8b4a80c7018c0c083690b5e4b0c36584ca80c737e430585af0242067cbea836300c6083caa083991dfa0b9c75289b301ba13446b8420f80c6067cbea83f91bf2182c09082e703a616bc00381e928fa3a44739850508ee0374723830d1ada06c427640638c1637e409082e709ae0124074860b024237e40cf820f04325f5416f85af000e009c05d858907260c04b998cc7286e018cbac84ca8603181c35286e50b79067e6fc860b02420b7c0e985af06e60e3c1a98351071a067cac983010c0e319a180c2e724de57cc06e419f82420dcc1a9860b1bf20b9c0e985af0446067c563845b132e11c41a780dc833f182c6fc812105be0dcc1c68351071e074c2d7819f28fa33540ebcbf301b9067e090837306a6182c6fc82e703ae3e32090c5af1bf2182c26b801b000e0d9c1b6860f0526067c53983012a821d0439e97b913c604844a68f9503ae327c5284121819a001c2d7860f06021ed437085050c1655043a0873d09ae006cbdc87bd2d1a37e4149836d0ae60d9c1ba963f1db6048428185d310e60e5416a85ff2396471c8e48567235117fe158880a8ba715cc30583012a821d0439e84d71db6006cbdc87bd0242140c307968d019a001c2d787b50dc237e41b3836d2c7e0e4c172847101ba1414569880b06ae0c0e1f583dd075e36a2180c4d7003637e41b3819f05260db42b9860b07320e5c11a830105aa288a066c0cd0337135c00d87110e4a28aa066c5d30d6a1aec6fc85af0f7e1edc3e2860b09ae006c36880cd2d1a17fc3848303145650dc784860f28ba066cbea8456819b174c35d8df90b5e1efc3db963f0c16001c67a80cd0c1e0a4cad382528e1316bc60f46d186e21b422e9c6bb1bf216bc3df87b70c16174c1b8852b0da30da46978cf48ba71adc35a86bb1bf216bc3df87b72c7e182c26b801b000e174c2f88a650e2258642ff83032e9233d41b686a50f7e49c4a2e8e6e8ba7135c35a86b90d7637e42d787bf0f6e182c303860f0e4a0b7c67a968d0606174c94896248ba7174cad6974c8bff17643888a528b5f135c00d85ff0b5e179c4a445af8bfe135c00d85af0bbe25222d7c60b0bfe135c00d8f5b0e721cdc3de86d10fda37e40f497b90e3a16bc67a8aab021a1c16173847709ae006c4a4867501ce0b9c3f68f8d040204dc1868e471ada384a2d7c5ff09ae006c4a486752ede1b44073963f000e0db4969841f1ef216bc4ff46d18c1637e42ff87ed09ae006c1b882df0da21aec154858114d22aaa368c98105cd17fe3058cca850318a42ff82808c17197c6fc42ab8f161e54121419f8556067a260c9d5172e34ea178d70105e110c668d8d4f1be24fbc989895685c700bc48189e680f701ec62d855505c501ee171843100f615845ac443188622d64382930c8863158417143598baa175c38442e38c1631242608b5905c6317c3688c37074210c4450890104b61f8463089dd0aae157462d8c590e6e1c6438a85c30b0e00bc1ac84f115c61daa305cc6118262c0457e8c610fde13045ac92ff147208cc11a83db0c16316438a874e8c17318451c83db05c6317c57e95070c151d3e1718c5f18c64f842ab85870e9e00ba32bc65726a51b462608b5904b60b8c62f8c610aae157462d8c591e9e4084a7397010e2a115426d8c5d18ae318c01787590d5e31dcb7e885d11f1130663082e318be1b44624877b0982316a368ce8718c10b8e17186d08c1759cc63142e385c631843c380791066303438b8f9b0cbe1e14172823711f20a6498893ef18561f3c9f9860b1d5120ce26b8b0101021c0c5ac478789ae2c0412f9323104a23fc3c2c2e309ae2c0412f8c610e2e1c0c7cd8c6316b208cc11a87d70aba31dc2e18c5918ba155c2c3874fa926316a171c2e30da3134462b42e398c21fb4171865f11da316c2ab854f16b25ab462c42e389ae2c0407c8c490fca30341718b5900f6316c63084c18a9e1c7462c43a387d65d6a03dcc4900f631243c28c49001e2c040cc84c1075a0e8c6068c372bfe1d0cad497011cc60a646158c570eea03dc36844c18e8e13043ef800f16020974212889d12625a8ca60855b18b21ca431b96968e531ca43a74705812a) (ReplayFast.packedGroup 6 0x2f1c0bc8bdf0ad22f5c357850f2eb515a6064856719f22f1c1788be302f22f7c9f88b9d170e0fac434880d1776226c48e95332f6e2f722b3c2f117c605e45ef8b870776553403d454d85e22f8c0bc8bdf0a7b1a345c3450f85e22f8c27bc3eb170d0fc69f88b9c85e31c5c39184f285131ecc20f417982f2135c57796732c7e2e1c5f1807b01a254842688bd682f32f1c3f281790efe0a2438e8be1116626cc3a582f129ce590c5a695ff17ae2f745dd8b9d05321d847364179978e4bac45089010fca135c577825d09ee26cc27983f10b8626d41e084f115c61c940bc43f189ee13cc4da8e9b07e213dc4d987e9136a1ba43f4869b0d321e243b244f7978e4bac45089010a1e107c38a8bc725d62284480850f083e14f42c39551078213dc0ed89b5152a1fb41f886e912061ee229ec8a112022f1c3f284d715de09742e1450f978e1f9426b8aef04ba26d429e850f0b8514f639b87ed14e21c1c3898a2b0485143e4da8be3078216645ec871909e22b8c0bc43f18cb62f1c3f2865f16de26d45f091a530322274498864b0ca6252c4d984f307e205e61e081792aa10fc632586370e520c12183c30707e1110623a805487e308e402a43078cbe015623b8055060e016c463983506da1372183c8c70a1d0156234847707e2231c02a846908ee143c1b683070852608caa984410f6e141e32a84d8860f070c28382b117c2143c1b68453170e1c8c183450788ee11d446381c31356141a287c1c30a0f0b9c49b8506872f11dc03b82b5074e1b24553846908ea11dc3048d790dd64b4c02d85430e460c34b5683970a1e14f405b89b28a7b313c4d9450f88ee0e9c6bc852125a50ad6234847508ee0ad403b450785622dba281c0070f3e239403d44dd91ca088c03d44cb8d161d22222ca5f01d50e5e48189e2860f01dc34e84f52c3207641ed828304f60d9c102927b151a5f143ab82e90cae0c1c1f5839717a62f3c3e9858d0efa2504436831f019251b45e380d515d90e5e341829504f60e5c32f8a80860f1a7427a961900ee0a5413d82050cae1c9c3b885f107b60c1c601855517f207cc2319698872f0fac7fe429f8bea0a7a1b2c50723da14248eb42b789ae0e5a076c4d701d904be2668eb6807f04bc850803f22bd04be02389c680cf1aec35b86b91ec25b7a00ac01f002a04bc6e595e500cd02a623b91b508f611c426c91bf236e1b242fa86190152230445f8913114e190c7c382bd0e5644b2054c47b237e11c48db86190dba1b9430391b9231e11dc8da95af0aca111405486bd0f3a001c0808bb3237902a68da91bf0bea1b2400d89030ec621c42828f57057a0abc39580692bda01ac15b8ecb015205ec381884f06ca0d82222d1bf0dca1b243a386f511da1114080854f1a29130623b8fea820318fc1b681008907342c26b8b1c803b197c00e41798ed63c2a088cf9102f228fc0b4811088f31f7c3ed8d0a88d712ac7fd44678bf6172a229d1b30e9a473221cc6e70d3d023e3e2808f099d0c1e3da87bd1cbe0c1a21ac1b12b1510860ad95ba8437086cbab4379a7fa1a8a183c20510150b660528d72853f1544a6f892a852f034c4ba41518d62338a099c00f09ae04cc45940718b6e11f2010c0210b2644b423a807100422584bc640718a0a008431482bb0b26009c00c805904fa180403885e71aea08cc11f887d060e4b2c3db870b0e1e3a3497f8e3e80e3141400c8297004201c4282978d057a164c4d881510cc219749fe97be80e33b6c03886010c52008415d81092f1a0af44c7859300b252a46ba8aaf0cb901c6010978d0b26263c31482bb053e1804282827d00e20b640a886f909064e0405142d9853e26c2038d0d700e2376c4af850e80e30424038814a853f141400c829680e30994008405988ea0b6415e829f00b201c216cc4211bf10a7e16b884282830b640344071a25a3b944ad4059884201641bc807680b30b6416b842100e209f432c865f057a050411a823d053e068c294843500b211ac01896d90af2179c17e8b4a886b44b41228235236a0d1c2898505237a232c1da8752853f11d4365829e884318a436696ad08ea18a436681990326392c16b82bd053f44b48dd829f23690f5e21a931908710ec60cc949286ff588c674421d9d760872169c389055d081e07089e9040d0a061bf8cbd0b3a336a127d20f0f8d08ee35084d90ce64b2210dc9551d2903b630386a311a21c5c3e683a70d46086c07686070d4219cc1da8f7b047504ce2609749077e313446740ed88de029403b84d30266001c375833d187e56fc02981a301d908ee26986a32a7e001c00796470d0601ec67c8ef508b20fa49c989b72eb5086e351879f0435087e16983bf098240ec467421b814a01dc1d3847d0cc2181c35086730ce217ac351953f049e39145a4800f076a1534003821b043e0dc4149872306ce03fc61a8281026654f40768583018a307c11d42818c4e143416941ef85a607ba10dc793000e029423e80a500ee198430388d11692003c39180ff04365b04a9e848305ba4ff414082ba8437086cb1243a7874e0bfc35143a788ee0e6a1cbc0070d450dd60808ade85ff1c8c9694241a78614f412042c9931a5032067c0cf074e0dd211cc47900ed077654d8396838f4aac0e384dd2a25044605e8988821b196c00ec7ed279e1c741d885bd0ce219d439b84d10592))))) (q (q (q (ReplayFast.packedGroup 6 0xa042ce8a1316fa158473383c109e23c2c57183590ed5048e65287231cb5042e2ec85e70bc258441e9401380262bf42c3810b1906535c4a583df059232047d087170715042e0098afd0b0e056458481570b56321403f8c890246042c46a807900ed042e411883903fa156c1ed810b0781055e57e8c932a2223fc41288fb107223f444087d702b22c2400989fb190a01fca8f853911aa08ac11680f501ee03cc0018c8100f25acc1f981cb2f8a055463f834103862d9c0d68157070e0e14397827482b3004c57e825509ae323c0ac8c93044a31f4358903e82b316ac64481190621004e57e82550b0e32342dc80131612135c0078c8f190a07ec48288a32a7e320c4a5942914022e0464087392d89004e00985b482171574085412382b210ac5b34013823216e457e807f01d6004c3ee87150781042e9e58b66802732142828119191a073412a89f713f6161c0fb85c311fa23e447d88ff11ce23bc4668825024a048c39880f1045a03d407b80f30006321c63e86c5034211fc964810b0972070409d8013116224e49fb84d1191d070622a81c08217115423f8587021607062b687ab0a761184645410b8d06055464289f713f604ec268807912e6042c21d41a184aa170c47d88cd11f223bc0e681f70a0a15ac25984b7027617e47b5419582e6098c3cc40efae021362073c0271569026e6bc80768017026c00380a901ce0ffc0038a0f04c6071c007801b07220704053800b0a9a38dc366902b01dd002e5078263038e003c00d8391038a001c05481950fda196c70f935300163a8c3dd83f11cdd065613181c70136029c00380a901ce0fe40ca8219141e003c00d8391038a504c0f48e4b1d3238dc2c280ef04721b8c948838b08790656a09898f057217543188f5b0805039e13181c52826242c1b980230b6502a60ea836d015207540e1800f0036085c13181c7159229cc4b4961f28265f5c0c9895d150a039c00783db019201e4053819508f646fa0cac38b019e0cd404993990b3a048c6518825113e54a447140e7832a5ddc38d80e7034102a610b826303aa5f5c0c98199015214147258252815307541b186370386029c14380a906f215346d391c10e9a0f02054c00f0036098c0e381c3042e2b240ea97d703262a144ae8637014e01e406483db14e625a4b0f94130de2134414a84772382251c05442958716033c19a812301264e64411859d10d6328c1668322850f003c00d821704c60754beb81c703862b240c98a8512ba09140538a7312d2587c01594130d0618dc159833718aa0df439287112a825ccc5f384710c69085e04e81c2838f003c00d84ee82c7076c1d840ef855e058a074c6bb0f6102ce09c8377038d024e3f28f6e8123135c07580ef06165cccb1f805309ae583c14394e32ede024403185668123135c02980e9016a006c14e8a73012603bc18586e904c602442f085d915665c4c98d40918b2a0a5426b8edb01de0c2cb99805329c65dbc00d829d01d202d4048835d034e024c374963f000e07a4b07828706e25f2c1b685050166085c2a090d88167001441692b709da464c8e991ab238602cc8ed44ed800a20c4456804509da24ac8fb44ed8bf213b22b3c007236a46e48e084a10a8212fe1b691b28617001c37a805309ae006c37293d912063a44426829d01d216f453980b50616098c25e80910e890c2e0038e910dea0a1c077837100c646fc86b84bf236a17d40f483670616469a25fc5051ce50a1e99e82bd09ae0dc4143409389ae0dc4049933d057a0a1e2348477184a03ac969806303d214140cdd0d7236e3fac09ec0611321024e143800706da1ad43df805309ae0dc4307859506ce06940cd86f9097e583c737809300c604f225fc0070d49120624081cd0ace606c2b787a911e6235c25f45678f4e1eb4a8588b48a1f143c6bc43598bba0d62184c7b5061115360b98194862f12bc43d4291862e0a421ecc7db1229002e39a800a80e71484039427d8fc6326a062c6fd0189078613e83d8805300a40f0453d8bea3d5a06fc31301bd14de52385468a1f04344c040c38cee030a0d5c197035513de38c8c52898b36048e64403910e1c9a1fec5a100f50fc62c097b8878f0a5c59480d91609099e133975a878332441e083c714b6338460b83f119ba135c58a83f58eba544411583fd11f50fc61e38ce10782305c64883ef25da33021e3c3c1182e3244660859f158632d42158b7b0e46157466743c1878e32d4648800719c20fac1e043c7a6d6330464883db07ea100c6558ce10eb61f5c348859d2ade250c48083c7162a003c5bd825b05dd0f1e12f943e87831cb466042f18b3a5ba2177c7d72e29044612282370222283a0bcc2f117c6159c5e3817900f655444cd417985e22f8c2b38bc709ee05e42b394d7178d05e617782e90ace2f1c204817917be0bc45f187d50b0e0f042cc8bd907e212ec3578143286e15fca16875709e22eec5ed83e12a52228444c88d9111624241e38537045613121f8c2f117c605e45ef853d0ace2f1c1788be309ee05e45eb84d315de0bc45f18567178e2f7c3ea95292ece40d444d42ef8ace33e45e3817917be143c2a685790ad254a444f892505de2f5c1f8975a8af315342b38cf9178e05e45ef87f917ae5cbc1f8c6b107e115a61788be30b322f642c383db2e11143e0bc8bdf05e22f8c29e856719f2) (q (ReplayFast.packedGroup 6 0x581a0aec00f17ea05740078bed15761ecc2b08e0682bb31a41938e08823f0f94175883b111e3f1208ec6612fa10436118810b800e382207ecbed075e381c12c8195000e368470483dd05d6203444c931111160cac1e1829906822a42072cd13154203946ee80fd00f60eec6f0810b001e05e41448f808217042c07ed54d1b5a03946ee80fd1a26001c0ae8de081cb03f4689810d2c7e36b426b8b3b01ca001c2688de117f6374c3ec83eb0b0e03e4a2780c9037e1dfa086c4d7021703f4075811d20d503f607e8dad02163774381877e821703f46d68d130216003c59d937f29021fac1ed8de127c2553478f410b81fa36b4689810b167604346ef87ef2ef601ecb39983b1bc23c7c6bd93e0821b03f46d6810b167605e43648d1301ca0ea46bb94f3039600946cb87c128d24cdc03d410b982613ca07ecd1301ca042c59d84d7001e09846ee81790d6209641d083af1aee377c39c866122c603f2085c4191a2604640858ddd023e01ec08e9127021a097407287e52a522b2c45097ed045620f40aa81f4823f039425a810d81ca05e41d083af1aee27d46ef410b8832344c07286c9021a01ec0858179000e0e841d78d771bbe06543e08b4d083d042e07280a70a9a05cc131810a821b1f8c12e80e528723e640688acb07d22284115883d03ea05540d697ed02f1042e9638de681fb37840d083a281cb32e408580fd1d0e36b4129810d05320394975889d1102047c6f0827d1aee4e240c893b71bb109f60078b3b0e725ddc14e40e5873e03946bb40fd82f201a413e8cb901fa36b41d58fea81fb03f4b398de081fb042c609877f01f909f60858cb9052a05e40408b3b04fa304c6d6427d99720a540bc80811676135c6ee826104fa227c49282a3066e1032151ccb9052a05e40408b3b09ae377413e88992622098414c93ef09a6374a14ac079021b042c7438dad1972047c6f08253052a0a8c08695ef088211f2151c00f16760a76bd1854d00f50a5665c810b04a6047c6f08e871b5a003c59d864d0d9a5e8ca4a807a84a7003c59d82af066e611c32d8d771bba4afc52e8024823f1c5c085c10b09ae2cec6ef8cb909a2374c3ee80f904a611ec08f84d71676097c6ef84d11ba64c8c41284f3113e1c0cc0c8dac84a732e4157825300d611c40348183106d094e65c810b09ae2cec2688dd301f2377c3ee8295023f02040bc87031b5a094c08f88370332525408e42959bbe1f742688dd309ae2cec7fc84f30e9a1c0c49d8dac8217377c6ee87db197213cc0078b3b04be042c0ab8dac821713cc9bf829509e6003c08580fd0fd6378214ac4d70fd21fc46d68b3b04ba32e46ef9819114224043da87d10b8620dc2798f1f033257cc0a7c1732705042e3da8dad04a6003c59d8ddd13b64b546e994ed106d03f659d8cb90eee37740a78ddf0216009443783d901ee35dc494891f104e4c44536832f02f20a6413580fc829f2cec65c8ddd1d0e0e3c0bc80810d4606847fd410b9bbe13642b0811529fa05e41358837205e03bc08593b7033212f4b10862d271252540a7424784ea4c0440442378ee6101a0acc7ef02b1087e1a5864723ad001641a85170009044e28c800481ff197c076834f0cbe4ae432f8651048e11d4330837b08de11ec076801b0b4a105400386730cde044c076801b0c0218dc2d284150ce619bc07f823b09b205d456a82371e9e4cd410f428b86ee0a8c95483b2850b17ec0d782852a4909d624381e310b508e613a82392c1909d613a8c1504c605cc11c8ccd0a9e1e64669427584ea337c11c8ccd0ab61c5c1e04275945e2c4c1438c8e847309d41e0828b0ac215545bc823919a50a2e145872319be0e34659428b8e46337c0b182951966514c1454295aa9a3052145c72d197d09d63918cdf0fae28bc589825f02c632fc1be812301aa0bbc14388fb120a3054435891d114609d4190950f12ae55bc1748cd91966264c65442878b420fd213ad77b28a5094e65c83ad1bbd093e3f1825d01a23e641f494391596228403c822b107a5c3c0fa422785163db4ab5910a8447252c1ab41fd81ca01dc04a81fd2bee0ce43e582b283fb193403b80e500361f2c80c8186835706acabc41ef9352268a0edce7d02c9075611181ee832b0fe450e968d055a1dc45ea4171800e2bf20b1c1711a4e058c2a78d2c82e31c7469a968502c7058c0b88d270e2e089a0b8c163000e07f45c88163001e2c9c57e81950b5634cc68c81d5039a05c439b867d2d6622d40aa88ff104a30a446a417195fa07f45c8800f164e058c0ca8d190b5634cc0b8825f0332152c22a848129da347a0cacafd02e207f45c8800f164e03ac0ea907682e3058c00381da82c707f45c88d3702e2161c2d085990b1a2bf469381631a6505c60ca82531a4e093c0b84253844e06540fe8b9108e605c6685817129ad093e0fe8b91047309ac962419583fa06545c841fd834e54242ae871d1a4d07ee3ad878083b75a7457e41d5852e034468c41c797fe40245c941c1930a349c0d0c9851a561a2c689415994d61d520abc3ad0c7a0d1421287af1269048e0918007241e16740ab81230b0e0a040ed840b02b2337c0d08b7d0ac21c741e041a182c6335c51485550dea0f020acc6c902b22df40b18cd70aaa15341e04159962e069c51981a7196e399c27894e70e6e0b04b4885711991055e091800f049e) (ReplayFast.packedGroup 6 0x1be12d85612a1a24ba02cc00f2b1900ae010802b00de020c00796e501c201640718d1d0b3e5cbc4a586b10dbe0ccc67540e387d20d340db84d31bad0166010800f2dca00ac037808301c22d942b08c7b00b2003c5b2972f12961ac41d08c31066630ea070c0e115fa01ec1f5859d04cd03862d083ed04cd020e26b85e3001e5b944ef85c32e5e23ec3d686af123a020c07081d109a6341a070c4d31895020e2698dbc80df00ac15e84d702c60084007806f18a2373c5e883ef2a22168447d8db3107221ac46680d909723d44b22834680df135c0b1806f07d6535c2d0859d00f501be26b80e08057008426b802b02c601bc04180e198f20a1c0db8dee8107135c0b1869107d60ff4a6b406f89ae16fa015c06f00422bf4015868b0b42266c682402b84c2134c0108afd09ae178c015800f2dca02340528ceb1a3a348c2b0859f2ab6482433095ca80df008426b868f04c216fc03d856115860ef402cc71d1e3d00ae26b8261005615841de871d0aba0702015c4d704c20ccc010808d001e058c57e8107236a052c20d8d048043003c01080070d0a0294aa68a370056016403780e301c2041408480831d8647d2041c0212a9a003c0038a37005601bc07180e102120294342805904ca044c5c0974901062ae475d85ef0cd5044e07080e3000e28dc05289e90cf22ae450a410989ae058c00780070d0a09841be81070cda591caad868b157d041e08386de820b0384071812b09ae058c0078007042a1f2435389e90dbe041413081078d161b1a082c00f000e28dc34281e9014a020c5c68ffb21ce153c0894083814a2852037c0a50d0a003c0038a370056016426b81632a9a0994a0a816b29520424082810707b608742c380db29ae2e1467188b71a1d0166b5389f880570994052802b02d60fe409a8278805755340078021000e1a1426b80e301c200ac04180590056553401080a51ff606d404691db014a3fec041827f01c2038c095800f000e1a1413281e902f213d4b0c84850d4e04dc873821500de2dc413a413782261414288879723e1044e08c888481070234052800f026e473c1fc821304324db450a827502f100ae071812b2a9a0084342826503d20234052800f023200ac09b8ffb23b6473c10995e10432439c50a818b23ea05e4002811303c6048c458882f28ba5a9c49c8811283e081c8fb80830a520b5c8c14137800e029426b82610aba2fdc0c0898480570384071800f000e1a1426b802b00b30df413085bf0ac20e841f583bd0cda1b6c3478d8c805731ac007800704ca029402c83710056285427a405987b631ac10a8a1509ea0d9c5464021804201640808137056e06f202cc0592a9a0adc26b8163000e02348e091b5026e052c7dd8d0482971a2c255894b1a1d04de00382b7238209840528feb2366084c0ba4059aa9a001c010808d014a003c0b583f901da07fc0f4855d032206bc86b818101ca40742c3870c804304dc13f8265014a135c003954d00420c041fc81d902d6272433c80e3130e367c1a8819f0c9e1fcc3c64021800e04dc5a48685014a135c0849415238203841be83330042237c7a186be8043038c13f826500b201bc1538021045104de5a4827f04ca07a404680a505820b9417382930592042496d82a7238246d40378ed90bf2435c09b814b13623f6a164c27f04ca0294007830107f207640b585ef025627243d285c107990b065a48685000e0b048e04191a01e402c0c88fc08583135c1be427b9c22557205bd135059e3fca045c08b2c490236463860d08d203b423a80a5001e135c220833d0dd609ec96982ff00b60db438e85212aa6023405b80dd1c1e0d5c34783eb056247048fb874d180502de2a380b72b65023604681ef04c10ab639b872085471f8c23c8d0c810f215c2ac8086853b057c934422989aa29cc11442959c1e0d5c6948a088513029416e428789ae058c63c83e91b9d022e0458ad884fb0b8432e40718cbe01c2130c00f065205e212cd54709b9094e3918ea88463086410a837283bb0e5411a95b3060202ec0ee422f8aee40da09ec13d21ad07d6345859d27ed072e35880f7073105d60d790d6822b04540ba41a1ac1e09d20cad729218106462f68fe4823b2f2c5de83df16b50436a6380e482171fbc085810d0e6e36ec3aa410d9d0e2b64743977b18ca043474380fd2ce63ea4808410b821a03f4743977b023a28e41ed840107e6042c78f9418821733f40858d2a823b0474632410d96465dec5819673168a03f41f792ed01c9042ea2c951081fb06447048717021631a407e8b4302c60a1c0864191821631a40b180fd050e2d0a086ce07021631a407e8b4302c638248b3842b1b820fa43ef97651142240408680fd1686042c7068c6882bb167c08f410d8b3e0392085c10b021a03f45a1825f08321ddc6e080e51c120bbc482902902c5047e12f88ea821b55346e0410383325f0a07ec16301fa047c07680e5001e2fb4130825b000e38244c284d30fae16742e18df523ea23e435981030b664c44117832d1b420ba44c940fd81fa370408f810d01c903f66e0811f04c2003c51789ef02c6134c07e81031be9047e076800f17da05740b1811f1b8227bc1d583af0472381c3308a3d093e3c7c4c291f4823f058c63480ed01ca0984a9f8e09130a16a41f7811f1b420fcc2dd924c82bb05746e0800f1826))) (q (ReplayFast.packedGroup 6 0x8a014cf7b01c9008e01480e3007e2b3416a860708ee1b9436e86e30ba25c4c26b801b01222b3416a804d06ce02641b8836d057a1b8c0388023129214340454023812225341b880230ce219cc33a85bd00fa07540b2850d0e6e1c7427d8f1f18e1026631386750c45022e364870d013101c616a86e30046135c00d86990dce254c281850d0e1900a63ce80e3007e0244014812d08ee2b3430384d7009a0b5475484110ce601c436e86e50b92161c04880790046006c1b3862101161c740614071857a024437186c906e23e5c04c403f8c0e1b9436e80e309ae00fc2e487bd00e25df4075948f042256b410480b506b608c2038c03f01c601c46fc80c90c0e37e437189e50a1e1e7475486dd0dca17243de824d00d6008c26b801b013e022c05280630b72147455640a582023edc06e89891e9e25bc587408b8f7a16ec7378063018a04040454071807e1e74014c4d70036038c38180290dba181c37285c90f7a104474889031d5219cc01184d70036027404a8a570b763ffc2dc83810062077c28f8a0f018d00a6303800702e639542088ea9141e19cc01486ce807f038c01f806909ae027404a80710ce6050c6038e93099a10443cf845680e301a4381860708ee1b7437184d7003601c434c86e70d7a3dec33286bd000e1b7401184d700360abc4a9807f066a41aa038c0690c0e11dc36e86e30046135c00d86c91206279c03882af0502475c8f991392282011c05290e312fa3dea038c9031d5201a40389440807f00fc064c6e305be1b9436e86732f323e2420887671b7e33d201fc0e30a1e1b8c16f80e1013e029c03582bd0c0e11dc01184d700361b247bd80c9007e199417140c98192001cb238ea90201038604f80a700d6181c23b86e50dba1b8c26b801b0d7a5df40758e3d1db63a442088903131258fc0318a730b7a21fc547874303c20cfa01fc03f01c1038e03b80e3072e197c30482e701224b4c02d8723061a1a9437285bd020a41ac8dc84a712da46f2082c4d70036182432f82e725a61c8c48187631d520c34b5685431356016c04883970046018c082810708be16e46278a9d149e1e6a083c1070e9a0db4262410798e60f1c83b410595fa167c4b6907723e61d341e340ed85622e4a071c6e3004611f2070c0a523e503260df8062814b47844bc91d680e31f2c965402389a2008c37193c308e21baa011c4d70036118c44886e3135e3a440118e7280af283c1c84023804611840bd8e910dc61b94303841108e237e437585bd1d520b9c120805702de2d2a011c02308e2070a011c4711d22118423184d70036181c1298763034a008c2348077014a149403886e51386090c9f982408047029403b846100463e2437189af09ae03ac2dc846905ce608c0ea85730a19008e2328463014a135c00d94e709e2008c30382530d4a19cc42c823d047e14dc29240239d22006c236852f0c0e5ee42d68ea90ec63ffc5568023009a0dca061ce8511665d2405dc0932731029652686e308e20db417340999dca45e48df8dff236902368db91bf12f246d2027c8c70386013c38e98328107009c00b8aa280df030c6e6402d9fee11ac7f7402b8076112a010c7c3124e3f02007ca2f005603b4041806f08de198431b8021020a026404680a509ae0464a0f802d001e3d3c09980bb02c62bf4110859f01c102ee0d991c11fd646d41b589f121ad003e016802b07b60264041941f00de198431b8021001e0414b7284d7052900b60158099010603b4037846f0cb219443308021014a003c0168a11019213947a780e3002254f40a6941f0cb203b416b8a5101760774340835503e5038e037846f01923d3c04180ed0cc2003c51240c98056020c076806f08de029400780c92b6649c4391808a819301bc3288659005600b450880990106507c0768021002254f415d828914a202ec34084148107134c0a182e900de11bc330863701da04140158021001e135c071810701063d3c06e8e0f0c6e0af4046800f0d1e1b4c490886b1176476c064928d16ed041e00796e509ae5d2446783bf1166167c04340e381c60416b39802a81c701bc33086370042003c26b96e501c6105cb0187012c0d038e391802a81c33f9c4a58150810f1a3c3544083ac8e01ec0bc808308b23e841d78afb158501be052806f05c9020e0bc877508b20e74279856129ae539c57d406f81060a4c010800f0056134c07682bd0132023405287230e2e0db41b38371187e4b0c0378a411cfe050c45d84f280df00aca9f80ed0042029400784d7023204ccadf806f21ae4ea4c1791b7237e3fac6fd8b8319fe340431d8037010d020e05282e680df19049bd969f046652a42ef8964805700ac517405987ce020a015c02109ae00ac136842f2aa653bc1ed806f02c62bf402c92ed19f6544447d891d0b42020e3ad935080df00acaa983db014a09b4a778225060210bc010800f00de020c5b28c3101c2311a041c26d085e0894a778083020a038c6a186b110ca3672082c00f174a1ac4432817881c73584070c2eb014a3f8c0da918e8107003c26b8e150ac23002037c00f09ae01bc0708b6101062f02070c4d704b60384621875b287e01ea070c0a509ae020c07080d90d221a8c987905502aa2852041c0831235038626b8d988107544447d88390b42502c18a889280df003c1dd8b5504b601bc3d682f100f5) (q (ReplayFast.packedGroup 6 0x9c4073c5cf01070344682407d88e211dc0968009141e213c0538caf08f636cc03c812b04be200c25e8d6b302e351436292c90106043c24893890bc218c422e8ef700fa0c048b185b88013039c053800881cf012c0dc81bb00f204ac12f80f11b5e025426880a71b5632bcaf9847126461d0c2a380e7030620846b5820726220a6c05e80e91a8903c60b9807b025601e412f84d11b564c8c41288ff2a2236dc07880e50ab60c52078c7150aaa36d2004c1bb00f232bc0958db300120acc6d78ef70a9e1c74072400982e601ec004816901e203942cd8abc856711ec6d981b9037601e401493b7003602f42668321056636d2190c12b04be18f44b881cb1b562d5c6a243158e2e36d2187c3d50a26364488b430d88c23bfa184c0911af107ee2d093db11f624743eb81fa858f1c5407242a38be6254210bc01d0c55028616380a080df19dc03742038d920a8a0bbc177042d030610180c0842705cc10941e38046078a08ac6c50229039e00c80e685b31834be942c18f8a0c2215dc0230ddd0ade0b989d684a7008c750423b80465f7210dd4f102c1061601186e882c3008cc1e415180465cca0a3c43102a1042e18a8352820f1ddc1c140ff82163422075c2c100f6346c0688150805300a4391804c808340cc89d91311a2e44ca014c023076a0e9c187802906ca087c0a38f930f460dc4020804b030a025415b8252808301dc07f833c8053181c01187a3005216943c98041057a37e403b881d012a11c4157823b0711010601180290b4a1e4c3cf830d0f4603f418783a7011a0ed40b080ff01760aec04f8097008232ec083824d0ac62004164404185b20dc4020821b01d50aee19e8371066102eebf680a7017505866fc8161196232241278c108053008c1d38607011a0ed415d807708f600a215dc023074e181c04680ff005357dc15d867300510c468e5836d1a910c3e003804c861b008c7d7430b80461db2180c54d02e6015c0e141df8e6e077a178c6f70ee20642027c04f08f9095e3f680231e22095a177c70300d10bae13580a726150ba600380c48037006c598400f801e4122171c00f2b81068600781a08187003c061404180360102170c01b0771056600d81588217003c08540e78036039a169c00f0a0d0b2600d841481df003c07741fd801e07f2162c00f2bcd04be00d812e8583003c1e342bb803610e215bc01b0af508ee007823a8567006c3604295801e0c3a149c01b1259094600782508513006c430428780362512140c01b072109fe00d86ce831f003c0c7407f801e01fa13dc01b087d09e600d8eba83e7006c0f9426f80363ada136c00f0931099e007935e84cb003c50f4261801e10ca0bfc01b02fd096e00d84f684a7006c2c14117801e045a123c00f15d5090e00d888c8483003c399423f801e168a119c00f0c0508a60078662844b003c3fb42218036125a10ec01b0d2d0866007896a842b003c50242138036243a0c3c01b030d084600794e28413006c56d420780362a7a0ffc01b0925078e00d8a8083c3003c74241df80364ba20eec00f2b59076600d83b683ab003c13741d1801e2bc20e0c00f15e900c600d8030837f003c58441bd801e2c8a0dbc00f165506ce0078ae8834b003c58e419f801e2ca20c8c01b0be1062e0078b1882df003c590416b801e2be20b0c00f162105460078b3c829b003c597414b801e2c920a0c00f15ed04de0078b16826b003c5724133801e2bb2096c00f09b104ae0078b348253003c58f401b801e006a010c5f90041046634780e4822728342588e68821311ec02a4107a36a44b4386837502c22a1c3c18d3e820b0db49384101a1ae46d48e083c5234d03ae23b90d922f647348d991c30a2e011414f40e38bee0b3421a40a186ee019405040e18fd2134448b40db80465ccc16940cf832e015ca4a40c98fda197c3aa865f018f008caa040c5801e03aa05dc371067902a601183a6812717f40c4408d8046003c1a7406b80462a5a02bc08d014a135c02b8b29208e135c04680a500ae1b24b1f848302e6098c0359413121901ae0b9894b0b0e02a202bc08d014a01ac26b801b09a211ec04980a700ae0abc7594093811a029403588e9011a0294b1f80792e92024cb1680b584be533c99140939a4215845c4408d8126135c00d8057018a135c00d809300ae01ac4f2806306da023202bc173012a015a049c0b5014e098c0b980a52c7e135c03c800b0152504c2c385b10126252c06780bb0669024e77b809327322cda062c65f00d102d603580a5016a58fc1ab80c509ae187c4d980d500c641aa062c4d70c3e01244d994e31db603a43918a090ea209ea05ac0a515a9002e0b9800a80d7135c00d8023000e01ac16c814100c6550470f847708e2134405a80c52b5a230c06e95f52c4903162688069013e26e426b801b0046387c0628505080a538c1e540c589e63a6412340b580c6008c04680dd2c4a591c2a295010a3a0f5a035c26302e602d4035963f09ae006c01180a7013a0b1456480a50016283ca0983db0b0e28a49da82b3306a39d445d80db066a230a05ac26302e601ac053895d141e504c15940a589ae006c01186fa81330dbc79d408d804638840488dea81170f6c0b28de92d861874712407d8a5e04a407240718abe359a026c0230d45010643e81c8807f41ac8da80410119008e268803f025a) (ReplayFast.packedGroup 6 0x7432f82bb0616008c18384d108ee331c29180ef003e01d402d80af048e07841df80f902b901d6969810b0841007e66392d30a0a11dc23482bd03d2007c0c0819a80df186c216405ba38241ac25491b8803f51c40314017819235e432f801f08fa4b4c183805b002e054401188c70a4260d40e182b12f2e15f43918f6300c6036200fc4d10192148c6bc95bf00ea0d9c0664017819235e4291865f018e0544268811300de001c3f4826d049a005c00f80bf19e2033c0ea8149019a0c14b8b40cf8192148c03787e90cbe054406384d104da007c6788d7901ca5ab4b8b406f819235e406781032d5a045c03787ed09a211fc064852301be2b8414c8a092892035a06fc65f022e032406f8522822f03246bc80cf020601bc3f6811309a2148c32f95bf08425ab423e810b8a4e231c16c93bf0a1a059425f40cf80de1fb426880c91af2148c98b80cf2b7e1084085806306da0ada085c023238241ac065830725a612c42d691bc819f07a408984d10286032404880230d92033c03191c120d6463c7f585f3062e00d48da810b15c212c4111406f8192197c2918d7902a213440c296df003e33c403780df81be11f2037c4d10cbe0614b6f8017018e01bc24a861125a6078cc1a92f4822713440648d790a46197c06381510fe24bfc11d8429046a5b7c00f8df319e1040e26881430192008c36492d30b763c7c6c240d98b0e044c50684a72451032623b80a701220af401186c90192134423880d900ae032c08b86190206049c45d8d71158e0412081c10320dd049e244853c822f41c4081c74d01d503c604882bd00461b247ba8bab12f21d34838913308ce479206cc4710192029c32f80c70046591c45d88091f720372065c65f057a008c36496e1007d0246078865f0046024483c80cb052e04ac08181272462407c0da811701b204d2093c0f10cbe024483c80cb025613440af8143024e045a065c0cb0cbe04ac08182bd03d2146c0a392d300c614140c0813d2019051e0818d788257032c077c8c72fd9032e0658091096a04aa065c1030a4a0a6426880f10cbe008c0628d9324460a7423f8143024e03bc14b816f01960a5c57e865f0e06512411f818b071a0aec0db40ef818a03ba095c4d101e2008c32f829d0286364c91181030195049e32f802325e1032e292865f004611f49e28217019656fc18592f12e91040e011865f01e2015c23b8102822f0a5c0d985610aae067c4de814a820f008c081d1f723b2057c257940920f103c607880a702f2015c06480c50cbe41e407bc56101d503c618484d10a4a0c1c32f82bd00461b248df907923b247dc7fc80350bf211244bd88b11156465c40c89190286045c8f4869501e2007418582a7107e22cc42f89072bf2478c06893c3050201ea078c65f061235e40118ff920f200d48fb830723b217e422488ab12321b24268897b232e050c8f486951afe473433386930eee22c440c91bf018e149414c82bd01ee1fb43f8800906be03c41d78179120e5154adf91e281ef134432f80c702a2149418381f1030a1ad4b6b83c9003e0f3c67881a3187d03c60a38dd48123024406280571af103be32f907881d304c40d88e2081cf2bfcb4d826481cb11c423495ef01bf131c23793c5019a0d9c17340cb8f1e40847d6845a815b015c0624083898246d203ec4a90bb5013e0f48d6e8013013c6da8fd7009e36d47e6807d02f602b49a4812b0012013c6da87dd09a236ac07c8199029e01ec0658083023d032e2c3949304e102b609580090e4a013c03e84d11b56097c03c8471013a4c8c39188251dee36dc47f81ff020e5212027c04f195e095c004404f809e36d40648008809f1d1c7eb96ad08b1002603e8009009e35146d987e10256097c0568db51dee3f5c0cc814f00f604b423080cb2d464b241c085c309b611fc6d8901311f102b6096807d0012040c6d7854f2cee039203ec1790aba03940bc85610e3a36d2027c12b04be103c07b807d02f2013c41480ad024e06a4415404f80fa04ac6d98e01009e236c06f40ad80fa05e40958a7f14f636cc2ae80e508b21ac407b87e104be21dc414933b0dda184c09380ad00be00d438a8db701ce23e448f95112aee3b842e681cf0ff9039e03e812b1b66380402788d301bf3b746d5846101bd01f60d38db30d6204ac07b87e104be29ec53f80e700f204b4b4d80cb0b86047c93e89ed11f2527ca4185f32622222c99d86ed0c36017c03e40e7809e36cc095825f058653d46d580092d36032e03d89df04e2166c16380e5061a3bda027c45501ce013c065812c809f04ac6d980e708aa03a40e586370012053c02740e982e630a2027c04f1ded039e22a80df82f236cc358812b04be1164700855d0e6e0394a8087151b6e0e0c4978d048197069c6d9812b01961d1c0818daf0a9e039406f871513bd037e35880f70fc2097c2e18abd023e49f44f694830545032e0d3807b025603dc2078db30fc2097c53d8a7f1b6a3bdc7eb819901de0e046b58db104e221bc45a81cd157a047c47c8807006a0184065818d087501f633480ad006a022421d880f10264adc42380df0ebe0bd2004cdb3001201e4095884f00fa006c13f807b01ce01ec2c3859b13be09c4a3080e480fb002450780a7195e36cc03c812b04be04b4238807d046a098c07492c9099e351472898171ad503a603d812b091e)))) (q (q (ReplayFast.packedGroup 6 0xfc3d0879d24e200f201fc0350f160724531403d855e001c38b80130e465c4c56a40378c1e001c3ca80330b02064424695da806b1e543c5824d0e460b2400380170e7604b2019c017099204b200ec9d32265006600c80a90001006601a852725a63a9446395a5006e006486090231f9612a447b90df109211a428092bd21ba5f848704019806a149cc1a803300324b4c75284752b4a00dc2f9803d007e011c254805700ba00742808ff500c206bc1678a1a803b12a400e8ff300c2139a02ed13708b644d202bc68306364a4489b881b2269011e2f98fbf008e28b4ab1403f806a569401f8035306a0064254846923be116c8ee403d802e183401a852725a63a94ad280370be61a0c09d850b01fa1a2c3478469007a44cc8388ff11d3a0b3c8e284c306c602c201ec50b0276136c2998047007a3f5474e8fed0f420a1c70240479f7e015c819403788ea00d428d907902be14048f788c71d4a439401e8ff8806b11d401a803708ee231c1b6821503860ac417f89ab018a0d9c546936b008e202c229403788ee0cf201ac683006a00dc819907920ee1294839846920e2231c811824908ee3efc2f28515035e30845a092911e3241a201bc0350d0612c489c89c523e611a48f088c708ee3fdc45c8c20806b00d4234907120f217cc23b8fbf25a600dc29082d10e9a0c0c83a403588ee12c47fb847508d247cc8f085f3006a46f202bc1af1841011e054800108ee0dc402381c301d900d601a8a2c808f005c17483bc807f11a48384037a0d612c48de4023802e557a002c01702590006000802323b50006002913d00023fec02391c108f647dc6d3874d2ba611c48f24001800200161b8800480030004011c8c7000900060008023227a01e460789d88003001446380008047008c23a8000804711d423791e50046470400282cb06e244f2002c0050386439c7fd91c1035a00fc01b846923c900de00281c321ce3fec8e081ad006e00fe0008178806f00dc23a91f6806f439c0028ffb238206b401b8a2d05a2241c63a880f257a5644bf0853100e647c2002c47721ce00fc8ed8517000900fe873847723b6145c02b803f1b15015e23d8da7007f00fc23b91da807f439c1b391b10272069c28b8443272231d423d91f6800b439c0228069057a47048a0913d05aa0b6c8c1829f23ed00068ed8001227a17f400290e71d7a22c44298057012600fcab04057a27a17f401d828d0596470201fc09303d20312002c02f23b6000489e85fd20f622ec40480051ace22c4429836f0522473a000c37100010016284983f23e1000603c800503860002002d0e7035e476c28b803b00ae112c01f88b123ca206423791f7000a022416891c0800b476c28b81af001a23c40f480d3018a41ea000c01721ce06bc8ed8517007601e40e881c1000a112c042803f134a22c4006805d23ca460c40c88f108de00048fb82bd0c7a0b44939814121a2380c0994005a1ce06bc8ed803b18ea47dc23791e500c2001483d8809007a14748f84057a3b6439c28b81af18ea47dc60e803b08de4794030800520f6202401e80d523e214745c54005802e31d48fb846f23ca47048ed8c1d0b8a171c873851700a608541b691cf093a47c402b81e9000a04b445e884480af501c13a851d07a2047201fc45500f211f400b8061035e476c01d8517089622c440c8089057a02148e084eb230604b401f821527e250ec00281e92a7900fe8ed907b01a60622017c05104ce0682011d1db00c200ec8e081b51c8214d440c85fd116244f4452837121cd007e27e97a7271900760c784a9016d005e00e802f003e008c23b88bb002e01a423d80c72eee025403184d108e211dc02b8079003e1b2400480670fd201ac15d8e4d01b6128c01f406780f60e340338cc3075a37c2033c07b12960c9c13080b51bad018e00b82ee805f134400b81e7003a01d400f802300fa202400b802f00ea018c036807d00ae01e404a812f0116050c052807f055e019c04e8221027e0244166809b015a1fc43c8824a815b0e2c1b081db225d026e00b938118720b04070409180ea01b403e8057020d01fe00f80170246004c03f8a170781022e00f8023010608bc0108f5280fb015c03c807b00da050c017847f002e32140948d1104aa0e4c9918ce5104a0c2c0fe889f0012606468d4075802e01a400e406d80c611ec04d4063802e01dc00b872a805f00bc00f8023252200bc1b6801f004649c2017c4d10285008633d8082803f02b400ec077002f007402b8309002d00760628017805e007c01186c909a200840a18633002e1344010814325ca0a9403a93f300da09140ad802f003e007432f82bb0d760c2c0638151004601f4045949500c5022e40485bb0222022c11b84ac80fb046c459402180ea00bc00f8017003a197c1858023117602bc1528021102a22ca010c65f002e0c2c01780e70046007c45d8009081205843e88091057a1b247f591b5238241ac8dc8425006a00844b1853f1132229c30b8615117e24243ac807c815f197c01782e480eb00bc6bc405b871a01ea017c05700f2007c00b801d0cbe0aec35d830b02a211c404f80a700b60b5410d92e515462dc427c802f0186032a02dc05b014e01e400b865f05762bf4185801d2c8e167c00f82bd0046086c061875280b711c4268801f004635c407888c2803f005c10d81610fa2) (q (ReplayFast.packedGroup 6 0xf6433885305ee398418f403780423faa00cc019117500ce0068d0c804301e40418021006600347a94033804e44b2010c0790106142428980210a0a110c013802906de00cc03482bd012e00dc8aa922f245a0514b3a983f250100de03482bd06de01e40418443006e00f421181452cea453a01ec079010612841338977244d00de03c80830bf201a415e8443192e00dc503881f250217a4c1f9086806f012c03c80830886453c1179037040e5bbc055804e806701e40418443004e00a404a8173025e06e40dd826f052a16249408eca806312340024027804e301415e860f1dae0dc4779802900f200c40418923237e45e486b80210c3601143bc40318c1e00a40008027180a029c15e8ed706ce0dc4779847708e200c48ec91ab22fa474486d806f00ca06c41454031801a17e401890cb21ba4354872855110aa0282018c1b10a2e2e4c38e8b8a804f183c76b83671de611dc014807908e2003403183710002009c3a691d921ca46bc2fc81ec804f020c8df917921ae00848db863925f20194aec8100802b2bf45858d1a8023018c006c01100f6013401e8037002a49bc05c94a1002a00dc01e926f04220144098801100020034348817903de06bc18c8fd4801b005401b803d24de02e4a50803d006e005493780b90002004403d8df9057a028c2828027026203a410c80330d1e1a240188fd522624e44006852c8063005400083192282470a013c03d006e005493780b90022016c060816d041605fc6fc81d902f90056013803d1dc60052013c011007a00542828add03ba087a00ac011002a01a415e847b08ee0dbc01b836309fe009c01881b12e5500c68608ec521b5009e000801100f601d4080871d0e9a019a00ac03d03ba00441b783db000201ec01b801500860d8c6fc833d05620af403a871103e60c4419d80270cfe022c0189131050a436a018c04704d1009e000803700e6368c2558046802b00dc1cd401180c2004400c81088023015401e802900020184024805f002a004401880b900e600dc0d3804300a6368c28b85f9089a22c441a95c506c6024a008c02704260042039c0370329018602a81c280bf00dc0148cd5018a015401b802919aa49bc05c805f04c605dc104405f806e00a4937977d19a9015601b817300aa016c02f808d132d017e0b982250079016e01b8cd5044a49ba02ac2c5007900de1b8803706da00a46f582151bf500de014803680a707740d0403786da00da023c5f92722003409c85351fd100de01b8001007a014c1b381eb017601ec02390d908a647348d481b100ce17cc09c871d0b1e01d48e185152b4a472a023c037007a014c0f5800101760c4c02a936b008e268402d4055807a014c0f58001006e02ec02a821500b706c4541405580f60d9c405869d042a2a32023c07b14724dac03389a10e9a465a01bc001007a014c42181e50c0a3bcc15e97ed0ca20ac403d8367008e01549b589d12d2a00dc4c583e307de2f1202ac80b0d3a0bc41024047a1b245ec7f691a900be02cc4078ab0807b00f40238cd5132e181c129404786de00f402381c300520154215847b007a011c7438001118655943a6806080ab00f402380290002070c4618055000e11ecab2874d0602018202ac03d008e070c23d803d00b640cc01488c30002559402a874d0e2e03aa02dc03d008e00a479d800106c6024409c81c3118611ecab2805501c64e0428a89c480ab00f402381c3014e00f4023802911860004ab2874d06c6070c02d81992586253c157805480b700f4023802911860004ab2874d080e4a441b1884f0386015415781ab05f20004ab285f306c63cec4618047059a44ac09c827b0b1e064c0a980731ee9015602d83c0807b015440a803c80ab00f40538c04807b011c01e807b06e2408c0268001063a0db486c404780f6011a01ec07b007a011e0268046807b00f40d8802905d900f602a807b0052000401e80d502f100de5b2868d006d015602a906b036200640bc405580aa0004837804720d617e41b381ed20d1011e0238cd480ab01ec026404780aa000403d8f751186011c819808906de3cec0d8841301a200f60b5868d0079022602a80891ee9011e02a8f75008e022628b8098808f00046fc82bd11863dd403d80891e761074023852b0109022620e81b10d220222048d12b063641a202ac01902f2015423d83a480eb2fc4346807480f701ec00c844080f71c8c03d802900020ba404d8cd5138a3dd404885190131026e1b8802900f60ba4082809b26da0db412c409b805259cc03d800707f61da4a5b871711ca37acb6183be81275a84895407b8e4601ea048c11900e901ee0148007018a59cc2c380130f42335496988bb00f62b0c004408b803209d201fc0070052000401f8df081131a3c01940858032202202dc71700b632dc1808c1900da04dc1278c9280b70c04042805b181502161808aff00da0e342d08dd10011016e180805b00da00a403fc68b000101f673a820c802f005c07f4075802e03f2036c017047101ae00b82d280cf005c0e34063802e058a030c0170779017600b827c80af005c1be4047802e601201fc017300500f600b81c0806f005c5b04035802e357a019c0171801004e0198007006a1e843ce80c5006e335415782df002500de23d86448067005c09680071bda00d401982ab006e177c312873f0aea) (ReplayFast.packedGroup 6 0xaf4a928851102e008401884af094212ac835846f0ede390485490a7307e42aa018c283000a0b9c00d8039057a5494428881700b6196402e8e4108de474200ec039057a5494428881700360a0c002801d08de0b9a00ec283001a00e415e84471c820072010c0050386013c00180050386013c0bc401f85060014173401b850600146c7401986d200140e182b10055002603b800588ee002400281bb02ce06e40b981a7003e0a0c1208095000e00a400d812f064a000405e80190c9205141799192800b11dc006801f00560014aa6803b004200c4282962480630d1c07b906e800b003423d801f002601e41418037000a5d2411996350242008c5a7803c800b002423d804b0e3a57dc238800d00090086009871d0041002623b800880431fbc0224009805201e401b847b003e008404e80a7012a00c4006806100ca321406280088063069c0038a0f109e00a4135842b097a071410e8057008e0f0401883470a0a392c88940318e9a4972010c02900f200dc23d801f002600ac04f800d0066089c428884b115e244c2388021068e14148a080710aa600c4aa69673018a16ec18740318062577cba44031abee0016002803115b1008614190f100421d340d88e572205011e0fe871b05fa0562022c00d040100ce0bc81450362436a018c2ad021e077a010c1b12215007e0068477003e01e40148037059a000423d91d9008a281a00fc021057a01a404a847b059a0afc8c08049003e55e415c86c31e7a084c222401f857a01a40cb82bd00d23cfc2224013805200cc38b800d27bd002604280130031001e0068023002200240038afd003e01640df401f80121c5c0538009001a5ab469297ed023600149db970108c2011ca76801f011e00c4164400980ca12d402f800d00ca004401196ad0012343c0db87e31d2e4f6c48080548013008c02f800d00222bf403381a5298e0022033c05f001a2bf4011801100ca5ab403385a704a2029c49e83ed1142226441e93110052000434597ed02aa07e4115832f05320b94322847506d61522033c1bd021a34aa032c02900650186180800a80bf008c014804d0002015c00681bf00da001c57e805987ee3212026c02b007f3a1c175800d2d5a3492012c1af006d008e02c804d004600fc02c81a700490166006871719d60044006802900fe339201ac3e11f45009601a804c8047008c02f855b2d5a0092026c00d19d100fe0068b7e806b0034764402380b20134011802900c201fc01a4023807e0af40398022807f0af4032804d00b2019c03780351746020401f4067805201640338034807f2c2c01f8c2e80df01640a68061857a019202cc04d00c201bc2b0805880df01bc03080810005018615e8023009a004431e806103ea01ce006842b19d501be008804d00520034000818b0d162c2c0b88cea80cf01fc02640658046083c02f404d801a3392011c0110052000400680230d163392011c023001a33aa011c0230fc6018412e805f009a1c5c0ab8d4e809b1c5c00380230052003402f80651296161c0264065875a33a2030c00d0315017e0068c7c80b711ec327404f836a05d2022d1d9095e41e200bc959002d002e6fc800b00425a6a005c00d14020114005804e808b00340c0804504c6504c1c54045801a2802019c0570001008e011871700660114006855b1a11013e0069285071501160068d0d0046002401480450b56013a022c023001200a4022804f800e01360628084808b0044022863d0046161c2d88aff1f7a1ac417180090052003400c807d19c5008e026800d00460002022c00d190500f6119974900c6080c0e9805506fd00eeaa680c4805705e4001c011001a016412f8003172a3b0c6e84003800e0164002803b00061a2c3478b9515fa2e3c1fb8b7f00562e4c030848d098e0374b12871f051100ae38a87e7033a2b62001c03b00b2031414b80050052097c3ff800315fa2dfc2cf8ad111f6233425c84b7088611fc964811508c211c414e849b0bea037456c968700561c544538b95256e5e8c2658879170a2e0c83387ef05f6096a001c0590006167c01e4003800a00a45af80030b0e55442cb8b5b0e2a2d8c02284db0ff608f40278ef9214a131c227845105263262027c005000600a42218ac1098e15542a38b5c808b00a485c84f11931000e02c87ff16a2265425d825f0fc24f6c043939913da047c47e88fb0f5e1ab4355822d01e603d400188e7119a12e425b85f508fe013c964845508c214ec5ae403b80b20a5c12f87e10b1639dc47c88fb11fe23bc4668825124a016c57e899513321a3c04393990daa049425c85f500761eb435686ab045603cc07a80450ad9016e02c8e7711f6233414b858b1dce1f840e681f700b61a2c3478b9516fe1c5c5c9806108fe017c25940618d1e001496484612bd5017e3438e7711f223bc2c584a12d1215aa02dc059052e162c2b280c5005242f444185b480b300340d940558d6221d449486ed0dae0a6431b805385be009c1724051a7b623ec48e8058808f1184b51403d8fc2097c9ed89ed27ee03549cc88fd11f223eca4f87af0f5a1abc35686ab023e23bc43588cd045603cc07a8003096e12e421b85f5008e013c2b6848b05422324402803d10820d24379404f886e011424582a1117e2014453884109c6112a023c27304ee0c7a022c4e9114e112c27084df272d))) (q (ReplayFast.packedGroup 4 0xe0018005004e2052002c00d0012000c0d382bd000a59dc08d82dd00b6349432c8007033200c45f982e10f8a090c01d80188013000c0028815067900160538003800a11d415e8009003a46d401382d71fd645e401480010bf20dc415880030fe90026002847b005606d400f837117ed0016002801d00560dc4004400580a60a640068063000a080c119974900461ac437688752622209c48f80130e9a1b5a009c00d172608cc09081b5253900169a987170e3a014c0068005004600bc11480170dbe061c2cc855d170a00d47d18e9f170600e4bb74005856a00a4000800d00c657dc38b871d0e8e014c15e93c515b20a3c39b868b00360b9c009809f06d22a6401e827900d6001200dc02706ce00f423e4013937243c40198025005a010c00982e70a2e24ac45489131cae11c400d4007864a001a002c005008100f619286fe8047074c011403b85fa008a01cc2fb004500ce002913a80630a9c011402f8552008a016c0052261009600290c08043001489c401f800a3f5200ec0052259006e002913280334b2c0114009804a435a002c00900520074002801b1fd60064141800d05ce11d402d80c52a9a12d4118802d2ff10076014801f000a11d415e801b00023fbc40f8fbe803700a40008021003600740178283000a0b9c006801d0072) (q (ReplayFast.packedGroup 3 0x1ed40008d3901f6155469840018022000c0068009000a00a40008e870d1601dc4888079068600da004c005007e000a002cdf9001a000c004800508521ed421382350016009c06e9625009a2c34a8a8f930561002e001800906da28e2004c003001a00146fc84290f6a109c11a8a3903ad0016006800308020014003958c800b000c00683db07e60ffc57e8007000a1584006800300220ffc57e83f3170616840284007800600343f78df90e3a0802002c00d002207ec6804003800a000c6dd4005800601dc001800d00c6009c0198079003a1d34002800b002a067a002c00300d21c7438b8061004e003474b85bb0041) (ReplayFast.packedGroup 1 0x3001a00040028e87033e09ac2ad81bd02f61e642aa814a800b00340008007001d00060068003000a3a1c215826b26fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37969 : (runProg 6 (evenMask 217) (s37969,get4 s37969 0) p37969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,Z6810,(R u1 Z3 1)⟩,⟨Z702,Z4204,Z7597,Z702⟩,⟨(R u90 Z1539 90),Z5055,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z5840,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨Z158,Z3575,(R Z6971 u92 92),Z158⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4520 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R Z5196 u86 86),Z1873,Z1873⟩,⟨Z2750,Z6104,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z318 15),Z3762,Z7126,(R u15 Z318 15)⟩,⟨(R Z1070 u86 86),(R Z4759 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2134,(R Z5361 u86 86),Z2134,Z2134⟩,⟨(R u113 Z2955 113),Z6320,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4026,(R (R Z7317 u24 24) u88 88),(R u90 Z504 90)⟩,⟨Z1357,(R Z4939 u86 86),Z1357,Z1357⟩,⟨Z2344,Z5632,Z2344,Z2344⟩,⟨(R Z3200 u58 58),Z6540,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3392,Z6884,(R u65 Z25 65)⟩,⟨Z721,(R (R Z4280 u86 86) u102 102),(R Z7648 u92 92),Z721⟩,⟨Z1629,(R Z5081 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z5964,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z184,Z3618,Z6997,Z184⟩,⟨Z940,(R Z4594 u102 102),Z940,Z940⟩,⟨Z1930,Z5245,Z1930,Z1930⟩,⟨(R (R Z2802 u86 86) u102 102),Z6138,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z375 u40 40),Z3827,(R (R Z7188 u24 24) u88 88),(R Z375 u40 40)⟩,⟨(R Z1100 u24 24),(R Z4791 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u122 Z2170 122),(R Z5395 u86 86),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 (R u90 Z3009 90) 122),(R (R Z6378 u24 24) u88 88),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4058 u86 86),(R Z7432 u92 92),(R u79 Z556 79)⟩,⟨Z1400,Z4960,Z1400,Z1400⟩,⟨(R u48 Z2364 48),Z5690,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u122 Z3222 122),Z6608,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z6911,(R u1 Z42 1)⟩,⟨(R u79 Z749 79),Z4328,Z7703,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5131,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z6006,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),Z3663,(R (R Z7039 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z973,Z4662,Z973,Z973⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5283 u102 102),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u127 Z2849 127),(R Z6186 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,Z7218,(R u65 Z434 65)⟩,⟨Z1235,Z4883,Z1235,Z1235⟩,⟨Z2231,Z5447,Z2231,Z2231⟩,⟨(R u127 Z3062 127),Z6420,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4104,(R (R (R Z7510 u24 24) u88 88) u92 92),(R (R Z614 u92 92) u108 108)⟩,⟨Z1468,Z4999,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5735,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6719 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,Z6938,(R u1 Z92 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4442,Z7791,(R u48 (R u15 Z768 15) 48)⟩,⟨(R u100 Z1796 100),(R Z5163 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2693 100),(R Z6054 u92 92),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z275,Z3703,(R (R Z7089 u24 24) u88 88),Z275⟩,⟨(R Z1019 u88 88),Z4730,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2090,Z5312,Z2090,Z2090⟩,⟨Z2896,(R (R Z6240 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z484 u26 26),Z3982,Z7254,(R Z484 u26 26)⟩,⟨(R u90 Z1320 90),Z4918,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z5508,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u63 Z3140 63),(R Z6472 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4158,(R (R Z7535 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1504,(R Z5027 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R Z5801 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6777,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3328,(R Z6818 u92 92),(R u1 Z7 1)⟩,⟨Z706,(R Z4218 u102 102),Z7606,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5061,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),Z5851,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3585,(R Z6978 u92 92),(R Z165 u36 36)⟩,⟨(R Z885 u26 26),Z4532,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1896,(R Z5201 u86 86),Z1896,Z1896⟩,⟨Z2766,(R (R Z6114 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨(R u79 Z334 79),Z3767,Z7133,(R u79 Z334 79)⟩,⟨Z1075,(R Z4768 u86 86),Z1075,Z1075⟩,⟨(R u44 Z2138 44),(R Z5366 u86 86),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 Z2994 122),Z6338,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u15 Z518 15),Z4038,Z7349,(R u15 Z518 15)⟩,⟨Z1366,(R Z4944 u86 86),Z1366,Z1366⟩,⟨(R u48 Z2349 48),Z5646,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u122 Z3208 122),Z6558,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,Z6893,(R u65 Z29 65)⟩,⟨(R u15 Z728 15),(R Z4288 u86 86),(R Z7665 u92 92),(R u15 Z728 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5087 u86 86),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2624 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z188,Z3633,Z7003,Z188⟩,⟨Z950,(R Z4612 u102 102),Z950,Z950⟩,⟨Z1934,Z5255,Z1934,Z1934⟩,⟨Z2806,Z6154,Z2806,Z2806⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3831,Z7198,(R (R Z379 u24 24) u40 40)⟩,⟨Z1142,(R Z4797 u86 86),Z1142,Z1142⟩,⟨Z2180,(R Z5401 u86 86),Z2180,Z2180⟩,⟨Z3018,(R (R Z6390 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u44 Z574 44),Z4070,(R (R Z7490 u24 24) u88 88),(R u44 Z574 44)⟩,⟨Z1404,Z4980,Z1404,Z1404⟩,⟨Z2368,Z5707,Z2368,Z2368⟩,⟨(R u63 Z3234 63),Z6658,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z6917,(R u65 Z62 65)⟩,⟨(R u79 Z753 79),Z4342,Z7719,(R u79 Z753 79)⟩,⟨(R Z1735 u36 36),(R Z5139 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2678,Z6018,Z2678,Z2678⟩⟩,⟨⟨Z247,Z3670,Z7047,Z247⟩,⟨Z980,Z4676,Z980,Z980⟩,⟨(R u104 Z2006 104),Z5291,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2859,Z6198,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7224,(R u65 Z446 65)⟩,⟨Z1254,Z4892,Z1254,Z1254⟩,⟨(R Z2238 u108 108),Z5462,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3080,Z6436,Z3080,Z3080⟩⟩,⟨⟨Z618,Z4118,(R (R Z7516 u24 24) u88 88),Z618⟩,⟨Z1478,Z5004,Z1478,Z1478⟩,⟨(R u49 Z2513 49),Z5745,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3259 127),Z6729,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,(R (R Z6946 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u79 Z789 79),Z4472,Z7815,(R u79 Z789 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5175,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2707 49),Z6064,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3725,Z7097,(R (R Z296 u86 86) u102 102)⟩,⟨Z1023,(R Z4735 u86 86),Z1023,Z1023⟩,⟨Z2102,(R Z5325 u86 86),Z2102,Z2102⟩,⟨(R Z2907 u88 88),Z6264,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z489,Z3990,Z7287,Z489⟩,⟨(R u122 (R u90 Z1324 90) 122),Z4924,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2303,Z5597,Z2303,Z2303⟩,⟨(R u127 Z3154 127),(R Z6486 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4172,(R (R Z7543 u24 24) u88 88),Z671⟩,⟨Z1514,Z5034,Z1514,Z1514⟩,⟨(R u113 Z2535 113),(R Z5809 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,Z6836,(R u1 Z12 1)⟩,⟨Z712,Z4248,Z7627,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5066,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2577 113),Z5862,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z173,Z3595,Z6983,Z173⟩,⟨(R Z889 u26 26),Z4544,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1913,(R Z5206 u86 86),Z1913,Z1913⟩,⟨Z2773,Z6120,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z343 79),Z3793,Z7159,(R u79 Z343 79)⟩,⟨Z1084,Z4777,Z1084,Z1084⟩,⟨Z2145,(R (R Z5382 u86 86) u102 102),Z2145,Z2145⟩,⟨(R u122 (R u90 Z3001 90) 122),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4046,(R (R Z7400 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1383,(R Z4949 u86 86),Z1383,Z1383⟩,⟨Z2356,Z5656,Z2356,Z2356⟩,⟨Z3212,Z6572,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z6902,(R u65 Z34 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4302 u86 86),(R Z7685 u92 92),(R (R u15 Z741 15) u47 47)⟩,⟨Z1659,Z5101,Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z5984 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3641,Z7010,(R u1 Z211 1)⟩,⟨Z961,Z4624,Z961,Z961⟩,⟨Z1944,Z5261,Z1944,Z1944⟩,⟨(R u63 Z2815 63),Z6164,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3860,(R (R Z7205 u24 24) u88 88),(R u104 Z392 104)⟩,⟨Z1167,Z4827,Z1167,Z1167⟩,⟨Z2189,(R Z5407 u86 86),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z6402 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4080,(R (R Z7499 u24 24) u88 88),(R u44 Z581 44)⟩,⟨Z1414,Z4985,Z1414,Z1414⟩,⟨Z2393,(R Z5720 u102 102),Z2393,Z2393⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6668,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z6929,(R u65 Z66 65)⟩,⟨(R u15 Z760 15),Z4350,Z7733,(R u15 Z760 15)⟩,⟨(R u100 Z1753 100),Z5145,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2683 100),Z6034,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z261,Z3677,Z7069,Z261⟩,⟨Z990,Z4692,Z990,Z990⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5297,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2881 u24 24),Z6210,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R Z7234 u92 92),(R u65 Z452 65)⟩,⟨(R u90 Z1262 90),Z4906,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2245 44),Z5481,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u122 Z3099 122),(R Z6452 u92 92),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4128 u86 86),(R (R Z7522 u24 24) u88 88),(R u15 Z631 15)⟩,⟨Z1494,Z5009,Z1494,Z1494⟩,⟨(R u49 Z2522 49),Z5752,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3264,Z6746,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3538,(R (R Z6950 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z811,Z4492,Z811,Z811⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5181,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2731 113),Z6078,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z3735,Z7103,Z300⟩,⟨Z1037,Z4744,Z1037,Z1037⟩,⟨Z2110,(R (R Z5343 u86 86) u102 102),Z2110,Z2110⟩,⟨(R u49 Z2932 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z496,Z4004,Z7294,Z496⟩,⟨(R u122 (R u90 Z1334 90) 122),Z4929,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2326,Z5605,Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z6498,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z690,Z4184,(R (R Z7555 u24 24) u88 88),Z690⟩,⟨(R Z1525 u26 26),Z5041,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2540 113),(R Z5816 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z6861,(R u65 Z21 65)⟩,⟨Z717,(R Z4266 u86 86),(R Z7640 u92 92),Z717⟩,⟨Z1606,Z5072,Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z5956,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3614,Z6990,(R u100 Z180 100)⟩,⟨Z917,Z4552,Z917,Z917⟩,⟨(R Z1920 u102 102),Z5235,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,Z6130,Z2781,Z2781⟩⟩,⟨⟨Z353,Z3813,Z7170,Z353⟩,⟨Z1094,(R Z4784 u86 86),Z1094,Z1094⟩,⟨Z2154,(R (R Z5387 u86 86) u102 102),Z2154,Z2154⟩,⟨(R u122 Z3005 122),(R (R Z6366 u24 24) u88 88),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u79 Z545 79),Z4051,(R (R Z7409 u24 24) u88 88),(R u79 Z545 79)⟩,⟨(R Z1390 u92 92),Z4954,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2360 48),(R Z5677 u102 102),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3217,Z6588,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,Z6906,(R u1 Z38 1)⟩,⟨(R u79 Z745 79),(R Z4312 u86 86),Z7693,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5125,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,Z5994,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z226 65),Z3647,Z7025,(R u65 Z226 65)⟩,⟨Z967,Z4644,Z967,Z967⟩,⟨(R Z1950 u40 40),(R Z5278 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2840 127),(R (R Z6178 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R (R Z7211 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R Z1177 u88 88),Z4857,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2198 44),(R Z5417 u86 86),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3051 127),Z6412,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z593,Z4092,(R (R (R Z7504 u24 24) u88 88) u92 92),Z593⟩,⟨Z1452,Z4991,Z1452,Z1452⟩,⟨(R (R Z2398 u102 102) u112 112),Z5725,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3251 127),Z6714,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R Z6934 u92 92),(R u65 Z70 65)⟩,⟨(R u15 Z764 15),Z4366,Z7763,(R u15 Z764 15)⟩,⟨(R Z1786 u36 36),(R Z5158 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2689 100),(R (R Z6046 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z267,Z3686,(R (R Z7084 u24 24) u88 88),Z267⟩,⟨Z1006,Z4708,Z1006,Z1006⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5304,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6222,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z472,Z3974,Z7245,Z472⟩,⟨(R u90 Z1268 90),(R Z4912 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2252 44),Z5492,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3127 63),(R Z6460 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4146,(R (R Z7528 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1499,(R Z5022 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R Z5796 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z6752 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z141,Z3553,(R (R Z6956 u24 24) u88 88),Z141⟩,⟨(R u49 (R u1 Z831 1) 49),Z4510,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1860 100),Z5191,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2739 113),Z6090,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3758,(R Z7112 u92 92),(R u15 Z309 15)⟩,⟨Z1063,Z4750,Z1063,Z1063⟩,⟨Z2116,(R Z5352 u86 86),Z2116,Z2116⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6310,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z500,Z4018,(R (R (R Z7308 u24 24) u88 88) u92 92),Z500⟩,⟨Z1344,Z4934,Z1344,Z1344⟩,⟨Z2339,(R Z5623 u102 102),Z2339,Z2339⟩,⟨Z3186,Z6522,Z3186,Z3186⟩⟩,⟨⟨Z694,(R Z4190 u86 86),(R Z7567 u92 92),Z694⟩,⟨(R u90 Z1532 90),Z5046,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),Z5822,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,(R (R Z6803 u24 24) u88 88),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,Z6812,(R u1 Z4 1)⟩,⟨Z703,Z4206,Z7599,Z703⟩,⟨Z1542,Z5056,Z1542,Z1542⟩,⟨(R u113 Z2570 113),Z5841,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z162,Z3578,(R Z6972 u92 92),Z162⟩,⟨Z864,Z4522,Z864,Z864⟩,⟨Z1875,(R Z5197 u86 86),Z1875,Z1875⟩,⟨Z2753,Z6108,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3763,Z7128,(R u15 Z320 15)⟩,⟨(R Z1071 u86 86),Z4761,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2135,(R Z5362 u86 86),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6326,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4028,(R (R Z7318 u24 24) u88 88),(R u90 Z505 90)⟩,⟨Z1361,(R Z4940 u86 86),Z1361,Z1361⟩,⟨Z2345,Z5635,Z2345,Z2345⟩,⟨Z3201,Z6546,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3393,(R (R Z6887 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z722,(R Z4282 u86 86),(R Z7649 u92 92),Z722⟩,⟨(R Z1630 u24 24),(R Z5082 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),Z5968,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3619,Z6998,(R u100 Z185 100)⟩,⟨Z941,(R Z4596 u102 102),Z941,Z941⟩,⟨Z1931,Z5246,Z1931,Z1931⟩,⟨(R (R Z2803 u86 86) u102 102),Z6140,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3828,(R Z7190 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1102 u24 24),(R Z4792 u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2171,(R Z5396 u86 86),Z2171,Z2171⟩,⟨(R u122 (R u90 Z3010 90) 122),(R (R Z6380 u24 24) u88 88),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4060 u86 86),Z7440,(R u79 Z557 79)⟩,⟨Z1401,Z4964,Z1401,Z1401⟩,⟨Z2365,Z5691,Z2365,Z2365⟩,⟨Z3223,Z6616,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z6913,(R u1 Z43 1)⟩,⟨(R u79 Z750 79),(R Z4334 u102 102),Z7706,(R u79 Z750 79)⟩,⟨Z1712,Z5135,Z1712,Z1712⟩,⟨(R Z2670 u36 36),Z6008,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3665,Z7040,(R u65 Z238 65)⟩,⟨Z974,Z4664,Z974,Z974⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5284 u102 102),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z2850 127),(R Z6188 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,Z7219,(R u65 Z437 65)⟩,⟨Z1247,Z4886,Z1247,Z1247⟩,⟨Z2235,Z5453,Z2235,Z2235⟩,⟨(R u127 Z3063 127),Z6426,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4112,(R (R Z7512 u24 24) u88 88),(R (R Z615 u92 92) u108 108)⟩,⟨Z1469,Z5000,Z1469,Z1469⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z5736,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3256 127),Z6721,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,Z6940,(R u1 Z101 1)⟩,⟨(R u79 Z785 79),Z4464,Z7806,(R u79 Z785 79)⟩,⟨(R u100 Z1799 100),(R Z5164 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2695,(R Z6056 u92 92),Z2695,Z2695⟩⟩,⟨⟨Z284,Z3704,(R (R Z7091 u24 24) u88 88),Z284⟩,⟨(R Z1020 u92 92),Z4732,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2093,(R Z5316 u86 86),Z2093,Z2093⟩,⟨(R u104 Z2897 104),Z6244,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z485 u26 26),Z3984,Z7255,(R Z485 u26 26)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z4919,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5587,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3151 127),(R Z6478 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4164,(R (R Z7536 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1508,(R Z5028 u102 102),Z1508,Z1508⟩,⟨(R u113 Z2532 113),(R Z5802 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3335,(R Z6819 u92 92),(R u1 Z8 1)⟩,⟨Z708,Z4232,Z7609,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5062,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2574 113),Z5855,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3589,(R Z6979 u92 92),(R Z166 u36 36)⟩,⟨(R Z886 u26 26),Z4534,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1897,(R Z5202 u86 86),Z1897,Z1897⟩,⟨Z2767,(R (R Z6116 u24 24) u88 88),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z335 79),Z3771,Z7134,(R u79 Z335 79)⟩,⟨Z1081,Z4771,Z1081,Z1081⟩,⟨(R u44 Z2140 44),(R Z5370 u86 86),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6344,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4040,Z7395,(R u15 Z519 15)⟩,⟨Z1367,(R Z4945 u86 86),Z1367,Z1367⟩,⟨(R u48 Z2350 48),Z5650,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u122 Z3209 122),Z6562,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3403,Z6897,(R u65 Z30 65)⟩,⟨(R u15 Z732 15),(R Z4290 u86 86),(R Z7674 u92 92),(R u15 Z732 15)⟩,⟨(R Z1655 u92 92),(R Z5093 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2632 113),Z5978,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3635,Z7005,Z194⟩,⟨Z951,(R Z4616 u102 102),Z951,Z951⟩,⟨Z1941,Z5256,Z1941,Z1941⟩,⟨(R u63 Z2808 63),Z6156,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u104 Z383 104),Z3832,(R (R Z7202 u24 24) u88 88),(R u104 Z383 104)⟩,⟨(R Z1150 u24 24),(R Z4798 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u122 Z2181 122),(R Z5402 u86 86),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3024 63),(R (R Z6392 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u44 Z578 44),Z4072,(R (R Z7491 u24 24) u88 88),(R u44 Z578 44)⟩,⟨Z1411,(R Z4982 u102 102),Z1411,Z1411⟩,⟨Z2380,(R Z5717 u102 102),Z2380,Z2380⟩,⟨(R u63 Z3237 63),Z6660,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R (R Z6918 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z755 79),Z4344,Z7721,(R u79 Z755 79)⟩,⟨(R Z1736 u36 36),Z5140,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2679 100),Z6022,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z249,Z3671,(R (R Z7054 u24 24) u88 88),Z249⟩,⟨Z984,Z4684,Z984,Z984⟩,⟨(R u104 Z2007 104),Z5292,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2860,Z6200,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R Z7227 u92 92),(R u65 Z447 65)⟩,⟨(R Z1256 u26 26),Z4903,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2240 u108 108),(R Z5473 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3081 44),Z6438,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4120,(R (R Z7518 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1482,Z5005,Z1482,Z1482⟩,⟨(R u49 Z2514 49),Z5746,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R (R (R Z6947 u24 24) u88 88) u92 92),(R u65 Z117 65)⟩,⟨(R u79 Z790 79),(R Z4478 u102 102),Z7837,(R u79 Z790 79)⟩,⟨(R u100 Z1847 100),Z5176,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2717 49),Z6066,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3726,Z7098,(R (R Z297 u86 86) u102 102)⟩,⟨Z1025,Z4738,Z1025,Z1025⟩,⟨Z2105,(R Z5326 u86 86),Z2105,Z2105⟩,⟨Z2912,Z6272,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z491 90),Z3998,Z7288,(R u90 Z491 90)⟩,⟨(R u90 Z1331 90),Z4925,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2317 u47 47),(R Z5599 u102 102),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3162 127),(R Z6488 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,Z4178,(R (R Z7544 u24 24) u88 88),Z676⟩,⟨Z1515,Z5036,Z1515,Z1515⟩,⟨(R u113 Z2536 113),(R Z5810 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z6837,(R u1 Z18 1)⟩,⟨Z714,Z4250,Z7628,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5068,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z5868,Z2594,Z2594⟩⟩,⟨⟨Z175,Z3596,Z6984,Z175⟩,⟨(R u90 Z904 90),Z4546,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1917,(R Z5207 u86 86),Z1917,Z1917⟩,⟨Z2774,(R Z6122 u92 92),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z344 79),Z3794,Z7161,(R u79 Z344 79)⟩,⟨Z1085,Z4781,Z1085,Z1085⟩,⟨(R u44 Z2147 44),(R (R Z5383 u86 86) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 Z3002 122),(R (R Z6358 u24 24) u88 88),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 Z539 79),Z4048,(R (R Z7401 u24 24) u88 88),(R u79 Z539 79)⟩,⟨Z1387,(R Z4950 u86 86),Z1387,Z1387⟩,⟨Z2357,Z5661,Z2357,Z2357⟩,⟨(R u122 Z3214 122),Z6578,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩⟩,⟨⟨⟨Z35,Z3418,(R (R Z6903 u24 24) u88 88),Z35⟩,⟨(R u79 Z742 79),(R Z4306 u86 86),Z7688,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5115,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z5986,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3642,Z7012,(R u1 Z213 1)⟩,⟨Z964,Z4628,Z964,Z964⟩,⟨(R Z1946 u40 40),Z5265,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2826 63),Z6172,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 Z394 104),Z3861,(R (R Z7206 u24 24) u88 88),(R u104 Z394 104)⟩,⟨Z1168,Z4836,Z1168,Z1168⟩,⟨(R u44 Z2191 44),(R Z5409 u86 86),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3045 127),(R Z6404 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4085 u102 102),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u44 Z584 44)⟩,⟨(R Z1418 u26 26),Z4988,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5722 u102 102),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),Z6696,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,Z6930,(R u65 Z67 65)⟩,⟨(R u15 Z761 15),Z4358,Z7739,(R u15 Z761 15)⟩,⟨(R Z1763 u102 102),Z5146,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2685 100),Z6036,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z262,Z3680,(R Z7070 u92 92),Z262⟩,⟨(R Z991 u24 24),Z4698,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5300,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6212,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z455,Z3895,(R Z7235 u92 92),Z455⟩,⟨(R u90 Z1264 90),Z4908,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2246 44),Z5488,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u122 Z3108 122),(R Z6454 u92 92),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4130,(R (R Z7523 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1495,Z5010,Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R Z5789 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z6749,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R (R Z6951 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4494,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1854 100),Z5185,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2732 113),Z6080,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3738,Z7104,(R u15 Z302 15)⟩,⟨Z1046,Z4745,Z1046,Z1046⟩,⟨Z2112,(R Z5345 u86 86),Z2112,Z2112⟩,⟨(R Z2935 u58 58),(R (R Z6296 u24 24) u88 88),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u90 Z497 90),Z4006,(R Z7295 u92 92),(R u90 Z497 90)⟩,⟨(R (R u90 Z1335 90) u92 92),Z4930,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2329,Z5606,Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6504,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,Z4186,(R (R Z7561 u24 24) u88 88),Z691⟩,⟨(R u90 Z1527 90),Z5042,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2542 49),Z5817,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3316 u112 112),(R (R Z6798 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z6878,(R u65 Z22 65)⟩,⟨Z718,(R Z4270 u86 86),(R Z7641 u92 92),Z718⟩,⟨Z1618,(R Z5077 u86 86),Z1618,Z1618⟩,⟨(R u49 Z2598 49),Z5958,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z181,Z3615,Z6992,Z181⟩,⟨Z922,(R Z4590 u102 102),Z922,Z922⟩,⟨(R Z1922 u102 102),Z5236,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2790,Z6132,Z2790,Z2790⟩⟩,⟨⟨Z354,Z3817,Z7173,Z354⟩,⟨Z1095,(R Z4786 u86 86),Z1095,Z1095⟩,⟨Z2167,(R (R Z5388 u86 86) u102 102),Z2167,Z2167⟩,⟨(R u122 (R u90 Z3006 90) 122),(R (R Z6368 u24 24) u88 88),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4052,(R Z7411 u92 92),(R u79 Z550 79)⟩,⟨(R Z1392 u92 92),Z4955,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u48 Z2361 48),(R Z5678 u102 102),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3218,Z6590,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,Z6907,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4318,Z7695,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5126,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,Z5996,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z227 65),Z3649,Z7031,(R u65 Z227 65)⟩,⟨Z969,Z4648,Z969,Z969⟩,⟨Z1977,(R Z5279 u102 102),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R (R Z6180 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,(R (R Z7212 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R Z1179 u88 88),(R Z4869 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2215 u47 47),Z5432,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3056 127),Z6414,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z602,Z4096,(R (R (R Z7506 u24 24) u88 88) u92 92),Z602⟩,⟨Z1454,(R Z4993 u102 102),Z1454,Z1454⟩,⟨(R (R Z2400 u102 102) u112 112),Z5730,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),Z6715,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,Z6935,(R u65 Z71 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4422,Z7764,(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1787 u36 36),(R Z5159 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2690 100),(R (R Z6048 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z269,Z3688,(R (R Z7085 u24 24) u88 88),Z269⟩,⟨Z1012,Z4724,Z1012,Z1012⟩,⟨Z2083,Z5306,Z2083,Z2083⟩,⟨Z2886,Z6226,Z2886,Z2886⟩⟩,⟨⟨Z481,Z3976,Z7246,Z481⟩,⟨Z1280,Z4914,Z1280,Z1280⟩,⟨(R u48 (R u44 Z2254 44) 48),Z5493,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u63 Z3128 63),(R Z6462 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4148,(R (R Z7529 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1500,(R Z5023 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2528 113),(R Z5797 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z6753,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z147,Z3555,(R (R Z6957 u24 24) u88 88),Z147⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4517 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5192,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2743 113),Z6094,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3759,(R Z7114 u92 92),(R u15 Z314 15)⟩,⟨Z1064,Z4751,Z1064,Z1064⟩,⟨Z2130,(R (R Z5354 u86 86) u102 102),Z2130,Z2130⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6312,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u90 Z501 90),Z4020,(R (R Z7309 u24 24) u88 88),(R u90 Z501 90)⟩,⟨Z1349,Z4935,Z1349,Z1349⟩,⟨Z2341,(R Z5624 u102 102),Z2341,Z2341⟩,⟨Z3197,Z6534,Z3197,Z3197⟩⟩,⟨⟨Z695,(R Z4191 u86 86),Z7582,Z695⟩,⟨(R u90 Z1533 90),Z5049,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2548 49),Z5826,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R (R Z6804 u24 24) u88 88),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,Z6814,(R u1 Z5 1)⟩,⟨Z704,Z4210,Z7601,Z704⟩,⟨(R u90 Z1545 90),(R Z5057 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2571 113),Z5842,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3581,(R Z6974 u92 92),(R Z163 u36 36)⟩,⟨Z876,Z4524,Z876,Z876⟩,⟨Z1880,(R (R Z5199 u86 86) u102 102),Z1880,Z1880⟩,⟨Z2756,Z6110,Z2756,Z2756⟩⟩,⟨⟨(R u79 Z328 79),Z3764,Z7129,(R u79 Z328 79)⟩,⟨(R Z1072 u86 86),Z4766,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2136,(R (R Z5364 u86 86) u102 102),Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z6328,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z507,Z4030,(R Z7332 u92 92),Z507⟩,⟨Z1362,(R Z4941 u86 86),Z1362,Z1362⟩,⟨Z2347,Z5636,Z2347,Z2347⟩,⟨(R Z3202 u58 58),Z6548,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3395,(R Z6889 u92 92),(R u65 Z27 65)⟩,⟨Z723,(R Z4284 u86 86),(R Z7650 u92 92),Z723⟩,⟨(R Z1631 u24 24),(R Z5085 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),Z5970,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3620,Z6999,(R u100 Z186 100)⟩,⟨Z948,(R Z4600 u102 102),Z948,Z948⟩,⟨Z1932,Z5247,Z1932,Z1932⟩,⟨(R (R Z2804 u86 86) u102 102),Z6146,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3829,Z7191,(R (R Z377 u24 24) u40 40)⟩,⟨Z1129,(R Z4793 u86 86),Z1129,Z1129⟩,⟨(R u122 Z2172 122),(R Z5397 u86 86),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 (R u90 Z3011 90) 122),(R (R Z6386 u24 24) u88 88),(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨Z562,Z4062,Z7442,Z562⟩,⟨Z1402,Z4965,Z1402,Z1402⟩,⟨Z2366,Z5692,Z2366,Z2366⟩,⟨Z3227,Z6622,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z6914,(R u1 Z44 1)⟩,⟨(R u79 Z751 79),Z4338,Z7708,(R u79 Z751 79)⟩,⟨(R Z1733 u36 36),Z5136,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2671 u36 36),Z6014,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3666,(R Z7041 u92 92),(R u65 Z239 65)⟩,⟨Z978,Z4668,Z978,Z978⟩,⟨(R (R Z2002 u40 40) u47 47),Z5285,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z2852 127),Z6194,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z7221,(R u65 Z440 65)⟩,⟨Z1248,Z4888,Z1248,Z1248⟩,⟨(R Z2236 u108 108),(R Z5455 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,Z6428,Z3068,Z3068⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4114,(R (R Z7513 u24 24) u88 88),(R (R Z616 u92 92) u108 108)⟩,⟨Z1470,Z5001,Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z5737,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6723,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,Z6942,(R u1 Z104 1)⟩,⟨(R u79 Z786 79),Z4466,Z7812,(R u79 Z786 79)⟩,⟨(R u100 Z1800 100),Z5172,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2700,Z6058,Z2700,Z2700⟩⟩,⟨⟨(R Z294 u86 86),Z3706,(R (R Z7092 u24 24) u88 88),(R Z294 u86 86)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4733,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2095,(R (R Z5318 u86 86) u102 102),Z2095,Z2095⟩,⟨(R u104 Z2899 104),(R Z6248 u92 92),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z486,(R Z3986 u86 86),Z7268,Z486⟩,⟨(R u90 Z1322 90),Z4920,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2295,(R Z5589 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6480 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4168,(R (R Z7537 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1509,Z5029,Z1509,Z1509⟩,⟨(R u113 Z2533 113),(R Z5805 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6781 u92 92),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R Z6826 u92 92),(R u1 Z9 1)⟩,⟨Z710,Z4234,Z7619,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5064 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z5856,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R Z167 u36 36),Z3591,(R Z6980 u92 92),(R Z167 u36 36)⟩,⟨Z887,Z4536,Z887,Z887⟩,⟨Z1911,(R Z5203 u86 86),Z1911,Z1911⟩,⟨Z2768,Z6117,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z340 79),Z3773,Z7135,(R u79 Z340 79)⟩,⟨Z1082,Z4773,Z1082,Z1082⟩,⟨Z2141,(R Z5371 u86 86),Z2141,Z2141⟩,⟨(R u122 Z2997 122),(R (R Z6350 u24 24) u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4042,(R (R Z7398 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1381,(R Z4946 u86 86),Z1381,Z1381⟩,⟨(R u48 Z2351 48),Z5651,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u122 Z3210 122),Z6564,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z6898,(R u65 Z31 65)⟩,⟨(R u15 Z735 15),(R Z4292 u86 86),(R Z7676 u92 92),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),Z5095,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2633 113),Z5980,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,Z7006,(R u1 Z200 1)⟩,⟨Z952,(R Z4618 u102 102),Z952,Z952⟩,⟨Z1942,Z5257,Z1942,Z1942⟩,⟨(R u63 Z2811 63),Z6158,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u104 Z386 104),Z3837,(R (R (R Z7203 u24 24) u88 88) u92 92),(R u104 Z386 104)⟩,⟨(R Z1153 u24 24),Z4806,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u122 Z2182 122),(R Z5405 u86 86),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3025 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,Z4074,(R (R Z7495 u24 24) u88 88),Z579⟩,⟨Z1412,Z4983,Z1412,Z1412⟩,⟨Z2381,(R Z5718 u102 102),Z2381,Z2381⟩,⟨(R u63 Z3238 63),Z6662,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R Z6920 u92 92),(R u65 Z64 65)⟩,⟨(R u79 Z757 79),Z4346,Z7728,(R u79 Z757 79)⟩,⟨Z1737,Z5141,Z1737,Z1737⟩,⟨(R u100 Z2681 100),Z6024,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z251,Z3672,(R Z7056 u92 92),Z251⟩,⟨Z985,Z4686,Z985,Z985⟩,⟨(R u104 Z2009 104),Z5295,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2870,Z6202,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z449 65),Z3884,(R Z7228 u92 92),(R u65 Z449 65)⟩,⟨(R Z1259 u26 26),Z4904,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2241,(R Z5474 u102 102),Z2241,Z2241⟩,⟨(R u44 Z3091 44),Z6442,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4122,(R (R Z7519 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1490,Z5006,Z1490,Z1490⟩,⟨(R u49 Z2515 49),Z5750,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z6735,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R (R Z6948 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u79 Z792 79),Z4484,Z7849,(R u79 Z792 79)⟩,⟨(R u100 Z1848 100),Z5177,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2719 49),Z6068,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3730,Z7099,(R (R Z298 u86 86) u102 102)⟩,⟨Z1031,Z4740,Z1031,Z1031⟩,⟨Z2107,(R Z5340 u86 86),Z2107,Z2107⟩,⟨(R u49 Z2927 49),Z6280,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z492,Z4000,Z7290,Z492⟩,⟨(R u122 (R u90 Z1332 90) 122),Z4926,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨(R Z2318 u47 47),Z5600,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3163 127),Z6494,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,Z4180,(R (R Z7553 u24 24) u88 88),Z688⟩,⟨Z1516,Z5039,Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R Z5814 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R (R Z6795 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,Z6840,(R u65 Z19 65)⟩,⟨Z715,(R Z4254 u86 86),(R Z7633 u92 92),Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5070,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),Z5872,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3602,Z6986,(R u100 Z176 100)⟩,⟨(R u90 Z905 90),Z4548,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1918 u102 102),Z5215,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2776,(R Z6124 u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z346 79),Z3799,Z7167,(R u79 Z346 79)⟩,⟨Z1086,Z4782,Z1086,Z1086⟩,⟨(R u44 Z2149 44),(R (R Z5384 u86 86) u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u122 Z3003 122),(R (R Z6362 u24 24) u88 88),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u79 Z543 79),Z4049,(R (R Z7407 u24 24) u88 88),(R u79 Z543 79)⟩,⟨(R Z1388 u92 92),(R Z4951 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2358,Z5662,Z2358,Z2358⟩,⟨(R u122 Z3215 122),Z6580,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,Z6904,(R u1 Z36 1)⟩,⟨(R u79 Z743 79),(R Z4308 u86 86),Z7689,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5116,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z5990,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3644,Z7014,(R u65 Z221 65)⟩,⟨Z965,Z4638,Z965,Z965⟩,⟨(R Z1947 u40 40),Z5266,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2834 127),Z6174,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3864,(R (R Z7207 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1174,(R Z4850 u102 102),Z1174,Z1174⟩,⟨(R u44 Z2193 44),(R Z5415 u86 86),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3049 127),Z6408,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4086 u102 102),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u44 Z585 44)⟩,⟨(R Z1420 u26 26),Z4989,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5723 u102 102),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),Z6702,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R (R Z6932 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4362,Z7742,(R u48 (R u15 Z762 15) 48)⟩,⟨Z1765,Z5147,Z1765,Z1765⟩,⟨(R u100 Z2687 100),Z6040,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z263,Z3682,(R (R Z7082 u24 24) u88 88),Z263⟩,⟨Z999,Z4704,Z999,Z999⟩,⟨(R u104 Z2066 104),Z5301,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6218,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z459,(R Z3911 u86 86),(R Z7236 u92 92),Z459⟩,⟨(R u90 Z1265 90),Z4909,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z5489,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z6456 u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4138,(R (R Z7525 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1496,Z5011,Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R Z5794 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R (R Z6750 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,(R (R Z6953 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4502,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5186,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2733 113),Z6086,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3739,(R Z7107 u92 92),(R u15 Z305 15)⟩,⟨Z1048,Z4748,Z1048,Z1048⟩,⟨Z2113,(R Z5350 u86 86),Z2113,Z2113⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6300,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z498,Z4008,Z7305,Z498⟩,⟨Z1341,Z4931,Z1341,Z1341⟩,⟨Z2330,Z5607,Z2330,Z2330⟩,⟨Z3175,Z6512,Z3175,Z3175⟩⟩,⟨⟨Z692,Z4188,(R (R Z7562 u24 24) u88 88),Z692⟩,⟨Z1529,Z5044,Z1529,Z1529⟩,⟨(R u49 Z2544 49),Z5820,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R (R Z6800 u24 24) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,Z6879,(R u65 Z23 65)⟩,⟨Z719,(R Z4272 u86 86),(R Z7644 u92 92),Z719⟩,⟨(R Z1627 u24 24),(R (R Z5079 u86 86) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2608 49),Z5960,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3616,Z6993,(R u100 Z182 100)⟩,⟨Z925,(R Z4592 u102 102),Z925,Z925⟩,⟨Z1923,(R Z5238 u102 102),Z1923,Z1923⟩,⟨(R Z2800 u102 102),Z6134,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z364,Z3823,(R (R Z7174 u24 24) u88 88),Z364⟩,⟨Z1096,(R Z4788 u86 86),Z1096,Z1096⟩,⟨(R u122 Z2168 122),(R (R Z5389 u86 86) u102 102),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 (R u90 Z3007 90) 122),(R (R Z6370 u24 24) u88 88),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4054,(R Z7423 u92 92),(R u79 Z551 79)⟩,⟨Z1393,(R Z4957 u102 102),Z1393,Z1393⟩,⟨(R u48 Z2362 48),(R Z5679 u102 102),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u122 Z3220 122),Z6594,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,Z6908,(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4322,Z7697,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5127,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z5998,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3651,Z7032,(R u65 Z232 65)⟩,⟨Z970,Z4652,Z970,Z970⟩,⟨Z1990,(R Z5280 u102 102),Z1990,Z1990⟩,⟨(R u127 Z2846 127),Z6182,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3874,(R (R Z7213 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R Z1180 u88 88),(R Z4874 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2229,Z5436,Z2229,Z2229⟩,⟨(R u127 Z3057 127),Z6416,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4098,(R (R (R Z7508 u24 24) u88 88) u92 92),(R Z612 u92 92)⟩,⟨Z1464,Z4995,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5731,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),Z6716,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3510,Z6936,Z88⟩,⟨(R u15 Z766 15),Z4426,Z7766,(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),(R Z5160 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2691,Z6050,Z2691,Z2691⟩⟩,⟨⟨Z270,Z3697,(R (R Z7086 u24 24) u88 88),Z270⟩,⟨(R (R Z1017 u88 88) u92 92),Z4726,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2086,Z5310,Z2086,Z2086⟩,⟨(R u104 Z2888 104),Z6228,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z482 u26 26),Z3978,Z7249,(R Z482 u26 26)⟩,⟨Z1287,Z4915,Z1287,Z1287⟩,⟨(R u48 (R u44 Z2255 44) 48),Z5497,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u63 Z3136 63),(R Z6464 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4154 u102 102),(R (R Z7531 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1502,(R Z5024 u102 102),Z1502,Z1502⟩,⟨(R u113 Z2529 113),(R Z5799 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6762,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨Z152,Z3559,Z6960,Z152⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4518 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5193 u86 86),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2744 113),Z6096,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3760,(R Z7116 u92 92),(R u15 Z315 15)⟩,⟨Z1065,(R Z4752 u86 86),Z1065,Z1065⟩,⟨Z2131,(R Z5356 u86 86),Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z6314,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4022,(R (R Z7310 u24 24) u88 88),(R u90 Z502 90)⟩,⟨Z1355,Z4936,Z1355,Z1355⟩,⟨Z2342,Z5625,Z2342,Z2342⟩,⟨(R Z3198 u58 58),Z6536,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z696,Z4194,Z7584,Z696⟩,⟨Z1536,Z5050,Z1536,Z1536⟩,⟨(R u49 Z2551 49),Z5837,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3321,Z6807,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,Z6815,(R u1 Z6 1)⟩,⟨Z705,Z4212,Z7602,Z705⟩,⟨(R Z1550 u86 86),Z5060,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z5850,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R Z164 u36 36),Z3582,(R Z6976 u92 92),(R Z164 u36 36)⟩,⟨Z877,Z4528,Z877,Z877⟩,⟨Z1885,(R Z5200 u86 86),Z1885,Z1885⟩,⟨Z2765,Z6112,Z2765,Z2765⟩⟩,⟨⟨(R u79 Z331 79),Z3765,Z7131,(R u79 Z331 79)⟩,⟨(R Z1074 u86 86),Z4767,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2137 44),(R Z5365 u86 86),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 Z2992 122),Z6336,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z512,Z4032,(R Z7341 u92 92),Z512⟩,⟨Z1364,(R (R Z4943 u86 86) u102 102),Z1364,Z1364⟩,⟨Z2348,Z5637,Z2348,Z2348⟩,⟨(R Z3203 u58 58),Z6556,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3397,Z6891,(R u65 Z28 65)⟩,⟨(R u15 Z726 15),(R Z4286 u86 86),(R Z7663 u92 92),(R u15 Z726 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5086 u86 86),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2623 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3632,Z7001,(R u100 Z187 100)⟩,⟨Z949,(R Z4610 u102 102),Z949,Z949⟩,⟨Z1933,Z5251,Z1933,Z1933⟩,⟨(R (R Z2805 u86 86) u102 102),Z6148,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3830,Z7192,(R (R Z378 u24 24) u40 40)⟩,⟨Z1141,(R Z4796 u86 86),Z1141,Z1141⟩,⟨(R u122 Z2179 122),(R Z5400 u86 86),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z3012 122),(R (R Z6388 u24 24) u88 88),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z565,Z4064,(R (R (R Z7489 u24 24) u88 88) u92 92),Z565⟩,⟨Z1403,Z4979,Z1403,Z1403⟩,⟨Z2367,Z5705,Z2367,Z2367⟩,⟨(R u63 Z3232 63),Z6624,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,Z6915,(R u1 Z45 1)⟩,⟨(R u79 Z752 79),Z4340,Z7710,(R u79 Z752 79)⟩,⟨(R Z1734 u36 36),Z5137,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2672 u36 36),Z6016,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z244,Z3668,Z7044,Z244⟩,⟨Z979,Z4672,Z979,Z979⟩,⟨(R u104 Z2004 104),Z5290,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2855,Z6196,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7223,(R u65 Z441 65)⟩,⟨Z1251,Z4889,Z1251,Z1251⟩,⟨(R Z2237 u108 108),Z5457,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,Z6434,Z3071,Z3071⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4116,(R (R Z7514 u24 24) u88 88),(R (R Z617 u92 92) u108 108)⟩,⟨Z1471,(R Z5003 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2511 49),Z5741,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),Z6728,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,Z6944,(R u65 Z115 65)⟩,⟨(R u79 Z787 79),Z4470,Z7813,(R u79 Z787 79)⟩,⟨Z1817,Z5173,Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6062,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3719,(R (R Z7093 u24 24) u88 88),(R Z295 u102 102)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4734,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2096,(R Z5320 u86 86),Z2096,Z2096⟩,⟨(R u104 Z2902 104),Z6256,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u90 Z488 90),(R Z3988 u86 86),Z7270,(R u90 Z488 90)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R Z4921 u86 86),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2300,Z5591,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z6482 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,Z4170,(R (R Z7542 u24 24) u88 88),Z669⟩,⟨Z1510,Z5030,Z1510,Z1510⟩,⟨(R u113 Z2534 113),(R Z5806 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),Z6791,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3351,(R Z6827 u92 92),(R u1 Z10 1)⟩,⟨Z711,Z4242,Z7620,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5065,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z5860,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨Z172,Z3594,Z6982,Z172⟩,⟨(R Z888 u26 26),Z4542,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1912,(R Z5205 u86 86),Z1912,Z1912⟩,⟨Z2769,Z6118,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z341 79),Z3774,Z7150,(R u79 Z341 79)⟩,⟨Z1083,(R Z4775 u102 102),Z1083,Z1083⟩,⟨Z2143,(R Z5372 u86 86),Z2143,Z2143⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u15 Z525 15),Z4044,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u15 Z525 15)⟩,⟨Z1382,(R Z4947 u86 86),Z1382,Z1382⟩,⟨(R u48 Z2352 48),(R Z5654 u102 102),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,Z6570,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z6899,(R u65 Z32 65)⟩,⟨(R u15 Z738 15),(R Z4294 u86 86),(R Z7683 u92 92),(R u15 Z738 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5100,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2634 113),(R Z5982 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3639,Z7007,(R u1 Z201 1)⟩,⟨Z960,(R Z4620 u102 102),Z960,Z960⟩,⟨Z1943,(R Z5259 u102 102),Z1943,Z1943⟩,⟨(R u63 Z2814 63),Z6162,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z390,Z3854,(R (R Z7204 u24 24) u88 88),Z390⟩,⟨(R Z1154 u24 24),Z4811,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2184 u108 108),(R Z5406 u86 86),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z6396 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4078,(R (R Z7498 u24 24) u88 88),(R u44 Z580 44)⟩,⟨Z1413,Z4984,Z1413,Z1413⟩,⟨Z2384,(R Z5719 u102 102),Z2384,Z2384⟩,⟨(R u63 Z3241 63),Z6666,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,Z6921,(R u65 Z65 65)⟩,⟨(R u15 Z759 15),Z4348,Z7730,(R u15 Z759 15)⟩,⟨(R u100 Z1752 100),Z5143,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2682,Z6030,Z2682,Z2682⟩⟩,⟨⟨Z258,Z3675,(R (R Z7068 u24 24) u88 88),Z258⟩,⟨Z986,Z4688,Z986,Z986⟩,⟨Z2029,Z5296,Z2029,Z2029⟩,⟨(R Z2880 u40 40),Z6204,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R Z7232 u92 92),(R u65 Z450 65)⟩,⟨(R Z1260 u26 26),(R Z4905 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z5479 u102 102),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R Z3093 u58 58),Z6444,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4126 u86 86),(R (R Z7520 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1493,Z5007,Z1493,Z1493⟩,⟨(R u49 Z2518 49),Z5751,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z6737,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R (R Z6949 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R Z810 u112 112),Z4488,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5178,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2727 113),Z6070,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3733,Z7101,(R (R Z299 u86 86) u102 102)⟩,⟨Z1032,(R Z4742 u102 102),Z1032,Z1032⟩,⟨Z2108,(R Z5341 u86 86),Z2108,Z2108⟩,⟨(R u49 Z2929 49),Z6288,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u90 Z495 90),Z4002,(R (R Z7293 u24 24) u88 88),(R u90 Z495 90)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z4928 u102 102),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R Z2319 u47 47),Z5601,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3164 127),Z6496,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,Z4182,(R (R Z7554 u24 24) u88 88),Z689⟩,⟨Z1520,Z5040,Z1520,Z1520⟩,⟨(R u113 Z2538 113),(R Z5815 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z6846,(R u65 Z20 65)⟩,⟨Z716,(R Z4262 u86 86),(R Z7639 u92 92),Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5071,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),Z5954,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3613,Z6988,(R u100 Z177 100)⟩,⟨(R Z913 u86 86),Z4550,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1919 u102 102),Z5220,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2778,Z6128,Z2778,Z2778⟩⟩,⟨⟨Z349,Z3800,Z7168,Z349⟩,⟨Z1093,Z4783,Z1093,Z1093⟩,⟨(R u44 Z2151 44),(R (R Z5385 u86 86) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z6364 u24 24) u88 88),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u79 Z544 79),Z4050,(R (R Z7408 u24 24) u88 88),(R u79 Z544 79)⟩,⟨(R Z1389 u92 92),Z4953,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u48 Z2359 48),(R Z5673 u102 102),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u122 Z3216 122),Z6586,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,(R Z6905 u92 92),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),(R Z4310 u86 86),Z7691,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5118 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z5992,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3645,Z7023,(R u65 Z225 65)⟩,⟨Z966,Z4640,Z966,Z966⟩,⟨(R Z1948 u40 40),Z5267,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2837 127),Z6176,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3866,(R (R Z7209 u24 24) u88 88),Z406⟩,⟨(R Z1176 u88 88),Z4853,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2197 44),(R Z5416 u86 86),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3050 127),Z6410,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z586,(R Z4088 u102 102),(R (R (R Z7503 u24 24) u88 88) u92 92),Z586⟩,⟨Z1447,Z4990,Z1447,Z1447⟩,⟨(R Z2397 u112 112),(R Z5724 u102 102),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3250 127),Z6713,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,Z6933,(R u65 Z69 65)⟩,⟨(R u15 Z763 15),Z4364,Z7757,(R u15 Z763 15)⟩,⟨Z1783,(R Z5157 u102 102),Z1783,Z1783⟩,⟨Z2688,Z6042,Z2688,Z2688⟩⟩,⟨⟨Z264,Z3684,(R (R (R Z7083 u24 24) u88 88) u92 92),Z264⟩,⟨Z1000,Z4706,Z1000,Z1000⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5302,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6220,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z460,Z3915,Z7244,Z460⟩,⟨(R u90 Z1267 90),Z4910,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u48 (R u44 Z2249 44) 48),Z5491,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3124,(R Z6458 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),Z4142,(R (R Z7527 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1497,(R Z5021 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2526 113),(R Z5795 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6751,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨Z139,Z3543,(R (R Z6955 u24 24) u88 88),Z139⟩,⟨(R u49 (R u1 Z830 1) 49),Z4508,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5190,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2738 113),Z6088,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R Z7108 u92 92),(R u15 Z308 15)⟩,⟨Z1049,Z4749,Z1049,Z1049⟩,⟨Z2115,(R Z5351 u86 86),Z2115,Z2115⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6302 u92 92),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4016 u102 102),(R (R Z7307 u24 24) u88 88),(R u90 Z499 90)⟩,⟨Z1343,Z4932,Z1343,Z1343⟩,⟨Z2338,(R Z5618 u102 102),Z2338,Z2338⟩,⟨Z3177,Z6520,Z3177,Z3177⟩⟩,⟨⟨Z693,(R Z4189 u86 86),(R (R Z7564 u24 24) u88 88),Z693⟩,⟨Z1530,Z5045,Z1530,Z1530⟩,⟨(R u49 Z2545 49),Z5821,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,(R (R Z6802 u24 24) u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z6881,(R u65 Z24 65)⟩,⟨Z720,(R (R Z4278 u86 86) u102 102),(R Z7646 u92 92),Z720⟩,⟨(R Z1628 u24 24),(R Z5080 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2609 49),Z5962,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3617,Z6995,(R u100 Z183 100)⟩,⟨Z926,(R Z4593 u102 102),Z926,Z926⟩,⟨Z1929,Z5240,Z1929,Z1929⟩,⟨(R Z2801 u86 86),Z6136,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z374 u24 24),Z3826,Z7186,(R Z374 u24 24)⟩,⟨(R Z1099 u24 24),(R (R Z4790 u86 86) u102 102),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2169,(R Z5394 u86 86),Z2169,Z2169⟩,⟨(R u122 Z3008 122),(R (R Z6372 u24 24) u88 88),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4056,(R Z7431 u92 92),(R u79 Z555 79)⟩,⟨Z1399,Z4959,Z1399,Z1399⟩,⟨(R u48 Z2363 48),Z5688,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u122 Z3221 122),Z6596,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,Z6909,(R u1 Z41 1)⟩,⟨(R u79 Z748 79),Z4326,Z7701,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5129 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),Z6000,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,Z7034,(R u65 Z233 65)⟩,⟨Z972,Z4656,Z972,Z972⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5282 u102 102),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u127 Z2847 127),Z6184,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z429,Z3875,(R Z7215 u92 92),Z429⟩,⟨Z1181,(R Z4875 u102 102),Z1181,Z1181⟩,⟨Z2230,Z5441,Z2230,Z2230⟩,⟨(R u127 Z3061 127),Z6418,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4100,(R (R (R Z7509 u24 24) u88 88) u92 92),(R Z613 u108 108)⟩,⟨Z1465,Z4996,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5732,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,Z6937,(R u1 Z91 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4428,Z7774,(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1789 u36 36),(R Z5162 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2692 100),Z6052,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z272,Z3699,(R (R Z7087 u24 24) u88 88),Z272⟩,⟨(R (R Z1018 u88 88) u92 92),Z4728,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2089,Z5311,Z2089,Z2089⟩,⟨(R u104 Z2891 104),(R (R Z6238 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z483 u26 26),Z3980,Z7253,(R Z483 u26 26)⟩,⟨(R u90 Z1319 90),Z4916,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2258 44),Z5506,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3137 63),(R Z6470 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4156 u102 102),(R (R Z7533 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1503,(R Z5026 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2530 113),(R Z5800 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z153,Z3560,Z6969,Z153⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4519 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5195 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2745 113),Z6102,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3761,Z7122,(R u15 Z317 15)⟩,⟨Z1069,Z4757,Z1069,Z1069⟩,⟨Z2133,(R Z5360 u86 86),Z2133,Z2133⟩,⟨(R u113 Z2953 113),Z6318,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,Z4024,(R (R Z7311 u24 24) u88 88),Z503⟩,⟨Z1356,(R Z4937 u86 86),Z1356,Z1356⟩,⟨Z2343,Z5630,Z2343,Z2343⟩,⟨(R Z3199 u58 58),Z6538,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z697,Z4202,Z7591,Z697⟩,⟨(R u90 Z1538 90),Z5054,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2568 113),Z5838,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3323,Z6809,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37969 ok37969)
