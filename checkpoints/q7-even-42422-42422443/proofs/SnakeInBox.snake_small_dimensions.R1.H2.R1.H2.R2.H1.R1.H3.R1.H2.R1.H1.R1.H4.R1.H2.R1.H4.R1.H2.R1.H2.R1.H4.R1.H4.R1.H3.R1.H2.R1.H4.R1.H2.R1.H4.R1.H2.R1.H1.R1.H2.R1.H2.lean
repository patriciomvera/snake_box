import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s12832 : Store4 := (node (node (node (node (node (lf 57349) (lf 8120639513) (lf 17249009904) (lf 1080962874132398132)) (node (lf 7600842263877932630150) (lf 57729259986953) (lf 3408225) (lf 801722100888010764)) (node (lf 1269903) (lf 8929278100447367282850) (lf 878300895061114926) (lf 11408850980)) (node (lf 11745452199) (lf 9224480056519836713138) (lf 9150404794865009737744) (lf 8560181066288524214332))) (node (node (lf 1409359877) (lf 9224227824150620029098) (lf 3326229) (lf 9150666034429723279432)) (node (lf 1220629) (lf 1974473) (lf 3506545) (lf 828755793682972684)) (node (lf 303139) (lf 15638257863) (lf 107214464319540) (lf 13288128548)) (node (lf 8929043885775664726162) (lf 16712130775) (lf 810731504132325400) (lf 127557442535506))) (node (node (lf 13355835527) (lf 12685099188) (lf 3309863) (lf 1826852)) (node (lf 10268893319) (lf 135804116066455) (lf 3359103) (lf 15570108428)) (node (lf 12282290311) (lf 15638241481) (lf 1117002671837872200) (lf 115459861659686)) (node (lf 64325255864357) (lf 1121531563521933496) (lf 95665833492508) (lf 64325255864357))) (node (node (lf 7379382255801213173892) (lf 1630403) (lf 3547567) (lf 97865662087176)) (node (lf 828750302635278484) (lf 843877) (lf 900827138058944536) (lf 801722104780570644)) (node (lf 1053944579064422562) (lf 16040943791) (lf 131954482479200) (lf 134152364916786)) (node (lf 11437512781245968695318) (lf 2105583) (lf 8322285596) (lf 11437512781245968695318)))) (node (node (node (lf 1138821) (lf 16711622839) (lf 3293443) (lf 9150485880549023481910)) (node (lf 1224996691971768328) (lf 15638012103) (lf 3514795) (lf 91262015537164)) (node (lf 2214830105) (lf 7047258149) (lf 95668451147822) (lf 11945787428)) (node (lf 8781505959233624260750) (lf 13724918087124272316468) (lf 9150512881256066826256) (lf 1098981670956924988))) (node (node (lf 2483134469) (lf 499771) (lf 3391773) (lf 113258019946574)) (node (lf 99516071190675) (lf 50033618214931) (lf 3309941) (lf 1098971775351734284)) (node (lf 1368227) (lf 9076870068535266164902) (lf 1080971125167358006) (lf 884772)) (node (lf 31339638579237) (lf 16577650871) (lf 819738703387082776) (lf 31339638579237))) (node (node (lf 40133315338247) (lf 1564855) (lf 3162419) (lf 666607512983797768)) (node (lf 12282159239) (lf 9076798001593970114710) (lf 13087244323) (lf 134148204101644)) (node (lf 1908903) (lf 7315742795) (lf 113262784675918) (lf 134151559610406)) (node (lf 64324987297813) (lf 16846315707) (lf 98964368424988) (lf 64324987297813))) (node (node (lf 1946296333) (lf 1459221259480481796) (lf 3293509) (lf 103363220307976)) (node (lf 6107144219) (lf 1892581) (lf 107212585271320) (lf 9002857866071852417044)) (node (lf 7315218469) (lf 1657386792662171752) (lf 136352529088632) (lf 12348588088)) (node (lf 9076653869361651925158) (lf 9445859000902036996286) (lf 9150404811357684154414) (lf 9076653869361651925158)))) (node (node (node (lf 1204359) (lf 136901614280857) (lf 3293449) (lf 100063880413238)) (node (lf 3422724115) (lf 12175328513094792527882) (lf 3178857) (lf 4563697676)) (node (lf 2214797329) (lf 7852564549) (lf 107214061666350) (lf 1098979471933243428)) (node (lf 1974417) (lf 16712114357) (lf 819738698689249304) (lf 15570108484))) (node (node (lf 4630814725) (lf 8389107765) (lf 3490079) (lf 131948912312410)) (node (lf 12147957909) (lf 2007189) (lf 3449251) (lf 101162317971468)) (node (lf 6778429477) (lf 66528037642313) (lf 102265520914490) (lf 765703203366191142)) (node (lf 33538661834773) (lf 13872528070710259515496) (lf 9150512885654113337368) (lf 33538661834773))) (node (node (lf 9740205143286557491204) (lf 1441222253529727008) (lf 3359035) (lf 74774038544392)) (node (lf 10330428900450345598996) (lf 778327) (lf 878301992559493136) (lf 846758097832935444)) (node (lf 1908873) (lf 7584211051) (lf 117660831187030) (lf 11409391658)) (node (lf 103916265447573) (lf 14020102025499227553852) (lf 927851479636181020) (lf 103916265447573))) (node (node (lf 3154239495) (lf 98531217821732469624815622) (lf 3293515) (lf 108860778528776)) (node (lf 221207) (lf 1876131) (lf 113262784528412) (lf 127553281785876)) (node (lf 7315365925) (lf 1974511) (lf 8855121781696298680336) (lf 127555697705016)) (node (lf 3825655861) (lf 1056893) (lf 95665833902126) (lf 3825655861)))) (node (node (node (lf 1597579) (lf 103916399648939) (lf 3457297) (lf 109957605965896)) (node (lf 10403094675) (lf 1071978770998018190) (lf 3375473) (lf 134148203511820)) (node (lf 6509830161) (lf 16376463589) (lf 963877534721294388) (lf 557092)) (node (lf 92487031301390908245950482) (lf 8121147447) (lf 6715398552731947221016) (lf 134148204101700))) (node (node (lf 4765048839) (lf 8389107765) (lf 3309861) (lf 1117024657305698416)) (node (lf 5838675991) (lf 12618104422856248672278) (lf 3219847) (lf 1098981670956531724)) (node (lf 10847144912193109418018) (lf 13282196222757368004680) (lf 963880284506996808) (lf 846767996659007526)) (node (lf 33538930286629) (lf 141303956283625) (lf 83571205996568) (lf 33538930286629))) (node (node (lf 13490004101) (lf 565315) (lf 3440961) (lf 9127100424)) (node (lf 88520954912905) (lf 193522637217886) (lf 89619862126608) (lf 747678906567671828)) (node (lf 102816082649227) (lf 7449960527) (lf 13087015002) (lf 11945934898)) (node (lf 1098979476296319124) (lf 1007727) (lf 109959484866588) (lf 1098979476296319124))) (node (node (lf 11745222795) (lf 8486466154191170060422) (lf 3162451) (lf 9127690248)) (node (lf 1319067) (lf 1892515) (lf 13087014940) (lf 11140382756)) (node (lf 1351139265865924620) (lf 7852679219) (lf 79171279880208) (lf 12617023548)) (node (lf 66524279136281) (lf 8657969249) (lf 8855337974269622157364) (lf 66524279136281))))) (node (node (node (node (lf 155655) (lf 12416639157) (lf 3162371) (lf 1116991671688233012)) (node (lf 1224988445433233416) (lf 57729259970569) (lf 3440993) (lf 828743699054886924)) (node (lf 1564827) (lf 7315726437) (lf 878301994572759086) (lf 1044928579017981988)) (node (lf 11745452175) (lf 2007157) (lf 900799096754339856) (lf 127555966140476))) (node (node (lf 2483101701) (lf 9224227824150620029082) (lf 3375385) (lf 1117002667073142856)) (node (lf 29139004497941) (lf 1646737) (lf 3539313) (lf 846770192460890124)) (node (lf 319523) (lf 16040911047) (lf 900827140072210486) (lf 606244)) (node (lf 8929061900174174208146) (lf 16712130743) (lf 7379517368183718068248) (lf 15570141288))) (node (node (lf 13355901063) (lf 1548474) (lf 3326247) (lf 778308)) (node (lf 12282175639) (lf 1108007568553951430) (lf 3383707) (lf 884748)) (node (lf 127005875364007) (lf 16712081641) (lf 109964250021960) (lf 945847188461338662)) (node (lf 64325255864341) (lf 1153058410315186360) (lf 98962489376796) (lf 64325255864341))) (node (node (lf 5033271307) (lf 1728707) (lf 3178821) (lf 101164197019656)) (node (lf 828746454143238280) (lf 942181) (lf 927848735823216664) (lf 101165002326036)) (node (lf 1053937981793255562) (lf 16040911023) (lf 136352529055840) (lf 1098976173398786098)) (node (lf 101717107957927) (lf 2056439) (lf 131949717749788) (lf 101717107957927)))) (node (node (node (lf 1204357) (lf 136901614297241) (lf 3318163) (lf 900819989354315830)) (node (lf 1187977) (lf 13490512009) (lf 3539297) (lf 93461307228172)) (node (lf 2214830097) (lf 7852630117) (lf 107214061436974) (lf 1098976173398310948)) (node (lf 1433745) (lf 13724936103172250566708) (lf 1116971880478933008) (lf 13288128580))) (node (node (lf 4630618117) (lf 4094124061) (lf 3490077) (lf 9150666037728258162766)) (node (lf 10268876947) (lf 12470512453668770955282) (lf 3342709) (lf 11945787404)) (node (lf 1400995) (lf 1908841) (lf 1116999922186387510) (lf 16375513124)) (node (lf 31339638579221) (lf 2039929) (lf 900803494800850968) (lf 31339638579221))) (node (node (lf 40133315338245) (lf 1564847) (lf 3195187) (lf 74769206706184)) (node (lf 14429905047) (lf 67626072694811) (lf 878285499884830736) (lf 765693303332306964)) (node (lf 15637733513) (lf 16040943787) (lf 1080977173353726030) (lf 828755797172748330)) (node (lf 103916265447603) (lf 16846250171) (lf 900819985864507420) (lf 103916265447603))) (node (node (lf 1171471) (lf 1630279) (lf 3342661) (lf 8560136001704948105224)) (node (lf 10478020867438799962132) (lf 1925349) (lf 107214463729692) (lf 9932668948)) (node (lf 7315365931) (lf 1657395039200723052) (lf 684626310076760080) (lf 1098979471933341752)) (node (lf 9076653869361651925142) (lf 8658067577) (lf 900815589428756526) (lf 9076653869361651925142)))) (node (node (node (lf 1597575) (lf 16711622809) (lf 3326217) (lf 9150666024534118629430)) (node (lf 5570207763) (lf 1695823) (lf 3211625) (lf 294924)) (node (lf 270361) (lf 7852564517) (lf 878301994975412276) (lf 12616957988)) (node (lf 16107552912) (lf 16443547829) (lf 83569326391320) (lf 884804))) (node (node (lf 10000343173) (lf 499741) (lf 3178789) (lf 1117024657037197408)) (node (lf 810731505810817156) (lf 16376283284) (lf 3506553) (lf 103358656905228)) (node (lf 10773348927598900822020) (lf 108807751488355205487820872) (lf 1080966176089964602) (lf 801732000385220646)) (node (lf 29140480991253) (lf 13872528070710259515448) (lf 8855401009271242670104) (lf 29140480991253))) (node (node (lf 10268778631) (lf 175930450870304) (lf 3350935) (lf 666607514057605128)) (node (lf 10330428900450345598984) (lf 778319) (lf 837759150552727568) (lf 9932406804)) (node (lf 127555698213000) (lf 7584211047) (lf 1080981571400237142) (lf 1044928579286925354)) (node (lf 134702859493557) (lf 14020102025498824900668) (lf 109957605818396) (lf 134702859493557))) (node (node (lf 5301985295) (lf 8486466157489772093634) (lf 3359055) (lf 9127411720)) (node (lf 221199) (lf 1925351) (lf 117660831105052) (lf 9932996628)) (node (lf 7315169293) (lf 1974505) (lf 9150269686876188377104) (lf 12348915768)) (node (lf 31339772813337) (lf 8658034801) (lf 819754094670823476) (lf 31339772813337)))) (node (node (node (lf 1597587) (lf 103916399583387) (lf 3490065) (lf 1080973869248675912)) (node (lf 12013707411) (lf 1695945) (lf 3408241) (lf 765703198936973324)) (node (lf 794657) (lf 7047274567) (lf 107214464041012) (lf 127550328700964)) (node (lf 102816619602099) (lf 7986667575) (lf 9150368770466037219352) (lf 115462009143366))) (node (node (lf 9597689991) (lf 68723570810909) (lf 3326245) (lf 1564684)) (node (lf 5838659603) (lf 12618104422856248573974) (lf 3391869) (lf 557068)) (node (lf 10847144907794593103878) (lf 16712016103) (lf 109964249743432) (lf 11140628518)) (node (lf 33538930286613) (lf 141303956283577) (lf 9150666008041444212760) (lf 33538930286613))) (node (node (lf 10268844169) (lf 581699) (lf 3473729) (lf 74774038741000)) (node (lf 101715631349909) (lf 1585337444088922144) (lf 107212048171024) (lf 765693307761541140)) (node (lf 129205167055019) (lf 7449927759) (lf 131954482479194) (lf 108863597101106)) (node (lf 1098981675520925844) (lf 14093889000144529899614) (lf 113258019799068) (lf 1098981675520925844))) (node (node (lf 13892706443) (lf 1646665) (lf 3424599) (lf 134149546344456)) (node (lf 1319063) (lf 1990891) (lf 136352529055772) (lf 91266713174052)) (node (lf 1433647) (lf 7718199347) (lf 6715425569931664982032) (lf 1044938474622844988)) (node (lf 3825639449) (lf 1056881) (lf 900818889842688052) (lf 3825639449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 101717107974297) (lf 3187075) (lf 98964368785460)) (node (lf 1224996691971784716) (lf 1477237857281687620) (lf 3473761) (lf 9932275724)) (node (lf 1237135) (lf 7852597349) (lf 900827139535339566) (lf 1098971775351734308)) (node (lf 16040452267) (lf 68727597867123) (lf 9150485859658302554128) (lf 12617351228))) (node (node (lf 4630585349) (lf 9224227823600260169882) (lf 3424537) (lf 1080977167783559246)) (node (lf 83417800140907063963435012) (lf 131955221397648) (lf 3178869) (lf 11408850956)) (node (lf 352291) (lf 16577781959) (lf 927848737836482614) (lf 14093533220)) (node (lf 8929061901273685835922) (lf 16577880247) (lf 819738701508034584) (lf 16375513196))) (node (node (lf 13356032135) (lf 1548468) (lf 3391789) (lf 1564780)) (node (lf 14429659287) (lf 999917328870719638) (lf 3506559) (lf 16375513100)) (node (lf 1515687) (lf 16712016073) (lf 113262784626766) (lf 127554489745446)) (node (lf 33538661720085) (lf 1153058410180968632) (lf 1080962874132037660) (lf 33538661720085))) (node (node (lf 11476787339) (lf 11953940559313576148996) (lf 3195205) (lf 846751501300236296)) (node (lf 828750302635262088) (lf 942183) (lf 107212585041944) (lf 828743702544842772)) (node (lf 1053944578863022218) (lf 16040714415) (lf 13087244384) (lf 103366441533496)) (node (lf 135801968418983) (lf 2056431) (lf 136347764326428) (lf 135801968418983)))) (node (node (node (lf 1597573) (lf 12416622745) (lf 3350935) (lf 1080963973644025910)) (node (lf 1543675923) (lf 127556839325832) (lf 3162467) (lf 101158828146700)) (node (lf 270365) (lf 7315693637) (lf 1080971124630487086) (lf 12348489764)) (node (lf 1974447) (lf 16712114419) (lf 9150666003643397701648) (lf 606276))) (node (node (lf 2483200005) (lf 499765) (lf 3359007) (lf 1117005965608026190)) (node (lf 99516071190661) (lf 2007251) (lf 3408249) (lf 1098976173398310924)) (node (lf 1466531) (lf 66527500755017) (lf 107214598537270) (lf 127550597431332)) (node (lf 64325255864371) (lf 66528306077753) (lf 9150485864056349065240) (lf 64325255864371))) (node (node (lf 40133852274697) (lf 175925887434784) (lf 3359031) (lf 765686706262343688)) (node (lf 1253401) (lf 794719) (lf 878297594512916496) (lf 801722100888141844)) (node (lf 1515657) (lf 16846250155) (lf 113262784905294) (lf 846770195682263082)) (node (lf 103915996995733) (lf 114852675792889672658419772) (lf 1116992771199516700) (lf 103915996995733))) (node (node (lf 3154255887) (lf 47834058006599) (lf 3162439) (lf 9127362568)) (node (lf 10478020867438799962124) (lf 1990885) (lf 107214597963804) (lf 1098959680724041748)) (node (lf 7315218445) (lf 1657395039200723048) (lf 6715299469142098378768) (lf 108863999754296)) (node (lf 9076653869361651826838) (lf 8658067569) (lf 927837187193028654) (lf 9076653869361651826838)))) (node (node (node (lf 1204363) (lf 1116994424628740248) (lf 3375377) (lf 1116992771468492854)) (node (lf 5570453523) (lf 12322848423038629232654) (lf 3309929) (lf 127550328438796)) (node (lf 6509830169) (lf 6778560549) (lf 900827139937992756) (lf 103361341259812)) (node (lf 1466419) (lf 1117027414004498612) (lf 1116976278524887064) (lf 16375513156))) (node (node (lf 2617319431) (lf 1024061) (lf 3195173) (lf 131949717749856)) (node (lf 1237015) (lf 65426781003847) (lf 3539321) (lf 12616957964)) (node (lf 1368103) (lf 13282196226605860044900) (lf 1080971125435793466) (lf 7305757421183091310630)) (node (lf 64324987412517) (lf 136905775554793) (lf 1080947480969609240) (lf 64324987412517))) (node (node (lf 13490004103) (lf 175930450837536) (lf 3375425) (lf 81372987424776)) (node (lf 84122774184073) (lf 1827031) (lf 900827137522073616) (lf 81371108507668)) (node (lf 1400875) (lf 7584211023) (lf 117660831416406) (lf 1098971775352274986)) (node (lf 134702859460757) (lf 1056879) (lf 1080973869248479260) (lf 134702859460757))) (node (node (lf 9731956875) (lf 7896134315035445444742) (lf 3457359) (lf 115457848393736)) (node (lf 188431) (lf 1990887) (lf 13086965788) (lf 134150351650836)) (node (lf 7315365901) (lf 2105585) (lf 684626316519211024) (lf 134152767569976)) (node (lf 3825655833) (lf 8658034785) (lf 8855256909476329340980) (lf 3825655833)))) (node (node (node (lf 7158066364012550996100) (lf 138001394393259) (lf 3277077) (lf 1117002666804510792)) (node (lf 14161436819) (lf 1974479) (lf 3457393) (lf 11140382732)) (node (lf 10805780625) (lf 7047274535) (lf 107214464090164) (lf 7248314404)) (node (lf 100617462112403) (lf 16712130803) (lf 810731502253277208) (lf 127556637229126))) (node (node (lf 10134560903) (lf 8389107741) (lf 3162407) (lf 1826828)) (node (lf 5838921751) (lf 135804116164807) (lf 3416479) (lf 7248314380)) (node (lf 10847144912192639614982) (lf 15638257865) (lf 109964249792584) (lf 91266713419814)) (node (lf 64325524332597) (lf 136905641238713) (lf 1116976278794076184) (lf 64325524332597))) (node (node (lf 13490069641) (lf 614467) (lf 3506497) (lf 91268592222216)) (node (lf 101715094446217) (lf 1585337444088922144) (lf 107212048400400) (lf 6789203541226405904404)) (node (lf 129204361715851) (lf 7449731119) (lf 13087244378) (lf 127555295051826)) (node (lf 1499191) (lf 2105595) (lf 131948912312348) (lf 1499191))) (node (node (lf 11745222791) (lf 57729259987013) (lf 3318163) (lf 81366276538380)) (node (lf 1319055) (lf 1925315) (lf 10939760668) (lf 828755793682972708)) (node (lf 1360147563759878158) (lf 16443662515) (lf 810727104206766096) (lf 103361341325372)) (node (lf 8120639541) (lf 1056865) (lf 927840485727911988) (lf 8120639541))))) (node (node (node (node (lf 1106053) (lf 12416639129) (lf 3219847) (lf 900819987475267638)) (node (lf 1224996691971784712) (lf 1477237857281687560) (lf 3490145) (lf 81371108376588)) (node (lf 8191210140627507527822) (lf 7047258181) (lf 927848737299611694) (lf 828760191729549348)) (node (lf 131403384971431) (lf 68727597867061) (lf 900799098633388048) (lf 134153036005436))) (node (node (lf 1409392645) (lf 1548349) (lf 3490073) (lf 1117005965339394126)) (node (lf 10182836929063844724740) (lf 63228026216531) (lf 3277173) (lf 1044928579017981964)) (node (lf 417827) (lf 15503777959) (lf 107214598307894) (lf 15570108452)) (node (lf 1482805) (lf 16577781943) (lf 8855256894083166552088) (lf 1099005860212736104))) (node (node (lf 1122313) (lf 1564859) (lf 3359023) (lf 1826924)) (node (lf 12282159251) (lf 1108007568553951382) (lf 109964249595939) (lf 127550597431308)) (node (lf 1368201) (lf 9150666052579048063176) (lf 113260637192270) (lf 11140956198)) (node (lf 64325524299813) (lf 8389615707) (lf 1116991671687872540) (lf 64325524299813))) (node (node (lf 11476885643) (lf 11953940559313576148996) (lf 3260741) (lf 7305757404690416893960)) (node (lf 3959660571) (lf 106994141370981130044981282) (lf 1080971123154092056) (lf 103364025614356)) (node (lf 2885984269) (lf 1974385) (lf 131954482577520) (lf 846777892263657528)) (node (lf 7010591510958326464662) (lf 2023663) (lf 6715425586424339398702) (lf 7010591510958326464662)))) (node (node (node (lf 1138823) (lf 16711622837) (lf 3211529) (lf 1116992771199860790)) (node (lf 1812111379) (lf 50033081278475) (lf 3309923) (lf 103358119837708)) (node (lf 6509830173) (lf 7315693605) (lf 95668451377198) (lf 101162317971492)) (node (lf 16174669969) (lf 16712114405) (lf 1116971880747565072) (lf 14093533252))) (node (node (lf 4630683653) (lf 4094074909) (lf 3440927) (lf 117656066457686)) (node (lf 10268876933) (lf 1728661) (lf 3424633) (lf 12348489740)) (node (lf 3557072901) (lf 66528037642341) (lf 927843788759089210) (lf 134148204101668)) (node (lf 33538661834789) (lf 70926621024313) (lf 927825092565123096) (lf 33538661834789))) (node (node (lf 9740205138888510980100) (lf 175930450870328) (lf 3424567) (lf 9126903816)) (node (lf 31337759285257) (lf 778331) (lf 878300893047848976) (lf 828743699055018004)) (node (lf 1908921) (lf 8389533805) (lf 117660831137878) (lf 11409063978)) (node (lf 134702859460787) (lf 14020102025499227619388) (lf 900822184887795740) (lf 134702859460787))) (node (node (lf 5301739535) (lf 98531217785703672605851654) (lf 3424585) (lf 74774039003144)) (node (lf 270351) (lf 1876163) (lf 109964249595932) (lf 108861583835156)) (node (lf 4093943821) (lf 1657395039200706664) (lf 684626314237509648) (lf 115461069619256)) (node (lf 1515577) (lf 8658067553) (lf 1080959575597514798) (lf 1515577)))) (node (node (node (lf 1335435) (lf 11585104750433446215706) (lf 3408145) (lf 927851480844189768)) (node (lf 10134659219) (lf 12322920488879339913230) (lf 3285391) (lf 7248052236)) (node (lf 270353) (lf 16443580645) (lf 927848737702264884) (lf 1098981670956531748)) (node (lf 92484965266054652776169490) (lf 8121147479) (lf 83571205439512) (lf 127550597431364))) (node (node (lf 4764803079) (lf 8389107741) (lf 3260709) (lf 136347764326496)) (node (lf 3691192343) (lf 12618104422856248672326) (lf 3187075) (lf 103361341259788)) (node (lf 10846928735012479320070) (lf 13282160193960349040712) (lf 927851487487967304) (lf 103365233573926)) (node (lf 64324987412501) (lf 136905775554745) (lf 1116976278525444120) (lf 64324987412501))) (node (node (lf 10268778629) (lf 1597507) (lf 3408193) (lf 765686706262540296)) (node (lf 101715094462613) (lf 1827023) (lf 927848735286345744) (lf 1098959680723779604)) (node (lf 3959808043) (lf 7584210991) (lf 10939531354) (lf 101167015591986)) (node (lf 1098981675520925874) (lf 1007735) (lf 1117002666804314140) (lf 1098981675520925874))) (node (node (lf 13892722831) (lf 8486430125394151096454) (lf 3490127) (lf 127552476479496)) (node (lf 10551960966120767406094) (lf 1892547) (lf 10939531292) (lf 765703198936973348)) (node (lf 1351139265865924644) (lf 7852679251) (lf 900799095143366672) (lf 891816085010546748)) (node (lf 8120639543) (lf 1056889) (lf 900818887963639860) (lf 8120639543)))) (node (node (node (lf 872488965) (lf 7010609527555859234970) (lf 3293461) (lf 109959485063240)) (node (lf 7748434236364146507923) (lf 1695889) (lf 3482023) (lf 91266713174028)) (node (lf 10805772432) (lf 6912794663) (lf 1080971125033140276) (lf 134148203773988)) (node (lf 133602945179827) (lf 16712130791) (lf 8855247886883911794712) (lf 13288439878))) (node (node (lf 13355786375) (lf 12685099188) (lf 3211559) (lf 1564708)) (node (lf 10268893331) (lf 118211661586583) (lf 3539325) (lf 13288128524)) (node (lf 12282355879) (lf 16712016101) (lf 1080973874818842696) (lf 108862791794726)) (node (lf 31339638464533) (lf 1153058410315284664) (lf 900815587817930780) (lf 31339638464533))) (node (node (lf 13490135177) (lf 680003) (lf 3522881) (lf 765686710691774472)) (node (lf 6789122479188201341064) (lf 1585337444088922144) (lf 107212584484888) (lf 97866467393556)) (node (lf 837765199679471754) (lf 16175194319) (lf 131952334995552) (lf 11946262578)) (node (lf 31339772796967) (lf 2105591) (lf 136347495694364) (lf 31339772796967))) (node (node (lf 13892968591) (lf 40136939708425) (lf 3375457) (lf 765693303332175884)) (node (lf 1269911) (lf 1990851) (lf 13087244316) (lf 846770192460890148)) (node (lf 1360147563759845390) (lf 16309182643) (lf 810727106085814288) (lf 108864268189756)) (node (lf 66524279119897) (lf 17249018097) (lf 98964368736308) (lf 66524279119897))))))
set_option maxRecDepth 524288 in
private def p12832 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xeca171c0fb08650b86414843302660b8c1708199087e04e2414c7ad01f620a2415c4b105aa11523f0c10d0fc112d622f84b4881b1034235482982720b940cc428985120d1a413c4690f6516660fb82010b3120961b98346904700d40284821875a0e2240fc00b00220dfa19bc31b066d1ff60e08132813302e43fe809901a1205601888150265207601b805090370eb42e34819805a033c402481785f60e5210ac0cd04291f8e3f18334902b10d420387c08c0700c430181329027008c0da82908fcb0c243f2829087bf0f7c02842d385a601cc07b456d83ee15b2259c091036612ca408c1a70fa61eca01fc03f04f10dfe0458060813b02741bf81a48967029c2598290842b0eac10a413d85020c6c01b813c8f8309f418d87c0900300c4400480f864209e2406c389081210da405c3fb0987045c2614809872e0ec2403c02306260704402c05107be04ca401c3fd0fcd200618a82668593032c16447ff822a034a3fec39707651fee089823107e207ec12847d987e20f1c3ec47f3869e1fca1cdc13f031102f605e839a892f046c24b40af83e21602055c0ab015e00723e7c7cf010d1fe601a81228fef0d340b247f58146042407547f3878e0f423f8c03300c111ce239848488fb0fbc23e439b873607823f7c01101650dbe1a7836e8fdb101c232403b806600ec00e42d985b20b7a3f5c2330fc110a6192827881db10a407647e184a603b4215845c8c071f4413345c78c06046c30187e10b8d1f9e08c82de8f330fe408c824b010b0d5c036847f090a111c20c84750f321f9c04247e986ba05f23f3c16d06d51f9619c87e3880e10d2258c23709611f8611987c2850f120c22882868fbf01b404247dd846e1a923edc3f10fb3094c1e887d7889a115a10bc157042d1f5611387ca891312241b547d382661f4621d846a8f9f1eac16f47b984a2109c06947b580e60a5a352c10d0f85120608780690496120424280f308320212262c06f052e0a041b644c384a6127404244c1891a0daa25ec6a502e61d4225dc0c303d912e60b18224896f127412944b187e2094a24ac32704f11206087849486df0fb4240824a86d30dbc1ea8368893f04342534481890212142268475093d129e1fd8252893f0f441ec836a893b106c22e449787fa094a24ac24b0f7203b2249c47506d9123e1aa826d052d123622f84a2884f109c22e448985be121c250417f86ba05fa23ec2df07a20b662268480807700ec01e8106800b001416c447b81ee0f6a23cc06f010d11de04e837f03451186140849484d30964134426584b2099212dc25b09250a4609084b8832f049c0cb4271822e192209ec25b04e1048e091813c8273048c09c413b824604ea09bc123026d097612e829082670484099426f84b609ba22fc46108bd03de24480f6885712242154453891211da20dc4890835109e24484268877114c21d441388a6104a002c47d000911d624f849c88e7127c23a446f896211ea228c4b108dd113625e84ba888b12f422242e789860b9a16ac4c305a910c62618472885f130c228442d89861132204c497094d0b6e25b82da857712dc15d4403896e11e21edc4c507b50b9e26083da85b7123417342d9891e0b9a07bc43101ed0b5e21780f685ab10b407b40058812001215dc40300090ade16882b685730b4415c42ab85a20aea14ac2d305290a5e169829684bf097c15542cd859a0b6214cc11b05b5092e08c82dc84930ff43da418984960622123c2d70531057e095815e82c704ac0b14161825605820f4c24903d107b612481ec844b091c1124221848e088210fc247043d05960958164834304b40d0427984c209e2164c2d505910b1e16a82c683cf09240f341eb849207aa0d2c12d0349068e09681a284ef098413b427384c209ca13ac26104e90b0e16a82c2858b0b5416247b184921ec23e6c3170729109625884248f7700bc133409381261eea227c4b1089d12a61338469095101f603e80790039099e12c826685b70b341fe82da8f97046c3e147c9823a037a16fc2cd05bd1f1e12480c303cd1f1624184af896212ba3ddc259005e029c3dd82668f870b341fe82db0f6e094a111c247044506660938198892b0c6c01b833900a21254208c47d08211f06183833886c70d8c1b083008f3b1e743c882810f151e76141827f0f39177e2c580690bbd1efe1f183dd07851ef60158269861a09a2234c47d08d1107e23e841e8f7711ac210c45308411e661ab806d02f9112611a825286170fc412842dd859a0fe416e40fb896e1122072c0e506260c3c3cc40e58e3a0c2c38f40e381c603ec07243c5878a1192132c02504c9111e26184468f731204214c4bd08511ede22e84878912121a3dac11b04a912e61848132881f013c1efc435078b12e420743c1878a0f7c1e047b384b209a23d8c3a9019607aa3d7c0d901aa041a259c437083b125c20e446d876a0ee41f44099884e122425940978132025c083443d8f5e10f2221c2d706ca0a62102c0c3040a037a206c40d08851016202846c8f5f12dc2484493863609ba203c407092510fe21f84b9089511c625c843e8817102c23847ad896e10f23d5c4850833127c20c46538192031c00e40c1818202fc00e464980da021a010c27d050619c200fc0210c92007c011867c8c93008432980290c9100860108027005a192a3d4c11b04a1) (ReplayFast.packedGroup 6 0xd94130807f048d0d7e130835f048d1dae1f28246888701fc22141eb833607aa38fc18d02c503c607881da8ddb1c7c3b581bf0dd90ea619283a9007d11f6087847c83f302dc0fc87fe8e371bd436981b50dbd197e0e081b90f0d169e1758816891f123c0fa85a687c30f9c1f083c28c9b193432f871d06061c6a322c727075a1caa31fc85f0f45169e0f8859e891f17d40fd85a6858f03141d082c688e701bc247847304950a1e14382dc8c7704643d8434786f206b40cc42f5801e00241bf42ed85ea0bb41a342bf87460afa25bc117046601a425b40ef8c8a18ec0b9863e811321c42dd4083810603bc044422381fe088a3e9c3f101d21f823dbc06f10151ed60af80651101023e04a808e8ea30cec19f830085e30be417883468dff04ac37f43ff86860ffc10483c283d70e8c0f5419d833a079a25fc2e10866000c3d6813683330c740ef833909221eb407d812300060662134c7d304d10b2e1f8834f0596130216cc3ef05b1097e1bb825e871f092c3db8898871b0e3c1c68300864f0f3425f845f04a5084610880e283c3101409e408f86f60662046c08f011a02440f04045808a0c9a3a5c6bb0d7e09f43604327864e09da396c21d0fed0e7e08b844882ff01cc0bf439d88ba121c3f342d3873e0e7418042cb87b20f3215fc20b09750926100824885730d74167845908ba115423782d305ce0b2c15c4279857e010c13c470f84e62214380c32507d11bfe094818884eb010413a46fd822e094a262c11707f6131412946b78186037a351c22d046a17ea347c3550ea512de25b808889830fec260824e8cbf0c5432f419f874a067a345c35d0f6901861d480608caf05cc37e46038d6e195c301465b8e5a196c363465782ea05ac0b8868a8c07180c34781690d45180e0b9865689530c54301438b862200bc254838a897b12f43a8448d891a2262207c309050200dc20746b18e1e1ac40b3874a8caf05b40ba86fe8c97195c32544bd897a1c040b686928caf05b40b986568ea31d4436181670e511d4e253848d891a224a32fc30d060e1cb2326c309061e0c543cb464b8c9a05a4325465b82ce1d4a328c6510cbe196a25ec1690979061e0c38882909b1b4c067870c881f008c20781328e9b1bac06787688b9f0c3c099449f861a0392249c3fb0926127a2cac2330452173a2c8c5910b291ade35b874d02ce1c522c8c2010b21169642688910402169244cc3fb04a9183630681f50b69225e1fc8488912b0c743f2489387f60daa15bc397056d1736130828c8b27046c089810d0b2516562e681f50b292246426860e8c2b16f40fa861490fb09fc35d45e78072048a2c0c1fd03ee179a2bdc1f10bd102be05781fd03ee15ea057c0af0b8d15ce0cd887d044515b62b982010ad915ce2b981f50b010cde13e83368b2307dc2c840298da600a4342488f8eda1dc413e8768911b00c401686ea911707dc2d34889806e00d439f48878f061de41418668910b0c8c139409987ee044c04c43c58b56080430e42ab861a0f12117c4ef045e145207ac39704da03d415548838696058a440c067020d21fe02f87fa90fb03fc0f5487b8506193a43cc26d05be11cc3da47fb816208340714251814608bc075c10904a2116422e8425085603aa16bc1fb0b8d07860f082d6887f08043fd8387087d03ae07580d0884f07ec0898426833f080c09f819e884f028c1178426833f067c0f442c384c609841614877836e1c2241ac21310690f4e10183d290eb08640b047b187ea0b7a1e9c19b0f610b6616c83d2800b0a3c002487384661de2438c20103ea184a437c22d0f5112b6136839705550a5e22684ac81eb03d414b40218f3a0082436c0310f6520b61c983188cef0fc433b40cb905a04ca030c0cb03d90046008806082770c7c09d486b821a08dc185444f8cf21e4c13f879e81e308640ec40eb81e203aa0f0c44f03c121a610c82428f730fdc33b425d839e097233bc1130f71008633b80210cd9219e1f58387076511ee1cc80b708f521961fa8863822a0b7a42dc00910b5218632c871904fe1c823d4c2990f6e1ea242fc3ad0f4920ce09f8832878b009402783c504c92176234884690b7003c0304821860a2082259c02d096520561838814903306fc40c4849805a21223ddc3070f75216608b87de890308f424048578466127a419c0c3106512c608684b08f7b09643de47a987fa1ea2423c307108d07861cc81e085ef0bdc1778346852b010c13a41c580de0a520d8c1b10dbe06bc36941b1838a06c4384485582260342429c10d022e044c2b544c586aa01bc22e845b0836114c23a84c5010d1fae08783fd0fd521461a783ed06d5213e1c883c0909b07dc0fa85b68f7709f43dd484b86fa0e52424c1bf026520e60168838900b00d4402442781a2109c128409b813602ca3f6c7ed04cd0cce1998464908f0a0c132484585ca0e22421c11b07fa09543db82988667101c199426f80720c7c1374841834e091241fc3d505bd08fe10c823e8fd301cc3f4483d8926095241dc3fb049d124e249845a90730724099483783f2029a1e9c3ef07a51f163e282de892b011424a483587fe0f0a419c20703d904ee01c813a8cbf059c32f483184320592417c31d006a04ea12ec2190345018e031834904b91fe618e87f885930ea4164482d88e210d2414c315096b00c4099443f896a)) (q (ReplayFast.packedGroup 6 0xb3c1e380e901ee11ec1ed8527072e1ec2097c06f00da04ba08ac1150fba137c27d81f9084a120c43241f984c2098c0fc82c9040213cc05c82230ffd07e611181f909d9088e0238024822b13a42b4811507ea0b7c245845f0491081e11a87ca83e70ff41f8856483c708dc3e941c580be173203bc077048d0666136868a832b0fec1b6413186aa0d5c097c5490f0e142a05ec3570a9502561e383f1079d023e03487e0809f13e425b84da805f02f438c8729061a098c392809503321c34027800d05621b4c01787b308c611ac07d8421106e023a05ec04f0332003400c82fd097a058c0bd8181025e05cc3b98793017a1d1a097c6af0d761a7405ec1f7040d013e00683ab05fe0bbc0d38394802705cc389400d8332004c3b4870d001a09840f1888f095100be017802d0e310036009819505fe0bbc13081a7009e04bc09881b3036a003415886eb0dc61bbc1ca83bd0de209f43f687c0801b069c012801b001a078405e86f483330534012412785621b9a027c2630e4a0dec009870d034e049c012801b001a013c39581b70da602f606e80b2809f098439087230e320bfc177825705621b4c1ca83bd0e4e0c1c18d87bb08c60b6c1a487288027004c05e81ab0352013c36940bd817a00940cc81c5028e07ca0e2c199017a00941308151038a10cc24888290e421f0439341c584c2098c3d680fb038a023c3cd4199804a077c0a3819902a21d12103c315006212fc25a41f384c61be43a08315011e0b8c25a40bd804a07cc0ef80bc83e7098c3c782610f160094047844b08e2071405e41e5874607a2009c013035a0094130826303e61e2c3c7879102961cec0ef81e5011d07ce00981ad06f2009418881f30712129425580fb0876023c0ef84b50df2052c39341f3804a0984131879b0e4a1e84018814b02661d0421981df0f5a0712009c1ad002600940a3819984c21be439d88150e7d004e1c181ef06560f0418281ad06f206540128013001a04d40ef81990a5609ec3e3837e83cb112c23881c483c7054401241e18eae06d43ba413d8416068205ec1470e75023604580248073033c375402585fe006c13080390042053c0a48861011a077401286710eda1e2c39f8023062a077c3ad8811034100961308039089e02340ee82610072008407a837310c204840a4814f05ee0bfc00d825704c60c3c012802304fe1e343c787690e760d240ef831f0eb206840d385cf08660b6c1bb83910f290096130803900422184187808d03ba05240a782ff003619b4331865d004a077c33081a1034e09a2046c2610072113c0468261007200844308149061e02f4336865d004a07144138440817b09fc05dc1730d750236130803910c21e7c0b986be807300e40d3808d0952023401c80f5017a02ea068c19b03d2079c1f18222817b098439087290d2600dc155806909dd02ee0d384a90cb1023633682610f1600dc131878f0c8600e40d380f501761da4101820f041a053c0a287190a46150427087910e76008c05b839907ee044c207829104aa10cc22c84050f5a100c21284af04b604f44178855076601bc15c808d04bd02ee38c80f5017a07d410085230176150205ec1ef0cda09843c5803701ea138440380e30f2a075443984ee81770e8c1ff85430a7e0d3c3c9403981ea098428a80390f1619b438c8023017604c4068876903f607f423080bd0f210346130878b04c61e3c1648539056a0824103854109c20fdc21f8542817b053c0a482850ed102ee28a82ff003606843ac81b503661e5404cc2b10dd5013e158872a807303d4130804f0e4200e40128515013207ec14281fd029202ec3934099845e078a027c0f50072009428a804f01a202f40d481b5036602643b981b182e61aba0d7c3a307fd034607a80250072013c28a80d1031a064428284d5045a06c422e81af090e0f54166853c8363064426a8117049a07ec14281fd09c205240f288350a8106be036845d08aa106c223817d02ce2162068c0f5004a00e402785150a7e03443c3818b027e14dc11684d5050a1edc1aa81730981034600c82fd02c612f205ec515036209843ad801b001a09bc40e80cd0165013e18a851505fe006c1308523034206bc3ad803703620284137804f103a04440f980b701a21d5c211814f085a099c3ae80bd03c2118a137c41308d620020d8c2610eb600dc18a86df036220640f141af8a2a06bc0d481e38f5214f201cc0f50a2a0bfc00d86590072068433081b503660a3201cc659056e198c18a802501ea145401c8661036a06cc04c403981ea098413182c90a7219cc33a8671098e095c0f1865d007214ec154826708c6101415d828f04dd0ade07a8515037e0704146c655056219ea012c02500621962142c1fb03e207f42708523057e150204cc1ef04c2098c1648209040e14e42a0809909c109961f183dd077d071618f85e681eb0984146827b00320bf425e8163030205ec1a2814f038a1e4c3a3879f01ea1ca20e2c27b04c2071439087190df219641868265081a04ea0e2c17302e21abc35d87cb095207f42b140f58276103440040bb860e1182002c11905be11fc2188483095e11bc228826d01ea12b440482b701760714142835906b60c441538004858b0d5c44b40c5818a098413182c49017098413180b701721fde29387b1859215422e6c3450b990b0e1d082c28f0f) (q (ReplayFast.packedGroup 6 0xce200cc3fb10790036006866505021dea006c27f04fa19aa002c025001a006400283ab04c205440a6804a801b0034245845f009200641fd822d049d0036006801b0092009402383fb011a013a00dc049021e0b72006c04909fe0d3c02d81a7003200141d582ff003600343b9813d0ebd016e02d84e5003221ba02dc04900320fec437822d022604c44058753084e0d3c27f40498092006400283ab05fe006c13182c3012a06840d3820f00b61dbc386876906860c5401881330aa6156c21b8391054e10241c48774812b00141d5800d004a00640a6875680b7006400283ab04c2069c107804b8e1a1da43b688150ee1012600282090092012c273826104c60b242a980b9004a011c00c811301a6109402d84590a6a08a4185856680b7012402584e704c2098c1648553017200940238019000a0eac00687570336147c11686770acd012e0d78004809300140d780250092017c29f4049804a001415f820b04c200640a5888e80330064002826303e602d4024804b046a1f2c2728561058e04c41a7855110a20b4424c849b018a11341eb83d08097006402d84e8809302d40f9804b000a098c04a82c701ea159426e85550ace11cc3cc804881eb08d407a839f08ba116c2438475100615840988850816b064405a856502361f0c11984fe816b08d405a80f58f96136a05ac00504c602d416381f300960e7c22e848708a6200c2a8829d0a9209b4345818d0a1502d600c84e5040e13a204ac019099613a42738117046a0d3c34784e30f0e064a025c04b0546012c00c84e100b7016c012404b812a0094023853d09aa045c1fe82df0096121429b84190f0e09c42824095800a071407a801909ca011c00c84cb02320a6c15084e309ce0fe402540198032009203bc2290f8500660a38151003207bc00282ff003607ec04a81e500ee068a04ac2ff0036069400283ab04c200343ac87090eba20543ad4077800a01be0a8884e809701bc3e7402f8c96194200cc1ef03ea07ec00c8513005e134402585030a4e0ff404a80770fce1eac1384095800a021e1a2884e80971e1c292804b031a14a2025c4d1000a0fec1aa85270fce121423a836d0656213a017c1f50032062c281802f032214a2017c29f0a4a044c29383fb06ba122416e847f0916111c22f87e902d6129a00cc1fb00960064267829f099e062c28b826104c60b2428c84cf0226140428e83fd022a0a8c28a401983de00bc00c855d0ab21f7427a4019800a07ac05a826304c20b2408481130032159403584f8803307cc16680050336079409f81eb01fe122c22f801905fa058c10f8227092d012e002802f03f6044c0f7811d00960254149818d0a3e03dc1fd812f09420db41958135008e021c20c851d090a1f9a09ac13f02a504be243824b0a39012e08e802f03f607bc09780050336079409a81f3030e1f9c23f844702fe012c2884187800a07cc0cd81e5026a142c2b2817f088e11541cf412f800a04bc1fd81af0a3d04be13182610592042428c80b90a3604bc07484ea825f044c16a847f0fce147208ec02f03f607bc08e818f030e04bc22e418f87fa14720c3c6fd046a1482097c487059a147208ec005003209840f5819b01fe04140f2811d030e091a08ec00503d602d413182610592042408985450a9a13c4035c0e9105500be0fd81f503de0014017878700d601bc29280950a2d01ae0fa81fb005e01ac0c584d080d707d40fd802f03de00140358095833604fc0f2406b83ea07ec017818b099d00be0f7811d005e01ac002801905fa0984036806f0a02141c0f5819b03f100be08e806b03de00bc04a835f0322133403984d6812b047403581ef000a006417e8261012a063c26684cf03d6066c09781f981fe091c1f284b8831f0a7c285812f80e61522017c0050032144429084dd00e607ac0cd854d01fe00bc0f24095823a07bc0028019025e025428f850d03d6066c03980ff03ca152c017c02f030f0f940c38224825f00141d1806b04c2133426787cb00e6089c26b876b0ae5025614f80950532121423a8850823b140c036807309a20a7c29240bd874607b204ac095017a141a07bc51f06aa145a06ec22b04a502561aa835d0a1901de291804d09a100be1308076800b001401785210ad2025427481ff07ee094427f4095800a00bc2b482ff05de0e5429081fd004a025411682450ec9031617383c70ab100be11a802e812b098c06e82b2805f00143e585630a3a156409781fd070e025414b8866800b00bc103800480970fbc1ce839e800b001427f40498a9a1e1c2884005805e001411987a8800b00bc2b483f501ee21fc2a180c50aaa083405881f9023a13743f3848b08be07dc29688570ace063c0258049000a011c1af80fd0d6d00162a184dd07ea132412b854d000a157208ec569023a016c10281f70a5907e61fa854303ee14b406181f9031e016c3e441f9865609843ce418f896e137208ac35d10f100be07b80b104c6159427c8025056608f402d802f09f2136c03486b5039e1aaa07bc11501ee13e2097c26104c60e5c1cc87f682130b44167854e81ef04542b2811509ca158c09784db0212142c14f854900e60d7407b4109825e136c1f582370212115c226818f0ac21fcc2ac412f901604bc07b81310ac208dc10087b9009a0a8429e4109840221aa07bc55907d60424405826104c6) (ReplayFast.packedGroup 6 0xd6608c864886af08b43e5428d8e5a0a320b4c67f0d0e05a433e43538c0207ec2da4351864a0644306434d87e20f4216fc80f05bd013e2ea8577009e17421a5c82f0cd90d2608d81130b390d1e0d381c486870d5c3a94123863a048a160c62303ee182a072c2c101c90cf63e5861a86731f2c30f433383e207f4309427184e217d2192c32500250c9e15d8244864b022c192406b8c2e17ac2e9861900d6187a192c7fb04890c8e0e1881a831312540c482ff11090b7e24a8152856b08d411985e480e7086415a887480d701cc03542d38cb60b4c16f865a848304cc2e78240863f05a4354415d846a1f6a070c0690bc902ae33d8661036a196204fc09f01f20382033c067015501fe1f8844880f301e40ae405d80fe017209ac23102690b6e1a8835305b50bbe1aa85ec851b0bbc10b41bd827e064a09dc13f00c10206040813b051a1b4209dc1bd03761b5a040c1bf03720704374401187b21302005c00b002101963c5813b0e75010603280410101097e12f861c862b17dc0fe861c845b08cc1164311846a08cc2f04305860a171c0fb85f286170fd43e283f507610c160f881fd0c1d08ae032822a85ab08cc16a430387e20c9a16ac2350b2d0a56034859084e70dcc0a9407b80f61de20f6c04503d9071e16a81c682bb05740c441ed80c209cc14a832503d90c06417885d08810bfe1b2807f031100e60fc84a9007219b217ec2b703d105fe34c817f0e090bee1a785bc843f0d2c1a6821e85ef0d3c30f42ef830a220a16bc45b08ea0d3c1b442d58cbe1c4c0de872a838f1c343b281c70ee9096e1fb863281831b0416a87a28027096c06081750025090618987a6843b087412042cf84020b5a15dc1db05760762013c029004e1a4a098c3070666099a096c233026101ae086806a80bb0d94096405580b2015402e804b003901ae167806a859708d4165408f8466023a110c1b50e91019e032806704410b9e10081f70b5107d62dc81f50c210b8e1fe8862849f0fdc127422d845a08d42e440c7818e1bea16fc16902e61a9a12ec1cf10950306349825d0d69025e060801d012e038201bc037006a1cd212dc78504b61ca216ac1730e4d0b4e34a816d0e050b4632c82cd82e6193a164c6b1059205b432b42c98d1a05a435041b18ee606c438642c7858e16b40fb85a2858f07d41008608858700540af42c186220c5424f872e857f193c43e86be8577066c121422987920f2c00240df81be08a20b0c34d043a058215cc6c1075a1b120dbc7110e0e06dc36742a98cf21e4c14187a28153083405442778f2a1da43ac879105521cea12bc71b04ae21dc395412f825e09da15bc3a7074a03da15ac2fb03490a9e204882084fb0edc1dd8216820b1c9c38c827d0e4103f632c872705061c6206fc21b020d02a607e81050152037a056c2a70cd1010e02180ac851f17a40fa859a801b0034147877685571b0443d86ba85530eb41828346854f033c3734299846a08cc2ec429784661752147c7810506199a146c1c30e2d0a16068859485030a0434b83030d290a06184830f0d8d09fe1c8824484e307dc2e3426f848a21a40ec426d837e070c39542698122098e0ef82e0811321c4445808884c30c4c41c425f83ee181a10ac377101904a6094821484bb05c412dc16f0d85095e38d81c904ab06cc3b04251836606fc3ab40ad858210a203dc66904fe1dfa03ac07b00ea0a92054c0a9015a016a124c21908ed08be02d81888457019c08341f9909a1962097c1f9025d08a60fc87b4844707e4387422183f21eba01dc1f90075087e0fc846c812f07e404b421783f20fa2083c1f9020d085608e83be84231c240ef86f884170df412e420580461f920ffc023100907e6320863d02e6191a0f9c0231045001e00387ee813700cc02f809a83bb0c540d481dc816700cc05941eb867a03da0eec86d0fa220a20e2c829062a1f4443641af8d92059c3aa41a1816208420cec17d07b2085a0c7c3430781061e0e486dc82ff05b439740ed880e1fe40ee80ec829703a43fa413d869e225a076c339042a0142025c13d0096089c3e580ec8217106422d849681db0124025822709ee01a408587df0aae105c07480ec827b04f426c4095841e025209ec7d5009504d61f6838703fa0f343eb883a826301a4261400384661f2a000c0010006029a018c03107be20a2097c3230e0104b60a48188800b00143a84129800a0e3208ec00505a502ae00280aa822b00141b1403b800a00ea084c0050ca5030600280c0803b001400e40f7800a0c0207ac16902e61a6a069c68902da1bda063c73102ce1a7a04ac39103b1023618487fc80fb0c244244077818e067202dc00502f6012403e404b8256180c11a804b046613f2025c12b0c050126024818d0092062c03b855f0092012c2a3805b09b21edc03484f680b701dc024822700b608a429840778092062c08d87c3011a012404a811b044e016c03b84d2812b046c16e848507f201241c787c303de089c02d809508ea1064094835508f20db4023832b02a50236024818d01a602343e540d38faa016a04ac04b012903161f8839e81730d5424640b5822e226204ac2290a5d0236114853280b704b4095821f044204041f286fe809f045c347404b80fe0d9437f40498a12012c02487c28097046c2844049846a143a012c495075212ea00dc31d0612)))) (q (q (ReplayFast.packedGroup 6 0x4c0d884bd036a09b40df81ab04161c22054c3730782025e13f8012806700cc04b407380e6076a02dc1cf047d012608680dc804b00940a88025048202e40bd805703de01241e2813f018620cc054819b07ce05941cd4049817207bc012818b0276033c007880f04e1009605c813f03de054c0f780b9027e01dc0bd80570092016c0c5802510b5016e00e83c480af034402b86a30f95015e05c813f03de1f2c1138284804b07bc05c813f00ee033c41983e7031604ec02b802500b6068a068c7cb046616fa067c0d1019e06342f540cf819e08bc036812d0ba6034614c87ca819f06442c187cb046a161a063c7cb011d02e6160825f0fba07dc13086a50bad028e08b80c5093a11e2049c24303ad022e1898214801b003411683250b26022c051829f0172024c30281fb0b7102e6006832503220d4a051c00d06ad022e14f800d045a0c942c981910f52022c2ee85e101270d3c049408b864a164c006822d049a117421587a9053e022c0518325032216d431a80f90c61028e3d4832507f6024c1a785b9014603aa045c1b1029e0a8c00681910172085c04582ab02e603f205cc00d064a0d240c8829f108602e2008c1350462004200cc297067900361928593001a006418880c7032218d43ec8630818f0064188800d064a164c3a9834307b2062c0ae85f08127062c063401980060c942c9800d01260a440c582c50b81003600680190127081c04987ca80330d3c00683fd03160c9400c82d50f95006643187cb08fe05ac11984470b820a7c3f485da801b0a8c06982f701a6064414f82a30622062c0458019040607b4068834f06aa17842f8849310ae0cac22e800d08a6090c0cc83d30c5d006606780d303220a7c19280d10032083c0d840d383220a7c0c585ef0c6a177431284b108aa111c3f4816d03c618c200cc34f06aa16e431b811300310346312834f0c5101ce0ec80f1058601ca067c32506a20d3c0fa40c786860672056c44f10c205cc15f4099818e03d40694093832208cc2f1407b86ea100201cc309108a081201bc709035a1caa018c03104f600e40a8812906e60a240a4814f036200dc03d87190e520c3415881f90da606ec04982ad0e4901ee094837302920a240a8803104f6053c0d88039006e02b4444802300f610e42088051019e0264018827b02a2053c0d88373025205241448039006e06e425440ad8cf205c432c407b8372008c41485cf0f2500de33488890f0a1de418687131032049a018c2b1029e04a41b9803902a20a240a48247034e00dc068807b0b2a00c203dc12906e600e4144815100f500de09483730072053c0d8803702a20a24163807b80f621840b8844e807304a41b98317029200dc0a7825d00720bc412082fd015900e6094814f029200e40308037015b06c43ea85a480730a6c195803702520dcc07b827b02a2053c15182270706214c06b80ad04a6069c0ea803881af214c09584a10946121c22f82dd01ad04ae0958355032904ae3e5862704020b3a056c5b50b7616cc1cb830a806319a4056871300621cda094c4bd06760ed41dc814f0256087c09440f7829e06c201bc14f02a20ac40714031806e03dc018877c859f16bc2db835507e60db2138c4430549098611b85d6838709bc0ed418782fe05cc18f40b3801602ca056c0ad0ec904f60c3813d0382070a11ec2fb0b7508ee3af867910261ca20f0c63f0361052e0c481e081f308ec0a540d585f2035206fc0f901bd019e09580668337066c0f341c3835a070c366413d8dea0d6c0d58186821f08f4087834f027a0f6423e4179846601a40bc41fd859e16f40fe85a084b706fc0dc86e684a70b3c2cf81fd0b75050e2c0857b0b8d036e199827081af094c253825a81ab0ba4179814305f901be06b80db020d00f60a6806e8053035401e4027805200b401340e7888e10bc073424785da1f3210ac21504c1068e12382a48013005400481a2817317f405c860085a31c6435d81670e9d090617982eb104905a612081690daa059c36d428f8b761884026858c833b0bbc3a941898382062207ac0f5018d050634186cf02e61b92064c1410191055e2cc828e81cf039c0ab819c852b0d3c148c15d046a09f61ec875282bb0d3c0ae421d843a09f210bc5fb069e17e206cc371042d025e06c8096822b06fc16840f382f6012408a40ed806a0c74076403d807a1fc2047c61f0b06174c1f8812d01e6023a144c31706420a22133c407060d00ae015830d04cd02361d687e301190a3616b80c484ab0a542b6424182d205b40b986ca836f0a4412041b58de61a140b986d2830f06dc0c382550de9061e0da818681df03bc146406781de019a10fc0ef043d04be077812e84fb03bc13e422381de088a01dc0ef0075085e0778216820f03bc08340e981d21faa0fbc1f70b950b460e086f484570b4433c412987860cfc094409781de08ac04b430f878e115c226834f069907fe322870c82030eb437a40f7861e07fa00ec05300ae0072052c0910149005e00b80f681bf040406f4307860e0cda03cc36100f109d610983c083d70d040f5422f87ee0ff430e409d83b203c404e418983520d6a081c49505fe09d40c440c98192079a076c46308d611943d6841301d9037e07f810301bd07a60e681e881ef03dc08a807880330cc400c4009802a00240ac822e86b71ab438581730ec5) (q (ReplayFast.packedGroup 6 0x6c01d80eb000e1e1201dc021001a0ad43344021804200ec113800d003619e4021805300ce028c0204053869e131404e404380e60d3c31640218042110c036403b80da006c113802101d6110c01d807d015e044c1aa80070ea500ee02684c50b610086010803b03de089c00d8043009a1ea42db404380fa044c126845d090e0b8c053403b801a08aa003c34f000e013404e402180da003405481530482003c195801b004206c2007c0a900c2040c16f800f10620322010c26b01120344010804d02220a1c2d2402181a2022414685bc801b004c0278243043609140368183001a164c17a881f044e05440a6801b018e01ec01d810701de070c0218383020a1d2c01080dd02e60b62027c06d003b02a4050400d897a014c0a6806d03060034009804f00da05341228243039e056400e82ad013d013e009814d04dd00a638986b302e61df200dc01b020201c41c18299003200a413e83028037006c0a681510782021200dc01b029e00c4027807105321d9c38a87890efa0704254404f8036021412280710172073419f822700da00c412180e7009e01740ad80d3000a0abc1c0404f82020064047804e817301b40a78031015209bc050401b810a02a40a9820f00da08b40bd824501521e0c33480710e2a1ce400d843d105d028617f80cc810b1874050811900320fe4125808500ae210a05bc0fd0d6502a625e818100d9023e087808e812f076409e800281170a2c194407f83a207a203ec0a9018601f404b80f9096101be3df803104c9000e03f806f0006022a03fc07f0172081c037407f80de01fc2e4822d06dd01fe0378069090203a42ff406f8c0a047408d859d016e045c03783fb051a08d41a7807f06561d4c22b83d9089a0f341c183ad04ea171a08ec1b100de02dc0a2811d00da045c05a848d08ae0d5422285fd05fe05540bc85c2823b01bc1a78604823701bc05b8111052a1812040c2e70c2901ae08d8727078204740d881a7027a0204159824900d50476145811b0da6046c395811b03fe009c13d87290e421c6418d838b069e04c208dc1b1023609ec08a811d075a12a43ca411d822a047208dc1b1022a09ec08d811d89521e4208dc88d022a1f9444a81b705ca051c21b82a70e91043607b81e501b1042e16481bf02d1017602e806c80e301c4080410982f601b2080c2990671001e003823c80eb001c03a40f7800e094a06dc00701b503ae00380f681c3001c075404f800e013a06fc00705d90226003808881b3001c247406d800e01b2066c0070199030e00380c28117001c2e24073800e18aa037c0070c01019e003808a808b001c31a4041800e18e2010c0e10139002e06781e6800f0a84003837300ce002c0104007897a0a740c6804102020a84022827306ea004c0b080df01b2088c09782bd0742003c0b1800700e60aca003c1d100de001a080c28b001503f6016869080170534005406b859201ac1918168817f07240a0409f817e027a07cc237061d03661ba80d880eb01d407c4029821a046c01440378362052c01b40fb84da0454369408d85721aba025c101028100a608b808c801b0034014401d80960072059c00d016503e600681a281ef003414740f5801a0952047c00d011d0106006804081e3012c0f540eb801a06f2027c00d009d039e025822881bb00342ef40d780960ada002c04b0009034e025811c81a300342b6403b809600ea067c04b0211033600682a4818f003408f40c3801a15c205cc00d0afd02de006857c815f00342c440a9801a15d2053c00d0b1502960068582814300342c2409d801a163a04bc00d0ad502360068578811700342c6407d801a15ba025c00d009501ce0e985a680e30d3c00c406d801a064a00cc067003101ae0bf8187035d019e067818d053a019c0f782090426210c30385ab016e01aa033c373078206441c886a3018d0126090812502ed00ce0188152805b05c40b786bc8053012c0148032801712f4024802d002606c40058191008e014c0c680a900ce01cc18280af02860d6420c823f090a04f431d85c68093063c016c097031a12f40aa80a903620644023802d060a02bc0a1811900da0d6420a8419088e121441f817c805b004c0ea802d014e1ca2016c013005a01240ea81b4809300b40548071009205a2038c0b1001500b61b9807102e600b43d14049831a01ca016c14700e205cc0b3802d014202a40d381b106ce0c2402487a5075a0234045831d0e8602743984049836201f421a84070872107c21980fb0f5a0c240a3807102e6069c0098227001603341b381cf014a0c7419a83af00921d7a052c173019a12cc3994071828e1a741b98281036200b4009822700160d9c038831d011a02940e786c4814b03340d3884908661eb407d8439083e10d42038367063a0cd41d780490d5501c61b986c0809300b404880a503be0b84091819700e2039c22a8048814f004c0e781a7001603340da80270d261c2404880a7083a119c3de87188153004c0a3800b0f8e02a40e681cf064d02a60a3800b0f8e004c01fc23f0979002e25e8191001600a4054818d028e216c023815f0362004c059819b0171002e0548191031a051c1b9885b06ce011c009800b0362033c05c80610c9a009c25e871f05e600fc082874b026605cc21a879f0f46099c3c940b9844e055c2b685a502160d62005c1910016) (ReplayFast.packedGroup 5 0x601e800f04f6004400f80e5026610e420f841100721d340f9805100020524016400180021b62016c0110e9a039400f803d026610e4208827b00a210dc204841f0f220004016403d822a02fc3764039802219b201bc011007500b637a804b007100460a681b1005a000c008825b0372070415886b902e61e92008c02d0022000c00781b101360ac40c44011836200b400181bf0352000c085823f002100b601b8151029a051c00781a704f612a401e802d005100f60e681d504ed00de007828b028e09ec0d384a902a21934036817b111a032c0324027808e009c1fe84b6804f011c03480830832116c42b80c50089007643f80028037213c001401981f606c2007c00500d9001e06a800b033e005a002c013000a0eac003817b0152003c25e80c1066200640d883ad0036016c00e810d0f8e036a00ec005097a030400c81b101520eb400d805b002a069c0ea81b5004e024400e872904c61d1a00ec1b5004e001405480c103620cb400e86f904221a4c09c844108161c8c03182930199007605481730039006e0ff87a502e6023200cc14d018208ac1418040802b006c384400f897a00dc00a80b1000e053c0a88013000a0eac06f8241003206c402080ad001e03d434981dd0d5500de00980050756037c1208015003200c40a78037000500660e68018802b004c00283ab0482061401880df02a2053c04b821902ca00540d2800f00e900961a7808080330614054821900120592008c6e10d9a05cc3404007853204040388019000a0eac0038025016a115c2228049002209643c94025804a0292008c235049e116c23a8457089a0fcc1b5836900220b2c195832f00060e0c1c281e10f0a0b6c0a681cb086608ea012c0050756210c003c17b00ae009418a4005802609140028007007a0682020c79301761c6200dc75f02e61aaa002c01b02a20014115401b8026001c054801b041e054c40f804f00860104105826e8087001c107801303aa0f02020c007012a006a00ec6ab04d21a7200dc0030082006c027801d036206d40d582510e11007611f8012803701b400d801c80830014059822a800b004c00282448037001c009806d030a0874001823f04ad001602380070152083c0a9800500ba0332002c00510d2004a002c007041e01bc02380050486004a002c0070152083c0a9806d002600cc0c1833f0676006c0ad821b018e00140698107070209e4056403b8152054a010c02d016e05d438e400d815200ca003c2b5000e003400d8021029e083412288868043003405481530062003400380e30162000c12281c6800f006c01d80070042013411a809c804308d42de40078042))) (q (ReplayFast.packedGroup 4 0xa010c06d033e000a00fc82d000500460ad806c80170734001400180021c52003c245000a021c0088059028e017c03680050362002c0e681d50632001c00c400b80b206c403581cf0016006606880270b21002e0cf80d500160e4c00b4015804a0222008c005007500360008728800b0534000814500da1be43948693000a0004036817b0cb21c9c417844108d209ec015871880030044000801f0cd900060008015034e07143c9400180420524036817b002a069c0e28023002a069c2e784330f5a003400081b10e7600643ac4021801a00da00cc03503be04da006c015034e00640068011029e0aa42544019802200343378023002a069c0a781450c9a1e5c39e80210265003600f8019002a0744006401f868e005200cc14f018200441668145029e00540d38011003e173c21c846908661eb400888470031008621987ad021220ba00ac0210006005415880010295008601082b1002900660848018802b000c00081b503660052010c003029e0514036817b0002004405580410182005418082208003000400940198e760d2c3c8400d804200a2000c001039a0912000c001039e00340a2805b029e1934008801f001e09ec00c880105a600bc07680988033000402d82d0801b004400680018002072c01f40018002003c13d80190951) (q (ReplayFast.packedGroup 3 0xb4006834f005d00060018009001e001c0d8802d000200ba004c00307820f840078007001206c4012803900030d3c11c8000801303840f280bd00660df40048059019d000e0018005829e0012001c1b10006003c05480170062003400a8013004203c4013803700160f8c0f3803501fe004411240178152005c0a940038006003a00bc01b036200640078151028e008401180550052007c015801701ae022a00dc151003500e60fd81f10b51000e0438002806f01fc00140358126000a017c1a703f900b60d380f68013069c004806c805703cc0364017802e01b2014c07900d9009e15d8002804b069c06c402380ee) (ReplayFast.packedGroup 1 0x280010062000c42081c68003003c002800100be00ea001c001003a003a000c0050006000400783450362)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12832 : (runProg 6 (evenMask 217) (s12832,get4 s12832 0) p12832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s12832 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1413 32),(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z5581 u112 112)⟩,⟨Z349,Z1828,Z3759,(R Z6888 u70 70)⟩,⟨(R u79 Z748 79),(R u113 Z2540 113),Z4316,(R (R (R Z7197 u44 44) u82 82) u108 108)⟩,⟨(R u88 Z1156 88),Z2961,Z4836,Z7702⟩⟩,⟨⟨(R u1 Z37 1),Z1495,Z3420,Z5786⟩,⟨Z459,(R u104 (R u102 Z2068 102) 104),Z3831,(R Z6934 u70 70)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u113 Z2623 113),(R Z4420 u126 126),(R (R (R Z7260 u44 44) u82 82) u108 108)⟩,⟨Z1285,(R u127 Z3050 127),(R Z4978 u126 126),(R (R Z7834 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1548 u86 86) u96 96) u126 126),Z3505,(R (R (R Z6216 u44 44) u82 82) u108 108)⟩,⟨(R u79 Z543 79),Z2235,Z3880,(R (R (R Z7028 u44 44) u70 70) u108 108)⟩,⟨(R u84 Z951 84),(R u84 Z2689 84),Z4584,(R (R Z7383 u44 44) u108 108)⟩,⟨Z1303,(R Z3121 u108 108),(R (R Z5101 u78 78) u126 126),Z1303⟩⟩,⟨⟨Z189,(R u113 (R u65 Z1701 65) 113),Z3620,(R (R Z6813 u44 44) u108 108)⟩,⟨(R Z614 u108 108),(R u49 Z2509 49),Z4084,(R Z7105 u118 118)⟩,⟨(R Z1071 u86 86),(R u127 Z2847 127),(R Z4712 u112 112),(R (R Z7626 u44 44) u108 108)⟩,⟨(R Z1364 u31 31),(R u127 Z3250 127),(R (R (R Z5189 u78 78) u112 112) u126 126),(R Z1364 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u84 Z1429 84),Z3325,Z5615⟩,⟨(R (R Z379 u24 24) u40 40),(R u104 Z1850 104),Z3763,(R (R Z6901 u70 70) u82 82)⟩,⟨(R u15 Z759 15),(R u49 Z2545 49),(R Z4354 u112 112),(R (R (R Z7222 u44 44) u82 82) u108 108)⟩,⟨Z1181,(R Z2989 u42 42),Z4881,(R Z7732 u118 118)⟩⟩,⟨⟨(R u1 Z41 1),(R u32 (R u22 Z1502 22) 32),Z3452,(R (R Z5834 u112 112) u126 126)⟩,⟨Z488,Z2096,Z3848,(R Z6945 u70 70)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2645,Z4460,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118)⟩,⟨Z1290,(R u127 Z3063 127),(R Z4990 u126 126),Z1290⟩⟩,⟨⟨Z148,(R u127 (R u79 Z1598 79) 127),Z3553,(R Z6713 u70 70)⟩,⟨(R u79 Z555 79),Z2241,(R Z3970 u126 126),(R (R Z7036 u70 70) u118 118)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R u49 Z2706 49),(R Z4636 u112 112),(R (R Z7391 u44 44) u108 108)⟩,⟨Z1308,(R u127 Z3163 127),(R (R Z5114 u78 78) u126 126),Z1308⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z1737 u38 38) u42 42),Z3639,(R (R Z6834 u44 44) u108 108)⟩,⟨(R u15 Z622 15),(R u113 Z2525 113),(R Z4120 u126 126),Z7127⟩,⟨(R u22 Z1083 22),(R (R Z2882 u24 24) u40 40),(R Z4732 u126 126),(R (R (R Z7647 u44 44) u98 98) u108 108)⟩,⟨Z1389,(R u127 Z3263 127),Z5441,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1436,Z3357,(R (R Z5649 u112 112) u126 126)⟩,⟨(R u1 Z414 1),(R Z1894 u38 38),Z3793,(R (R (R Z6907 u70 70) u82 82) u98 98)⟩,⟨(R u15 Z763 15),(R u49 Z2549 49),(R Z4368 u126 126),(R Z7237 u82 82)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R u106 Z3007 106),(R Z4908 u78 78),(R (R (R Z7760 u44 44) u98 98) u108 108)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1513 32),Z3465,(R (R Z5863 u109 109) u112 112)⟩,⟨(R u106 Z501 106),(R u110 (R u106 Z2181 106) 110),Z3861,(R (R Z6980 u70 70) u118 118)⟩,⟨(R u22 Z882 22),Z2664,(R Z4498 u112 112),(R Z7305 u118 118)⟩,⟨Z1294,(R Z3092 u44 44),Z5034,Z1294⟩⟩,⟨⟨(R Z165 u20 20),(R u32 (R Z1629 u31 31) 32),Z3589,(R (R Z6729 u70 70) u118 118)⟩,⟨(R Z588 u44 44),(R u63 (R u15 Z2420 15) 63),Z4000,(R Z7042 u82 82)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R u63 Z2808 63),(R Z4680 u112 112),(R (R (R Z7481 u44 44) u108 108) u118 118)⟩,⟨Z1326,(R Z3201 u46 46),(R Z5149 u78 78),Z1326⟩⟩,⟨⟨(R u15 Z317 15),Z1789,Z3668,(R (R Z6851 u44 44) u108 108)⟩,⟨(R u15 Z731 15),(R u113 Z2529 113),(R Z4160 u78 78),(R (R Z7164 u44 44) u108 108)⟩,⟨(R u22 Z1094 22),(R u104 (R u88 Z2895 88) 104),Z4748,(R (R Z7679 u44 44) u108 108)⟩,⟨(R u32 Z1395 32),(R u63 (R u32 Z3268 32) 63),(R (R Z5505 u112 112) u126 126),(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1478,Z3395,(R (R Z5779 u109 109) u112 112)⟩,⟨(R u65 Z437 65),(R Z2029 u101 101),Z3826,(R (R Z6916 u70 70) u82 82)⟩,⟨(R u15 Z767 15),(R (R (R Z2593 u82 82) u98 98) u118 118),Z4400,(R (R (R (R Z7252 u44 44) u82 82) u98 98) u108 108)⟩,⟨Z1259,(R u63 Z3025 63),Z4953,(R (R Z7768 u98 98) u118 118)⟩⟩,⟨⟨(R u1 Z104 1),(R u22 Z1518 22),Z3495,(R Z5872 u126 126)⟩,⟨(R u15 Z519 15),(R Z2212 u44 44),Z3868,(R Z6991 u70 70)⟩,⟨(R Z939 u20 20),(R Z2671 u20 20),Z4568,(R Z7351 u118 118)⟩,⟨Z1299,Z3108,(R (R Z5053 u112 112) u126 126),Z1299⟩⟩,⟨⟨(R u84 Z183 84),(R u49 (R u1 Z1669 1) 49),Z3616,(R (R (R Z6759 u44 44) u82 82) u108 108)⟩,⟨Z602,(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z4034 u112 112),(R Z7058 u98 98)⟩,⟨Z1063,(R u63 Z2820 63),(R (R Z4696 u109 109) u112 112),(R (R (R Z7592 u44 44) u98 98) u108 108)⟩,⟨(R Z1338 u82 82),(R u63 Z3238 63),(R (R Z5156 u78 78) u126 126),(R Z1338 u82 82)⟩⟩,⟨⟨(R u79 Z340 79),Z1815,Z3697,(R (R (R Z6876 u44 44) u108 108) u118 118)⟩,⟨(R u79 Z742 79),(R u113 Z2533 113),(R (R Z4176 u78 78) u112 112),(R (R (R Z7183 u44 44) u82 82) u108 108)⟩,⟨(R (R u22 Z1100 22) u24 24),(R u49 Z2921 49),(R (R Z4764 u78 78) u112 112),(R (R (R Z7692 u44 44) u98 98) u108 108)⟩,⟨Z1404,(R u63 Z3272 63),Z5548,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u84 Z1422 84),Z3317,(R Z5582 u112 112)⟩,⟨(R (R Z376 u24 24) u40 40),Z1834,Z3760,(R Z6889 u70 70)⟩,⟨(R u79 Z749 79),(R u49 Z2542 49),Z4320,(R Z7199 u82 82)⟩,⟨(R u88 Z1158 88),Z2965,(R Z4864 u112 112),(R (R Z7724 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z38 1),Z1496,Z3432,(R Z5788 u126 126)⟩,⟨Z471,(R u104 (R u102 Z2069 102) 104),Z3832,(R Z6935 u70 70)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2632 113),Z4432,(R (R (R (R Z7267 u44 44) u82 82) u101 101) u108 108)⟩,⟨Z1286,(R u127 Z3051 127),Z4981,(R (R (R Z7846 u44 44) u108 108) u118 118)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),Z3506,(R (R (R Z6551 u44 44) u98 98) u108 108)⟩,⟨(R u79 Z544 79),(R Z2236 u108 108),Z3881,(R (R (R (R Z7029 u44 44) u70 70) u108 108) u118 118)⟩,⟨Z961,(R u84 Z2691 84),(R Z4588 u126 126),(R Z7386 u118 118)⟩,⟨Z1304,(R Z3122 u108 108),(R (R Z5111 u78 78) u112 112),Z1304⟩⟩,⟨⟨(R u1 Z201 1),(R u113 (R u65 Z1705 65) 113),Z3632,(R (R Z6824 u44 44) u108 108)⟩,⟨(R Z615 u108 108),(R u49 Z2511 49),Z4092,(R (R Z7113 u44 44) u108 108)⟩,⟨(R Z1072 u86 86),(R u127 Z2850 127),(R Z4716 u112 112),(R Z7632 u118 118)⟩,⟨Z1369,(R u127 Z3253 127),(R (R Z5191 u78 78) u126 126),Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1430,Z3326,(R Z5616 u126 126)⟩,⟨(R u104 (R u88 Z398 88) 104),(R u104 Z1851 104),Z3764,(R (R Z6902 u70 70) u82 82)⟩,⟨(R u15 Z760 15),(R u49 Z2546 49),(R Z4356 u112 112),(R Z7226 u82 82)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z2991 u42 42),(R Z4899 u112 112),(R (R (R Z7736 u44 44) u98 98) u108 108)⟩⟩,⟨⟨(R u1 Z42 1),(R u32 Z1503 32),Z3456,Z5835⟩,⟨(R u106 Z489 106),(R Z2108 u42 42),Z3849,(R (R (R Z6966 u44 44) u70 70) u108 108)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2647,Z4464,(R (R (R Z7286 u44 44) u82 82) u108 108)⟩,⟨Z1291,Z3071,(R Z5017 u112 112),Z1291⟩⟩,⟨⟨Z154,(R u127 (R u79 Z1599 79) 127),Z3555,(R (R Z6714 u70 70) u82 82)⟩,⟨(R u79 Z557 79),Z2314,Z3976,(R Z7038 u82 82)⟩,⟨(R u84 Z1006 84),(R u113 Z2739 113),Z4640,(R Z7432 u118 118)⟩,⟨Z1315,(R u127 Z3165 127),(R Z5117 u78 78),Z1315⟩⟩,⟨⟨Z300,Z1765,Z3641,Z6836⟩,⟨(R Z694 u46 46),(R u113 Z2526 113),(R Z4136 u78 78),(R (R (R Z7132 u44 44) u98 98) u108 108)⟩,⟨(R u22 Z1085 22),(R (R Z2883 u24 24) u40 40),(R Z4733 u78 78),(R Z7651 u98 98)⟩,⟨Z1390,(R u63 Z3265 63),(R Z5469 u112 112),Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u84 Z1440 84),Z3359,Z5650⟩,⟨(R u1 Z415 1),Z1977,Z3794,(R (R (R (R Z6912 u44 44) u70 70) u82 82) u108 108)⟩,⟨(R u32 (R u15 Z764 15) 32),(R u49 Z2550 49),Z4372,(R (R (R Z7243 u44 44) u82 82) u108 108)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R u106 Z3011 106),(R (R Z4917 u78 78) u112 112),(R (R (R (R Z7761 u44 44) u98 98) u108 108) u118 118)⟩⟩,⟨⟨(R u65 Z63 65),(R u32 (R u22 Z1514 22) 32),Z3488,(R Z5869 u112 112)⟩,⟨(R Z506 u78 78),(R (R u106 (R Z2186 u98 98) 106) u108 108),Z3863,(R (R Z6982 u70 70) u98 98)⟩,⟨(R Z888 u20 20),Z2668,Z4502,(R Z7330 u118 118)⟩,⟨Z1296,(R Z3094 u44 44),Z5044,Z1296⟩⟩,⟨⟨(R u84 Z175 84),(R u32 (R (R Z1630 u24 24) u31 31) 32),Z3613,(R Z6731 u82 82)⟩,⟨(R Z590 u44 44),(R u63 (R u15 Z2421 15) 63),Z4002,(R (R (R Z7048 u44 44) u82 82) u108 108)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R u63 Z2811 63),Z4684,(R Z7486 u118 118)⟩,⟨Z1327,(R Z3203 u46 46),(R (R Z5153 u78 78) u112 112),Z1327⟩⟩,⟨⟨(R u15 Z320 15),Z1812,Z3680,(R (R (R Z6858 u44 44) u101 101) u108 108)⟩,⟨(R u15 Z732 15),(R u113 Z2530 113),(R Z4168 u78 78),(R (R (R Z7165 u44 44) u108 108) u118 118)⟩,⟨(R u22 Z1095 22),(R u104 (R u88 Z2904 88) 104),Z4749,(R (R (R Z7680 u44 44) u108 108) u118 118)⟩,⟨Z1397,(R u63 Z3269 63),(R Z5517 u112 112),Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1481,Z3397,(R Z5783 u112 112)⟩,⟨(R u65 Z440 65),(R u104 (R u102 Z2057 102) 104),Z3827,(R Z6917 u70 70)⟩,⟨(R u32 (R u15 Z768 15) 32),(R u49 Z2597 49),(R Z4404 u109 109),(R (R Z7254 u82 82) u98 98)⟩,⟨Z1262,(R u63 Z3037 63),Z4964,(R (R Z7782 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z115 65),Z1519,Z3496,(R (R (R Z6082 u44 44) u70 70) u108 108)⟩,⟨(R u15 Z525 15),(R Z2214 u44 44),Z3874,(R (R (R (R Z6996 u44 44) u70 70) u98 98) u108 108)⟩,⟨(R Z940 u20 20),(R u84 Z2682 84),(R Z4572 u109 109),(R (R (R Z7357 u44 44) u98 98) u108 108)⟩,⟨Z1300,Z3110,Z5054,Z1300⟩⟩,⟨⟨(R u84 Z184 84),(R u49 (R u1 Z1675 1) 49),Z3617,(R (R Z6762 u82 82) u118 118)⟩,⟨Z603,(R (R Z2477 u44 44) u46 46),(R Z4036 u112 112),(R Z7080 u118 118)⟩,⟨Z1064,(R u63 Z2823 63),(R Z4700 u109 109),(R (R Z7600 u44 44) u108 108)⟩,⟨(R Z1340 u82 82),(R u63 (R Z3247 u31 31) 63),(R (R Z5171 u78 78) u126 126),(R Z1340 u82 82)⟩⟩,⟨⟨(R u79 Z341 79),Z1818,Z3719,(R (R Z6877 u44 44) u108 108)⟩,⟨(R u79 Z743 79),(R u113 Z2534 113),(R Z4184 u78 78),(R (R Z7186 u82 82) u118 118)⟩,⟨Z1129,(R u49 Z2932 49),Z4813,(R Z7694 u98 98)⟩,⟨(R u32 Z1406 32),(R u63 (R u32 Z3273 32) 63),(R Z5550 u126 126),(R u32 Z1406 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1423,Z3318,(R (R Z5583 u112 112) u126 126)⟩,⟨(R (R Z377 u24 24) u40 40),(R (R Z1839 u40 40) u44 44),Z3761,(R (R (R Z6896 u44 44) u70 70) u108 108)⟩,⟨(R u79 Z751 79),(R u49 Z2543 49),Z4332,(R Z7201 u82 82)⟩,⟨(R u88 Z1159 88),Z2966,Z4866,(R (R (R Z7725 u44 44) u108 108) u118 118)⟩⟩,⟨⟨(R u1 Z39 1),Z1499,Z3434,(R Z5832 u112 112)⟩,⟨Z480,(R (R u104 Z2081 104) u112 112),Z3842,(R (R (R Z6941 u44 44) u70 70) u108 108)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2634 113),Z4440,(R (R (R Z7278 u44 44) u82 82) u108 108)⟩,⟨Z1287,(R u127 Z3057 127),(R Z4987 u112 112),(R (R (R Z7848 u44 44) u108 108) u118 118)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),Z3528,(R (R (R Z6682 u44 44) u108 108) u118 118)⟩,⟨(R u79 Z545 79),(R Z2237 u108 108),Z3885,(R (R (R Z7030 u44 44) u70 70) u108 108)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R u84 Z2693 84),(R Z4632 u109 109),(R (R Z7389 u44 44) u108 108)⟩,⟨Z1305,(R Z3123 u108 108),(R Z5112 u78 78),Z1305⟩⟩,⟨⟨(R u65 Z232 65),(R Z1735 u38 38),Z3633,(R Z6829 u98 98)⟩,⟨(R Z617 u108 108),(R u49 Z2515 49),(R Z4108 u112 112),(R Z7116 u118 118)⟩,⟨(R Z1074 u86 86),(R u127 Z2852 127),(R (R Z4720 u112 112) u126 126),(R (R Z7638 u44 44) u108 108)⟩,⟨Z1382,(R u127 Z3254 127),(R (R Z5192 u78 78) u126 126),Z1382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u84 Z1434 84),Z3328,(R Z5647 u112 112)⟩,⟨(R u1 Z408 1),(R (R Z1868 u98 98) u108 108),Z3765,(R (R Z6905 u70 70) u82 82)⟩,⟨(R u32 (R u15 Z761 15) 32),(R u49 Z2547 49),Z4360,(R (R (R Z7233 u44 44) u82 82) u108 108)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R u106 Z2994 106),Z4901,(R (R (R (R Z7743 u44 44) u98 98) u101 101) u108 108)⟩⟩,⟨⟨(R u1 Z43 1),(R u32 (R u22 Z1511 22) 32),Z3460,(R Z5837 u126 126)⟩,⟨Z499,(R u110 (R u106 Z2168 106) 110),Z3859,(R Z6970 u70 70)⟩,⟨(R u113 (R u65 Z857 65) 113),Z2655,(R Z4468 u126 126),(R (R Z7290 u82 82) u118 118)⟩,⟨Z1292,Z3086,Z5019,Z1292⟩⟩,⟨⟨Z159,(R u32 (R (R Z1627 u24 24) u31 31) 32),Z3572,(R Z6716 u70 70)⟩,⟨Z565,(R u63 (R u15 Z2411 15) 63),Z3992,(R Z7040 u82 82)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R u113 Z2744 113),(R Z4648 u126 126),(R Z7442 u118 118)⟩,⟨Z1320,Z3199,(R Z5125 u78 78),Z1320⟩⟩,⟨⟨(R u15 Z308 15),Z1770,Z3642,(R (R (R Z6843 u44 44) u98 98) u108 108)⟩,⟨(R Z695 u46 46),(R u113 Z2527 113),(R Z4140 u78 78),(R Z7136 u98 98)⟩,⟨(R u22 Z1086 22),(R (R Z2884 u24 24) u40 40),Z4738,(R (R Z7655 u44 44) u108 108)⟩,⟨Z1392,(R u63 Z3266 63),(R Z5484 u112 112),Z1392⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1443 u96 96),Z3392,(R Z5652 u126 126)⟩,⟨(R u1 Z426 1),(R Z1999 u40 40),Z3799,(R (R Z6914 u70 70) u82 82)⟩,⟨(R u15 Z765 15),(R u49 Z2551 49),Z4384,(R (R Z7246 u82 82) u118 118)⟩,⟨Z1235,(R Z3013 u126 126),(R Z4919 u78 78),(R (R (R Z7762 u44 44) u98 98) u108 108)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 (R u22 Z1515 22) 32),Z3489,(R (R Z5870 u112 112) u126 126)⟩,⟨Z512,Z2203,Z3864,(R (R (R Z6987 u44 44) u70 70) u108 108)⟩,⟨Z917,(R Z2669 u20 20),Z4504,Z7344⟩,⟨Z1297,Z3099,(R Z5051 u112 112),Z1297⟩⟩,⟨⟨(R u84 Z177 84),(R u32 (R (R Z1631 u24 24) u31 31) 32),Z3614,(R (R Z6743 u44 44) u108 108)⟩,⟨Z593,(R u127 (R u79 Z2446 79) 127),Z4012,(R (R Z7051 u82 82) u118 118)⟩,⟨Z1023,(R u63 Z2814 63),(R Z4692 u126 126),(R Z7488 u118 118)⟩,⟨Z1333,(R u63 Z3234 63),(R Z5154 u78 78),Z1333⟩⟩,⟨⟨(R u79 Z328 79),Z1813,Z3684,(R (R Z6869 u44 44) u108 108)⟩,⟨(R u15 Z735 15),(R u113 Z2531 113),(R (R Z4172 u78 78) u109 109),(R (R Z7166 u44 44) u108 108)⟩,⟨(R u22 Z1096 22),(R u104 (R u88 Z2905 88) 104),(R Z4750 u126 126),(R (R Z7681 u44 44) u108 108)⟩,⟨(R u32 Z1400 32),(R u63 Z3270 63),Z5518,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1482,Z3417,(R Z5784 u112 112)⟩,⟨(R u65 Z452 65),(R u104 (R u102 Z2059 102) 104),Z3829,(R (R (R Z6927 u44 44) u70 70) u108 108)⟩,⟨(R u79 Z789 79),(R u49 Z2598 49),(R Z4408 u112 112),(R (R (R Z7255 u82 82) u98 98) u118 118)⟩,⟨Z1264,(R u127 Z3045 127),(R Z4975 u112 112),(R (R Z7788 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z116 65),(R u22 Z1520 22),Z3498,(R (R (R Z6084 u44 44) u70 70) u108 108)⟩,⟨(R u15 Z531 15),Z2229,Z3875,(R (R (R Z6999 u70 70) u98 98) u118 118)⟩,⟨(R Z941 u20 20),(R u84 Z2683 84),(R Z4576 u112 112),(R (R Z7360 u98 98) u118 118)⟩,⟨Z1301,Z3112,(R Z5056 u126 126),Z1301⟩⟩,⟨⟨(R u84 Z186 84),(R u49 (R u1 Z1678 1) 49),Z3618,(R (R Z6774 u44 44) u108 108)⟩,⟨Z605,(R (R Z2478 u40 40) u46 46),(R Z4048 u126 126),Z7095⟩,⟨Z1065,(R u63 Z2826 63),(R (R Z4708 u109 109) u126 126),(R (R Z7624 u44 44) u108 108)⟩,⟨Z1341,(R u127 Z3248 127),(R (R Z5187 u78 78) u112 112),Z1341⟩⟩,⟨⟨(R u79 Z343 79),Z1821,Z3756,(R (R Z6884 u70 70) u82 82)⟩,⟨(R u79 Z744 79),(R u113 Z2535 113),(R (R Z4186 u78 78) u126 126),(R Z7190 u82 82)⟩,⟨(R (R Z1153 u24 24) u31 31),(R u113 Z2947 113),(R Z4822 u112 112),(R (R Z7695 u98 98) u118 118)⟩,⟨(R u32 Z1407 32),(R u63 (R u32 Z3274 32) 63),(R Z5562 u112 112),(R u32 Z1407 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z1428 84),Z3320,(R Z5613 u112 112)⟩,⟨(R (R Z378 u24 24) u40 40),(R (R Z1843 u40 40) u44 44),Z3762,(R (R Z6899 u70 70) u118 118)⟩,⟨(R u79 Z757 79),(R u49 Z2544 49),Z4340,(R Z7215 u82 82)⟩,⟨Z1168,Z2978,(R Z4867 u126 126),(R (R Z7726 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z40 1),Z1500,Z3437,(R Z5833 u112 112)⟩,⟨(R Z483 u42 42),Z2095,Z3847,(R Z6943 u70 70)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2636 113),(R Z4456 u112 112),(R (R (R Z7284 u44 44) u82 82) u108 108)⟩,⟨Z1288,(R u127 Z3062 127),Z4988,(R Z7852 u118 118)⟩⟩,⟨⟨Z141,(R u127 (R u79 Z1595 79) 127),Z3536,(R (R (R Z6684 u44 44) u108 108) u118 118)⟩,⟨(R u79 Z550 79),(R Z2238 u108 108),Z3934,(R (R Z7034 u70 70) u118 118)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z2694,(R Z4634 u112 112),(R (R (R Z7390 u44 44) u108 108) u118 118)⟩,⟨Z1306,(R u63 Z3127 63),(R Z5113 u78 78),Z1306⟩⟩,⟨⟨(R u65 Z237 65),(R Z1736 u42 42),Z3637,Z6830⟩,⟨(R u15 Z621 15),(R u49 Z2524 49),Z4112,(R (R Z7123 u44 44) u108 108)⟩,⟨(R u22 Z1082 22),Z2859,(R Z4728 u126 126),(R Z7641 u118 118)⟩,⟨Z1388,(R u127 Z3257 127),Z5418,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u84 Z1435 84),Z3352,(R Z5648 u112 112)⟩,⟨(R u1 Z411 1),Z1886,Z3773,(R (R Z6906 u70 70) u82 82)⟩,⟨(R u15 Z762 15),(R u49 Z2548 49),(R Z4366 u126 126),(R (R Z7236 u82 82) u118 118)⟩,⟨(R u88 Z1218 88),(R u106 Z3005 106),(R Z4903 u126 126),(R (R (R Z7754 u44 44) u98 98) u108 108)⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1512 32),Z3463,(R (R Z5859 u112 112) u126 126)⟩,⟨(R u106 Z500 106),(R u110 (R u106 Z2169 106) 110),Z3860,(R (R (R Z6977 u44 44) u70 70) u108 108)⟩,⟨(R u22 Z881 22),Z2658,Z4482,(R (R Z7292 u82 82) u118 118)⟩,⟨Z1293,Z3089,(R Z5032 u112 112),Z1293⟩⟩,⟨⟨(R Z164 u20 20),(R u32 (R (R Z1628 u24 24) u31 31) 32),Z3575,(R (R (R Z6726 u44 44) u70 70) u108 108)⟩,⟨Z579,(R u63 (R u15 Z2417 15) 63),Z3996,(R Z7041 u82 82)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R u22 Z2768 22),(R Z4676 u109 109),(R (R (R Z7448 u44 44) u98 98) u108 108)⟩,⟨Z1321,(R Z3200 u46 46),(R Z5128 u78 78),Z1321⟩⟩,⟨⟨(R u15 Z309 15),Z1788,Z3654,(R (R Z6846 u98 98) u118 118)⟩,⟨(R u15 Z728 15),(R u113 Z2528 113),(R Z4152 u78 78),(R (R Z7140 u44 44) u108 108)⟩,⟨(R u22 Z1093 22),(R (R Z2885 u24 24) u40 40),(R Z4746 u109 109),(R (R Z7673 u44 44) u108 108)⟩,⟨Z1394,(R u63 Z3267 63),(R Z5503 u112 112),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1471 u31 31),Z3393,(R Z5764 u112 112)⟩,⟨(R u65 Z434 65),(R Z2002 u40 40),Z3823,(R (R (R Z6915 u70 70) u82 82) u118 118)⟩,⟨(R u32 (R u15 Z766 15) 32),(R u113 Z2569 113),Z4392,(R Z7247 u82 82)⟩,⟨Z1256,(R u63 Z3024 63),(R (R Z4920 u78 78) u126 126),(R (R Z7766 u98 98) u118 118)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1516 32),Z3493,(R (R Z5871 u112 112) u126 126)⟩,⟨(R u15 Z518 15),(R Z2210 u44 44),Z3866,(R (R Z6990 u70 70) u118 118)⟩,⟨(R Z938 u20 20),(R Z2670 u20 20),Z4560,(R (R Z7348 u44 44) u108 108)⟩,⟨Z1298,Z3101,(R Z5052 u112 112),Z1298⟩⟩,⟨⟨(R u84 Z181 84),Z1659,Z3615,(R Z6749 u82 82)⟩,⟨Z594,(R u127 (R u79 Z2447 79) 127),Z4020,(R Z7052 u82 82)⟩,⟨(R u22 Z1025 22),(R u63 Z2815 63),(R (R Z4694 u109 109) u112 112),(R (R Z7573 u44 44) u108 108)⟩,⟨(R Z1336 u82 82),(R u63 Z3237 63),(R Z5155 u78 78),(R Z1336 u82 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1814,Z3686,(R (R Z6875 u44 44) u108 108)⟩,⟨(R (R u15 Z741 15) u31 31),(R u113 Z2532 113),(R (R Z4174 u78 78) u112 112),(R Z7173 u82 82)⟩,⟨(R (R u22 Z1098 22) u24 24),(R u49 Z2920 49),(R Z4758 u78 78),(R Z7688 u98 98)⟩,⟨(R u32 Z1401 32),(R u63 (R u32 Z3271 32) 63),(R Z5547 u112 112),(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1494,Z3418,(R (R Z5785 u112 112) u126 126)⟩,⟨Z455,(R u104 (R u102 Z2060 102) 104),Z3830,(R (R Z6930 u70 70) u118 118)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R u49 Z2610 49),Z4412,(R (R Z7256 u82 82) u98 98)⟩,⟨Z1265,(R u127 Z3049 127),Z4976,(R (R (R Z7789 u44 44) u108 108) u118 118)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1547 u78 78) u86 86) u96 96),Z3500,(R (R (R Z6214 u44 44) u82 82) u108 108)⟩,⟨(R u79 Z539 79),Z2230,Z3879,(R (R (R Z7004 u44 44) u70 70) u108 108)⟩,⟨(R u84 Z948 84),(R u84 Z2688 84),Z4580,(R (R Z7365 u44 44) u108 108)⟩,⟨Z1302,(R Z3120 u108 108),(R Z5092 u78 78),Z1302⟩⟩,⟨⟨(R u84 Z187 84),(R u49 (R u1 Z1679 1) 49),Z3619,(R Z6791 u118 118)⟩,⟨Z612,(R (R Z2479 u40 40) u44 44),(R Z4052 u78 78),(R (R Z7102 u44 44) u108 108)⟩,⟨(R Z1070 u86 86),(R u127 Z2840 127),(R Z4710 u112 112),(R (R (R Z7625 u44 44) u108 108) u118 118)⟩,⟨Z1343,(R u127 Z3249 127),(R (R Z5188 u78 78) u112 112),Z1343⟩⟩,⟨⟨(R u79 Z346 79),Z1822,Z3758,(R Z6886 u70 70)⟩,⟨(R u79 Z747 79),(R u113 Z2537 113),(R (R Z4188 u78 78) u126 126),(R Z7191 u82 82)⟩,⟨(R (R Z1154 u24 24) u31 31),(R u113 Z2958 113),(R Z4825 u126 126),(R (R Z7700 u44 44) u108 108)⟩,⟨Z1410,(R u127 Z3295 127),(R (R Z5580 u109 109) u126 126),Z1410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12832 ok12832)
