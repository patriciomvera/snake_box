import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s36445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 891820485607211076) (lf 57349)) (node (lf 1466531) (lf 900799095143464976) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 9150422829054728552500) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 909801896486076424) (lf 1925227) (lf 1925227))) (node (node (lf 84122371432581) (lf 3506553) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567594852390) (lf 963853888912687128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 999912930287337614) (lf 9298140907827865796680) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250566708) (lf 7748515293456293724172) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10805715085) (lf 837759151358033948) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 783712100156768284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 14965768212) (lf 5973286937) (lf 5973286937)) (node (lf 8255332443) (lf 1098999263142838292) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946378251) (lf 981891933633462330) (lf 1946378251) (lf 1946378251)) (node (lf 2105529) (lf 1135006070465789992) (lf 2105529) (lf 2105529)) (node (lf 1892515) (lf 1004418178912763974) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 97863783120946) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3195211) (lf 1044943972181147718) (lf 1335435)) (node (lf 10847144912193109417990) (lf 7896017190651223769104) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509478091) (lf 9150512901047276126260) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016824881924623630630988) (lf 990866690986934280) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10403029131) (lf 95668450910254) (lf 10403029131) (lf 10403029131)) (node (lf 16107552912) (lf 7527082313574408159256) (lf 16107552912) (lf 16107552912)) (node (lf 925769) (lf 9298239989218691383372) (lf 925769) (lf 925769)) (node (lf 16443547829) (lf 76973062422540) (lf 16443547829) (lf 16443547829))) (node (node (lf 945853788618670227) (lf 112163272884264) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339772813337) (lf 8043591149838238384156) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139035) (lf 122606687289382) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366077) (lf 828753598149492774) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237069845) (lf 963882483530252364) (lf 51129237069845) (lf 51129237069845)) (node (lf 13758963909) (lf 981894675969933352) (lf 13758963909) (lf 13758963909)) (node (lf 7852564549) (lf 134155384815704) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 7453367412465659838520) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 134148204101720) (lf 13221568645)) (node (lf 7046897705) (lf 7896125277042280857616) (lf 7046897705) (lf 7046897705)) (node (lf 5167996941) (lf 7600977392753112088630) (lf 5167996941) (lf 5167996941)) (node (lf 8855513644349823500462) (lf 747674507984289804) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112710479093899) (lf 963877532305375248) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061901273753084066) (lf 7527109335172172431384) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482323) (lf 122607492390962) (lf 16443482323) (lf 16443482323)) (node (lf 9150697582724241866934) (lf 891810587452260372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175943) (lf 1080959579020197934) (lf 3691175943) (lf 3691175943)) (node (lf 16711622837) (lf 9298059818845317169180) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 1004410480989077554) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 7231952432688632627242) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 1117012567442522202) (lf 270351) (lf 270351)) (node (lf 113812943986823) (lf 1080981565829988392) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 74770817384456) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 891820483057057852) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 1053937981793255562) (lf 6862891440528599253016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793849485) (lf 7600977402648716738632) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577896691) (lf 7305739392490930634764) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 900827138058944536) (lf 9731956875) (lf 9731956875)) (node (lf 7852236853) (lf 9150503878454858579992) (lf 7852236853) (lf 7852236853)) (node (lf 12618104419557713690646) (lf 1004396184787566604) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775554793) (lf 127550328635412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759285257) (lf 1116999922052169780) (lf 31337759285257) (lf 31337759285257)) (node (lf 137451504222362) (lf 9298239962830412316700) (lf 137451504222362) (lf 137451504222362)) (node (lf 6241853473) (lf 122608700391484) (lf 6241853473) (lf 6241853473)) (node (lf 1153058960071049438) (lf 909820590465564714) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1826959) (lf 9150269686876188377104) (lf 1826959) (lf 1826959)) (node (lf 4899528713) (lf 8855337970971087274030) (lf 4899528713) (lf 4899528713)) (node (lf 108807751456828358694338600) (lf 7231889363602151653384) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506479) (lf 1098989367538040892) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 8560199085085080240196) (lf 155659)) (node (lf 434181) (lf 981863889644093456) (lf 434181) (lf 434181)) (node (lf 1044945627757707400) (lf 8043681235024925491252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 1044909887320457224) (lf 7181262891) (lf 7181262891))) (node (node (lf 684626317392527492) (lf 3375485) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452199) (lf 1134990677302902808) (lf 11745452199) (lf 11745452199)) (node (lf 647245) (lf 7896134317226884448332) (lf 647245) (lf 647245)) (node (lf 16980549875) (lf 882782500026875916) (lf 16980549875) (lf 16980549875))) (node (node (lf 1543675923) (lf 1080953531236483100) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 918820090991149084) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 122609640030228) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 7305676356389798494246) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957988797898440714) (lf 918844288233209928) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 614467) (lf 1080963973643681832) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1099000917913403462) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 1044932977064869938) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 111057922883658) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 9297969740255699828752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243915) (lf 9298122882434240004148) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449960495) (lf 1044909887589253128) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624270987) (lf 89619861667856) (lf 13624270987) (lf 13624270987)) (node (lf 63225610018867) (lf 8855247886883911794712) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728595) (lf 8855419053356566134862) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1044912086612508684) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 119857706909736) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 7527091322972686172188) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 1099000915765919782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 91266713354278) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 1135019269370642508) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369609413) (lf 927853678659469352) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 134155384815724) (lf 15638241477) (lf 15638241477)) (node (lf 3473689) (lf 882806689282687032) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 8043708236831480463376) (lf 1400875) (lf 1400875)) (node (lf 59929625469003) (lf 9150666024534118629430) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194665) (lf 747674511205515276) (lf 7584194665) (lf 7584194665))) (node (node (lf 112710479093893) (lf 1134996725959720976) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 9150422813661565763608) (lf 1482805) (lf 1482805)) (node (lf 14765670596) (lf 1004400582565707784) (lf 14765670596) (lf 14765670596)) (node (lf 66528440295481) (lf 97863783038996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268893319) (lf 1135014320159031342) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 8855355975473992138780) (lf 1531963) (lf 1531963)) (node (lf 121510733389981) (lf 122607492595762) (lf 121510733389981) (lf 121510733389981)) (node (lf 974959) (lf 828755797172748330) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 5756068777307456864272) (lf 188431) (lf 188431)) (node (lf 127007486173319) (lf 1117012562409111592) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 74774038609928) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 990899676335603772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 40133852274697) (lf 40133852274697)) (node (lf 352269) (lf 7895909108658213191704) (lf 352269) (lf 352269)) (node (lf 112713499443340) (lf 9298077857433082495048) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880275) (lf 828739304498331660) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 963859940656201752) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 8855364980474223640600) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 1004410478438940684) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 107758045659156) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84628054144109948558278664) (lf 918841538581725238) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570860085) (lf 927837185984806952) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 122610311200828) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 93465736839210) (lf 8658034801) (lf 8658034801))) (node (node (lf 270365) (lf 6641530507245635469328) (lf 270365) (lf 270365)) (node (lf 5973286981) (lf 9150548926545760272430) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 801715504489578504) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375413) (lf 127550328864828) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 107759388000324) (lf 1204357)) (node (lf 30239724216359) (lf 6641611572038928285712) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 7600977391653600460852) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 882780299661443080) (lf 16846250155) (lf 16846250155))) (node (node (lf 900803498022609030) (lf 3506557) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452263) (lf 7527055291976643887128) (lf 16040452263) (lf 16040452263)) (node (lf 647185) (lf 9298086866831360507980) (lf 647185) (lf 647185)) (node (lf 16980582645) (lf 909804096448970764) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570224147) (lf 1135014318951071772) (lf 5570224147) (lf 5570224147)) (node (lf 135801968418983) (lf 1080949679992406044) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765561280206010400794) (lf 134155384815636) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846250203) (lf 801731997163995174) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 981894680869027912) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 918836583665713192) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 122609103372362) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 9003001997752602951730) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 1098989367538319434) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 7527172381168909221904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 9298239976024551850036) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194343) (lf 882782497342128140) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 878300893047848976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357093109778) (lf 7379517368183718068248) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 14698602707) (lf 9298276019115222040654) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 91263491948564) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836929063844724740) (lf 138551552344104) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279021593) (lf 9150422815860589019164) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956382669815962) (lf 1004411579963850794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 909818391442309158) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230797) (lf 1117005970372755534) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 1117004865827602472) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 6789032397843495747592) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 909828287046959160) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3506535) (lf 9597689991) (lf 9597689991)) (node (lf 3959775243) (lf 8855401004873196158992) (lf 3959775243) (lf 3959775243)) (node (lf 5167947789) (lf 9298059835337991585850) (lf 5167947789) (lf 5167947789)) (node (lf 140753663541480) (lf 7748398199865981878284) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 918820095555379338) (lf 783715955561054232) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3557187605) (lf 8043681219631762702360) (lf 3557187605) (lf 3557187605)) (node (lf 16376365252) (lf 1004410478170505224) (lf 16376365252) (lf 16376365252)) (node (lf 70926621024345) (lf 101162317971476) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429642899) (lf 918833290969448500) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 8855364982673246896156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 122607895019576) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 990885382684377130) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 6715299469142098378768) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 1135043453861691432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 7231871349203642138632) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211559) (lf 909835981346619452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3277173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315218445) (lf 9297861658262689251352) (lf 7315218445) (lf 7315218445)) (node (lf 1695823) (lf 9150512912042392404040) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 945832893065166860) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 1116982327987077144) (lf 13892968591) (lf 13892968591)) (node (lf 16376045746) (lf 9150548914451132366872) (lf 16376045746) (lf 16376045746)) (node (lf 1108007568553853078) (lf 122604942458892) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302812360888) (lf 1044946171204288532) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715631349897) (lf 1116999922186387510) (lf 101715631349897) (lf 101715631349897)) (node (lf 4094074909) (lf 837768490630152232) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 1004411581708681284) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 828760193877082162) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813401) (lf 7600761199080276983824) (lf 10805813401) (lf 10805813401)) (node (lf 48933166948361) (lf 7527091336166825705524) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835899593) (lf 828737102253850632) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 120953527566396) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1098986069003436100) (lf 1204359)) (node (lf 56628540203047) (lf 6862999522521609830416) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 9150503893848021368884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8389533805) (lf 891787498916200456) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 1433745) (lf 9150368770466037219352) (lf 1433745) (lf 1433745)) (node (lf 5167980561) (lf 8855419052257054507084) (lf 5167980561) (lf 5167980561)) (node (lf 16712114357) (lf 8560235083095773691916) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161207443) (lf 102265520603176) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 7600842270470639566876) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003542139091) (lf 1004410480183771174) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 7231952430489609371686) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 1117002671837872200) (lf 14698111115) (lf 14698111115)) (node (lf 11953832472922519257092) (lf 1135009369000722472) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 860261) (lf 122609640243282) (lf 860261) (lf 860261)) (node (lf 3178773) (lf 1044936275599523896) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3318163) (lf 1044956066809086040) (lf 172037)) (node (lf 31338833174537) (lf 8855337954478412857360) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 76973061865484) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167521805) (lf 900827137522073616) (lf 5167521805) (lf 5167521805)) (node (lf 133603213615283) (lf 8855256894083166552088) (lf 133603213615283) (lf 133603213615283)) (node (lf 14698569875) (lf 9298276023513268551766) (lf 14698569875) (lf 14698569875)) (node (lf 16577880247) (lf 93464394285076) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 900827139535339566) (lf 1677910023) (lf 1677910023)) (node (lf 12416639129) (lf 7896107269240841109532) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 122606955888682) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975708) (lf 8560280133385698639910) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120957017759898) (lf 1117010366271782998) (lf 120957017759898) (lf 120957017759898)) (node (lf 98531217785703672605851654) (lf 1080977167783411752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118569510) (lf 8559919828922833928200) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359007) (lf 8560280143281303289912) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 129204361715851) (lf 9298239956233342550032) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625468997) (lf 9150548933142830039098) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 765688909715030028) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 819744752580083736) (lf 3154255887) (lf 3154255887)) (node (lf 3825639445) (lf 7600977376260437671960) (lf 3825639445) (lf 3825639445)) (node (lf 65426915254343) (lf 122604674023432) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950812216) (lf 111055640952852) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7896026202252887867526) (lf 963877534721294388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260044443) (lf 9298122869240100470812) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 1004418177973239864) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 8560172049193664806954) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 7600743184681767469072) (lf 1269903) (lf 1269903)) (node (lf 48933166964805) (lf 9150404811357684154414) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 8560036922513145774088) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359023) (lf 108858899480636) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605869320014209028) (lf 3375481) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7315365901) (lf 837753097467265048) (lf 7315365901) (lf 7315365901)) (node (lf 61028197556295) (lf 9150548940839411433544) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 76973062193164) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035172900632860393480) (lf 89620666974236) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 9298140881439586730008) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 122606686879764) (lf 5973401625) (lf 5973401625)) (node (lf 1153058410180968632) (lf 7248478228) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101165338640520) (lf 918836589504331834) (lf 101165338640520) (lf 101165338640520)) (node (lf 516155) (lf 963869282075574312) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 1004423676336767044) (lf 1876131) (lf 1876131)) (node (lf 2105585) (lf 882803388063383602) (lf 2105585) (lf 2105585))) (node (node (lf 1319065) (lf 9297861653864642740240) (lf 1319065) (lf 1319065)) (node (lf 7047028745) (lf 9297978767246163886132) (lf 7047028745) (lf 7047028745)) (node (lf 1080992019110461640) (lf 8560117987306438590472) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326265) (lf 134148204101692) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 7748542345840383574084) (lf 155653)) (node (lf 434217) (lf 918813493921382416) (lf 434217) (lf 434217)) (node (lf 128106595131529) (lf 7527172400960118521908) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 945830694041911304) (lf 7315742795) (lf 7315742795))) (node (node (lf 110510650499205) (lf 3539321) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594852366) (lf 981868287690604568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 9150666034429723279432) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 882782498684698636) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715081) (lf 918820090991370268) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 810733698323644444) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 122608700391444) (lf 8120901657) (lf 8120901657)) (node (lf 8255135803) (lf 1099005860212703252) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 1080966176089964602) (lf 3959660571) (lf 3959660571)) (node (lf 17181376672) (lf 900819985864507432) (lf 17181376672) (lf 17181376672)) (node (lf 1990891) (lf 122608834773062) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 1098976173398392882) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3244369) (lf 945866979670638666) (lf 1597579)) (node (lf 100617059360903) (lf 8043591143241168617488) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813212455051) (lf 9298086853637220974644) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 1044909887320686600) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 734170311808974864) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 7600869289869380583448) (lf 1466419) (lf 1466419)) (node (lf 598033) (lf 9298276018015710412876) (lf 598033) (lf 598033)) (node (lf 9298276040563618513076) (lf 1098955282677694476) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15944596496403) (lf 113262784528424) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136309) (lf 8855247889082935050268) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 1004423674323501094) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 91265371176998) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129505521685) (lf 981896882039767116) (lf 51129505521685) (lf 51129505521685)) (node (lf 112713432342661) (lf 1080973869248479272) (lf 112713432342661) (lf 112713432342661)) (node (lf 958565) (lf 122610311331932) (lf 958565) (lf 958565)) (node (lf 3326231) (lf 882806687940509752) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 1099005860212736104) (lf 13221601413)) (node (lf 7046766601) (lf 8855355968876922372112) (lf 7046766601) (lf 7046766601)) (node (lf 51132458688581) (lf 9150503894947532996662) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974385) (lf 7305658327697637818380) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 1080953530431176720) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 7600896311467144855576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443400389) (lf 122609640030271) (lf 16443400389) (lf 16443400389)) (node (lf 2039929) (lf 945853783786012692) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 1116988376039227438) (lf 5838921751) (lf 5838921751)) (node (lf 136901614280857) (lf 7600977378459460927516) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853197) (lf 1004411580500721714) (lf 14832853197) (lf 14832853197)) (node (lf 1056879) (lf 7305739408983605051434) (lf 1056879) (lf 1056879))) (node (node (lf 516129) (lf 1135026965952036954) (lf 516129) (lf 516129)) (node (lf 127008023060679) (lf 1117010363385823272) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 882780298318872584) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 909834881834975292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 7379400274593406222360) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793800333) (lf 7896125307828606435400) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846332147) (lf 7453313345080875483148) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 918823944382414872) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299797) (lf 9298077831044803428376) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164807) (lf 1004400582834143244) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 7248248852) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 48929945329673) (lf 1135006073083625524) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126002723126591642) (lf 9298275991627431346204) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1056857) (lf 122608834625596) (lf 1056857) (lf 1056857)) (node (lf 8658067577) (lf 945849386142416938) (lf 8658067577) (lf 8658067577))) (node (node (lf 999887088542466190) (lf 9297843639466133225488) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 57730333745223) (lf 7600977388355065577518) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487591464) (lf 765686709349597192) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522863) (lf 115454627168316) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178821) (lf 909834884116725828) (lf 9518817189505810874372)) (node (lf 827445) (lf 1080943082922639376) (lf 827445) (lf 827445)) (node (lf 1044945627757707400) (lf 8855337974269622157364) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 74774038937608) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379382255801213173892) (lf 3391869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452175) (lf 6641611576436974796824) (lf 11745452175) (lf 11745452175)) (node (lf 647241) (lf 8043708269816829296716) (lf 647241) (lf 647241)) (node (lf 139104664576181) (lf 7453376395475658784780) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1812111379) (lf 1116982328255512604) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 927827290380107804) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278171) (lf 14965997588) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 765703202024013862) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 927851487487967304) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 1116992771199516712) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1004418179181199434) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 1098976173398622258) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3359063) (lf 8560280153176907939914) (lf 1089541)) (node (lf 1035927981531652258) (lf 7527091316375616405520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509461643) (lf 8855419039062914973748) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449927727) (lf 1098953083654602760) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 107212047712272) (lf 11476885643) (lf 11476885643)) (node (lf 32439284424723) (lf 9150395792063801491480) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470404365078690807826) (lf 9298140911126400680014) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147447) (lf 9003056020057410568204) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465157) (lf 131952334995496) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638497305) (lf 9150404801462079504412) (lf 31339638497305) (lf 31339638497305)) (node (lf 8191345281055680184474) (lf 1004400584847409194) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1098969576328626214) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 963883583041880142) (lf 51131384569869) (lf 51131384569869)) (node (lf 13758931077) (lf 963882476215304232) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 630578715964833800) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 891813887195267128) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 3959808043) (lf 8855364976076177129488) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710733) (lf 9298276005921082507318) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 6789167508031340363788) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 734172511369134104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3825639475) (lf 7527172385566955733016) (lf 3825639475) (lf 3825639475)) (node (lf 16376365266) (lf 1004403881100640264) (lf 16376365266) (lf 16376365266)) (node (lf 66528306077785) (lf 1098976173398310932) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282175639) (lf 819754099167117364) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 9150503880653881835548) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 1004423675128807474) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889000144529899582) (lf 882798990016872490) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 516111) (lf 684626310882066448) (lf 516111) (lf 516111)) (node (lf 8486466157489772093634) (lf 1135026961187029032) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 6272640657369000624136) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1044942872669356092) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 892971) (lf 8043483061248158040088) (lf 892971) (lf 892971)) (node (lf 120960038027404) (lf 7896134315027861192776) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880243) (lf 882782497342455820) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 963877532842246168) (lf 13892706443) (lf 13892706443)) (node (lf 12349513906) (lf 9150512885654113337368) (lf 12349513906) (lf 12349513906)) (node (lf 1108007568553951430) (lf 1004411577950584844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641238713) (lf 990899676335603732) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84628054252200188107210772) (lf 963877534855512118) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 1080959575597105192) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 127558314950716) (lf 942183) (lf 942183)) (node (lf 1056889) (lf 990885383758381098) (lf 1056889) (lf 1056889))) (node (node (lf 2214797329) (lf 6715317483540607893520) (lf 2214797329) (lf 2214797329)) (node (lf 7047028805) (lf 9150666020136072118318) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 7748434226463977652232) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424565) (lf 7248478268) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 990899677409542212) (lf 1335429)) (node (lf 30239321546759) (lf 7527055287578597376016) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081294923) (lf 7896125296833490157620) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 8117450172732132589576) (lf 15772246187) (lf 15772246187))) (node (node (lf 900803498022609028) (lf 3539325) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403384971431) (lf 7600842268271616311320) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583948817) (lf 8043744298613848326220) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028021) (lf 8117477196528920117260) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570256915) (lf 95668450738216) (lf 5570256915) (lf 5570256915)) (node (lf 828762948696850582) (lf 1116978477548240924) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765696388745191374874) (lf 1004400584578973734) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250171) (lf 7231925408891845099558) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 1080973869248479299) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 927843783054671912) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1099000918181838922) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 9003056040948131495986) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 990907372917162066) (lf 1409392645)) (node (lf 3825541159) (lf 7600959357463881646096) (lf 3825541159) (lf 3825541159)) (node (lf 8634004080183119200394) (lf 9298276004821570879540) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 909804095509004300) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 819744752043212816) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 7527091320773662916632) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309215443) (lf 9150566962934502342742) (lf 16309215443) (lf 16309215443)) (node (lf 16712130775) (lf 1044926379994693652) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931262867980292) (lf 810743601377476654) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11511025036863824265240) (lf 9297996768450533867548) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810525) (lf 1004413778987139114) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 990883183661350950) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 1135020368882270286) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834057990151) (lf 1135019264605519912) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 630578718649188360) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 1044936275599753272) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 7181131819) (lf 9150548910053085855760) (lf 7181131819) (lf 7181131819)) (node (lf 7315628109) (lf 9150503897146556252218) (lf 7315628109) (lf 7315628109)) (node (lf 1990771) (lf 765688908372852748) (lf 1990771) (lf 1990771))) (node (node (lf 918820095354028164) (lf 878297595049787416) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7852171315) (lf 8855337958876459368472) (lf 7852171315) (lf 7852171315)) (node (lf 1761367) (lf 1004411577682149384) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 1098979471933243412) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159239) (lf 918841538447507508) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 9298086840443081441308) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053652125) (lf 1004410481391730744) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105567) (lf 1044928579018129450) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 6862873421732043227152) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 7379508373079091216430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 7453232278088559411208) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375401) (lf 945864778902454332) (lf 3375401) (lf 3375401)))) (node (node (node (lf 79791760605864921497911300) (lf 3309941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 499725) (lf 783709901133512728) (lf 499725) (lf 499725)) (node (lf 5302214727) (lf 9298086864632337252424) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056519836713138) (lf 76971720015884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 1116999920173121560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16376070325) (lf 9298122867041077215256) (lf 16376070325) (lf 16376070325)) (node (lf 9076798001593970114710) (lf 1004423672578670604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 111057922768916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635278472) (lf 1135007172595253302) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107765) (lf 900818886352863272) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 1004413780731969604) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 8117396152626348228658) (lf 2105597) (lf 2105597))) (node (node (lf 10805813393) (lf 8043483056850111528976) (lf 10805813393) (lf 10805813393)) (node (lf 57729259970569) (lf 7896026217641687826484) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 7231952413996934955016) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473719) (lf 1098999263142838332) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 909835983628353606) (lf 1335431)) (node (lf 10847144912193109426215) (lf 7379508356586416799760) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 99740291179273090748661770) (lf 9298077846437966217268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 8560181037701221892104) (lf 7584194637) (lf 7584194637))) (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (node (lf 1974447) (lf 6715425574329711493144) (lf 1974447) (lf 1974447)) (node (lf 925773) (lf 9150566957436944203852) (lf 925773) (lf 925773)) (node (lf 16980549861) (lf 945832894810177548) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 109962102112296) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 9150368772665060474908) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733439131) (lf 1004411579695415334) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 828753596807315494) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 1135017068199903304) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 918844280247222312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1099000918718709842) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 101162318004280) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 120953527566424) (lf 4630683653)) (node (lf 57728185999399) (lf 9150485859658302554128) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167996997) (lf 8043681236124437119030) (lf 5167996997) (lf 5167996997)) (node (lf 16040911055) (lf 6272640659568023879692) (lf 16040911055) (lf 16040911055))) (node (node (lf 5167620109) (lf 918841536031588368) (lf 5167620109) (lf 5167620109)) (node (lf 133602810945683) (lf 9150404799263056248856) (lf 133602810945683) (lf 133602810945683)) (node (lf 16309182611) (lf 9298239996915272777818) (lf 16309182611) (lf 16309182611)) (node (lf 16577781975) (lf 93465736462356) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 918841538044854318) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 8043681221830785957916) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 1099000916034355242) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468946140) (lf 1044926380263669798) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990879889489084556) (lf 1117010368419266646) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821732469624815622) (lf 1117005965339246632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 630578721870413832) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 990893080339775544) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 129205167022219) (lf 9298275985030361579536) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551661581) (lf 9298140900131284402234) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 801717703512834060) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 878301993096364056) (lf 5301723147) (lf 5301723147)) (node (lf 7852204085) (lf 7896125281440327368728) (lf 7852204085) (lf 7852204085)) (node (lf 48934106488855) (lf 1004423672310235144) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643491687329514818043960) (lf 115454224334868) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1253401) (lf 981883685752750132) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 8855419025868775440412) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827023) (lf 122607895248952) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 882798992701292586) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 7895891089861657165840) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 7527172397661583638574) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 747672312182259720) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408175) (lf 945866977925742652) (lf 3408175) (lf 3408175)))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 84122371432583) (lf 84122371432583)) (node (lf 1351139265865924620) (lf 900803493189976088) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 43435743043599) (lf 9298122893429356281928) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681396) (lf 1098955282677465100) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731956877) (lf 783715955829489692) (lf 9731956877) (lf 9731956877)) (node (lf 93694038668630720082395158) (lf 9150666008041444212760) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106505241) (lf 122606955347988) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056315) (lf 134148203937812) (lf 2056315) (lf 2056315))) (node (node (lf 828750302635278472) (lf 918841538850160698) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516151) (lf 981883680853491752) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 122608700719172) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 97862440943666) (lf 3162371) (lf 3162371))) (node (node (lf 1319057) (lf 810727101253877776) (lf 1319057) (lf 1319057)) (node (lf 57730333745161) (lf 7379535397975390371892) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117020816129425608) (lf 828737105475076104) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359035) (lf 7453376426261984362564) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 909834882774548548) (lf 90119)) (node (lf 335877) (lf 927820693310341136) (lf 335877) (lf 335877)) (node (lf 127556839325892) (lf 7600959377255090946100) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315742763) (lf 74772696760328) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328850567594819598) (lf 1080947480969150488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 9298239987019668127816) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114419) (lf 8117450174931155845132) (lf 16712114419) (lf 16712114419))) (node (node (lf 720655664502898824) (lf 918841536836894748) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957911) (lf 837755296490520604) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601495359512) (lf 122608834625556) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980599027) (lf 134148204101652) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 918834384642424872) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1004423676470984774) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 945853784188928050) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3162451) (lf 990902974870650954) (lf 1335443)) (node (lf 127005875364007) (lf 8855247882485865283600) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 8855401024664405458996) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 74774039166984) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 878285499884830736) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 7896017195049270280216) (lf 32439284441139) (lf 32439284441139)) (node (lf 925713) (lf 8855401038958056620110) (lf 925713) (lf 925713)) (node (lf 2023543) (lf 8560280119092047478796) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 117658683621416) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772715033) (lf 9150395794262824747036) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855771) (lf 1044957720237375526) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 990883183661121574) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 1080976073842098252) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369576645) (lf 1117002666804314152) (lf 15369576645) (lf 15369576645)) (node (lf 827461) (lf 1099000919389798492) (lf 827461) (lf 827461)) (node (lf 3375385) (lf 8117450199120411656248) (lf 3375385) (lf 3375385)))) (node (node (node (lf 107761535877253) (lf 3514795) (lf 107761535877253) (lf 107761535877253)) (node (lf 57728185999369) (lf 9150503874056812068880) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 8855364996966898057270) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 8117315066942334484492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112709673787525) (lf 1080971122617221136) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061900174174208146) (lf 7896044216647034552344) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443482309) (lf 122604673466376) (lf 16443482309) (lf 16443482309)) (node (lf 66528440393833) (lf 97862440861716) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84023517546404981246148614) (lf 1116999921649516590) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622809) (lf 7896125283639350624284) (lf 16711622809) (lf 16711622809)) (node (lf 16980353243) (lf 1004413779524010034) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 828755795830571050) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 1135039058432458864) (lf 221207) (lf 221207)) (node (lf 118210990497927) (lf 1135024762163740712) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 990866690986377224) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 945863679390810172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 7526974227183351070744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120960038027460) (lf 8855355999663247949896) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662547) (lf 828739303156154380) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 918841536568459288) (lf 11745239183) (lf 11745239183)) (node (lf 7852171285) (lf 7896134288639582126104) (lf 7852171285) (lf 7852171285)) (node (lf 118211661586583) (lf 1004403881369075724) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 134148203708436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48932092846101) (lf 837769597188259894) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094124085) (lf 900815587817930792) (lf 4094124085) (lf 4094124085)) (node (lf 1585337443753328672) (lf 122609640030268) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8658067569) (lf 990885382684606506) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830105) (lf 702640709391581200) (lf 2214830105) (lf 2214830105)) (node (lf 48933166964745) (lf 9150503890549486485550) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205353373736) (lf 8560054936911655288840) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162419) (lf 115455969345596) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 945863681135755332) (lf 1106053)) (node (lf 1315106070263562244) (lf 1116971880478474256) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 127556839325832) (lf 9150485879449511854132) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943787) (lf 1098953083654209544) (lf 16040943787) (lf 16040943787))) (node (node (lf 900799099506311300) (lf 3416479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 6715398552731947221016) (lf 16040452267) (lf 16040452267)) (node (lf 7583948873) (lf 8855365009061525962828) (lf 7583948873) (lf 7583948873)) (node (lf 16443662517) (lf 891789699281633292) (lf 16443662517) (lf 16443662517))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669463) (lf 963856087935942684) (lf 135802102669463) (lf 135802102669463)) (node (lf 67626206978123) (lf 122610311200788) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 8560054953404329705510) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 963880282359513160) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 1135007169977434152) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 122609103208522) (lf 1597603) (lf 1597603)) (node (lf 3293449) (lf 8560280139982768406578) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 990902975944425546) (lf 1409359877)) (node (lf 1035923583015338118) (lf 7379535378184181071888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768011) (lf 9150566944242804670516) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 828739301008375820) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 783715955024183312) (lf 13624369291) (lf 13624369291)) (node (lf 63225878470707) (lf 9297969744653746339864) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512451469747699730) (lf 9150666037728258162766) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 1098955282677858316) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 136350381572136) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279119913) (lf 7379535384781250838556) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675162) (lf 1004403883382341674) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 8560172046994641551398) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1080977171206242382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412634141899923931268) (lf 981896874993221672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134155989721284) (lf 6124949611188743929864) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326235) (lf 8560181064089500958776) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 4764917767) (lf 4764917767)) (node (lf 3154468875) (lf 9150512881256066826256) (lf 3154468875) (lf 3154468875)) (node (lf 6241755205) (lf 7600959380553625829434) (lf 6241755205) (lf 6241755205)) (node (lf 16175194345) (lf 765688906493804556) (lf 16175194345) (lf 16175194345))) (node (node (lf 7526974222789667537028) (lf 878287699444989976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 7600959361861928157208) (lf 31339638579221) (lf 31339638579221)) (node (lf 16376283332) (lf 74771019038728) (lf 16376283332) (lf 16376283332)) (node (lf 66528306077753) (lf 101159096746004) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429659287) (lf 837768497676632116) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665770) (lf 9298077833243826683932) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353229) (lf 122607492759602) (lf 16980353229) (lf 16980353229)) (node (lf 2105595) (lf 909820588183748650) (lf 2105595) (lf 2105595))) (node (node (lf 10551816850932691550222) (lf 6420151563962208682000) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7896134315035445444742) (lf 1117024657037197352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266164902) (lf 6789149491433807593480) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 107759387836476) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 40134926082057) (lf 40134926082057)) (node (lf 4093992973) (lf 8855139800492854706200) (lf 4093992973) (lf 4093992973)) (node (lf 990904631520952460) (lf 8043708267617806041160) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315731) (lf 891789696731414540) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 981891931351760920) (lf 11745222791) (lf 11745222791)) (node (lf 134152768102578) (lf 9298086838244058185752) (lf 134152768102578) (lf 134152768102578)) (node (lf 999917328870719638) (lf 1004413776973873164) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956185273) (lf 107759387836436) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84628054252200188107210760) (lf 981884785264377910) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 1116988373152940072) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 14966161468) (lf 942187) (lf 942187)) (node (lf 1056881) (lf 1044928579286925354) (lf 1056881) (lf 1056881))) (node (node (lf 270361) (lf 7379400270195359711248) (lf 270361) (lf 270361)) (node (lf 4899512329) (lf 9298276001523035996206) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803301) (lf 801715507710803976) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 134148203937852) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 9003002007648207601732) (lf 1597573)) (node (lf 56628540153895) (lf 7600842263873569800208) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081278475) (lf 8043699249423435006004) (lf 50033081278475) (lf 50033081278475)) (node (lf 1126030764498567338) (lf 8560172030501967134728) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 7895990173451506008088) (lf 131403384971407) (lf 131403384971407)) (node (lf 630857) (lf 8855401037858544992332) (lf 630857) (lf 630857)) (node (lf 16712114405) (lf 8560199054298754662412) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570453523) (lf 98966985670696) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685277862) (lf 1134992876326158364) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765696388745191309338) (lf 1004403883113906214) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846119099) (lf 7453286337776762372134) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 1080973874818842696) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1080966172666970152) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 122609640079442) (lf 7852597349) (lf 7852597349)) (node (lf 3440913) (lf 882806686598266936) (lf 3440913) (lf 3440913)))) (node (node (node (lf 106501) (lf 3391835) (lf 1044950569250914386) (lf 106501)) (node (lf 2751782921) (lf 7896107262643771342864) (lf 2751782921) (lf 2751782921)) (node (lf 8634058123378647646346) (lf 7527172402059630149686) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194287) (lf 76971719688204) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957195) (lf 837759150552727568) (lf 1140957195) (lf 1140957195)) (node (lf 100617462112403) (lf 7600878297068635340824) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 828755793682972692) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931263069331460) (lf 819750800632234030) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416639157) (lf 7527172387765978988572) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 1004418177033715754) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606975708) (lf 1044926379995103270) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 87971467575436) (lf 981902379597906006) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768226848834) (lf 963883575726948392) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927719) (lf 630578720528236552) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 101162318233656) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 9298140877041540218896) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241755149) (lf 9298077849736501100602) (lf 6241755149) (lf 6241755149)) (node (lf 7986913395) (lf 8117333081340843999244) (lf 7986913395) (lf 7986913395))) (node (node (lf 918820095555379332) (lf 810737553325326360) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64324987412501) (lf 9150485864056349065240) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587207) (lf 1004413776705437704) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 107756703416340) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 927848737702264884) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 8043744272225569259548) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135028616763637916) (lf 1004411580903374904) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056439) (lf 93465736609834) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 7379382255796850196496) (lf 1826977) (lf 1826977)) (node (lf 1646665) (lf 7527082325669036064814) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 747672310840082440) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522857) (lf 108857557303356) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79791760605869319544422404) (lf 3342709) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 892989) (lf 810731499300388888) (lf 892989) (lf 892989)) (node (lf 5302214671) (lf 8043744296414825070664) (lf 5302214671) (lf 5302214671)) (node (lf 2007157) (lf 990868890009960460) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 1134996726496591896) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8855419023669752184856) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 122604942622732) (lf 5973401673) (lf 5973401673)) (node (lf 1121531563521933496) (lf 120952453791764) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 87971199107208) (lf 1135014320695902262) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723570810909) (lf 918833285130780712) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 1004418178778546244) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 828760195219259442) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319069) (lf 8855139796094808195088) (lf 1319069) (lf 1319069)) (node (lf 7047159881) (lf 8855256909476329340980) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063176) (lf 828737104132898824) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506487) (lf 127550597431356) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 945864780647383110) (lf 1597575)) (node (lf 10847144907794660253702) (lf 7527082309176361648144) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291233316286277107722) (lf 7896134304032744914996) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8389501029) (lf 909801897425715208) (lf 8389501029) (lf 8389501029))) (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 16174669969) (lf 6862999526919656341528) (lf 16174669969) (lf 16174669969)) (node (lf 630801) (lf 9298140910026889052236) (lf 630801) (lf 630801)) (node (lf 139104664461493) (lf 990868890010189836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161240211) (lf 109964249595944) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 7379508363183486566428) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 1004413778718703654) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 8117396146029278461990) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 927853684363739212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940559313576148996) (lf 927851479636181032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 122610311200856) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 1098979471933276216) (lf 3277077) (lf 3277077)))) (node (node (node (lf 565253) (lf 3408225) (lf 127550597431384) (lf 565253)) (node (lf 57727112241161) (lf 9298059812248247402512) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241755211) (lf 8855337975369133785142) (lf 6241755211) (lf 6241755211)) (node (lf 16040911023) (lf 6567788564747913576460) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 927831143100301328) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213598867) (lf 9297978751853001097240) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 9298276037806919712880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 97860561813524) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 963877534318641198) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297241) (lf 8855337961075482624028) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389369933) (lf 1004403883919212594) (lf 8389369933) (lf 8389369933)) (node (lf 139105000128732) (lf 801734196187250730) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 120956816408716) (lf 1135024762163740739) (lf 120956816408716) (lf 120956816408716)) (node (lf 118211393167559) (lf 1135020364117164072) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 747672307484491784) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 1044936275868319800) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 837765199679471754) (lf 702645107438092312) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793849541) (lf 9150666026733141884986) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986896979) (lf 828739301277106188) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 837759151089598488) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864341) (lf 8043699234030272217112) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617969311018801217558) (lf 1099000913752653832) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 113643749955258445145505848) (lf 5906071572) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48929945346069) (lf 1080962877555081268) (lf 48929945346069) (lf 48929945346069)) (node (lf 137451504287914) (lf 9298140883638609985564) (lf 137451504287914) (lf 137451504287914)) (node (lf 761945) (lf 122607895412792) (lf 761945) (lf 761945)) (node (lf 2023647) (lf 891806191956049962) (lf 2023647) (lf 2023647))) (node (node (lf 1237135) (lf 8043465042451602014224) (lf 1237135) (lf 1237135)) (node (lf 5973286983) (lf 7600959373956556062766) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487820872) (lf 6789167505832317108232) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440943) (lf 990902974870536252) (lf 3440943) (lf 3440943)))) (node (node (node (lf 110510650499207) (lf 3424633) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 918817891967893528) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 8855419050058031251528) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316468) (lf 7305793435686459179020) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956873) (lf 810737553593761820) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855654) (lf 9298239960631389061144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882073) (lf 122607492284436) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615707) (lf 1044956066809085972) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165808427144) (lf 963872585778118714) (lf 101165808427144) (lf 101165808427144)) (node (lf 516143) (lf 1080962874132037672) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1099000917779185732) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 990889780730888242) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 819734300642836496) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 7527109350565335220276) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465800) (lf 882780298319200264) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391803) (lf 891820484265033796) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 8117477227315245695044) (lf 155655)) (node (lf 827433) (lf 963849490866176016) (lf 827433) (lf 827433)) (node (lf 110514207752328) (lf 7896107282434980642868) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449960523) (lf 990866690986704904) (lf 7449960523) (lf 7449960523))) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 91277957943849737030778894) (lf 1116976278524985368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092016033906830) (lf 9298276015816687157320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 8560172032700990390284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 900805692213231644) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 122609103093780) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 765703200144965670) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 1135009371618508858) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 963870381587218472) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 122608834936902) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 990889780731117618) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3277139) (lf 1044946171204403274) (lf 1597587)) (node (lf 127005338427527) (lf 9150395787665754980368) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410282221707) (lf 9150548929844295155764) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 8560280116893024223240) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 734172510832263184) (lf 11476787339) (lf 11476787339)) (node (lf 30240126951443) (lf 8043591147639215128600) (lf 30240126951443) (lf 30240126951443)) (node (lf 12396716463577138528272) (lf 9150548944137946316878) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8121147495) (lf 990868891083964428) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944596496389) (lf 117660831105064) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136297) (lf 9297969746852769595420) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407790235) (lf 122606687453222) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419804) (lf 1044926379994873894) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 1117004870861127756) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490495621) (lf 1135017065582231592) (lf 13490495621) (lf 13490495621)) (node (lf 16443580645) (lf 127558314983528) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 8560172056890246201400) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 7896134284241535614992) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 42336231399437) (lf 8855401025763917086774) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 8560036924712169029644) (lf 7584211049) (lf 7584211049))) (node (node (lf 112710479126669) (lf 1116999919636250640) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 8855274908481676066840) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134155184259268) (lf 1004393985495842824) (lf 134155184259268) (lf 134155184259268)) (node (lf 66528440295513) (lf 1044932977064558612) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10268893331) (lf 1135002774548742190) (lf 10268893331) (lf 10268893331)) (node (lf 1116994424628740248) (lf 8043699236229295472668) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14832853149) (lf 1004418177570586674) (lf 14832853149) (lf 14832853149)) (node (lf 1007727) (lf 8560118005998136262698) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 1135043458626453624) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 1080983764853276712) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1044909887320129544) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 107758045659196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 22541666230281) (lf 22541666230281)) (node (lf 499755) (lf 7600761203478323494936) (lf 499755) (lf 499755)) (node (lf 990904631520952460) (lf 9150503904843137646664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662515) (lf 8560117989505461846028) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 927848735823216664) (lf 13892722831) (lf 13892722831)) (node (lf 93091568025198314593337364) (lf 8043708241229526974488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164759) (lf 122604942229516) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956283625) (lf 909834881834975252) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 48932092846089) (lf 900827140072210486) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064504349) (lf 918829986595848232) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 14965997628) (lf 843877) (lf 843877)) (node (lf 1056893) (lf 1044928579018358826) (lf 1056893) (lf 1056893))) (node (node (lf 2214830097) (lf 6420169578360718196752) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 9150512897748741242926) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 765686710691774472) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309875) (lf 120952453791804) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1044942872669519940) (lf 1138821)) (node (lf 1368103) (lf 1134986279256391696) (lf 1368103) (lf 1368103)) (node (lf 127556839309448) (lf 9298059832039456702516) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846250187) (lf 7305793433487435923464) (lf 16846250187) (lf 16846250187))) (node (node (lf 900803497552822404) (lf 3441021) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745419407) (lf 6862972505321892069400) (lf 11745419407) (lf 11745419407)) (node (lf 925775) (lf 9150512914241415659596) (lf 925775) (lf 925775)) (node (lf 139104933028069) (lf 7748542315054057996300) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 981870486713860124) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 14966161428) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 765703203366191142) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 963880284506996808) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 900822184887795752) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1004423676739420234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 990889781804892210) (lf 3326217) (lf 3326217)))) (node (node (node (lf 73733) (lf 3490135) (lf 1044946171472969802) (lf 73733)) (node (lf 1035927981061849222) (lf 7600896307069098344464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478226456770) (lf 9150666023434607001652) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194347) (lf 76969840640012) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 810737552788455440) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158069854226) (lf 6863008534118911098904) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12470512453668770955282) (lf 9298239990318203011150) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 801731996492808212) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182836931263069331474) (lf 138549404860456) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279119897) (lf 7600896313666168111132) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 122606955495466) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 891803992932794406) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 1080977173353726030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 1080976068271767592) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 909828285704781880) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 7181033515) (lf 9298086833846011674640) (lf 7181033515) (lf 7181033515)) (node (lf 7315497029) (lf 8855337977568157040698) (lf 7315497029) (lf 7315497029)) (node (lf 17248952553) (lf 7305676342096147333132) (lf 17248952553) (lf 17248952553))) (node (node (lf 918813498284261508) (lf 89620398538776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094074931) (lf 7896107267041817853976) (lf 4094074931) (lf 4094074931)) (node (lf 134155184259268) (lf 122604673794056) (lf 134155184259268) (lf 134155184259268)) (node (lf 66528305946681) (lf 990893079265738772) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 900827139937992756) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 8043708243428550230044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832738461) (lf 1099000916571226162) (lf 14832738461) (lf 14832738461)) (node (lf 2105591) (lf 93464394432554) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 6641512492847125954576) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 1135039055815114792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 747672308961034248) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1098986069003108412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79790579942186610048679940) (lf 3178869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315365931) (lf 9150287705672744402968) (lf 7315365931) (lf 7315365931)) (node (lf 120960037978252) (lf 8855365006862502707272) (lf 120960037978252) (lf 120960037978252)) (node (lf 16846315699) (lf 909804095509331980) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 1080971123154092056) (lf 13892706439) (lf 13892706439)) (node (lf 134152768102578) (lf 8855401009271242670104) (lf 134152768102578) (lf 134152768102578)) (node (lf 1108007568553951382) (lf 1004418175020449804) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 990902974870536212) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715094462601) (lf 1080963977066709046) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570860061) (lf 819754091852234792) (lf 68723570860061) (lf 68723570860061)) (node (lf 13060808272824844976194) (lf 134155384815676) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050873) (lf 828760191998033970) (lf 17249050873) (lf 17249050873))) (node (node (lf 270353) (lf 7526974222785304559632) (lf 270353) (lf 270353)) (node (lf 57730333745221) (lf 7379517383576880857140) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388489) (lf 9002812823478508863496) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408183) (lf 1044956066809086012) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1044942872938086468) (lf 1138823)) (node (lf 30239724199943) (lf 6715425569931664982032) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385855918146) (lf 8855355988668131672116) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389501035) (lf 882780301003620360) (lf 8389501035) (lf 8389501035))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 8855220865286147522584) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583932489) (lf 9150548943038434689100) (lf 7583932489) (lf 7583932489)) (node (lf 136905641205941) (lf 909804097791148044) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013723795) (lf 100066497314856) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 7527055294175667142684) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733439179) (lf 122606687060006) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 828753594928267302) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 1117002669690388552) (lf 12550627467) (lf 12550627467)) (node (lf 11953940561512800755778) (lf 1116994970222805032) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258181) (lf 1004423677276291154) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 101160975827000) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 8560280157574954451026) (lf 4630618117)) (node (lf 7046766631) (lf 8043681215233716191248) (lf 7046766631) (lf 7046766631)) (node (lf 8634058124478159274122) (lf 7600959378354602573878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 1044912086343385100) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946296333) (lf 900809545336029200) (lf 1946296333) (lf 1946296333)) (node (lf 102816485367955) (lf 7896026202248525037592) (lf 102816485367955) (lf 102816485367955)) (node (lf 16309248211) (lf 9298239994716249522262) (lf 16309248211) (lf 16309248211)) (node (lf 16577880279) (lf 93462515236884) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 837765199141748782) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 7600959364060951412764) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369947) (lf 122606955724842) (lf 8389369947) (lf 8389369947)) (node (lf 140754468946164) (lf 91266713583654) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 990879889489084556) (lf 1080981571400237142) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98530627489893313900199942) (lf 981897974504865832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 8117197971152999383048) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 1098979471933505592) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 9150666003643397701648) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315496973) (lf 9150512904345811009594) (lf 7315496973) (lf 7315496973)) (node (lf 8255348851) (lf 8560054939110678544396) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171471) (lf 878300893584719896) (lf 1171471) (lf 1171471)) (node (lf 4094107701) (lf 9298059816646293913624) (lf 4094107701) (lf 4094107701)) (node (lf 48934106587159) (lf 1004418174752014344) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950943288) (lf 108856349261844) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 963869287243235380) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 9150548916650155622428) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 1004413779926663224) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 1098971775351881770) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 7526956208386795044880) (lf 1269911) (lf 1269911)) (node (lf 4899528773) (lf 9150395804158429397038) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 8117315064743311228936) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 1044943972181000252) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014209030) (lf 3252619) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 892941) (lf 819738698689347608) (lf 892941) (lf 892941)) (node (lf 7449731143) (lf 8855401035659521736776) (lf 7449731143) (lf 7449731143)) (node (lf 68727597867061) (lf 1044912086343712780) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140957193) (lf 1135014318682636312) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796967) (lf 9150566928849641881624) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 1099000914021089292) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315186360) (lf 127550328864788) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165808427158) (lf 900822190994817082) (lf 101165808427158) (lf 101165808427158)) (node (lf 8389107741) (lf 927840484519739432) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 122608700555332) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 9002839868166017318962) (lf 2105593) (lf 2105593))) (node (node (lf 10805780625) (lf 9150287701274697891856) (lf 10805780625) (lf 10805780625)) (node (lf 5973286921) (lf 9150404814656219037748) (lf 5973286921) (lf 5973286921)) (node (lf 1117024664621465828) (lf 8117396129536604045320) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522871) (lf 1099005860212703292) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 990900775847395398) (lf 1204363)) (node (lf 10847144912192706764806) (lf 7600869285471334072336) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 120410416455883) (lf 8855364995867386429492) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389501005) (lf 8560199052099731406856) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 10939293736) (lf 9597722763) (lf 9597722763)) (node (lf 1974417) (lf 7379508360984463310872) (lf 1974417) (lf 1974417)) (node (lf 7583932433) (lf 9150666036628746534988) (lf 7583932433) (lf 7583932433)) (node (lf 16980549813) (lf 1044912086343942156) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161436819) (lf 112161125400616) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 7527082315773431414812) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733373595) (lf 1004418176765280294) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 8560118003799113007142) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 927853686511222860) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 963880277192015912) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 893029) (lf 14966161496) (lf 893029) (lf 893029)) (node (lf 3293461) (lf 7305793459875714990136) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 1099005860212703320) (lf 9463472261)) (node (lf 3825541129) (lf 7600977371862391160848) (lf 3825541129) (lf 3825541129)) (node (lf 7315497035) (lf 9150485880549023481910) (lf 7315497035) (lf 7315497035)) (node (lf 16040714415) (lf 6789149493632830849036) (lf 16040714415) (lf 16040714415))) (node (node (lf 112709673787531) (lf 927848735286345744) (lf 112709673787531) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 7379535382582227583000) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832787653) (lf 122606687084582) (lf 14832787653) (lf 14832787653)) (node (lf 16577650871) (lf 882803388063301652) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 981880387217866798) (lf 3691175955) (lf 3691175955)) (node (lf 12416622745) (lf 9150485866255372320796) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 122607492366386) (lf 6241755165) (lf 6241755165)) (node (lf 140754468896988) (lf 828755793951522858) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 120957017759884) (lf 1135024766928781398) (lf 120957017759884) (lf 120957017759884)) (node (lf 127007486189767) (lf 981902372551442472) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 801715503818244104) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 1098979471933669432) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422562) (lf 6420169582758764707864) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713566560397) (lf 9298276008120105762874) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 7231952416195958210572) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 900809545872900120) (lf 5301985295) (lf 5301985295)) (node (lf 4094074901) (lf 8855355973274968883224) (lf 4094074901) (lf 4094074901)) (node (lf 12618104419557713788950) (lf 1004393985764278284) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955257345633878072) (lf 120952453562388) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48929945346057) (lf 1116991674574110772) (lf 48929945346057) (lf 48929945346057)) (node (lf 137451504287898) (lf 9150666010240467468316) (lf 137451504287898) (lf 137451504287898)) (node (lf 8657805401) (lf 1099000916973879352) (lf 8657805401) (lf 8657805401)) (node (lf 1958111) (lf 909820589123387434) (lf 1958111) (lf 1958111))) (node (node (lf 1826967) (lf 8855121781696298680336) (lf 1826967) (lf 1826967)) (node (lf 7047028807) (lf 7896107279136445759534) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 765686707470549000) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457327) (lf 111057922768956) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142112669538808283150) (lf 927825091356852248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998051014) (lf 9150566955237920948296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936101522781798452) (lf 7453367388276404027404) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940489) (lf 819744752848519196) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 9298275989428408090648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 122607894986772) (lf 8120901705) (lf 8120901705)) (node (lf 8389615675) (lf 120953527566356) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 963877535123947578) (lf 1269787) (lf 1269787)) (node (lf 1515681) (lf 1116991671687872552) (lf 1515681) (lf 1515681)) (node (lf 1892547) (lf 1004413780866187334) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 1044932977064640562) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 837748699420753936) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 8855274923874838855732) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621449416) (lf 891787497708158984) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440955) (lf 8560181070686570725444) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p36445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7fc8a050dd867e447a113c5cb21b903b60768226a1b30e4486c50db8722436a872c67121c9430e1c890c2a1230e1484850bb86f242ea866c391219942b61c390aca0ff0e3483f50c18aae4302243c55b090d09760ff825c84c307fc130425f83fe097a1d6c38d075914a62ab8528886f0e4421b4431872210c2217c391085d12062ad848088ff156c23f44858ab61212117c1fd045d08ae0fe822a846307f4118426383fe098a15fc201057d0b0e10082c2897b0e4c25e422983fa08a21e8c38f07a113ce2ac84f289e3156427844ef8ab213ba163c201058d0b0610082c0858b0804162426583fe09921e9c38f07a50f3e1c783ce87970e3c1e543cd871e0f32219c391086510d61c8843489d7156427544ed8ab213b28b4c63320b114c62ab85308a5b155c296452b8aae14aa297c5570a5d41461c89050a2c70e3c8b4513f867a458a88bc1ff222d16362c6913ea11b156484641bf840206fa839c1fd20e546162d386a28f4f21fc3d35183a0b608bc2e0840a845b172c11647bb8f7607328c0c13322ff43f41ce517d821e451a8bdc5a70bee45e62be86a2905f211441747f190fe1fc28bbc18f036945d601d91738cfa0e744098872a2e304348a3516f853e289a8b6c28b014e09823e9c7d90fa545ae3cf8872a2d301842e583d2a2cf03b40748028873b0e141ce51658afe007486751638d6a45860a58316a1ab126c86a515f829a450a8aec19901c2078a3dbc8090f6d456e385835ca2b3095c1ae51578b8217ea8aac6310c5e163a8a9c14b062545460c58028a29f20fc43ec87f10f945362e085f6a29729bc1b58ac8a2931d3c3aa8734a28f0e1401d813121fa0e728a2c393071a13328a1c5590d760f0c27851418722184c2c7513f8afe0074117513d83aa077c0b9513b802a007404451398032022289bc2c7005209540cb8360a26b1d4439d513380aa08ba898c5c90b8a1d82897c70b06bd42de3b890b6a25b1dcc1c1512b8b62012c2f0912980ea449e42c878d90721e32892c1f702f5448e18c814b02a6023a890c1fd0b8208aa88fc1f90705447606c8284a2371c2c1b05119831e06ea88bc613015e098a88ac7630cee1caa889c5970bc1444631e86390b1d443e26a85049c5b443c0b381631c59443e73281611c6944361f9859707393ad66ee8eb502c63d12885c7550e9a1bda884c7650e55441e0a684eea20b073c0eb8174a2071994264439f8b3a0e7a409c83910251e7e41c879ea203193c3268760a1ff0cc433e50fd902a1e8640387a0a1f715ec2be8716a0b7172c82d50f98eae1d54112831b03ba0a5a113c757044e0a5a87bc7730e7543d6445888d10c943ce1c2844f0b3a0e6a878c65b021a04c415787e50f3143be382876f0ec143b61c7855b0ab20f4a376c6e50dda1d82875c16302611f9644287e4a1d3039c08250e7847e08d478c417d8b46167c80c417982f207440be50e5823e12f217fc37b05fd438e3c4880ca1c300c41cd50df871e016c07883d2845b07f4030829104594376181905aa1b7029421850d98322063421850d78ab24184014818b03c54356252848f147d1f6644b87d8a1a720f43d8c88d0f6143462819078a17f1aac85f47058e0e1c142c740d58c161902068c0d1001e0352867c1fd045943360528432a0b707f482d50cb8b4e1a442fb50c98b4e1bac2fb50c78e12152c39d50c5830a1452241c55b01e2120a861c0a50869430638684b70a59210e4228842a17f0dec1088627050a072418050bd829607e419c817aa1771c0c0c3834ea1731c4c85bc62f0ec142d62ab87150ec142ce3488738837f19c408f82c2837b06f40e781bea1630b540868132a15f166410650ad8b6e013c1dd50ab80e6221e3e28789910e1e2237cc70b0ec11bd637c874f0de942a641588970f49429e3be880a872f0e141cb50a58e3e19fa851c2771cc9428601f80ff019d427e1c2839ea13b07c40bb509b901e217643b885ca13309ac7a250978e4219fa84acfb504ea3e5a3c0c78110e219fa849c6bf02ae0c5a40fc81f110a202a848c5a100760e7a847c10f0265423635f815709dd422e0f481cd0aca1ee444b883aa1130e2c32c810f095d421e09990858f921e76430879ca107073441a888d0f75420637086e70ec141fe02183aca0fb04f4354816d0dba41ee3d58845110141e61bd813b0d560c0483bc6dd0fda225c43c50758e1214b2049c0a301950246049800d012141c61c89070a0e71704184805d045d41c630980af086541be389835c9043028c144826089d313a436047cf8fca2214437473f90421f3a241c63f09051cf639e874d0e7d41b602f8028a0d7196c15750698ab6120a833c2890541205e442881e8efb1df440b4821910a214a40cc81910411fe60a681e28f0b1e143fc48278f02209a42ac5b107711dfe3bf885490331dfc40c47d1910e1f42832c7690db1418e44287ce8f2f21ac3cb506182a20554014505f82a6053c014505d8292051c014505b80c208ba82cc557083e120a0e5c1cb038e1bfc1a8872d20af1fec44b8888a0ab02dc07c505395c213e464b5051831a064421a504d88b63f0a7bbcf7720934134824504f9cb60b4c73d504d85b60b2c7c14f7785ae3dda825c18f06bd41268248f7785c20b3c7bb50499ede0b4c7ce5047894a28c2822c49d14710e661c28398806b00bc01c80351b55) (ReplayFast.packedGroup 6 0x1e445928aab01660a7c61781fb12c2257c0f4849b0eda123c60c8c21018a02fc2ad80e7180230cc3b9912d053203fc90b8b7f17ae078c0bf8c2723ea30b41b59202a1630f042404c2d8c4e06bc70387af0f66090c11a87d910a20a04135864a984f126c8ca4c01853e30bc2a083770c323fc414f8c2f091e3084073849b183212846068461090641a4240863b078203fc8678b7f17ef382c11a8f2895571e4414c8bd7053e30bc0fd8b2512c2257c24d84a1091e30646068c210ab6039c874808700fa020c5558c33225a0d1c2a683a108ce107c2108423185a417c01482610a72078c0c98c0106d6092c7a84aab8f220a7c61784a1181a07ec2478c2121d2126c60c80e7010e2aac3b6829917ae189c592854117ee0ddc30c8e75235209a461681cb235a30025fbc76703f62c9424d84a1091e30646068c2101ce43a40438aab06ee18648954791964a289c0f384a5185e486c6198bf70f211e4e3d881ae8f23289c59284a5185e1de414d8bd701b2486c61983770f262dfc0688383092215046108c27238621dc7038791007e20cc06580eb2161470e5bf8067048608d45558fef23863c92613ca270922308431984a3181a0344230906908fe19440ee83bd0802309c0ba8aab00ce13e4702521b894a30bc3bc896112be128c248849d181a308460c86330ca217a42f7870524351e4e2528c2f03ce1e4c5fbc1d303f22aac2518491093a1d9c2a08c0d1842306431990b1090a20cc1de883b184e13e42b24793816e0ddc3c985411ce91e4e29984a5185e0a6c5eb80d906ee02dc0f384a3093a303460c8793094a30bc3bc8377016e2dfc14d8bd7070636cc0338aab06722fdc1088e4124474484910d05b0819487e0a58176a43b1dcc385921b8a9a1cea8edc26104ba184c8ed52198782121290bd05d20be0d1a90ac7710e75484e2a6846ea42347a41ce520f83e60204014920d831606d286bc0c321ad47c60c191f0a417062c0c68028a3e30dbc8f8520983e244140da5207831606e2902c74f0eaa1cea901cc0124031c2c39d51ff8d6e1d828fec70f06be19ae3358760a3f718b4141511983ea44628fcc5e10efe1f128fbc75b052d47d629985390e761c2461651f3830647c637f83508ff315643fc51ef874211928f6c3a1081d46d60c891b4a3d703240db51e98f9a20528f3d05f0631479638a8530a3c712c429851e18d5a050c27051df80220b0a15ec70f03260af41b151dd90661eba8edc19b0a5d47663d887ba91271cb43dbc7b71125394e72982771ed146868d08282a3af1a2439a51d58742101a28ac1870a29474e2a791a2a3a30e8423451cf83a607740ba51cd82960c628e5c5c1226d472620f8464a26f0154867479380ca21dc3c987b1226e06ba8e3c41f0a5547162e090cea3870ce489051c1827a05b28dfc1910a5d46f62e583d0a377076408251b9830a14ec37e8514a36f201c44851b5883e14ba8d9c1f1036d46c620f8482a35f0ebc203519190c61f643fd91910505072e37f872d039622243ec8282a35b107c8d5c19b0e2a14ba895d12b235307a42a081850dfa1cb44488843100e159428a84f90822309c8d3c3bd090146961de84850eb613c28d1c3a108dd46863a38350a33f188c141519da1a606ba8cdc051011146662d385faa32f060c0d751958a9a30628c9c0a501a546460e38350a31f1ee404642858c5a0a128c6c5c12265462e4138810a3131bf428951878aca1cb48c1c84f1079457606381b6a16318cc8b490b120d11ee6028805303c5002e00587b8a26f0614895c543185944760e68848a21b18cc24250eb807e032c870c017011143462d09172a18b07c40ba50bf818200a285bc6330ca142ce1de84f0a16330b420890a58dfa431283ec76720f315042b25055823e19c4162489d840244da44dc1fd230522661f3912a912f0c9c85f489589fa41f2446c02d21d5222e1949078910b166c852487f8652434243bc1e720a921c62ab915c90d700c488648698e0e42da430c37d22390e7e1c2839e90ab0e148704845870e215241cc03b216120de3b790b2904307fc410428386fa0a0a1dac38707690eee1c383ba86030dec180428586fa0a1213fc37d04fd106e1c4841a85fb0dec17e42fb86f60bea1a6c37906990a1e1be828685030df4140439b870a0e6a404c03b073112b61c584ac876f0e1c1db43b9870e0ee2255c38b0955201640488048fef20243fb47e390121f8a3eac8090fa9073642281cc8f6b21143da4807908a20da3d5c8450f5506264038188828b201c0a247cd900e1f323c7c8070f1d002e41c800a90a321ac43447df90d61f7a3ebc86b0fad1fae43f87ea905b21fc416484f911a222a41ac88d10691ff644687fc8f83225c3e04783912e1e0a419c897106520ae44b882a8ff7225c3fd47ed912e1fb2426c86110e120c64308830904721dc41147bd910a1ef23bdc8850ef5209644288248e9722743a5484b91321d2a424c89b0e951f0644a874a8b7321442dc456f909a15ba3dfc84b0add1ef6424856e8f73213c2b741cd8f8207323d6c7bf03991e8e3de81cc8f071ee40e641898f5a06220a2c7a30289002e3c1800a8ef71dec005434f86f20d3a1a8c37906a110661c48418883b0e2420e44178712105a257c38b095d45b60ff916ca0eb155c83a51358eae44d2899c1fd2265441e2ac9106a283)) (q (ReplayFast.packedGroup 6 0x43929aac2f5055d4d4e172820ca6a333ac8b18cdea4d7015c1e6472f8ece1cba934c71503360d828dec0612379498e9359269166d29ae9318a6aa69f1dd437b46f98ee21be24b0c9610bbd46ee0e791ba94a7140c529534d8b2a4b3a9a5c34904c54d26027821ca68f170499853458512433a9a1c2691bcd4d062df83cea67f160c131533d8eea1bbc99dc75b0ca14ce6144933784c24cd62bd90cea667184c21a509785c6425c0d288730f3e423a998c303045d4cbe3858736a65b16cc914532b8b620f9c2f0532987f219242ef532786060b0a992c7a102614c8e0b18e1ea6431a7439b531f815a02bc1b052658d7e499298ec3cb07a6015c20747d18fa21f1298dc36f0cfd4c66109821500154c5e08a865f095d316e0b180749667316c29c8b32a5a71184969531590264242989c16107e6451a988c67d22d604ca987c011003e033a986c017019d4c2e008801f01994c26008801f01a5425e32c9096a60f1b3433e449387f216c402585df00e6124c1dc530587ce4bc2981c5b10c920f7c2ef530180e6449c2ef52ff8b62177a40cc81908354bf60878130a5f708348f4839aa5f3160c13252f785b6083297ac031073a438c03952f38efa202c1ce5113848a00c440a880d0f1e1dfc03a832922254bc60258074a5df160c35152ed807a4846908820ca5d7012c0b08074a5d3184c0578264a5cf18143de5257a0a6495c56d52e58c12106a829c4d309ee414a96fc59505aa4b7a40dc4ad104e206a8fcc59923f242ba971c53515ed294e52984f913c122662ca86cb11314b8606f81cca10b04341689084a5bf196c96752dd8b96018411852db80720b640b09084a5b317cc37752d7802e033296ac16700e94b4e28b90c2a5a3015c1e852cf8d9619f2966c11f0ce20b1a965c403259301041d652c78c4e0a043f1874a8f5b1f7c3d652c5a2d604c287fd0ff02614b0e098916b0cf94b0633382c0a57f1b2c3c852bd8146097295dc039210b04c484290aea5730f9c2d8804b07754ade01c92b58262421410652b387b616c488952b1807a49c2957c5bf07a14ab632f811509594aae0b28130a5532a9c29b8aaca54f21343e452a58cb619f2951c0550451137e27e84dea5430de437f87c0a53f4a7c252848f14654a7e51c849118dd4a7658e8c0f06de2fea94dc4a30916291a335c66f0cd54a6637f872ca52f16ac83f5295829a05d2949c0a9013e11a2948c02f047e168c16d928f80ea4a36443820ca5170124018807521c60e62836c1e3023241b2944c19b0e2a14b2943c76f0d221bca8c1c76723054a1607080e300514a0e040807b00514a060c186ff069d49fe35e831a82871ab40a18300a3e70ddc12591f2a4fb15040d744df827a1aa426f527b8fe21ffa93cc2a324ef19d4178527586da14dc7f852739512186454252718b4a0e72401c18306de200a449c36f1125200e40191f2908f1fdc423526f8a0613e465c4ca1a0be00a415a8316992332442478ca0a4db37ec0b18ed0a4834904250848f18e149ae250848b16a149a62478b3ca4bf13fc28184f709d62b3a8cec1e9030a14e48ce8564a46307a4918525b865204ec3558300a087496c7de86cf2085496e36586d31f7d222e2eb888a9c6b496c92f41ab835206ac71a5267a4ce49a427b8c7f0a6e321a934cb390a8231ea933c4ff09ea32cc29b8cb8a4b7140492d526582ae13ca931c53714e149860f6816ca4bf497463c8503159d497627b84f915a9496e27f84f515e1496635486d8a4af140c8294119823a04640f1525589ee29a2929caff09ee2bca928d0291d42111c8084b5d8a7a14fc29a8b5ca49f186c57e524d896213aa526c49d09122932925c18f03c548660778633243149260c78360a48f0644212852ea48b153c921c0c9075611ba901c54f23d6480c01452419906122c656523f8eda186437e85370e592c961308637164948f691e8a57092232b291ec4a5091e293291dc63f01e212128a8c14322a11c0e060842308cd14563818514a47348e4526848b147548e6251849118e148de244849d092a28ca919d23314ae126c5225235831e44ba919c49d094a327a617cc2f0336476c1b0523183061c0c29c83511007200c0d745ff874215348e445fd8bfa15c42ff522f82861ab40e687f505fd48b601f80caa45712c427752298092087a913c1c506a1489637e872ca437150429e8b4aa42f053c1895203831606da8fac2a52175470e3fd90baa35b055c27851a9829a13c28c1c56523061caa0e5c24b0395465615f82a51ef944ae89584b10eaa14b28b7c393072214aa85fc54f03ae05240a391b323d642fa8a8c6ad05fd44ae258852b09de109c8304c2f884e06642974c19983205b2616c19503c530863db81ae90071ed4401489383061bfc44981ae98331e9c3d1478386f21fec3c1834f026e0a8c18b4c0d83b214ba513c4b1211925863bf880c92bf063c0dc47918f220a7c61747918f2207d43c88c2d185e289c24e8c19225603040648491184218cc2518c0d12c2257c3bc8383242e45440ec81b8a2a3156c24281e307824542895c791185a06f2617cc2f094a289c3c88c2d09363064619c0c7037930b66168c3322dd30b66168c19093630ba619cc2d093a3062616c54f0f21309e3cb80f898031ee40444bd7a30615925bfce07046a3c92592c61320d12aae25484cc8f23) (q (ReplayFast.packedGroup 6 0x5ec37b816715f21b4c56a8c970cce43b48b1840b07422b8426292e3271943b60ef875d1a360c6487680190585414e9d580650b6216cc0ef875303aa1d742e7935502c605d48298c970dde1b2c5435053a6aa143c33382df0b6616c428782c90b5e15642ad93b71a360c0c161801926612bde2ac855b15ed2be616d850f8b6216cc287938e8fcf0104653455f84860832287c5b10b661f9c64b855f20a6143a2afc5cf071245d42d885b30fce325c36592bf0eba173c3a986ef0abe16bc9679395097e2be49c6539583be07540ba833726ea44cc68d52cfa2ea16c42d987e7192e1b2c2b3856b0cfa21cc3cf93bd021e4efa8bac7e70abe16c42d985af259e4d540b19175099a4eec9ba937f9a364d7602a9330a6ab173c1c450538d96159c2b59052a59f15642ab85cf072643941c491758b6216cc3f38c970d96159c2b5867d10de1f942d78163277645d428793751a36350c899810d26a945d636585670ad60fbc8ba47e78b6216cc2b3856b0b5e15642ab87e7277a0e4c87284c30cca4e5428784bd00760fbc0838019073a451c876880b02c6346c6698d430fca4dfa3f3c55f0b6216cc2d785cf259e4d743f3838902b61efc3c8816327764dd468d833b22651f9e96787e727814f0e3c4879aa78316cc2d893bb07f6159c2e7802f048608343e5879f0f1a01d400393c08fcf157c2d885b30ad616bc2e793751a3644cc02a933105ea350c08a82af0fce1e7c9e0c389277f00e4098535da59e157c2d885b30ace15ac2d782e9272a00e4087935d02621e643ce87e50f92083412193bb26ea346c6a1937fa6aa44ca9aec15b02c64eec9ba80411a36358c02a8273011203fc9a852cf8ace15ac28783ef272a043c01d9147073a202c412937ea58b4edc6b1521190ba18828b9c03d07de48422afc5cf0abe0e22829c03d22e5157e2d985b11a2a4e3c369875d0b9e1d4c37b81df0ab207542ab855b02ca05dc479855f021e04349de90e515ef350c8b18d128abf077c0ea81770b6216cc9c78d1502ca1d742e787530dee1b4c2ac8af109ea2b542ab8af70ace15ac2ad91470a1e0e84829935d0a6a157c9c690db098a4d4464b8033258a4b3a9dec5590ab6347c8b18d80a77715642ad8cd322c6331a95fc6750b6216cc3a9875d0b9e1bbc95f938ea77315642ad93b7a2c6345a68ac5590ab635548b18d14a6a315642ad9350a76b418c3c353af846e090c66353ad8146098288ed11d1b054e4e2ac855b24d54a3e07f80889a1b012494747bf8ab2136627b850315490e2668793af1ad6343426c8d6b0b324e4c9ca8d11275a0e243df877f0c9217743658d0a89b335ac686939309b14e5e0528436a727180c3028d0726de33ea686d3971a064e4c68544d989b234242608d0c89b335ac26c8d03098a343668693b38aba342a9d8c5570ab6117c86d44d989b24ebe683936f04d633ea26cc599272a0e2c01e84450736202c3de865f19fa20343bf86490bbe09ac67d8241046e090c67f8cf909b233129d6c5590aae196432d92e79a124d5c67e4ced87c60f6c6bb4ce199c24dbc6764da58b264b9a392cda91b4a1c946b74cbb9b2214246cc4b6199762d829d5c5b30b624e3a9d4d36f274d4e5e9cb83db1a0932ee29c8cbaa74f09dc1348d38a74b11cc9c2531b86ce4c6a9d1c3f310a908762d98049047a08729cec59727394e8623984d515c94e7e13b82731ad9444e1f99112a73b0fac1cd517387de45ca9cdc4bf1a114e662348554a72f15642ad83d507e60f3402b8cc4a72b15642ad85b30b6233e48b18d04a7270fec1f18cc526ea34129c8c539167d326e2ac85571966326c27a83a118fd44762ab855b07be11cc6364cd599aa1b343658d5a99ab36843698d5e98e31b2c6c6456199aa4dd46bf455f8ab2156c2d985b11a3a458c6bf450f8ab2156c2d985b10a1b34648b18d7089b301541818289045111ee11b85e088f315642ab855b18e231fc63c847b08f215842af850f0a1a136c26c911ca71f15642ad8d2122c6360a653c055011d325e2ac855b1a52458c6c444138ab2155c2ad8cb318f2329c1d08413192d4e362ac855b0b6616c469191631b094c5e2849316a273004489c538b8ab24e262478c76a70f118486d5385809e16dc1dc53838a06329a9c0c1ed0ed615948a786dca6ff13e42564da7866222526b5cda704ea35aa9bec05721d94dee3d0812c882f180c2248509082d4dd62ac855b26e94de63c08810a6ef4d94263537580ae0ffc1e653738ab2155c2ad8431085e007c9b8c58309794c969928814a6df155c2ad936d815e184c21b536b8cce0b129b3c01701954d762ab936708264d729b3c55b26cd4da6244848f15bd037656c849b15d1036e06d80dd0ef54d9e27b8aeaa553155c95453658ab2155c9ab53638ab2155c2ad83cb079a15ec00b8436a6c31d643a98734a6bf1d643a9873aa6bb13dc57b516b821a196c2d18039026245ac33f4af983aa076c2ab8af70a7206e45374a6b94d614e42a08af8a3f7037c8fd535b8eb21d4c34f873494a315642ad935b194a4d742488a50a53715642ad8ae5091e2bba51ac55b0ab24a6c51a849118d5291e2ac855b26be29042448a46a6bf15642ad8491093a32229aec55b0ab232940f081d5091604140438c76a6b707842ac81d50ab6123c25284a118d6291c0438104a6b333bc67193578726) (ReplayFast.packedGroup 6 0x33cc13b8da287c716bc1f18125009a07540ed853309b613542d881b70d8e15642ab853f0a72324a363c5590aae2d1429a8b548b631354299855903aa076c36381b70b611b1e26a85590aae0e8429c8c748b630e8459c44db824a013426183b399de09dc6cc4125809a130c2d784c50766049223bc53715c50ece9d8875f0ea615642ad85cf0ca215746cb8d8f1b46192423984d51949049602684c51b3a4ec46c684c31b2a14242d783af024a4ec46c683a1223904962ab855b08e610f4645404d8b9e01341c440db89aa4ab2026c5b10b2e16bc6768413075e173c01d839d102a1e843e683b309b6497c202804d26ca199c06d8107021e35e409290af0482356418183b585d20b0a06dc59700760e74406877f082616bc1d791470592036c10192b281b74d940ef81d50eba4972026c5af075e173c92f840509b60ecc2d88ced0b2e00ec1ce8811106220543d0880b01b6451c06d841300aa16bc168804c81b7041c66190e4809b3304412877d070e143c2ac8557025a352c6a384d5221e0ed41dd8c75095a1b1c06d804d0e0211da6a5c4c11986352c00881a7011a03fc671525f89b616c42cb85af19da497c8418d48a4bf136c20983b30b6216bc676859726ca3654087914705920b649558d5aa4bb4aac0bb925ea1cb043c0868d46a107043495a4d79826a04b41648107021a330c6a3866705860b641818d5899b70ce40bb4cc38ab2155c567c6650979136e1d9841309b6056c424851199e209cc6b344db89f216c42d78ced0b2e00ec1ce880d0efe202c3be850f076a140c24785dc892714cc26443b38b6216bc676859700760e7440a87cd0f420ecc2498533099215642ab839321ca136c66c8d4905a2157a26dc5570cca156425e8107072643940b18cc905a204cc0d48cce89270ecc24984c11b3a058c66d4493876607540ef81750b5e0ebc2e7840b0b6233b42cb803b073a20343bf88150f1e202c3be84db0efa00ec2cb85af19b2090c24944db875e143c3ae925f09f2177424783b4876707540ef81750b5e0ebc2e7840b0b6233b42cb803b073a20543c787a11016104c3a985590eba155c2ad8acf15a22b341d98d7925d6136c083810f021a36546a3925d0cce1bdc34c932689b70ecc1c3812d01b61dec0f48185082a136c9718cd889b7136c26a8cc321061442975c1d503be05d42ad8acd00760e7440a878f0982336c971c49100e135e62ac85570a6614e4264812d0cca041c25e45b18b5e33b41d781df0ab207542ab85cf1aee4d542d88cd1081605d40b18acf15a2135492e8d750d22130456b85371af116c62d892c584ee35ea2d8c41300aa33a496285b10b5e0ebc2e78404a59f199c35150878072421c1064d23a1fa04ca689c2d11991331e16c820c997f056c424c03f109131e63b5919c966f0b4416f8d3e90930154947465d81460a2412e44138826348223ccb4307422cda209c5cf0826197468c847907111b4626186ee8cbb173c1c4803d0b2e104c2d783e3197e0e1c28785590ab60e744058815102220343be88250f422134418877f198e348c6898c791a3e135425684ab18d60eec32e870101b60134967847787c604b488786d1030a07a40e68477109131e62ac8557072643942608c789a2715642ab810f021a347c9ab8d12a59f104c2d783e30a1e15642ad85030bba13e42478c6a998f00f42d783e30b2e0e7440a87a110161df4209850f0ab207540ed85570a664b3c63a83bb0a6a14e400380470096318c59c812d198e06dc06480c702b6022a967c5af07c6165c2ac855709aa347c1c990e51a26043427c92b585a2451a209c5af075e173c209840499bf007c00880ca98f3344c96f8d28882731e468e85af07c61d4c3ae85cf0aba348c26286ef256a12fc967841298f316bc1d785cf18f24e7c66f4c79a762101223cc5af07c61d4c2ac81d503b61d742ab85cf18f2348c23c8d1d2762337c0db81a716722cec27b853727222d0434886ee98f316bc1f187530ab21d742e784c50dde4ad463c84bf259f135468f44798b5e32fc6918479259e34a223cc3e30ea61d742e786750d961bbc23c52cf898a157469152c5807e010467452b59a521b2c69052ab8eb2076c02a8303266208a42be82c105120d82876c3a1019d2bde01692ea8b5f173c2d783888a1b15642ad850c8b5f4e3c2d793bb005e090c2cc85590ab6058c8428af726ca4ef408792b505be4b122d7d0ed1a364aac9a885af0af620848ba52aba1da09dc6c34d1785be345a876c55b0ab2458c693cd2704ea345a2d7d37d1a36173c2d790ed071145d669882671ac516be2e783890b5e2bdc9b293bd22ea345401c82410b3208343e5879f271e43c608792aa9b0b1f943de82b10c024d2a2d7d37d1a3644cc89b85af1a3601541448d3104d24d4457cc03f0b6303fc04645afa6aa346c2d79351051209a469845af807e00e416882f51a3601542e780ff0112056c9c7840521e2325c262855d1b09143e2e785af0b6616c457c93bb26fa143c1c452bf84d634c28bad37d26fd143e2d985b115f24eec28785af1a3643b616882d915ee4d7468a4af984862be2829c4bd09992be62d985b120a6346c57c8af70a1e0b3c9dc50538b6616c457c8af70a1e15642ad9163059e358a57cd3ab07f6019428782c90b6216cc2d781df0ea615640ea875d0aae156c2e790531a2a)))) (q (q (ReplayFast.packedGroup 6 0x2bbaa6ec5c307a5536e2238eeca9b3199c16154d781ce1202a6ac49b091e323aa69c0e300c5534625a84eea99f533c1fc83df1c31533e71183e12041533629f853516b5311e35486ab188d532e6078537181153269ab84caa98f46b471a54c581c6054c03154c3827a04ec61c4741a8f21d02a54c667295152fea5f94c189fe13dc4c74bdf89fe13dc5ef4b5789ea2d5aa5fc9bb09ea2662a5ec48b0912262269dc69b1a7552e62ce93e6a773028404f81e2940b4ee4a5c8a04a977010c06554b98912280aa5bc48b140952d63068260a96713d45e154b18156078aa57d4af196a13d464154af89fe13dc63b50bb854642eaa56c1d7062d19ce15c8672a957003400b80d2a95351dc266540f8726503aa53c15728ee0c6aa52c5430a514a668f99057a0ae4a62a36c6770ed651b2845c539030a422a869c54121a649f2a51c60d04bd528630c861b1835527e2478acc896f12dc0ce549d89ee2ada9bec54726f9526e34f8736a93318e431e875b072651dc88881fd06354c7698e8404a5b31d443ad92d8a92f16ec2fc54958afa160c3205493862e0c540a990cea7930d749e4835e8f631d9c09485410f61524625984eea91f0e84268548d896e107c294548b818e52262a781bca90f07f41008314a90b18349d654258eae1d4439b47b183ca159441f883d0f4e1ec4a12816aa8db51b42b25483a5421bfc1b788890e5552062dd85f6a8ff0ef4a384d8f8c76363a9f0cfdf27c23f32a3ec0150046034a9bec4b726f919ce3ab875b09661a34339547b89de13ac0aa83cea8f30e4c1c784eaa8ef08041c986710b1d51d60d880d2a8e719c42664741a0c213c236fc4b3220d1b6e36f87410db551c625984eaa8df12cc846546d907e20f443e884f0db21d1488a546b814e0982a34d0a924c11ede37e81850e5606b63db81ac97af2f5c94c5467818e2c1aa32c10f210d518e29e81ed28b151862a9873a942b122450a4be3892212745f1545f803e0064079545d82ae0c6a9dcc49d2771516e0f287630a82140ca2ccbd70e5d515e3a8875b0ddd515619d86f0a1a7434c2b2545389f22f0aa28c057090136760f98d9ca89f42a40b6544d83ae0c6aa25c13b149151260f4919786d6465aa23ccad0912327a270c6a909c150b609d816aa51b50b43d2406fa51a01ba97fc03d213d449e025912725fd51161a981e2a8871aac19486dca8830e94a1fc6a10b5950f608d81e2a87714cc232543987f23d4aa1bc10f095950d6281876b02da41ec36c543382ae0c62a18c03d041950be00c808aa69316dc9a45077a0ee050aa16c7ed060150ae0c28c21244950a62448baea6431d5c3a89320a84f13048465425838a06b2a11cafb09f232d2a10cc1f09222892a0fca0b091e2812a0ec05d045d506e2fe9419868a0242a0bd0550635505602984f2a82729ec0948b06a8232a145e684fd1781503e25a802898d3186430d8c68a81b327c27b8c94a8171404542540983360d8aa03c061219d501630c861b1765500e28189dea80301249f353ff8b66087439f85de9497292c2448a42a7fb14042818c82a7f7150c25884c6a7f3140c63c53f7898213aa9fac7630cee1b629f9c26127e3003c00b808ea7df0154029831aa6cf00349b353ed8a9a15440685127a24e01ca820c6cd20814fae08c84bca7cf00c49f353e98802015c9a053e780e64f968718854a3bf477c1af486790fa219a149c2930c814f8e73784451cd54f862238e78a7bf028c06753dd860a4f6e08b82c2a7b300fc06753d783e606d29eacbaf0c3e2f3a9e9c057079d4f461f590f2a79f445c23449618cb60434158439b92c20e6a10dc2f504354f36086906aa797005c13053c981560982989c597262530ce2a98c32a60f165498351738b2e45ca994c5932651425e2cd9096a10b00e484252db848a4b6a93ec1e924f930be38a8c2ea17f074485f525f8946497a88ec11b223923ae0f488ea8e0314e4380455f8b32157a9e3c0ff2459331e01c8cc6a607164c98152e186fa4b828f5c54f23d54f163b5887ea78316941cb532d847a4cb2940c36f2501491e2a49246a36b15248da51598e264562435c38510d543763b990dc9a4b104c69253a38b2e4e8a8c9c04308be464a9dcc49117514ede28b8434a757108c0758480a35b1afc8d653958b7616f43b053458b824d12965c5a925954e362d4907e94931aac17f4a37949228dc9bfc49118d94a7e95a929ea6fb06442964a498946122c524535d886e11929a8c05f07994d2e9a583ed07c23ff29a5ce1907ae3842975c1d703a206da971c60b086d4ad625184a10916292a959c05b03c528fe24a84a3091628fa955c4a309421254521525f893a1294632525d85be0b3c7624f9383e6038c0f14e1ba4ba3e4c70d83df1c293e4e7c9925d87da49727c9ce1b1c1d3c0e7818f9305ca3b1a781c2d305a23c0a92ec3f907c23ffa70dc3eb07ae386a88ec1db221f19ac1624d9d8ab6039c0f148eb8a721592474c8e911d6163a2d8c4f70b61365e27c89b885cf0a941734d8f8c6e163a6bcc0ad0a3e10d26a5c0a304c534ee3a887570e6933ce3b786ee998307dc4389283185b155c6164c9383e6031c8744c8b83ea0e0a5aac6990de91c060c286c783d206ba2d8c76b24b1136e21f847319190f8e6c9936f1a7504962ab8b3b0a823202026c1250a220134262812507c6) (ReplayFast.packedGroup 6 0x363aaf7c6b50ec1369e0f580671b4d4cce0579332abd30184af445ed8bda179c2c755ed93f601a453a55eb953e019c50d55e98b960f3aaf3c06d00d6273aaf2c6bb09e1578e2bd85730bf5578633582c09ddb3bfc77684431de5577e1d88b528cd319b43348760abbb17041174a31959628c40338b9a9047208c40746618cc619843b041af83ce0ddc05b81aea91b1c34a4655db8be61942142c0df0509356e6ad81e2abb318b41088860abaf1ac4357858eabab1ddc1a08c8aaba71acc37755d18d66573e1de90b303ba1212ae6c5f3269d138609e84fd09c1572e1de840cab7303c431f95b9090557262f585f10e09571e1de923aab8b008421a55c39ee20b4c7db40798d6613c203bc079000201daae0c5c70ec156fe88281b6ab7b17545be55bb83fa0a5aadcd117052d2b3e2688acf099156de1c8838d08c956d602d847eab670e4c26455b18cce0b1aad7c08d00a2015c242405b87a2016c83455ad80ae0232ad5c1e706ee02dca1555a98c1e10baad3c33f191556962a8873cab471d5c3a68650ab4317a42f78704a82f055c8d6908d280e505aacfc5512b3b1a7c39e41358bda179c382412f809a35aa001c135000604baac8c5bf080217e284bc38f2b213eb682e8cc09f3f3e7c7d383d71f5900ce01990968527183414954918d6e5242a25c329289551c635b94708abf00bc2af537d8e1a4df236fc6b70dbd50ce35f9432a80f172ca0352478e22491a836c38f20d94b1e1be92c6a25745bc895520f80f6483aa0ac057282954d6a599534ab373ecc11b8f1aab3331f429c8b3cab2f09041198f349cc7115c21f8e62ab23170c2c74e97ab22327a73fce97089e39faacad595089e115c72f55959f52114473455938ed615927d0c43f1f4156462818adeab1f3c7411b8fb89b2f004400c808e91e3563c6cb88f0ab1f140c27b88e8aa173934a85500b8a36067273fc43f08ae39fa726c2751c993db67b68ea89d2f3a5c220845120153a5e744843b1d2d393613b826b1c995636324950cab173ca411b8ff4ab132e8c24d8b9aa94f529c8465587894212542458c8cab0b02ac1a9811b0339560e009801b011d56067e38f2325f555fe0b781e2aafb16ec320557b877a46b2abcce7704d23d4a791cfe9046e3c8aabbc0552a8955d60eb852ca5f7169401e92faaae709cc1338e3b046e395aab8cb0906d62e42ab7cff7046e3caaa14d4291753126c5d4556daab20fa41fb8df2aa5f3d64a97555f9ca6557a79cc1f702e9375e6eb8243046a3ce22e2c5c5045555ae79182351c0955a6a298a8709ee2a02a29c50328a50a4e2e28292aacf09cc72c5565aaca08fc1198ddaaacb37ec11a8f20aac739a41348f48aac3388c11b8dd4aa5709dca955429a8522ee25d4c48f1751557e7b482691d41557622b843f1d21556eaad8f3b046a38a2aadc243046e376aaaccdf507f23ecaaabcb9d091e2e8aaaac06d02d9554ea4f8ad2aa0b541463252e5813a4b9271dc27304ce38ea6d7c2671b5d375e6eb82371c4d554611a8e46aa9f07ec896554d9b7209a4a9e4db99b5a08dc6dc554b89f23292aa4cbab09f229f278fc8cf09f224926ecc737098a1cea6e6cf1f1b9a09041198dd89b9b37346fc4f1f847e090c11a8f1eaa8f16642cf85a5202d55162e290ceaa87171414890ce9b9b08dc6e65541846e47e26f5c10d021e37aaa94c2352a5154fe32d867ea973113ca5c553d9bca08dc6e5553b8cb219faa9cd5391c1208dc6e75539846a090c793481f903e106aa93c2352a4d54de6fa82351e354c863ab87510e6e4c843459154aa6b2e9427b8b9ea96713fca59549b8eae1d44a4d55338c6e430ca6b5531891231ba7eecfdd18cd54be5d2850314f53d6627f8501150d222e108888a9e1b090c11a8f0c9bc33d646f083eb1bc93d661fc8f58aa5b54b470483eb1bf954b61fc83ed1f9554ae1358dae9edb09a47b65343a68636eaa94c0492155394e1358e52aa4f01242cf90ab805e42ac106447d88fa0352a92cf5b04ce3f32a91d05d02f554861338feaa9cf0804a73551f80764342a8ec0391b85546e2cf820c9bbb09ac6ee55198c1a1902a8bce6908823ec2a8acfeb2a2709dc739551184ee3ef27cfc3eb07be3e7aa87c8010fbe47eaa86c2771ced542e73c82691ea95426009802101a5541e239898a932314e44c85505891e3182a81c4f11c69540635582fc9eb30fb47ac47f386021fcc140486790ce192a428c8510c9553fe0b18ecc8d271a4c37954fd83a207740824fdd8a062b2a7e4cfc9089a10f47e14fc99fba10ec7e454fb871e0e3420354d5823e1332402c6fd030a14ec28941ad835a1cb23fbd22b0aa91faea6a944686f31fac173434f86f21aac19182a50e961fdc40281c5949207141a754f98a8a1cd28f8ca1f0916286a10fc04f043d41e63b1850320f11ec619785030f61415e82b91f090b71e8442d47f38fbe1fcaa7bc7411c6953d601f80cca9e73b341688f6ea9cf539c01454f1a46e28fc51854ad856652b41af408b807e022aa77c48b149d53b62a19052a8ff1d6ca3f8d8e97d313e45f44a5382b6294aa75d05509914b5e00692d6a9d30da459651d78eae1d448eb54bda97a262c24a899ea93f1284a4f4bd78a822f5aa73c75f022e50f2a72cefd05a23e32a71c9970a0223c2a70c1ed2869537e01e80391dd1508ea11850309ee)) (q (ReplayFast.packedGroup 6 0x38741c78e1929f615dc2bf85f92d8e541a7d7c93b066a37d27d5c93b066a253ea7d894f123a0e3c1c88faf1f5654dc8b296ad2a0d253e11f891c927753ec4a7820312391896313862512765ab44cf53e5a7ca01d2b67c7550e9a1bca349c76f0d25087e2db821ead9b1d5439b497592ea49944df56cb871e0e44a6b56c98be610120e5c36d03955b1e1c783912d4d5b161c683912d87153423248bf853222fab60cebd1d955aeeb5d81b4ad7f0c2c11753998a0613e44d896b1135526be1c68391273122fe45f829b2d5a26baaa8c2432aa13e460e78382917f0a6c45f48c585a23e4245fc8c52d5a123c45f56bda27653eab5dc18f058d5ae60fa912cab670e34ad949af892212944d7505786de415a6d7cdaf1b655ade27c88ccad6b0e3c1c996b3829a13b2b58c6b328f15abe1c6838f2c821012b56c63f071e0e440788486ad57075c0e881b8ad533dac7f8826b1ea13dae13382751ed55a9e319847ead4b06448b755439db23b7c2848eda82a70cec35a8317062a077c0a995430ec158062f99600ad4707d40dc433d867a487a423c1ed20f2211ca254a7196c60cc453856a19dc60b947fc569f94ea14045b9482389fe140c54f44a79046129ab4ec33922a55a6e19c9432ad332e3c09f8ba6ad2f123c5ce4fad81023eb2b4ac0ad086d5a4e2e386b325a144ae2a1912aad23140c09d832924c11ec61ba87b0a94f0f0c35f94a69d8b3bec1698ec4ad1f0b6c16b8feca88b0c3ca22568d89ba2a1282bc7670a82415a977c57325dd5a2e2488bb8ad135174b43c11f21195a1616c92eca9a31acca6856838eb61d4437b442b81d610aab27c49d14494106820903ca1531ddcb2744dd979a0cbc5be416d827a13e40b690a909b95a06589850314b959fe25a84ccacfb29f42818bb0acf7054427756798d661afc1a3532f8ee64cbab3bc26104ba59d6308835eace7171c35983d2abe307fc02b838f007e57c2b37c44f2cdd59c61e9857b086d59be21f90088fdf20d43f7566d8aaa145c266546f871e0f0ca37858eacd7140c542566981ce03842194a1597c628520aec5970b660e6a084c15d02124efa215c42b20d14bb62d292ecaccf1244574544f89fa04f4a2784e0a8d313dc198813d28d21382b32c63329b9598e35986f6acc31acc277565f8b825972ae9d62d2ba543d687a864aacbb052ca0e517fa2fe000aa2ec6bf28b9596e1de9608a4f70da415291f524f64542978c16725e14b5602492d4ac7b58f48b152d584724b52b2cc60f0a3a10d2b2bc0af0c260982ad4c51d2b513af616982e105ca3af2765cecb05a20b7c7c14ecb9dca0b3c765542b8a7650aab0ec7772c3951863b994608d1f0974075868ea207440c3515655898a06e2b29c57d0aea17ea8ffc55923fd594633582c6a76f13449db84cca587196408792c2832b065425c852aac470a3c867536983e606e28d2c0e7234a0ef4a7e840708be535a99ac289266a208206ed36901b91d2638590f685f70ef4a6b428784220d420e4c21105f60bf40e48749050d4f2e11582290af64f2a09fc369027d1ff63bb962286a30db437f824b0ffa071c0e4835124f60c02a58c5530e79489e12e80a729611ff61b6824b0dfe09fc3ee87db0fe21ff49138300ac9f0cec35a86f6ac9b15ec2c182c52925592eb25879106622dd2b25c32b065e2ec2472c8e511c600a291bc45508a63a2208ac115246d59263ad95770631591e1338e589ad3113c6b4555d88ae113c741502f888240ba814d55d1d42110481456458c36187c65e56438af615cc2fb56418afe15dc2fb563f8b0215e42fb55bb83fe56eab1ed08d20b558ee8d69407286550f60a7943d2c731ad418b5637856a0c4aa2cc5a90b7e0ff42fd53f5a41606d28e6c2372109368e2d985de9ad311442268ea69493052c3b091cd06360cdc1ab911c90b70e8471a481f81fe4a7a3ffc5590ab60ff4b1447e988e60f7426a8c6a8c8b10ec40f93c08b2735a413a8da2869f1d9ca2c434d8cb212ba173c45f008603320e2ca85162204a45be413f86460a9437f87630cee07144448729027e1ffc135834c827f19dc37f8763054a0c8c0e288890e521cac35588790dae164c3f482e727ea00e43f882fd2896292411b85b3027e0d3c322854109fe04b442d85deac6b1de432841c58fda1fec0e2437986f21ffab19c54103d2460ab18c6b309d558be1a08382ac5b1a54342858eac5718f43b056298b7e0f2ab0ac1992c2957ce01f95f2ac4f05348625625896214aa610cc210e55588e19d8c8aac430ef4b08561f83361c541af561d868a447ab0dc5bf25a158662d38650ab9f1d443a795ceac2f1d4423f5615832a00a2216c4b128e2493427687550d76075c830858f085a14c2a52c4252949584e3199496ac2313b427581dd0eb61212b07c1f321d15716ae2858eac1b11fc240875b03ba13ca606c47f09021d5c60651e583364792386c70d0e22163ab05c63320d1582607384848d6f16f435b858eac0f0a24a03560585ba4c1ab01c7750ca158063ba95d2abff029485055fd80ae0ffc04755fb80820ffcad652f784824bdaafcc0a5019d57de13e82a0abeb01549a255f3814a00a2af8c0a3005153c604f80a520d14ba61208cc6a46f197c15752298c061072889c5b30092202c889906324513186a78923709223182347d4a325d241a2341c6830d1e) (q (ReplayFast.packedGroup 6 0x4e6447348cd871a0e3cb6448c7871a0e3cb648fdb118215fc46384f72d8e12444d848c7918215fc27b88c6918323041c6838f080e233404c802321412336469819f2d6a5ac446648d3871e0264011838d11824f1c20348c191ae5ad4b58893d11c115fe1c783910afe03d47e894d7091e26aa2bfc57f0132008c00a80ca8aff02640d985890aee16142bf914511b626ec46994bf0a0623a4ad3833f0ef205e44db8087094a230246dc5890aee16141c6857f071e58743bb88e9070614043758405131d234e2c485770aa23d0a393c1f1036a10660eb81768133234c20c80988c4b1bfc37e8980888f0fd47ff40999272234c04c82a3004e0074011838d002a0e4c27b84f909ea269c4728989227e25a435684470d221332223c38d071e111cb6489a4888f26a43b382a3227e25a41bd85330c4a111c4d186fd0f82451444486750c321c9a223c533071a0e441c991e50a8e25ec48294830cea133220cc38d071e0e4c22388db0832112c4868e80888f0e3c1c9890712e2111c74d84d51d19243626a8e7c88330e341c783910726106246dc45b088a236a483c38d071e0e4c80684d52001236e1c7839107263a2c26a8e8e91a7234cb5896b511b6249c013801d00460054466890711c9233648685030a9e2332486c54f1219249e1c7947907220e4c27681d70eaa14c40cf8927135d24f62818998924f5ad4013801d00460054493854d11c9249eb58854d120f140c4d348db91a60e3ca3c875b07220e4c27681dd090e5ad4b5888db0a0612244d848db8912239a46bc5012d6a5ac427f88f291a7234c46d89be91a7235c4dd88d3120e026415185890aee16142bf89391342249c476850311d1249e38c89bb0b1215dc1c6839112b21a8c1ba8677209e3f3c2238fe091db0cfc17548db91ae26ec2c485770b0a15fc2a694bf1342140c4da88e891af1b0c46989070b1215dc2c2857f0eee587445f88e9127a235c4df876711b6073c1c1834106762564493916512d60dd409482111d61236e46989070d86235c4df88bf127a0264151853300461614130837706b6393494c897e91af153446d925091a7026415180230b0a15444698ec112b222fc3fe896b054a25fc0c7826106b5234e2c485770b0a15fc4e040998b1215dc2c2857f11a6026446b89070aa223b44e0c9bb0a06394447448ed8a9e26847608589004e00741c6857f072222fc49e87fd12d60b0c118892704223c4c78a84471c79235e04c88d711da25164a2854f0aa226a24a2c9050a9a2442476c09911ae38644e0809911ae3864476854f09ee45144d38699128a254a70cc027003a008c00a96b70a9e13e447248ed91da270627b961d121923b629981f10a9e151c4d19145036a1d9c37e8675031e1cac4bd91c31111235e04c89c11c3213dc27c85890aee235c72888f291af026447689c11d822514b0e88d6928b3b042c48027128a1ff41614ec18d324512728c1f1036a45140eb86a3067e05da70cc0990aa2270627b84f9121a58744664971871e0e441c9902309aa406a04cc09909ee3862476c8ed12e2111c4e04e198132234c2c485770b0a15fca60850311d226d449c89a0936b12747ed88c0928b0b7c760409991a614cc1c88393128a02644da91e50a8a25fc4df86ff25021d9c1b787fb1112451433a872a8133251404c8971004616141c98e1909aa099c45f82611ca138660118585071e099c70c8e4e813309cc04c4419a00613547fd409989ea0e3c1c988ed0132270401b84470732202c40b8825083a10642b68fc108e63f4a7e0c4d5095e043c76b49c1871a0e3c1c98fc509aa3f024a2c9c1030a234c4a24fdb810e53ea4b8c38f072639b426a8e70928b07a41c78391117e494427c84f521a623cc4a289b12d9607e41be8fdb01b225c4b0b838292e30c7419c922f12e1434eb0e88e721a62382928c5890aee16142bf89bb135658744748501131e434eb6596bc938324e44e04fdb918e58744524fd1936e0a7c46049c191a6236a476c38f07220e4c7e884d51fb5236e46d88ed091258744d348ed804e007401180150912239246dc4f909122682469c38f07220e4ca3c84ed2d625ad4352874f0eaa1d6c09b81d703a20774298848721a6236c17f87f511a623cc4e089b111da24340f2818525c222fc4a248edad620e3c1c984ed03ba0e44a3c875b090e26c42a78489134d234e1c783932d6a51e43a784ed03a2434c0eb850311a606d446648d3ad6a140c1c7839309da07741c894790eb6121c47381d70eaa14c447686a5026e236c17f87f503d2061497088bf11a5236e1c783932d6a5ac493288db0a0625c2869c31d07053d0e1c683930d461332761c6b50de5398673082691e853b061c783931d861354760508b8ece1eda810d0a12abd0a7614e808ca00b076c3b04faf8b4a50c27d5c6b506293bee0c7835a9dd30f5c1f590209d230b8416f8efa9d070e341c8893ba4a224ec802844b1d0538763b3908a9277111449d4e19917e09824b3c1611dd1253e3b390d29277116c748458d871a0e3c9a5858c92730e341c884688b1b24eca7d8e1d12ce163470c8fab0aee53ec2bf85f90bf6386448e80230b0a253c1a188e100ce22e414e893904c20844785826b1e6d3eae7d5891d1e6b08d479a4fab8486247270cd4fb123a3864ab04e1da9f624747d58faf1c3209047114e198722) (ReplayFast.packedGroup 6 0x22d477d88a6928f15e42c0893f1be2251619d85f6928707e48964941ab2e566a49fc1fd2a7122860fe81ff114124ee10088ec918708041a088c291432284aa6826d1e1924de49b836506e2240249bc94d06d623f2478c8f1129a0db44b148f186e60d944c348bd840207f4a2e858b0af2161c2c091531f5623c204bc097053622f249ac7710ca1249e3ba95da91871a6417648bd924e230c04b834b094a22f2498c3a10809230e04b89270696230c24889ac917b123c45e49278532025a489cf21046e3ef2468c553234522b60ff8624914701ac03688a2914307f4303d5511b7115fe71f82351b610d2e078863f2b750c4e2a7948e855b08dc73b42ab87423d2a128c5f3216d081e16a893a840b151c0dc4097922615fc4688313126a0d2c04b893711420c9449882050682181a102c57f0696006c0fe81ff0026081478382351bbe249c0444205840a081c4508097126e0d2c189893504a6094413588ad127e0ab41559318927f08047c048ad8afe23441a5801b03fa004c49388ad0112019c6e74931840207f40ff8f6f1e7e24c478b431386260cd43034313840207f418a831312671d3c47dc1d1070515fe10081fd0afe5a7449a457f91f60d142bf8941126523ee47d81f9127e244a4a0c20105d524fe4a181ff064e24f44a0963f0bae3d1c1358fbc927b1de41c1493184a6094415682ab040e081498c48fb867e181a1a5c097126e24f447d8335126a0d044a186ab12260cfc468831d1262025c49b81fd03fe24fc14f89412c7e1da42eb86d710f21fb4a25834b1e1a379407f9572927f23ec19a8935067e234409d834112861aac489831d126222b40f58067286923ee10088fb05d624ca47dc097126e0d9c1b488fb2d72251a49ec365126524e613a8de6924f244c4a181fd03fe249a498c675040224c41788932924f0a7c4a0963f0bae54e47a9826901fe39da303c9330aff080c4894123853e17da04bc2010afe49dc10081ff1df623ec2bf835b039e0d743a68383067e23440fe81d70eaa0c6c49a8927128e0d044a18913063a161449f88a106ee04ec0f286ab0ec60dec37e853b030a1cac3db8c21111e2244444812702461fc443e8807039a1f04a25925b0dae42948c480970c0e197c2e993188aff08040ff8efb11f6162c2bc893322b60d6c1ae81cf0e9a0e0c49c893b0d4615fc1a2812911a124ee1008eca8aff08040ff8efb22b6251c49c88fb12660dd42c2857f127d24e6499893184023af22c2c19b0b09249e10081ff22b5248e31c82969243140ca36491d866a322a488c24b0c4e4644325490d8eaa1d3c7c8835e920f00548dd80c32415241635587f110fa512c47bd2790db123ce647848f288d23be2d283ed2a5123ae00a86910eaa572467948e986be0d6c473c611275923965548619155911ee2d9859908f52386020808c91b74d2c2c6c3e90b19235e00a870f0e2617b245fc919116a01ac4bb472d91fa14e44ad458d87ee0f747074585840207fc38a8362813315043964027ab9e42da011c5a10739005645f80990b1a008c2c282612abe005401380ff2275009e1a28026802b026400a88d3a1323ed2466c067003b37746fd401591a6026400e8015119a02342c648cd91ae233401348d7917e0a82469c31d004e231e3bb88bb83f60e0a45cc777191522c635a831891571d9c2b248a581b247640d7439180624f921c7c1f512bd0e361018790804f009c1c6838f09461254b6288ba871f009c1c68099004600541c796af2d8e5b140678e83117612444cf438f91721244252898b2d8e2652013c38d004e0e3c1c88fdb29ae5b14a5e483d8ed623aa013c38d004e1a7c8a24027804e0e341c78391114a22c4a6b8955091220f2452c49d107b5b144a94027871a5b1441e8027003a008c00a88e5093a122445296cb11cd20f61c68719013256cc2a8854d28fa20f409483711db920f604c8e8312890b8e19787a710fa05ac17186d88c4b54ac9a14589816e31e22bbc32b06621e421c9c0cb2a150e361c685890aee3d0a1c6c393107a18941c688ab123a5b2c24589229157247425188aa871b0264011838d002a0e442c695b3010e153c067893b124118961c98625117e4594ad3833f0ef2590404c959a8c4b026445f91652b4e1de4b2095968b631de46454415882a1dea1c9d145013219d431288f7138e07b43b58393118e5a944e185b10aca14d4adb89a8918f067c04c8023071a0e442a789450b1a428449d43938c4a271c3b588f703da19d404c8911072614cc2b285b1907e21f42d84393917e25241c988810b6316c4198893087271dac0f68099071e0e441c9884311d6270c8b78529181a05fc0eb875513664b84279813d137d16c63b58099071e0e4c36c85b10d5625d2312c625107923063a68382907b008c2c288bf04c202642c68023278e557a312c6750132008c2c286250a9e163445f8261204118961c683912d4a189423288c08c4b1d9c04c838f072218942b281ef03da22940de80c7053e535c06e4625ad4a1d9c0118585107a213c45f82612d46063c3128f6b0e55230629b853d134515fe29c81e921150266ad988c10afe026446384f909ea2382463c8c101325874a5f4099918e02647ed8023002a033c01180150a9e032a463c8c7118215fc27c88ef2d7a5b2c24788d2918f23042bf88c7119a13dc27c88f291a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1e541b2894a8f2b025c125836511462352171c20103fe002c8ad82e3130a230c3ca42e3840207fc005915b05c6237400583930ee20aac10081ff22b6569c3cac8ad12310b8e3b5820103fe002c8ad88b5072623fc4b2820103fe002c8ad81fd28ba25f4354813d0ee20aac171891d12990b8e28181eb012e0364155820103fe002c8ad837d05c61e543d1855102fe07d40dd89190166019c07c48ff82b608040ff800b22b622d404b801b00262464044806704220a9a47ec2ab125a1ff448b48f98652241441f48bf917e3cf22c2c24b0b0923261678eae9147025c0fe81ff0422019c6e5488b8a9a48121c9d5f7012d0aae15581ff0042004c133826b072608040ff800b22b623d23f9c70921ed0aae155820103fe002c8ad802100261fcc06589011c9a39623f9c20103fe002c8ad8097053e07ec4c1912d0eda24643f9893721ba230c19a88dd130a2594281888a8fe7025c0fe81ff1e0e084446442f983fe0be2155c7f306d6228c005829f03f644b415588c983fe07f478385790b02232410188f1046e232e4a58f53118617da464c1ff04023cf448b8335122a22fe1688eb6855707fc1b582011e7a07f4783809704220a9449584a10936246c97682ab123d1fce451820103fe002c8ad8097053e242431388bf126e4374461954f066a232c485831d11f223fc108813b0d561fca45fc097053e07f40ff8f0711f2084447888fe914707fc0108013019639344a9858583fe559a17cc8b7049b377c07f950a835b07c40dc400b849a228c005809703fa07fc0d685850c3223d44a4821105f116160d6824d012e07f40ff892f130e08441258f07055309d478741ad849a228c04b81fd03fe06b44978211114e025c126800b053e228c0d6892f042208040ff8efb121e07f41b88e3b12c603fc46182a72c7e556c1378f0c835b08040ff835d0df63bec2c282f5012e189c0fe87650c320aa40d682f984ce3c3a154c09706fa08040fe8f291f02084417c892911f21f0429d88892449093604b88a30c4e08040fe81ff0552161477d88bf12da23fc48b89730a760ddc3b286191e5208dc12642a99146002c46489730552186447a4207840207f410348f18af207f42c081ff1e0e08dc1198f53128a3cfa464c00b053e025c0fe81ff11fa24bc4c3824b11e2542c78388b7119123c610088f091fb002c45182010c3223d4478c8f1066a0baa47ac09703fa07fca858f291eaa03fc1258e0b046a2462451c00b053e025c0ff892b138a228c108896f117e260c125836d116e542c464c23301fe251a45fc20103fa07fc1ae835b0eaa5132451c20103fa07fc45189831df624241bb88a79e0e09ac79448a3812e07f40ff824b06da3c1a44fc36d06d3092c7aa424f842225ba126d0f52449002e04b827d00160a82103c33b1f55002e005858b0402006c2bc802103fe004c126824f0e7e0224b0e893b0d46081c4568efb0725081e04b820103fe092c1b48eb71e7a081c4b1473f83fe377c1358e0a8b1308040fe969c86d3025c00d81fd03fe004c12589691e0e02241198211040624ec79f83391295093e100801b03fa004c454892f03de1d9c1b4891912d2093c044969d122d0da64548201004207fc00985851df624a406588f91c9a02dca15424f812e080400d81ff0026092c4b48f3d01120a9449d8914849b002c3bc80970036004c12688f112760224127891d054e0aa41088949125d0aa64b9836d12c90a9e0fe81ff04ce372a127c02103fe004c06589551b5e0db4480424d812e080401081fd03fe004c77d835d06b6032c3aa81d71c760c6c0d6892f042225ca0d6c09712920ddc10888fe801708040ff800b119206b41bb836d114d06b64548097040200840ff8013116e092ca8588b51df6032a005c3690ef208040ff88a3125e252400588cf035a0b24461892d0a06127448f824d1232161477d89290b1223e2126c3d5012e07fc12592ed055506b64518779125e252400588cf0ece07bc1b483d50c86025c10081fd03fe245412686c30be606b448c824b1e0e3cf47a982a504164cb439f85e4835b2524100802103fe004c2c28efb06ba0d6c49480cb11f21bec0bf853b1c9a04a40d6424d922a24bc04b858b040215e40ff892d0d461ec433b88f91eae3bec1258918801724bc44f80970b1608042bc81fd03fe07e4b0e893b070624b448a86a3067219dc48b8f831e563d5c10b8219005e082c15382a9049e093400548a38ef208040ff8067117e228c47a893b12c623c41b88efb121d22fe04b8201004207fc009950b01963bec45b824b11ba24ec45648b783fa07fc11a8f06915b080c4a648a386ee0dcc1b688a311fa24ec46548a3840207fc77d88f12b4e2372450c1fd03fe099c13a82351e1d0da64ac88ad06d2025c100802103fa07fc00988a101963bec45f836d04963c1c11a84a3123522864ac88ad06d2004c00d808d0af21604451891b00ce237cb0e85fb114224fa451c959115a128c1b4c013003602342bc8581115222dc451961d127617ec1b4893e915b2564009801b011a00844b580cb1159240648080b7116925ae10081ff1df6004c00d808d12d225dc25188b492d3025c0ff836d0496377a4acc8c90946266a4aac8c9004207fc00980cb121e02dc6d7495383fe542a4a4c20103fe0ddc1b689191df623e21b4c20103fe22bc1b48375114f) (ReplayFast.packedGroup 6 0x39de6b58e51025d39660b181651995394610793ae9c7b35142398d42914335ac09788a1274538ee01c95409c3336846a485a30072043432d93109c1f351c26a8d4299c31c7c3918d6c997733849d482771975338667a8cef04d614246704de59b1a14246ca4ddd8d12163a6dcc0490b5d36be07f803f261a02326c7cbb30a6e2eb2691c017011933ce299936088ef11dc56e4cc1993a2d3429b8b46887b14cc9af8557087a327429981db198214dcb518b469983076cb518b4c993b14e42a08c9c9943367c6bb94df1a460e7a63cc2d11a9131862ae8d8c98b70b946cd4c33986634441698cfc98670b941688d4e983306a46b24bd783be07542ad816302ea037251fc049009616ba4e3c00d2619271632c865b1aea11569b28d40887b1154229843d1b2111562ab855b21b6114c22a8cf49387153434891488d0f1d6c3a8863b0c6e1a1c379490d9c763c1c1348e4081331d941bb86190131223e19a890d295a0c5c3a688fa8c8f1d9c884888f111221f43e086470da927063bb88fb2c7126fe1a0954e9377003c00b80ab011205c4abf4697807e3002343c6970d0e163a4dcc7790cd126dea0391ac936b26cc57584f715c926ce27c9382936331ac27c8acc935f49a416349ad8b4e1bac96749ab83361c54934835f2cae06fc8f249a989620f424d3c6b30de52696262840e9347092ca8791f29343243c0ba49978a9206444cb499f80be4aca4cec5f10bd6163a4cdc53b2b5526660f980c70a9e25740db499783e645724cac4350c1e1cea4c7c20f22621704097437986f247d245fc24b117d263679e826b1f01152e0fa81910a9606e24c5c0ef005120de47588369313153439e498781864f5a4c1c1f103ae06d405e80c3121d260629b8ba0835b151c0c881ac92ff031c9eb497da80e120caf4497b8b52010c22f83fd075925e622f90db014a010c8c980cf21b2151c9b440018002001c09844af821e12ba4bbc5810af217ea2f2ce2507da4042031c5810b8216fc0318028892f168433e951f10e6125c98a45e3817e04122b3c5e50ace178a4bac02d18b525ce2e195c092e30dcc88a4015802a3eb24b7c0152ba525b600a962c92d70054af9470d802a1c32216c01508591ade00a86b692d30054b0a4965802a4fd24b1c01521ad257600a920a826b005409a495b802a575a4acc01523cd1a0e00a868292ab0054ad045ed802a17b24a9c0152a45254600a94e6929f0054990494d802a51fa4a5c0151b1d252600a8cc0928f00549414945802a4a1249fc015194124ee00a9202927300548884937802a42fa494c015241d249600a9154913b005444e4919802a43ba382c0150e09245e00a905e921f005482e490b802a4182014c0150051163e00a858e9213080c480c4d90f2123fe3368519097923f600a90810c2258b247ac2dd109a1e7487f48f1883e0b8a46ec6b311b31a6437942518eea0942465c8cb132e13dc4c648cb89fe13d44dc48c3853e17e245bcf0d2a7922d610893c49167021c96448af81fe11ba456c5f30d664d3a454ce3f046e399a155c1e905550aa62ba82a8914707a44a741538eee054a450c23922251ede38494f88f2b166497b4743947e318239fc59925d116263bb962e85cf02941734587829e58da2c2c543291910ae31b842a8727005413e809722cd0be6a7684d085571d9c5eb42a98afa52a2153c53b0f6d0a0e3b39462849f54ccb04421786f648ba0e6c1e520f100861358de280271674310400b812e006c0fe81ff0026002c1558021039a085c3b8824b1e0e093c17c88b70422080c39f88d90111093e12788a9053e085a127c49d123e025c0e6824b03fe008400582ab0aa63d442ae8f4e849b0ff423f4217872603d40e68021012e08040fe81ff049e0a0c1258f071e7a084410b82a5122a230cb1f892d1ea616642ea90ab04990a0e0e6809704960a0c2c4820103fa517401081ff11e223f4467892509fa3d3a141c1cd0042025c2bc81fd0b0207fc48b824b1e0e08dc10188ca849f0734010809703fa07fc495824b1e0e23c412741cd850607341c94283840207fc005915b039a22d4010801b00262464141808911ba019c39f4283840207fc005915b055624643b895a71159073615581cd018e00844a941cd840207fc005915b053e260c4bc80210c3623d2010c015039a0aac2c280c7001608040ff915b012e162c2bc80210b0e07f42c0829f0ee60aa485090c704960d94ae282832936230c171963f28521d0c78688a1054d16160ff8e4d00160734100915b012e1e5414f8585055122860058773055608040ff915b012e260c49583650422257448e896e8f2b0aac0058c3303991d0e24d848f13390b8e07390688553260c24d89788507257424d8950839b0b8c00583930ee20aac04b801b002607344548365115e569c48e80891166084445082a6839b002c15596b9063a0e4c3b890c705c6025c1be80d9055224a41258365030e2454ad3891d1186233c48b892d03d604ec0e687a30fc20a0c3a1850312090aa6155800b07261dc486396b905c6025c0fe81ff0f2a228c108824b0551228e1b288a311b3569c2c4894a91470d9404b824b003607fc00980891146247446c80671271228e04b80d9063a0df410081fd068e256c3c888d528ba061c0f5806712ae13f409e8c188f2b0aac171801b0026587446187fd0112)) (q (ReplayFast.packedGroup 6 0x7f421e83cd0e32068c19b888513220eac1d491571ad62ccc02a88e113322d661ef81249667077c2ac81d502ea38d46d0871f1b3d26460968cbb110b083c3ac8753131e04bc35085fa866f15642ad812d22c610f429987590ea6155c1d084d1159e263c00c822f066e101c424846e83471a640d183cc8e4b17042fc45619d1e2b5a1e6c2c9087a10e4299855903aa076c2ab935b0e4a4ecc0d481b90ac22d641e6869916822d8c1d084f7159e041c65047258aba359a2b0c5330ab2155ca6482f0879b15642ad95df16b1068e2998ce10e4905b629987590ea61cd4092412d8aba15840d18b33025a35ac0b68d77098620746c183cd18c1211663a8539167115860b6812d1ad61bac5998395087a14cc2ac85570ab6578c7458ace83472ccc0968d6b034615841f4881d07ba35c240ec5590ab658a22b0c1a302da14cc6bb84c9087a10e42d292ff102a1e8401e936519863524685810705a204cc1d8c1a91acd068e0b6812d1ad62ccc26181a31a4236541d883cd1b190ec63ff8d83082214242b085590aae156c5db83b1177d158621e85330aae156c11a8cd908d603fc51b41a3825a35ac3ff816d09861bac599843d0872077c2ac81d51c6a05d40d183dd1b02142427f8c9a83471ffc1ee80650ac24dbc8ba412d966604b41fa81a187f20f7c741412d82da04b49aa8b33087a14cc0ea81db0aae156c0d082e9034620746048129167606dc0638a36903b056c26185cf087a14cc3af87530ab207540ed855b18f638d43488125036e031c328929e834705b4599812d009a08dc0ef81d5103a068c9ba817514f520762ab8ba0834705b4599812d098631ec0d18d81110a31821e6d36f2762085e7298d9e834714240b68b33025a130c0268237034613544428d7e834715645cf41a1898600e402685590aae43940d091cd1a92351c0d18e0f1a8631d4856853926f620720d1c1df03aa155c9ba936302ea35142848ad08343130c21e83a90756013428781a126ea4d8c0d1850302c6344c71d41a38b32155c2ad8c7919b237949bf95288343439401c8599009a08dc28785cf0ebe1d742e681a318f236546a481a1215e421c1c5865f00361f0c0cf87bd024a18046ee41a38a1e140c23d8e3b10a60b443be8d471a66350a0d0d0e503be076c09080390b3208dc2ab8c791b2a360c85790870716013c3e189910ef60254014412da6aa05b40268b33063a14cc2ac85570ab63d0c78a84c9159e4d940838019079a04b46bb85031add04b601c8599046e10f421c839725da202c40a82d118f21df483187a11a86140c096804f043e4d2442290ad0342068c06f82169e874d540b6804d046e2ccc2cc843d087214cc2648ced26ca3c4c1f78c789d073a0c66c4ced99da15642ad8d771ae20fec9358cd09e2b10f421c847b10b2204c9e0850f0a6638ec26482d108a93c3629b8b0e9d9700ec8bf4d7b85a23c4a6b7d1cd1a812cce21e83a10a661194599843d074214cc2ac85570ab611bc2078405014a015cb384d3f99f208d46624d39807604cc87e839896672ccc21e83a102da1bac29985a726be440a599c559087a0e842998557159e0064083801109924d941ea816d0eb2076c164869f06be2ccc687cf151ac12cce21e8439278200f440a87a1166604cc68082751a1d2cce2d2853303aa076c0dc8b331a02451c0ad8d389667155c1b58377166534e66808ecb034e022407f8ce69a6713548564c6d8ab2316e4849568824b049429c8537168130ce2ab855918664d5c62d8d0898c331b42398c6098db155c2ad8c6d0aba3792698c7ff1a09349e9b793b11a6209c46754ce38b460b4ca9f416d82da4eca65dc53309a131ee6f28885a76232ea3c0c4ff09ee31ea0b6c16d0b3e168c6d4416d82da094e6d482751add05b6299816d0952132a0b6cd27087a14cca47853309a20b943a987590a661cd43c08d7b046a094c0b688850ca6196c13b82751a6633bc9b28ce29a6735942ac855726ca12f4664801901fe23820b6c31d0a6609d40b684cb137b4d9469f42138ab2155c6a293571b1505b6172803904d621cc3cf886f0fca1c7c11a810d0cb64f3409993bf042a084c0d1816d0ef60254699416d8ab20e1c0b689bc9a67155c2ad87bd1b0a180430184371a65094e3ff82e5007236646a68d87021a196c1c3804f0b6e3c3433e886f0fca1ef43bd82b104a602546c28d389e1b367c21e85330ab2155c2ad86c30a06594caf18131097a1e6400f877d086e3c342354d7b85ca00e410687c90f8e213442e8d7b0e3e3534086865b1b3e4adc79ec5030cf93c363ff8d8708be36441ee93a49af710f421c867f0d0215b432d86c31a9a188432185fc8f0335ac6928599046e0e2401c87811af63c32795c2751a993c3621e83a11e1935ee21e8039046e10e4172820d0f921f1c426885d1e5635ec2b686591a9a1c7c32486209a9b15642ab8d4d26ae36626bdd34d1af53cae01c823705ca08343e4884d0cb64b7c6bdc8851b3d1e0621e84390a66133c9b28c331e2608346be8d7b1a821f2438f865b0f013c5613a8d7a9e274bfc8f48fae9e1b1d4c2ac875d0dde54d46d049f98a66132a4f9c9f90a6e27ca765cccf02c6359a760c5d50bb22c4a75ec10d1a9d3abe66493a31a813a3e27c850118f53a2e00f935c9d074e4c6c14e819ab633640b08d0a9cfb3ebc2d291e925fd) (q (ReplayFast.packedGroup 6 0x25616782d11a0101364ed84f713c100b6016815b012a35ac026843d0a660e24096816502da27e49b284d11b420a74a478d4907560b74086865b2c0a21bc3f282af05ee329c209416d809a00b404a8389025a05943ae81df025e083c18c8d6b0476143c21e84390aae166466382d90f8a3c4c3bf8d770742130c0d08c7b0bc20ca461d412d812a0e246b5804d087a10e4299812d1aa6165c26484d126ca04bc69e82371af504b621e83a1005a056c04a804d03c2077c3a9855903aa076c3ae86f702d900b604a804d087a07840ef87530ab207540ed875d025a00b41d086f702ee05b671a8d5a805b013409680951ad600b409782372766421469e85570ab24d5c249412d812a0e2404a802d025e35ac11b8599198e0b6495b87cb020e1e7c661812c805b02546b58599087a10e4299802d02da09049d982d9210a133c789845482db00b404a8d6b0b32013421e84391aa6357c97f8811109a05b469e82d30cb6335433e416d8a664dda016c04d087a14cc0ea81db074200b49ba82cd1aaa05b421e83a1012a1d7c3a9855b0ca2207a166c095071210f41d0802d26ea35ac2cc824105b21cfc84292b70f961f24087879f109a000c0cf82cd0d9a1a0438f8d4c805b0134016913d012a01343a985590eba1bdc71a8cd8859b10f41d080951ad614cc3ac87531b121cd45ac416d836e02546b583df02d9091616a9170805b02541c48095009a1d4c3ae802d0dee263a016c8d911424d9404a8d6b009a10f41ea83a1005a354c69e8597210500b621e83a107aa23644509365005a019404a8d6b087209143c5878f0f3a2054757810d059a04c2122c245005a01d457b8db8931f2364450936503aa077c032804d02e600b404a8d6b03c215640ed8e351a92356c08682cd02624c4c3cf8d7710e6130c6d0865b260d22860ea81df00ca01340b98095087a10e43a985590eba27e46ac88a11aea0e8437b8e351b2923660ea81df00ca01340b980951ad61d4c3ae84a913f204bc11e88d90a12263c59086f713212c8604a8d6b009a12a44fc812f047a10f421c83d507422c849458d52964302546b5810f25b526460ea81df00ca01340b980951ad61d7c3a9855926c638d46c183e71b3e19443248ad2931f0254026843d08721d4c2ac875d1aae22846b983a10dee38d46f248d9809a077c0ea81730aae2a0a42fc5410a6e2c8233cc679007600c466246799a0600b466843b1a7864efa10fc21f19fe0b5c680421f85b20b7c6a8412da77e000c0878c18812b04b421e80950742013429981df0ab207543ae8557043e4d9418b8177159e00641d8885f1a0635040b282cd0cf20bdcaee8d1890bf0ec42ac843d012a0e842998557159e041c10f9365025a0f5421c885f19fa0b6446c485f825a0b2c42f46798ab22a6c33c949d157523660b2803b264a202242fc3b10ab210f404a83a10a66155c567810703be01343ae821f26ca0c5c09683d50872169497d8233047e1dec67c918d19891dee0b291468763156421e8095074214cc2ab8acf0032041c008804d03aa077c0bb821f26ca04b41ea84391aee352468582cd007634e41cc81a7102a33c43d08131251e0a721c3cd9f04ea359a10fc0950a6610f41d084c8825b025421e83a1287601349b78d2d04d63572092c5bf07a50256026809503b607840ef81d50aba356a04ac095103a013429981df0ab207540ed875d02ee38d4943812d02ca0ec40b38cc5012203fc0db8124825b025440e853303b607543ae804d0ab2077c0bb8e35250e155c53581b7087a1d4c379869925520b641658d0519fa4d5c264845f07ba318204ac12d103a360c6908d9f1a160b6401c8233009e0e1c02685590aae167ca8d87c30f96418c3cf821f05ee35249ab8d95021e421c098877b033e069c14e8095278e33c2092c3dd024919e602687530eba23621e6c5a505b23c4a1d8cd8302ca341214ec1e103be07540ed8e80825b17041d885f9041e0f3414e81a302590a76026853303be15643ae855700aa44cc89b8317053a4d5c02084c8879b0ec48ab875d009a1d4c3798699250e07840ef81d503b6155ca65855d1ab60b6468543b18b4e0f320d1c3dd07c23362096c55d271d013602685590ab604b48b1898f034636242d1820f0b5e35ac1d886c30aae361c38f899110be213433c8ce30cb2350c4ccd3571b0126464c8804d0ab2156c0969163131e068c6c48d870e3e083c2d78d6b0b820f342fc86430b4610f421c86211a4e180c6bf4991825a263c0d18cba931f04b402685590ab6458c21e85330742361c232936f257d01362ac855b025a458c107843d0eb21d4c02683a11322263c09785a70dd64534203829b226d2646299843d291e0132442c0c723a50f362998336876304b40d1853322ae0cde2d484d08347083c1e6812e809b068c096853303be075419b8175009a35ac442812d087a14cc2ab83a922ae1b0c37584cb095230cc1d88cf32996140495443b18a66132c2548c3326ca342c1d88e18809b077c0ea833702ea04b410785330ea615643ae85cf009a1bbc2658e35166612a49b28da119b235246718c33254e157a19bc1a3025a083c21e85330eb21d4c0ea8557066e04bc2658991095230cc39a94ca93230754299843d025a0cdc1ef8d6a866f0cdc442c4d1079b169c3759156866f46341d583a9194e0cf48ab41a3825a) (ReplayFast.packedGroup 6 0x156c3df87910dee4fa46b884d508e6307214ec20f258905ee6b5812f046e42ba023c047087a00b42c984c1041e35d4038855b27d235c406d804f092505ce1078d771ad60fec287812f012a1b0c71d4071805a164c0b98071053a3342038c17319b201c42f08cdc80e300f40b9807119b205ec04a802d0b26130466b9271102a1e848788cc4853b13140b98cd902f61d6466e421f812a4bb20bdc3d502e601c418e81df0ea615640ea875d02f6336471a84550ded05ce0b983870eba01c418e8753043e1bcc0ef81d502f608fc04a855902ce0fdc71a92ed053a0e846be43878eba01c418e8753043e1bcc0ef81d502f608fc04a85590ab605cc0b383f724ae4bb414e8d7d0f12223214ec071047e025497685a3252222840038a3f00964adc6b58d310a1905ce10f8071047e00bc18e80951b4205cc2d1820d0f961e7c14e8d0b00024a4210fc21f005a164c0b984c500e208fc04a92ed1aee087e0168593098201c411f802f012a0fdc26292ed012a35d410f8d030f161e74878421fa5aa4bc428641a3805a164c2ab855b270d068614c912080e301c41c3417387aa05cc0d08d6a82e70f5440e81a31b0501c60b98071043d11561ea8454843f087c2f0c6750cf21d64668803d198a133425485e10cb60914281881e8eb3168c04a802d0b2612fc6628cd7007219640878759095a135466993bb0ffe35ac28786cb1ca247e23acc10f0cb2025441488250f4221bc79e81308cf3077c3a9855903aa1d741ea81751c6a1bbc22ac81d07ba334a10fc02d0b2633742628cc519a219e410f83d908a9087e016859319ba130466b810f012a49c4976880b102a1f943d08133043e39dc37589bc843f00b42c984c119ae02541748ccf1992076e1b5865f056101c646c8173043e2b1403889bd138a1d642ac81db0f362bc40b18d110d3e0ba465c8d0106be0db462c479b87ee01c44de89c50f1213e401685930eb2076c4fc84c10d3e0ba457f8a4706be0db45644789812a00b42c984bf098a366c688810f09aa00bc0b18131192e1e6c3c482dc958b05cc10f88d909ee01c44e285590ab6140c5728ac50742122492b4ac587ee01c44de89c5005a164c3ac855903b627e4260869f05d22bcc1af8ac506da291e04a8d611aca34042d2917c93f302546be8d11099a16948a393651d7927160ef81d502e926f604a81df0ab207544de421f82e62364038809503be15640ea821f137b1e440ba84d8843f05cc10f88d890eb101c2df85f690e74e9c7268cf4843f26f4038855903be07540ba8675099a0e8493c9257074a156cab4821f048608d46b5887510e61ffc68d8cf909aa058c446c48915c9087e038821f137a19d42669279012a090c11a8d6b10ea1ffc4e2810f111a1e6441284ad09aa383c1818d1a938b33f41818d3e937b19d49b282f0913315d42fb421f80e20fdc04a802d0b2615642ab85690ca6196c32c821f02c6228443a84bd097e041c8a389c490eb087c0b1802f0cea351c68f93bd099a0c0c1d288731ad6090c44c48738b8217dc129c29b2241087e2ac855725cd01c61a086c307ee025410f86eb0be600bc03882530b4621cc4e2867d10ea1f341068235235e1432439c6c30dd6094c017809521a2196c32c8f2b076f26f46b240718ffe01c468883a117ad01c6016859300e2196425f83a117ae3422038c5a3005e0fdc04a802d0b26077c0ea867d10de21cc3be879f0f1a05d41db939b012a058c0008aa9094a01c21dbc095076e058c96143b7812a1564682804b09aa0edc2478c24843f0fdc3a9875d0dde0e240b1821e932302542ac855b180a0d0c4d8497588c64e3246cc3f702e625d41a288d9068202542ac898f89f2301a4bac1df0ab207540ba8e34921313dc3c848d9812a0d0454f41e188c641fa0b9c1e103be1d4c2ac81d503b61d74665817311b20f546ad8e3507ca1bdc40e8d5491b307540ef8cff199607840ed88d91cb2356a46cc02f012a23646a989090f161e744ba92fd1ab125d601684bf0b252426017802d0b2607840ef81d503b60b7468a804b00e203d46ad80f719ca118c52384bf09aa356246cc095005a164c2d2917d1ab213049b28d5f048a34f2450c02f046a343210fc0951ad604bc10f855e848b1684122429d82ce0a72443c6591b4921ae2078e34903f025466890d119b91cfe9b28d2a8bc315642ab8cc926ae335a249cd41268e346222ac3d507f635ac40e8cd307e235c2166c02f059a49c21fdc3d507de33b2166d0e305b9087e44382dc812b02542f083fb005a164c6b6827704d6339c697803f01fe024c2a793de841f00b42628592812b115410f82cd005a164c04a84c50ab60fec9f4820f00720b7c6b28d631ac20f6469985a525e5087e10f83fb012a2cdc2098d16812b0b340168593098a156c1fd93e9043e083c04a8d0b1a0a342467e8d0307b200f42d2839d10161df4699841319f10fee1fd8ccf05be33121fdc49307f6359c2f0c2df07110fee2498d6b07f60b34097823d147e00b42c984c5071225d43c7881510d60b7c6b04493859a087c37582c903be15640ea8455092605d4484449388aa087c16686eb03be15640ea81752ad111566b382df1a1510f60168593098a35da166c25305c20b32209c055268d0b760178049046a01d2166c2e51a01083e016859309521304619416da6ca353a096c01f04c5)))) (q (q (ReplayFast.packedGroup 6 0x5da0edc0010cd24faa0d1c95b0de505b601f928e825f120c59240958002267c1e740718002183447e403396ba3302016c001222e595c30980af03fe010c22f90c323264f7c83896692512066c0f9906d247500069cf802d034600cc2d2800100e2156c1c48d0727d210ec68292ff07ae11cc405877d102e4e949728cf92bea33ea016ccf504ea339a000c00126de068c4394001806604bc2ad807100024fa40168d931b1210ec1098da0805b00cc016844f08763642016c033005a156c038800127d2105401d80950732202c40a877d104a1e840b68d8d1afe43c469980db1aae34742098d4482db0254019803b005a043c20a8399102a1e84098815b10161f9469c855b00e200049f4816d21e2084c6aa86eb18da0ba46b181db1a85084e019802d007610541cc880b104a205c3be84d508e60edca1b416d806600ec20a83991016205c3be80010ab601c49f48d8308e64e949728d212bea34da016c12f0ab601c400093e9082a00cc01d8095005a164c10982af0b3a43cc405877d102e0e1c0b684c11b02362c23993a50c060edc20d8d1f043e00248c68d47060611543bd8d5882db0e1c019803b082a0abc879880b025e084c6c98d9b042e05b21c3c2af025e10440d183e303460abc016859309820e1a157c12f005a164c6d484c11b31085e086812f0ab601c400093e91b1211cc20a80950efa1f9440b93a5076e34a410b82ae876f15b42b58496843f04342ad807100024fa46c08415012a1df43f293a5055e347c10bc2f52319084e019802d0b26113c21d84931b5213046c5412f8066087c097844f0876124c10b8212843f19d41fd412f825e353410bc0330b42105401d839d1022213440a87a110161f9404a865b048a043441c82b12a3e19fc98d8503055504be01985a1082a00ec1ce880b102e156c038800127d215642ab8277042e04bc302821f076e068c9ac43b78ab2155c10992e51c7a11cc4cc421f8066168420a803b073a2044426880b0fca00042e7821f070a025432d8245021a41aca8f867f0f7a1d8c10a887e825f09dc01985a1082a00ec1ce8811109a20543d0880b0fca0254016812f0cb609140868839056219fc0f28802825f085c01985a1082a00ec1ce8811109a202c40b877d0ab601c400093e9012a04bc9b782130c060edc33f856b087a11cc24bc41b000a0ee21dbc2170e420eda10bc0330b42105401d839d1022213440a87a11016209400085cf043e01c40328095021e1964847953b22fa23d4a1b951f03ca1c7444a412f8e7e34d2000c21f1ad608dc00081a3082204bc10b8da907c733dc13883e2842f35ac097800103464dbc1fd84970d96085a24bc033007635ac255939d101a1dfc2cb850f082a02542ee84970c92196c6a64001806600ec6b584ab273a20343bf85970a1e10540008d910c921774286812f09b114366b58237043d13666388d92800335ac10f8001046e16ba000c001006600ec6b584ab273a20343bf880b0efa143c10f8415012a19242eb847b0b5e04bc2398da90772125c002856d0c8900063af87530ca200cc01d8d6b09564e7440a87a110161df42878415072a01c404a855b274a11cc69283b9191a000465f8468895700cc227843b1b22124e0198451089e068c67a4455805a164c6d084c11b2910f60198675082a02546c183fb1b024d946a1865b048a140ca8f4415806601c42ac855b0829087e01980710ab2156c10f841587aa0f5c1f4926b1b05087e10f803287f700cc1ca8aaa87670e54202429d949a011e6478491148900ce687802d0b260a74231851100e210546878047053a00b42c9840307f60ecc2318033053e28d2023c29d005a164c0388d0f082a100c1fd83b308c6011c3a9875d0bfa1bcc0198a51253614049c58990806701c49ba84d51b0e33ac68280331ac510561fd829d1a1e011c3af87530eba156c6b586510dde1b2c1d0924087f70ecc687802d0b260a7422e807126ea011c3af87530ab2156c6c48da91b260f7426a847318d6100c6b586510c9232921d9cd0f005a164c25f8d0f005a164c14e846307650e1e13b8cee853b0a74687807125961d4c023875d0dde1d7c3288d6b0ab60e1c3248da90d961faa1c3c29d1a1e01c49658753008e1d74377875f0ca235ac9ba85590ab6508ca2386cb1b1236a426d8d9327624dcc52884d51b350a766878071259635ac3af87530ca24dd42ad8d831b3e192426d8d8d26de4ec469b827119e1083e2be85750bf1077e27b8c0683ab13dc5ef8211187105ee1a2879082e70d043794047808e05cc0ef81d502ed011e0b9815b005a164c260820f1aea0254681810f00724efc3ce87c902f6083c0388d7702e6340c04a815b005a164c2608d75021e4efc3cc882500720a7467481a31ae60e2c2ac855b27d235c426a80db095635041748c1d008e10520b9c20f053a33a40d18d7300e215642ad8d7702e60e1c9f483fb1ae211cc4d943878ab2083c1c38d7702e638d41ea802d0b26340c01c84c11aea043c04a8d6b025e143c2cc82371c76083495b84d90f8613f41748825255a35020b9c20f070e340c3758172870f10f41078d530ab20e1c681816507f635ac097823b2ad10fee107829d19d2068c6b9802d0b2613046ba80710ab2156c9f493a11ae10e1e34c820f053a33a40d18d73005a164c2608d7500e202543a985590eba) (q (ReplayFast.packedGroup 6 0x48ec9b64a538cd60f3a35cc6bd0d72163a026ca53009933564b4852e99a7010c8764cd184c6160c1634a4ba1aa292a667c96d28ad332e307821e949712745254cc9898a1bd2663c2d11ee91ba68ff91408dc71b8c374821e9987330c7334cc5803e056265dccbb198a3fdc3678fe8998b1b343698fec99870fac72f4cc19e820fac7a345978062165c8934cbf87f237c265dcf9d1f321b2c7cb4cb9814623a412e4ca78142032a650c00b0ee2255439b4c9b8b925afa64bc16702c23be263dcdf129fe3e5a63cd4f122c531d6050947498e31afc0ab8559127d31b63b7873698d308bc4ae891703c531865b98373174d31664ae9368989b07640e981b8987706cc0d881e29013058c40490e300ed30e625393a298670b6495b4c2182b2078a60ecf9d05ca3b3260cc68d05e50e6e2cb839a980f05c40b78558980305c40b781e297bf0b9473d4bd786064b725dfc0490b664c025dbc559019d2d7621d92fa96b325740f14b3b820203ec0f14b37830a1bf46104b3380a2514257bc3a1253d28ce2cc859f1d5117d69b582c1029e17d239ac7050e6928b6487909c9047208c3c8452d92d214b248cc4a1123126ce38685289363045c0ac45f591620c642de85f49233122c62240398b4600e49a948f5921613b246cc0bf005122fe359947a83bf077c3c841a392da068a401c6ab11b11fa686084368a1313545cf85011501135627a84f914f511e63bb821e802b100c9f4801500aa14242628919097e4b2c231845d00a6200c51685430032005c2a7819d136622fc23c84d511ea1fa474644d59de63cc481884d5203523d613988f488f34fa496584390806408c80e8e9b07ba11cc23c80b7136201ec51948bf84ee09d445f49b3945e26cc528ce911dba0b947f649b3aabe0d4c17889b31846122c6074a2f9d4209cc7f54a2d802a100c1fd810303f202424d9c9b32a2526f622a82c291eb3f943f48fd8917f23d47364509802a142408188bf07f526364de848b137a128460f48f59cde39cc3f48e70917f16a420188bf0bf215ec2fe8509002a03fc00b92cb08d610dc2938777095522fe14f85088b5f16bc74682691eb916be13582771c9d164e32694968a4b183c21b4509802a014c02893e908060244528864f0c9a2bdc0b888030a12132c2c986e50b5e14940ed45af8806024457b81710082143a2c9c5a9080600540488a510c9e193457b81710a12132c9f480531006006402085fb2ca616f425e850f0a4b14948024509a7d20054029840301222bdc401817114a21934327805500a2006400b85a900821bac2fd95e30b7a16bc2848593112914262d486eb0bf616f4af19653098619343278b330d3e124c16182650e761c2451b8437145a142445f88f5142122fe1b2954305a22632284c8bf04961e440ef8f631ebe14247b24a2d945a128c2458a2e945b28b42488c4c917f0d9445f4b33867e1a8a2d7c05500a2005c14b85af0a1e2c861ac826295ef100c528864f223e0242578ca0109222e72572cae5094653ba572ca3d092231ca562d61d012129462018091002a014ca0d81f902ed29361ac826494931c240ce4a478e1a076a51fc8d7043d206e82a91ab26ad13561ee84d5021e196440d8d3283bf13fc0ef48c384ea09cc75040158806238414f80410806023c46185fd002a16f41a289ba946b1de425549b9840654d22c0cec505ca0b447c540159372230c2e085bb0b02100c4708041011e07dc9f492cb098a0a7c2fe86eb02ee005448749c5884e14aa00ac0bf0b0203d42358015138a557a4fcc2d105b23dc24e2c87f138a0f7473082331e123cbc1388e42938b080c4decc0b091e30124dcc40311c226e434c829f0bf926ee3bb86f29373100c020808f067e0bca4d9c72104ee3a8a4cfc5410a6e2cea4ccc197032600a2461c40311c216a446149918b52100cb0980411119200eaf28079100525ce25194b69233153496548fd815a10d247ac4a317a52366108832720ed22864a28104912b052c0f1488f83ee03940f1488dac1256ba00ac10301fa02bc9b68015011e0fec0cd911690ff21fc2508a012c125a5a43fcba31416122cb048bb890e71adc3a048698566223a41cd14108d1207e25894a4903b06143b283770a7648948db9188900716a420185fa8fff05340bb47c987260a5a3e1c2892cad1efe02e805903c51ee60ec90d920a218dc2424671823e19c4993479f8206078a3cec35303c51e6e2d290828f170b549e647398e161ce23c4c0f122191dee281876b288641ecb4847618156078a3afc6b528a91d7637f836f2c651d660fa91768ea731a4632861f190910ce21984310c1e14b239fc6bf02ae505cb448029128a065c0f146f98eb6171c17183ce800300044dc46ed8002267a34bc001180119e600086968cd700044b94669800226ea330c00111f9191600095e08c0b0004a2245e18002489a2eec0012ca116be000962a8b270004524456d800250f22adc001221d156600093b88aaf0004334451180021982287c001231d143600095ee89b300047c944ab80024e5224bc0012201124e00086f888ab0004335443d800241b220ac001249504660008118882700048fe43fb80021ee21f1c00110d10f5e0009130876f00043764389800224621c3c00121010abe00090b8843f00043b041e38002078a10bc1830dfe3082109c1f125d6) (ReplayFast.packedGroup 6 0x2d242478b429ec72d242eb8b4a9ebf43ec1eb4f5da8de46b2763cf5d05be0b3c7634f5d9efe0b4477049af899a0bc408f89af0979165e0e881b487b70f6c2cb4a3f8eea28fa6c1c00b12c913a62e384e887cf0f9c6c14c9d8a7e32724c1c00b1305178e07085e28553160c15442b98e1e0ae24e2c1e920f9207e388881e9323264400a43b58cce0ed20ccc19913891ce63b9873893830cec4e049ad85d226b2716c66f1c593d56200961a82a30544a6848a583ce22927a9c8df29ed13762bb84dc9ea3529c8d64f498d7e505a7a3c1f12b7d3d0e11e93fe927f521c49f4929801624a24a7c00b129d323e7a18491191e140c56c4f4393ae140c5224f339eca407c799809d20490aae60d8bfd05562c7a7a0d093044a51da769c2df05c23b4a79fc00f21c103ce94980f29d43557480884511d413cf6227843b1f6134ae0058d2a8cd3029c3344f39899a13442a384bc9b0336042344f3588d210dc2a1846e9a47003c6914f318af6005c8674f2f8aaa146c2664959a90e256246fd4e30a0613fc46f4f2baad21d0427783c5281d3c66218861485730ae41ae4f15856e0d6a789d25d1dba0b447bd4f0f8d362492784c35505e13c1e2c186111a62087a77cc90b09dd34ae4928d2a8f6f1edc0ce4ef3826a34ba0eac4ff03a935962648119159d23fe47f84d08a3314642664adb9aca13d42808ada9acb35945654ced99da087a774c36f0555223eb2e81f70f7e223c8674ec58c6a1712218c0ad08613af63df90ce9d5f17bc2c747e98fd2163a751c0bd018600a274dc70b1a5d3a56384821e9d2355841218f349d1b568c39b4e8bacca1942741ce0507f23fa2740c23f0466373a73bce77048208fc7044e779f32090c6f84e3d9c7a09041198f269ce3370411a8eb09a271d546894e6f889e115c7354d778326251a1f0cd7707ee0f847ea46318ca218bc318896c9cd3138c2034e63846e3c82730c6671249397e3ba96830ca139668738df288533494a3880290852163a72bcfb3048637d2729d4070819375611f82331ba934ee69d8e529cab0f5c1154e53a3ae2492728c57b0b061b041574e4f8a8e10c2725c7750c9a1b9451f49b7936e5172682cda902e932063188d048b2b16545df499f933e2d0429c8c809c872e9c2a08b069c7b3c5c11b8f989c7725a42954e3984e6099c72a4e3383ae02c448b4b0f8a6a14fc58749078016241c0dc4de1aa5a099c6f04e31a9fa05d2716c35702360b1a70ccf5104d239d2707c2372af123f64b488fc9bcf10ec74a4de5ad760bc2633c767230d24ee06381f329fa46ec08284d9127530d65e284f9151130861fd8c20888f1034a6343df802e0f4a1eec3dd1dd23ff41ef900e87bb0fa41ee844697b72e6c61a8bda98c7318c27b8c669bbf0104afe4ddd8d761732692c1511a490d8e35d83629bb33c6411b8fa69b7318d4abb4db184ea09ac7a94dab8ee219443ab8dd880df00bc0374da980be05341e94da584d609d47834da18b322efa6becd7d1bcd367e13582752871366e79f826b1f3536663a7933a9b2b04642664d9384c202ac3fc93f09b2310fc74a439b807a16cc1cd4d8d84d609dc72b439b846e0e6a6c1c5991b05362e13582751bbd360e0178d82977f08f45df4d89aa1609ccb2348c3918639ca156c2ad1c81361eb2b955e9b07090c8934d81886e147c23745af87be16ba6bfc3ed1ae935f61338e0a9acf0fb46b344a7889e129c8794d7b88be4e326bbcdff07ba38126bac5a5046a50026b9d5211ed135c61d092569adf010c1d080d29033242c48b8d308c130f1401444738a064e0204ec609013a11cc40c93a49adb3d241338f9a9ad73c3c1338f289acf012411a94b8986b084461a4d6589f2318a6b1c90f02ed3586308825e9abf53f479c4d5d9c6a345c2fd4d5b9a7a356611f86249aaf0054a2c89908d73163c35c845529253556308821e9aa708fc7124d519cc6545a6a7c2731cd1353613a82771cb935263c885031541350e6a193e29a1b0d4c6864d4784ba33142f04d4594f613e45cf4245848a3fe26a1c44b209909167e68ee3048a3e026a0c1570d7e078c1ac821e9a7f2e04544832f17a134f6ab1827704d6392a69bd0a31f6934d6a9c82752ab5139e27384cc91ff23fc2664d318b7a1b02697c7710e6d34b6288845505e133960ee81d302ed338e6728ce29a5718542c74d2988421852693c0ab04c5349625a84ec9a431c4c387899c9a3f12ac86446dd8ed21b7268ec5a70a221a8a5b0c5110aae1332523ca47043d24ee070893a903b186440e4b5b96c2150429b8b5a9a371d6c3a886f290130fc44044d19ad0e424a68bc5bf2bc9345610f8cef855e33ba689c6150d6d17962f283f707d2385a687c7551a1d34464ad86ee92c702f44b14d0f8c2a1ae2686c1e31a17045c4de47158e2a5022684c7772cc5341e2ac80d29a0b18bc4b692d89a0727f419089ca998b005c6624d018dda0f4a67fc42320d124860f6892099fb1ddc3af413f987a04fc6414cfb8dda0f4267cc7bf045133de35c821e99eb52ac0ac4cc7998e3b42679c3d7045d33c6185821e99df1c3c2c74ceda3fe1aec2c74ceb8a822c7a1b1c3c30b9901d69da8074857b0af41b187130b1d33a664b8dc902ca3892673d043208133967168dab02ca36d2671ce2d1b613386a6d8ef299bb38c471c84451c65336630f924e99af))) (q (ReplayFast.packedGroup 6 0x1c3409a94ca917f231c8aa8775117e3734b41910b0a1a416ca6748bfa2aa002c2d385e722ca198c2c780711aa6080caf380208bdb31842f68a3f215222fc8884a3f8bda0cdc630800b0b4e1b841019111131e34640ab9093211a58eca488d1726d6526451f85f88beb169ca4b820f0bf2454c56983870b8218647d58ad70e1617d22f6cc610bda3ede45f877721521bdc3598fb6917f1ddc85486f70d662ada2f6c33718c2231c00585a70dce1b848ae95e7224e179c8b286630bda01c4665916712fa236c86b84c3117e2a9627a85011549459e6c59564a2cb1b8424b5127a24e454a8aec20318c145566ea823f0482388c2d38724a2a7169c2fc85c12ac9449e280869111c9340e6e6910b0eee42a414c8e5498c30cdc33a9127118e002c6818a0116e629ec0f78321170642a42d391470bce398409a8981974e31844c04e618b4e0e1c730815293031bec38689812305451e2528ba29a07231c88188c7228e42a42518d02a28f0cdc8a2c8c72262169c0058685228a2494a4b51458d0a1b84373800b228a17b4665838303a641a44b951458d221b9c2d385f90b820e0c0e888b11eef3ddc674513d8d222e0289dc4a1150944de2df80f510fd449e19b969f118e002c89b8d4514f61ddc35983210dee2e0c2d39126a26f1404898c4a31395449e34281512c76424ca19822512724dac68a85f8a23f1ddc37b51158946273a881c4a313f5116e22d8ba4a203140427a8fc1150143fe7e0898ea1df140427a8fc11549439e2df85f8a1c729ec1908b829f6f3edc27a8aa49f6f13ec1928bf2956f0cac18f8ab109ea2ada7bbcf77064249ca7bbcb890c322e32072c0e528d50cde7bb83371f6e3ddc19b91029eef0cdc8718f7710461e4480690ef0d7b1de41c181d115360a6cb1d85b12bc6230c9d69367238a0c6487386bd1b1636941e88239221e2dca7bbd1012d1d0cde87183371eee1ddc37986b3222642544c795e721fd444e6f882751bf5442608d8360866f3ddcb678d1b21c61ddc28691110706074c0e786f30d661abc37a84ab11720cdc884829b2242230c9b390e707a2443a888cbef153e0c945b9510f84ea0f82884c50d1f3a0a8446193671fa60a5c6a591df01250cdeb678f770eee1bcc3598d1b0a1a1bd44c790ff066e0a6c89090f59d0209d4ab24337ad9e1ddc37a84ab066e17e27bbd6cf1a363ddc3bb850d21c1438e14f88c721c643d4881cf972203080ca9750e3853e17f414c81fb21c644b4b478791204232ec81f8e2320721c8c11f8d3ea1ff140453a4fb7904642527cbcf9705c23eda87ac5fd104640847d950f1822e0b12877ccbb04ea339a876c8c71172034272ece5d04ee3e6a873d56519d229d2872d40527a9206e40d965724d1438e71a952f104658ec55dc577065a2aea870c1bf09954366a9782031045435e4a5847ea1ab12945064517899a145c26850d39a420d72868c4511f993e16086810f1f093de61688f789f0f3e1c1688ef4a18f445c241502585f2409285fd50d1fe942e623784690a3a1492843d08707a128be800812924c5230e5178277118542be13982751d513a167f586491fd135a61b68c6694b335a452c4be3893a013252cd2372026115c7424a1397c6284a527ca59091e129452750ad9d3e09dc81e50a79b2a0be2852c48f1911428e220902ca1331bbc2ab899c9b1339346c4508f8af644cc491409d9d6e3ac476b809d1db1422e11b8fee98230ef46084de788a2379a78cc3bd1e3251ba843d0fb0cd5420e14b863f29b909ee05d827aa1030efc83ec4210b1d26d624889b48b2f075c2cb4d798902582431b8d788a37134428d84cc93b327642529666a0f700fc79f80ce857b064c15e507981a6331468350778d321342784c0a31e1141b608b92169a1f1d6c687506b8ae245e254dc79115361e445b7832914e9296652c8491195d418601d9180a0bf045c014436386c61c1282ecb832d322e92826c70b09553386b258a7c99bb3f144b64a9b86622a6a22dcb73065e29ea225ccdd19c2112c22d8ee6a083273c27c8a20a0632aa427c8c24931f263c54f5025899a13449db851726e1408ea6c81178236045c0f150218f2240845b985d7181540862ed95bc8a37146c25e501f999610d255dc31f15751dbe2bb83211715182e305860f076e590a378c76f0de140363c8900d066240764e784a515513dee7bd93c09d2b1dcc74a501ba92a1442665c60b1995333e305863b199d40364fd84a516f9400eac484a1175d4006aa9949f09162ba27ffd5772c1132364a5960894874354521849119193ff624e849b14153feeac395049fdb30442478c16943f5084252848f143d3f865bb848f16f9307e2448c1e9fb7377c4c84fd5a4d64b4431d82e29fa714346794fd18eb60b8cb39473f8e7e0804a2e4fcf89063dc24ecc9df091e27627e2c6110c1a1b8a54dc32715353f063bb89a69f63275c2528ade9f5f305c2528a1c9d27115c21f8e929f233e44b2b449f809a127ca114e9d8912552a0d2ce9d034a3bd27d6c35325f20b1a7d3c57b0ae6160c41c475d974e2e3c3ae8b069f3b15ec2b985f89f2751cc17c4f91a47641c2784c6111e12098a7c1c7550e9a1bba7bdd0a7270922662be88989eeb23fc1db4ec19d822d7c2ed8b1093eb2d4424889f49ee3507cb4584a5283d3dbe4a584849ed32ebc2528a029ecb) (q (ReplayFast.packedGroup 6 0x81c010910b1cae3734854905b08161ddc6818a3f19e60c7c1504021840e04d484a8dd50be6231c15082891aa608fc010445b92960b8a103c13508b61ddc2f38135040e442c85486f70d623734681905b19e608ac205831f802e0a246698d58840f0c7c34882030bce04d42f5831f040e17d455488e52aca448423d858c8beb0c9435e8bf508f61a445fc86192ac9081e101831f0dc204d42f585f10eee081c2f690310f061a1434881a311ca55942fa83871296208e2478aa28beb081c69085f50b1b0a642c647838bce059c1018135063e17b481882070be21e0c0a9c75702a6199c3fac939118e0a823c1c5ed040e1b842f585f10eee0e1c69081a300e218942c681fb053203ecb26906d0beb471400c964c863f1ddc2f396cf1a361bcc28686b3063e40c435e85f513861cae24d8aa08beb40c43bb850d11ca17d42c646bd864a13e45f9431f8eee143418f832b15721af424d89c315651af618f87770a1a0cac55c8abd0c3217d425289d08beb0a6489095648bcf04d422d85e70d22080c2fa8aa90eee1af468196630b191af610185f50bce04d42f885eb11ca1ddc46a81a300e235b22fac5e70d2213e43bb82030bea340c6e696630542288414488cc8beb13e43bb85e7040604d42f885eb0bea17b423d800b0d7a068c038801d00ce231c51246bd801655942f585f1294218640d18071003a019c51491a5091e308a2fad03112ae30a40d180710c3235b22f6c5f1117a50ccb1d90931a3242347a0936b0c7234841c345e7840604d437a85f30eee1bcc3599031118e1636252904088f7416ca0e807888b757342f986b52442373219bc7771d8504d622d813516e61cac6308b72826b11ec19b845b2a5e04d4b47447b866e116ca9781351f2d116e19b820310461e4484a833108b617d43c8845b0bb6208c2fe8479847e388a09ac337026a54bc23c8b73212a1cac5cf4479866e04d4a9784791d02425223cd52f08b6425209ac337026a116c101882322aa27e414f86bc826b0cdc09a90951c6a237c26085c91b9a17f4af19653230a169c327864d0e6233b219bc4790b1a179c2c6847b08f20cdc880968e8b1b11ec37a8d1b2d9e11e419b820321de17b42c685f5853e44522c6c23f0b1917b603683250b1a0a7c3ba850d0946285a2c6cdd51f3a354c13b826b1b6a20846f1447b88f20cdc23d858d0bda17d2395c29f220517d646391028bdb0cdc23c847b0b1a17b425188c7139517b619090a9118e128c4fe458d9f6e22fa23dc47908f616342f3c4a313f60a7c630458d88f611e48a2833688f7169c37086e708f20cdc09a88bf001608fc10191270bce4594331858f19961844262858d12fa459a23cc3370eee11ec85486b508f21bca23dd11121c60c7c1958ab088f311ec19b81350cea169c23c891b16e629ec19081ed170617b42f38e610e6226022f6d147118e280223cc67508f60cdc09a853322aa11e40058a9f222239840f686fb0e62235c6078bfb06da460a23dc3370eee11ecb678d1b0de614343599111156e351223dc337026a11ec23c8d4514f60c84a138b8288f30cdc09a88c708f111ee8889427131d11e600585a70dc219d43bb8533063e0cac55889d50bea07bc2f38e610df61d5c331873111ae1c342c78ad7157e2b4466583730ece061c39588890f06124406b906915990cde19b909487c30a7c50d4337866e0f848808337026a17b4262956c87c30cdc1f096cf1a36080c55286b308f10f8619b81350bda373410183e115490cde19b8d450d6626ec19b8d450d664a1c5d3815116e6246c09a868509824234b189661058607740aa87f508f6331c5d147f58d2a1b9c2df85932682068c6659068866f0cdc10190fe866f04d419b8dcd0406263c1f0c4c10b910cde6fc829f04062a7c50d8067222504d609a833707c225dc3fa90d913f22e7c14f9103066e04d41f087f512ee43644fc8e81973e3a0414f91309d030a7c1978df789462832630c4a116f92e7e89d84a109b927e66e691550536501ca674977826a1fd422dc45b0aee2b541968a9e8feb04d486c90948b93423482d84eb09da1724a0e43e1826a0cdc2fe85a70bf60a7c2df87f521b2425435e82d707c11fd609a85fd2ca60cdc8c289770b4e24942fd85bd092616fc14f91570fea425435e845b1d025ae4196832b22951fd62fe952f1046454ca63831f065a30fa0b5cdf7046a3c7209acc61026a45740b5909508f74d3c3598a3f1a8905ae8ae8c61026a1b0c19b916f1bea395c7d98a7b174607b423d87771e362dcc88596830dee14343598b83173e530c0a18fd30fea00643d594d913f205aa23dc02f08f6012442c878d094a01ca8b7d15d18c245bc6848d44a2df457463082031a12263a8aecc61026a0cdc37386e1212a37e42f3800b22a635145b9896d02a20abc9b58b8f21262e0c152855d1ee5454e14f8203153e286c033855d1bed37e62d385f90b8237e48a98faba22609d411a8f169bf3169c2fc85c1292e42543738d4516e62e8c68b94331a161a445d38cc78c32331a630c337026a17b4aac8337026a17b41fb83f51bf117b684a85ed18c2080c89345ed8bda318600585e70c9a19841fb801c8bdb140489d4135866e31842f69155026a28fe3ba8dcd221642a414d8e54826b0cdc63085ed117e4554463800b0b4e179c1018a9f143644440338e611c42) (ReplayFast.packedGroup 6 0x1dbe000876f093624ac263848917711dbe5d7891f098e2ea2395ca0b0936280a126c1350002101c126872b09362a12395c40707aa0b2427c872b17820ef4a14472b8c360e32126cbaf049a552209ac3a100021a1c09a8a8506430c8435cc48f14fd0c866498a5d0d3241dc2a68543099a2a2454184a9103904d6000868708720f54164832102c604d2190c4f900020c8434c86af0d633f045e046af8d32123c7e08bb4864346945e090770a9a0c845e24687939613e450386838d661a644dd45ed81ea17ac2f88f7105421ddc24184210345131e3439608871b4bb47d4424d877a2ea209ad2fb1be5008614d801dac764482000c021026a17b400e8001081a0e347484001803a0004010829f026a272c207849d074229f200ec5ed0002008414f8135098e00741268dd5065a0a6c4e791c524321244551424d8bda425200ec4c70bda0004010801d026a42543bc8a75063e1dac14f89cb0bd217bc2e7800b0c9a0a6c35c963b093a2a0453e86a9049a20fc43e82db0da909360f79593092214cc53f8421049a11922fac49115d517b60008021003a04d42f385ed0922080c48085a3154517b614f8203139d179e14f95691396168c2c6c49114fd131e000801d0f22080c5434001803a16342bb800100420a7c09a85e7065e131c4fd45e7800204d400e858d0aee008414f8a0d098f47b424e964a871b0a6ca03400180420a7c00e8135071a16342bb81ed0bda0cbc54d89fb092212745bb964b2af617a42f785cf16f21aa4319876b00160e8420383af09c220ac41d88792b261b542998675098e00042f345ed80420e342c6801d026a0a7c2bb8a0d0f22124424e8bbb2c9618cc3bc85e90bde002c1d0968f1a3a14442a685e78b1e1084232458da12a0e36281858d003a0e322c6c021003a0a7c62d81350a0616322d1c00b243218cc1de84851a4a101c07583a7005116365068491093a2eecb3e83bd23a9008600e858d0f2200842f68aa90bae04d42d18a9b0bea179c48084788beb2aa42fa8dd5229a169c6a988e50c362a842a6948e8beb2a6c55489010bcf55ec41145a38b1a17b455481350b4647b439545a3a12a0074b21858d0bda2aa4010813507aa240480e85a30bce1caa2d1caa922f623945568fbf2aca168c2e4914d095212c42d48aa71f5220747658ed08bdb00742c68791004215dc28190948bcf0e848d2854d09920d3c23284b1017e10da2c6c20300410d3e1d09212864318647684021803a00841a7968d064216343b9838303f640322c6ca752d1a34fc3c883791606123c2528b7713f6126c649964a86f318640f6876b0a8207341bb945b18ce2104366874710a10c8600e834f00420de419096b914ba0dc416c8edc86430c8469f4379869e00740108379065e1dcc45d90d486f334fc30c8c971c490d3e84a80218042007409a8153064747b4141c49b2cf9008600e82832ad204d4010831f2af658ec14c8f70863f0c7c543832314ed0c7e197876e85071e442818a74840f130c2034021826a007401095690ee6081c86588fb2285081e01089892cfa126c0a9d66b179900868bd8021179a179c5e840218a062a1454486770c323efa00ec135003a5a0c4938153003a00841038b7d14ea1bd43bb86f70d6244f43bb861905060ddc45c8b02850707b448a8675069e0a0c2a0853716ea2c0c5bd92470d2a068a103c01d0dea1a44103801d004204d48548f77150a126c8f68a7c840f054c00e86f5004204d4348831f1f69054e00e802102a629d427c8d0916f1054e0a98135003a5a0c49341538042007437a869102a61a5437a96830eee42a4b3186f70a22081a0a9c01d0dea1a540a9431fa3da43920a9c01d0dea5a0c01087772cc61bdc2888f1f12b6163400e87772cc6008461a84f90f062f0200ec021026a17c42f985eb063e007448a83790dc2054c1c486831fc1054e53a85f302a62df21bcd6cf0eee1cdc5be8a7502a72e0430c8ce8803b0c7c00e968f0d2204d4010801d063e5a3c2f98153150a2a24190c3730c323faa0a9c6e10be63ddca43815305b20c820a9c6e1290e17c42f98152864317ac3308ce904d63ae2165c2cb05b63e2a18fc01d21290bde0518071851a52d200ec01d026a17ac2f985f100421ddc038891514ea2df427c816716f21acc0d181510de64a1c2c185ed170211ec5b782c30c3237b417b8dda80e31ddc00e81350be617c401080710d220c7a038c01d026a17ac2f985f100420c841bc807115090de62f984f91eee17b45e08167186a0dcc30c8e0a86431ddc18fd6cf1a361bcc28686af0d66081e78f895b0b1a0c8427c8b86803b04d42f98021040e007453a8b7d0d221e0c5c0401d826a17cc010801d150a081c2f585f100e3233c342831f12d90076103869109f2081c33a81350bd617cc2f880210bea24ac5e78bc10d0a25b41b985ed00e22e2400e816306f21fd41c343798be624ac2f585f11a421c345ca8379178d17d610381350be219d42f580210bea17b43c1892f171a25b4038801d02c622f41c3894d091e2ef245ec92f0bd617c4690870d17322f2c1b283788f07186493646bd8aba3eea2facc350bcf0dcc30c8f9a840f04d42f985f100421ddc37986af0d663c7c4ad82070b1b2a1418fc4a50936123c4e58a7d14fe108422d42078eee04d437980210d6617cc27c8bc1094a231c5034021826a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5414f8fb504d609dca8d8f451cca1f2c051881321e6334c7d14135864a310a023c4cd09a2138c3fb401d803a1fd400080472ad2373409a8d5b02d70a2446a886904be3cc412e4135826a007402387f51c6a55a46e6840f053e334c00b840d2cca31e2023c7f5026a05ac0238239054e356ca9783a1050659f2153c2892c76235211cc7f5003a3734000804702d604d46c4952f074a08e2141c29f050612744e5428399c609dc141423980161de414d8651124a19cca51416b826a1fd400e804702d6172400084c305e505ae14f80011b9a54bc1d08cd301a2028417984c52d45011e00080470b92007409a800b096650fc492801d2c6a04d2023c01d0fea3734207952e803b1e0c2d387f5026a193c3268511003a011c0b541c990d209720b5ce350bd255a46ad914123a215a2023c7830b4e04d414f800b0c9e193428887f5003a38d42f4858f0002011c0b581c9045a101a0e4d163280e120c665831105d505ae82d95dd080e005c66941678512008446a40478f06169c09a800b0c9e193428887f5003a38d42f4858f2ad20004ab2804702ce08e414d802082cf55a4ab28f070471011e3fa801d054e55a2010c86925790076010801d0f06169c3fa952f06460aca010c135004200743c185a7026a0a7c005864f0c9a14442f4858f02d6168c000869f0fea50cc2639141191647440238e7f28b213141d3842d101211dc019816702ca3712023d67d0c4a011a00ec1350c9a193c3c185a70fea0a7c005801d2bc617ec6ae86b719da16fc0ee8485249a13ac3a184c3098211940c3c0a50a49007609a829b0f06169c09a829f0016193c32685110bd2163c30085a307aa02cc26986750b9e1fd4321800105920074b1d8c8b01a210e41d0881f080e208c0c38249257a0abc17586a5054616340e486830bcd0726ab28e590b3a0e5c408880f1062217431086810a0a1dac36b888110f21ed43ec87ed0bea124455a81c9152517d64ee89c906ee1c022c6d0f50be9061e23084c10a66207cb1d801d0d3e169c005858d0c2a344c38984ef026e0a9c0c3828304d63ad2411c4650992138c665458d859216342fac47702ce05949768dc2830f29dc4e58a7314f22974544818715051636ab286250bea059c2c645f58bea2782312c331064e27442488ab48b1b08cc1358dca86471fd4a978e351ab60c8c4044569853e0dea263c6251ab6059c23bc58d13950dee5f192568567455c153418786f6061c45242a79f565592116c3a1191603420b5c1351a7a1fd4af186130c2247446a8849702d659f435f88d50ad105ae6a89256826b131c00087830d421a7c34c8823026a002c0b58dcd054e39dc17582b311ca21448d685c9144e0184b03822d098613040de8f6b191607d4b51874d18e2032423b8f191bc214d4568485180021a6471a840f0d3213141d396a310a22572472d14b0da613dc47285c9144e1304535823f1c4d2396534837715e5131e4118135098e373246bc4eb126613b2263d05b02d600043c186990d1a1a7c4118135054e2354263840b1c6a172469284b1098239dc17582c7071e235a263c6990986172426348df9b1635f246bca6b1ed5235614493ca919b2ac41938ad4917f087c33586c0917b005c00c900b0dd921460308446904704d40b587f50f06169c8a690f48473369411c8d8a903b256c4dd4809aaca08cc11f82771b590c8691d82a082d704d419087830b4e04d43fa85fd229a17dc2df8407098a05aa3fac7830d3200023c1c2f300011dbe12b82a08e572b7c30c8ae28d63169c2fb43878c1a18441c346af88fe120c2e246939a9a1a1e6a78e5c8ad315a4ab244d583b20a5a190c4d506411a0e141868184ea31ea33dc117058d17b614c857fa80e101a069c0a301a515a613b857e82d715740b544d584ea39da263c40d1c690a9e0b38165054d0e361d180c500890c8e144801c86433ef41218dfa854f09046e3428399d249b20a9c6810ad219ea09ac283026a054c191952e850704d40a995691eb254bc0008321150e0e3436782a705061a7c16483a10a9a0c4c9fd8a5d150614e49769014854f2a1c36781532ad254bc54484c7054e0a0a263ca892c7e590c2d385f70d6e16fc8a184eb249a075c25484c115065a8c40e8a5c854f0e8421c86190eda38ac18993fb2032297454181e9094a0ddc40482a6871b0c8409a81532ad23d64a978001071a0a0c34f82c90742153418993fb14ba1354541438d826a0c840a98f592a5e00041648a890c320a0c1d0838c864304d40a995691eb254bc00085030642059c0b284c705061a7c16483a10a9a0c4c9fd8b13179214e49768e12898f1a1c5e843218a0604d40a995691eb254bc00084c706421a7c16483a10a9a0c4c9fd8b131792135629c92ed1f49131e3c18bd0864359f430d926c849b1a7c4c4413580022d540008321026a13542f68001064204d41264321950a1a6427c86b0826b000409a86930d66270c24d9548826b0c84a0281350d061fd40b3800b098d1a0e24d8f688643000434186af07420c82357c683026a13e40b3816500021abc8d28bc50d0f18646e446838002129434344c787aa00041649429098e0ff49768e16826b00045aa8001026a135412685ed8d062a02126c5010d06351209ac13501ea09347b480f51ff9093600585ec826b04d412683fd0ede1caa3fac49b14f9) (ReplayFast.packedGroup 6 0x2eb45d58b85172249ec5ba4c3f823a00a2336c66d09d530d60758484985353c4b2c4bff8942128c512496992d214c25fcc4ff0a022b825f9c02901d633fa5f4c00b261625aa5f1ced502c637f25e2c7a100052ed61a285fc97532ea454a8a989753140c5f44b9f857e19bc1b04b999a420d7a5c6c4f718492e1e0339468970327a42528b2296f707d46c14b7997a215045894ab7956e126c8224a9589ee140c54a46d98ed61b625bbce950a8a45225b7c48314852c867fd849b2a61292e240847f01de5512521ca4b14852bc60ec81d303692a6e0df84cc88f32a6c23c4357860a0c1c1ab900503c50d9e94e836729d22d021b3c37506ce314256bcc8706ea2cfa56ac2371b7929a628084f514d12b468a38a00959b128c2508a0a957f12945ad498b9ffa3da23b6c76b0ece1db465e40eb81d6262a155c36f05552aee02c8484956f4aac8238c649563429464a4aa7822e1772552c7510b9927c624789f08d5b311c62486ad19692a8e1e38ddc953f129450d4a9b87ee0fa41fa8e1490cf1da443386dc950702c44854441a01211047434a818cde49221abc1e306ae43c253bc91706350d8e3ab8362947f3d7c86749398e9e28fa26ac00b05720d6c49c84d494eb0b0c0a3817494d7342c0ba4a53845633e471683d686df306c58f836f17f9292626681bf2d8128fe3aa875b19d928ae91d905b047127464e88fae944f2c8c618836f17fd27e6a2b89bd2d81274624d964e9387463482d8404931f08ac1eb870b045608a467c83d7002e0064524498186d60ddc628435581562c82096c61106aa04b42ee45318e1a14c24bec7711d1925de227843f1f85202602485b3101125ce13e8f4292cf31042488a2a8dab1dac36a467f8c3e19fa4abc03b00623702499c7050e6d24be37681e3014e00a23b0c0a70ec11f1e90887c692570324060890e872f2ec41cb8a7c87bf10ac1ef4631801618c2493caed0922278a35bc3550d6d247e0f788aa906320c41cf491b9aaa352a48ac97315e124260ee8e3291f72c2c1bb8bbc9047208c5c048efac963384550832d15c11e764d8879c91cb07bc0f489c891b30ddc1b68b0491a70dac62f485186ee0db4598431f863e2aec54d4831a136004a411c3771605207e2a08f0c902735b413a8d9a901344a42ef44e58d121a6c2c74047899a139402347f7858e4b34b3d40cd8ab2033218fc31f15351fd625984cc80b7016cb1447d19e7a3e847d447cb801634543aa8d2b08aa0d723e2ca01016e2c1a3c1c32715651ade30887168d072e8c30c8ba68d030f5c75e4673aa22399a010d5e90041198608b82c28c833adc71782711dc5189624d8bb08beb1de485b45ed87fa11a22f3c1ff0cc1168e5d8849b1799159e6988cca8abf24245bc43d3a4764a7a12cc259052d00060bc80008797087c2558640863307e449e42ed890a03bc8e242a7818a2362136c6490acd08b6255858e80031fd400041678b52453204ace9f1fd209b47b34021a8660f2c9a885c70631007602f890b1361000600e88c3054e157c0008299003a08b41e981670b46040407d83230706028c12e93ad00421d3c592857b2852028c005804307a60e8418894cf012a0f2c1a98ef909860bb22d1c40f08f22e8c53d8ba52a9e2e9c24d837928ce2e6a2afc01d0002157c0b583228abf08b4150827d000200741e982c90abe179c2d1845f1f9d168e116801d00020b242d182752a59157e81e8e251e6e157c3e8821c8b470f4c2f384390b45179e06896b921c9168e13a958082cf0f4c1648df51f663ed4469855f02ce1f1478d877f0b664ca2153c22d054e16a48a694592c7e2264b21801d0b46557c8b68f6f1a6e37547b881fb0209168e11682a70b524534a2c9643003a42542d185690645168e00e8dd5045a1636150923b1ee10a9e00e88c3045a17f41ea9643003a000416482a701ea15a42f6858d1c4a3cdc47790108b1b09ac78595271bc515a614c93ac854f000400e822d212a0c8c2fe83d50592419c6ea92ed054e404211cc63f047114965cd8505893a2802263c4a3140508b63fa822c88f311e471183eb1c2111e61fc83ed201d0c461888a7a88ef0c941988c3e872f0ca45c2422d803a0004116816b072e557a1e9ce57048211e21cbc397045a0a7c3bc829b19164d9caa29634872f08b4327829f0536322c9b391c4864735cc13a826b1e9d0ace8e2840c845b007411688c2847303c414b422d845a0a7c00e80010ef2322c9b380d1087208e4021919308c6329c04982b31d22568c85b852f14a6533c5838f330a722e82159c7791916516484a8dd52b3a0acc8878d728567390c79942398002007411682b305920a7c3bc8c8b01a210e411c8dd505360e0c0e886510eb618cca42831908ee3784188cb8306522e92159c2c9053e1de464580d1087208e46ea864d0706074c15988db090a2bc2159c5bf0bf6169c17942399bea54dc7d183ed25f508b61598239053e1de41164239881e0a7c3278239045a0ace00e88c285070e840684239803a000416482391baa0bcc20385e90bde1934327829f00160074288858f0506230c64580d126ce0f4c210906903a60e0a141c5e9053e17bc327864d003a144420383bd0506557c41c8a048507101c1de829f0c9e322c1ea8282854f09d47e3428381a210e400e8001059211dc97d89671c2108e66fa9537005e)) (q (ReplayFast.packedGroup 6 0x2c4a442b183ee1a2434f869100ee131426185ab053e15fc19c8773176a0ac42d6872d1f0e26e488396b3252a1d543ad86bb00ae1be422f86e91c9a0ec2396c33903ee1ab453a45ad83ee056c14f90210f223bf481b9039021e4efc0ef84f70f324a5441286ad255a3e32158c077053e130c348869f0d1215fc1d58bb5067216b481087910e5a0ac427f8c090a722c72158c15b1dee40d408793bf0f321f9441287f50d5a3e2432f82b1262e0d24813845f222e557a3fac1f7134202fc85645ad8d3e130c26280770d221a2419c85ad0d5a3c4c27a9205220d1ab60fb80fd0cc116b619c81f7252a29d478984f589ea13fc27b88448b4714e45e344f589ea4e4429c8b5689eb31fc27a8cb28aff16ac0fb907f259238c21d8ceff05a23e3a03bc087220a13149b483b100ee0e842628345010e44146c9833f010e0a7c835917b111e375c2d143b180ee1a7c348879107420a7c1d8849b04062ec21d8c203179901de19f85ab098613141ea808707420e9c1d8807709ee1b0c88281f7252a0a7c351906b0b1643044d085ad006645ec4478dd71782126c5d540778d86473c0fb9105112a05d40a383b502b60a7c07a833f0d4641ac8bd858b2182223c4d08e910b5a00cc7c3807687630e8426284c30d3e1a242bf40779dea38847c283b100ed16b605e91b28aff021c88290750ed61b0c8e781f7112a05d40a383b5252a0c742d58675053e4da42bf86ad0b5a1b6444088430fea53347c3856503d22c8a3facb49107a32622d6c4f7184a080c5e0457f810e441483a8087220a07dc0ba92950ee6021c24d848f29fa0a640058cb9132a116c64483228243077409080ea855f17846c441db84be3622013c00b004e1dc468a40f3a39615fa013c4cd09a2002c14d877906fe16b401383450672076cb3f87f50962457c0a69295124a01fc042865100521004334855923522dec68980f30aa9076e0058ddb0bd219345b08d310b1e125c5238ccb0e22473c0ed84012d4d009e01385ad0ef20a6c4d79601068e3d2435f82af17ad26be3bc8ddb0be626ba2d6c5ef0b5926be013834706fe1de426684d11bb619345b08dcb2d8224044d7854f1e724c3c9064dcba6ae234c82a49af8ef2002c0138ddb0c9a2d842f785e906fe0a6c26684d11b96101c4d781db097a15548408cdf08d1372e87588c29a2b1cdc67bc9552b452d8e8e88b39acae362240dd357103641524d7c347001626bc38688d3043e33dc18685e11a1e10940688d8883b7076ca2f84bc935f151c9be8dca91a742d4183961e90a32ce43c848398c9e332a013c00b0ef20cd419f89af004e07d426884cd0fea20e42f485ef0c9a0bc467092cd0362345433c8e68850f1aac14348398ef2002c20286510c5e510484b47f789222eea023c85111a62d8a013c00b004e17bc2f48779067e26bc499864d066a134426687f50962163c2aa804721d6101c17884e31a2a1fda023c8391b11009e4d7833f0ef2568c2078405004e19446978f3f21d618bc79a8046935f1de46ed864d0ef20cd41a08b611a6226ba6edc40f080a015c7454c5584d63d2a45bce6f1bb510a61b5837718a909beaad88b704de54e2079c517099a002c203817100fe021421480f3186a108425d858e81e703cc0ed4ddba1a239e222cc459088a3bba6eac01f096a3be20d9c0d103662eda4d7c2f116e226ba6e6c3bd21ad354e00580291aa6032a219c4330a55338e671890c9b9733a42674dc586e20dcc58a4d698dfe35a26e1c37718cd36f61b88365160935f66be87908cdb24e43368cec9b27486c6c98ca2948301fc4d049f589ee290203cc9f500f136d631a9544954b1d3c5524dad8a7a14fc58a4d9b9eba55a2537d25514dd364e90d853f16c535f627b8a20824b04942034d739b82090c7704d71a1163c926b6c491191313dc644452f8eae14ba6aec7690eca2d8a220cde70881068e4ad86f70bd6068a6acc3bf1edd02a60548f6e9aab35540d38d589ab7355476f4d5985a2396a6aac2d11ef922c648488b09aa7257409048398b0620e2490c32f12412c86ac38b2097d34b5c5f44d4f81563eb26a6c4531d250af601282bc81df03bc8584c798d7631e2551c63b154509660748258852b183414a4d459e5654ba695d46b1b2531a60fe8c68920b0ca448248a586fa2292689c75b1a252cde3068f06920f07cc48348398af620e229dc53b166d30e61f68c38932b02944ca4d199ae238d2673c31d19cd342e0388b709a1318fc681cbf31a030f0461a4a8391ca564a4fac1d703ba2a0a4f8c9f5094a27c44fa4cffa0b61022160c2c322120b02674c1b90316064425e431792120c5a671d5731c1d33869068de496e304b410f4b0396060dac5b84cc7a20a102c94a8d0082370b0c160811b223527a605c89e8852b0a54a354c959c72386260ecc951da6307265ac085192f01fc014487590ea103a64ac2d905ae0b6c7724c87a0921e4263dc117057d2f5e7a891ad17ae26da433c5d710cd23960f688e498f30f0c2754c719d060fd41fb8e0898273b7c1728ff297ff0efc31d847e967313dc6094a9fa0d2120431d83d094d32ffc54f8c0a918b23147804a6394d22ce427c8a6291c301544704b0d962613dc58646afa0b61aba630c3f51e05292e2419407149531460758c47929641a255bd2ab156d310ea6a8f9298830044a174b859766) (q (ReplayFast.packedGroup 6 0xc746ca8d1b2d9e269c2868c20915f01dc7ed80ff08d22c9c457936d16af03fc6c448af8a8601dc7ed88ae968311a4b2b8d3c967f2ce423445c98b9247dc2754b2d801600a2593d3ab01fa48ec07f8b251b1125be2f8896e964706dc02184c8960f02440004abb947602dc59f49618b1e41346a542d585aa258239cc54d0e7108c696e8abb04612c0e008801901192a9619f8090824307640904a4d861608aa523c16b1d2111b688b846c945f405c81e83f11c510a4e18582929373342cb3b49af896200ca4c1c46105c526069c48c6a9293098412e8611209506ae3088260834f2f7c71741a5834e06ac0d241a79dba39cc0d38fe6928f361c814494580ee0a7c517492998f619840c7870f0e5a0d82487ccb9031e4af2486c4630e7923fe0518b24912b031c46d43c5878a225246dc1f3010d170e2458ca488fb170c23e405f80be0562465c3030cc1165e2cb85e10b2e1052462c3050102078a459d6451946186464f472b80ee0a7c66c8077053e1caa44ac90b29a51ade22a86b7043d223e9b6835a828f051c0bb48719a4e0a5a42fd46b2cea17822c0c58116e5211633583d0904717aca8c83b68a5b0c1c69844bd8a5a400a056c0ad097a4012055c0ab200a184452647f59d822c1c59f85d716791ede69e82410afd1e668638a2a8e5b4eb465c85830cc105f62d2817c8e2336f4581458b9b3e0fe47fa44bd8a4e10d21a9c0ab022e0d4c668436fa65e1eda0fbc29119e102060558353267e43c203dc117097901de1b7808100f601dc0fb80ff1b050dbe3888076810f2bc40824077810e03fc03b42938526087a03bd0bd010e03fc03b42b986a631ea122d06f0571084e1f483f71bf901de03b80008293099c13a8f5a80ef021c07d81f700ee0524207829f080e16fc8648d9520b60f54005815b252a05d488288ff0b160cfc1a282990702084c52488e90e6e0914513849b06dd091612294a116fa076cab5414980ee07dc94a817502921cb4043800b0b16441414f833f176a0a641098229197209bcac4472d88f24abc46d46f98d2226222c5c0bf018a243a2c0c371160d0abe157853d0df10abe6758c1a83b72e343c84087855e021c0ee80fd2249021e15781f7243e357c04082af001607dc6b180870ff202ac6c44087855e07dc6af80810016358c00f829925460e0c3a6829f010e58742fe81db18320bac17986a102ee0b1c0eb931f06c2096c7ea8aa50b1d076e15781f71abe02040058d63003e0a641c1874d225a587404380770b02292497794d92792076a2c0c1df118513d64c08b4106da2cb225ec661292a26f2218c2331e590abe0058d5f02de07dc157442796ea2f545f8821112190ec66e2882285b7147c21842cb91d631b2158cd4327c10aa62d09378842705d40a582a914e906663758f7480ef084c03b80ff02f101de0fb821300ee05e4040807b1b0501de2c580ff0332084c03b82f28333162c07e821303ee162c03d8081010e0b6c96485791ac615d42b8829f056201dc00f86f502ee075c0a6814b19f60b0c1658a9f1f221e642c0819918c6126ca5742db853e162c043807b042601dc0fb82db08ba05dc0ee814d153e0bcc60e898c85971bd4396898d0596570a16dc29f0b16021c1588081042601dc0fb817709960bcc005890f05b6109c23542db829606fc0a681470dea056c25e857d2cba0b6c0ef83b085b71bd42c084f505b51e66810857e8b17084c00042db918a0b6c2c542138f3203fc3cc8081042601ec0fb8d828f33084c388c1f7130605d237cc53f164d1ba67f6849b183d1b7e1db85fc84c74a2488b82630e2214a2296c4952b110ae615c858e8427002c0fb821302ea051c8e79105112a4a5403b852d0086268405f80a3067e1ab4b608323068a0a7c3c8885109362e32356cb9f14e916b66c488d51a6915fe6c68f6c8a5b084c6af427b8c3e09ea109c33f042513fe0f181171a9d084e14f80870562084c25f816f00ee056c19c834509fe4b242ba852d0e321dcc356857f0e6e5b043aa910703bd14b600580fd1292155227fc00b042605bc0fb8463055f0a6407e81e30a5a0aba158c5a90561084e19f80770996021c040816f03ee056c14f83451aae002c19c8213037e5b0481087910762077c25a8945128e1fe405085ad0e7a13fc4cf45ad9fde09cc75243b18762217c2bfc581204240fc77b916b1f11084e0fb84b910e2251a0cccc610b0101de2d584c500ee05e44598199018e084a0ccc29f0b5601dc0bc8087056222cc26284c30afe066434682eb0b5605e4459808103ee05dc005890f017e052c0a382c707061d3498f846a8333250c0fb8177028e052ca6c8179029a075c043808102b60a7c83586a3111e43042d681990dd116b61d885ad0b16077c12094e48333053446592670332243a2d6d5350b59162e7b98fb91d9e563c842457f80ee231a158d0e7132101de262807705621be415880770b56522c96442b1868a0ac2296c1971aed0ac619f82b10b561a8c36f8077098a130c14f85ab0d46198c2c592cf0afe01ec040852d0dd21cb64dc81de8dd30ec44cf84a116b515fe2d586a30b1607dc8e7857e8563131437482b08df33d1c06392968dd34da40c6910501fe24a22d6cef5206640e47c3810f257515fe08281f7252e010c05f89a0876317f47c3902120710ac615884c5098641d40eb81d9220a) (ReplayFast.packedGroup 6 0x26641b0886906be1814480959686f301dc005804701fe040c03e808312ca29820a7c31f0016011c14c831d020603f403e8083004a13741bc8c61029d13761c1874d13320d841af86051c7909ee14c831d2c75053e1938077001603fc14c831d020603f403e8083053e137454b8a6d158e2ae412591f31346053c4008ae90fae161c13d8ade89bb1d8c1938077053218642eb84dd151e2984313864b10da2194421884f0a822714367872e89bb186403b8299063a08ec5468a5f1dd258ec54a4379865a01dc14f8a8b155208ec54e431f808e01dc14c810300fa020c5438a8900ee0a7c5428a73119e0c741c1874d0ea208ec53c899906c2595c17186b8847718643b4862706da1bfc11d4047808e140c1e5423b92221b24366416986520cc414f83791711011e03b80ff053e011c0cf8169069208ec3c8857709ba1c44094831f1a7e126c444431f8c323b8a11dc169008e067c14c831d053e553c11d8bcd16da2f4431386190eca2de40e5423b863a553c0238169069203fc14c810301fa01f4041829f00160c9411d831f1896053c24d8ca30b0e123c658431f853e020c03e80fd020603fc18e8299008e05a4aa7800b064a08ec192800b03ca0c7430c87df063e2f623efc8930692053c3ef48938c321d940cf8d9314e2224c05d8be48fbf18641a48587091e2f9c18fc24b20ad08ee1a48beb197a31241b591f30496053c40087d70fbe09ec8fd8c9f0b0e32b20b4c29f02d213745e68325163505a60238077063a040c07e807d010608ec3c8831f0aee24b45cb899903c604dc0ab8169225a34fa0b4c12903ca01dc032956902d21e9c41f89c484770c7408180fd00fa020c11d8325125a2e5c4cc83830e9a1d4424d835f1762123c08b8d03177508ee18e954f008e0a6403e802516be24241148b8b0c320ddc7fa823b1e51242603e808310d2242424d8c52921303f4081831d0532553c434814f01fe26142c3848f18ad161e3478908829f007c2c3814f185a24fc3a78a3e921300a45f984231212592258dcc5d10d23122023c047020603fc58d832500fa020c5988d8316552cc602380ff163615dc005886918c22cc25afcc5f10d2312a58dc29f179a2e5c58991190936153c5d8404781fe0a6418e829f008e2f345b68b132d722f443b28a710a6606f2023c07d01060c74aa7800b053203fc0818965008d29c631386190395011e1a48077053e2d7c58d804714e2357437f861918c709044884c61810601f407f810312c922261a78bb08d9b1bfc3b492a110c6222432586cd0e5112665ba8077093227ea526ccc50ec10f5e3aa874f07ae293261fc77706763b0a60fc3190541306e88596831fa52ede0ee8bb7007e473a604c93909d52fc62a08dc284ab007c00782550f91068618181a097bf0fc49764bd7863a000208ac2d1022911462df83fd0bf103de22880f71afd2f0601284012b592ed602a8af897570dfc0f141fd80aa07f401f884901fe05bc0b88b8d1aa630fc0f14b9f8c9a30d2046c08d00ee023a5c6cc071e7d2646afd89908f3f03f43cf4a0388be41fa422cced10891cce3df95dc8e631d04304cdd50c1111663a796cc845b1ccc39885110459018e0ec818b00c511260a48fc880d301a450144439dda116477584491dcd05260a48f6b04ce09d42218f6096f70e8431983bd080a11fca3885ef0bd241f259ccded1bd21c846f74b27867207e43304a51923a3382443d40314ad21c60ec818f10e10d5e1ab866087170e2c44349bb87f23d0a013c29f004d22c607f8678915f04f427d95548d6b10448e8456d8ef23a2a286c0650001109e13a958c870f47542f1860886df0a6446188ff06450cde3b9836e824b049420740ab8bc20d64055860d27910c5e14f955681ab06ac10f40b1a17211a406a821e80f309846c44025853e03fc081802508023d547ce82991a563622012c077115e00942868b2700f246b419d80b115b64252058c0790a1a0cec28680790d6a26ec457800b01fa143405885f1053e1a1434c8f6f0dd102c603e800b010601e408180fd0a1a15b401485eb0d6a03fc16483370dce25b41c38ccb116202c418b91cb0522065c88e43378a1a0cdc03cc8af164e002c286802501fe109c5288b3900f2307403b8adb0bd625b41c38d3c80f322bc005850d01fa0a7c5bd85a70d0a3dbc590850d0dce1acc005899d070e01e25bdc50d1f822ce621382c900ee14343758fdb14912946213850d004a03fc69b86eb14a1109e28684270682231a213d18d164e22bc07e80ff053e0a642138f9109021ba2593c0771fb603fc593450d80ee3f6c07f850d164f39fc479c2991671143607f88c301fe362445780fd1f22120416dc077053e23cc28180dc804b22bc03b80fd01fe009416d8d891f221204461967d00ee0a7c479833101b90f2e07f88c280f303fc041899d199601e216dc31d118d009618e88af00ee3f6c07e80ff14b239fc16d85a70532472c28686e127ee0f2c2428d790b7618dc0128315a90e0c54333858e804b040c07e85a7053e525c31b86e7063a01dc610802503450f2e37386e1053e56a466583ca8a1b169c14f88992c7e3dbc8388d8885b70a6403b8fdb01fe39fc18e810301fa0a7c8e582db113214344d3c2f3063d1436b1d906d0a2e414a16dc0ff00ee3f6c73f8a59063a22bc08180fd1a36582416d8fdb0eee)))) (q (q (ReplayFast.packedGroup 6 0x21bc33f492facde010c21f843904d609d49ef8f4c819f03fc21f8ef1204e033c70f816308721caa067c43f08a640acb378439019e0a7c03b892f05c63bc4813808f26460372497c4c52849033e21f966f08a640ac2629425008610e449a80ce9233115c6c842ef8c1a0bba488c33f164d24260058b7a8b87006c2e1412d8e9a04b2479c04723a9233e02391ec911306ac8ed405980b2588a0c9c1931e29178e02385e28c73009404842598c72096243fc2c913f11e7e1648a4883ff07fc49746bb83e6258a2e3c49b1d39170e0068d008a13002c5cc405b8b7e016a096c757025913ee005893289e7002c869444d83a647ac0754435a3ba14521f0cc05131a12441f0442f8ec209821fdd05d16e502a621a80a9085d0f3e24d848916a10cbe227844d087640b2195c07705324fca16dccbb05b509a6125836b2461040e3b28a7081fb0a7c0238b2101fe0a640478b3e804303f4010808f008e01dc01280ff02064fc414f8b2108de055435986f527ee0f3c2bd8f34820703fc010808f01fa0a7c0238b210f3e1acc012804700ee4fc408184f3282a0f3c2bd8d80820711bc26086f4804303f40238103004246b2081c047053e490404780fd00ee400401280ff02060a64195891906523e7c6618057079e15ec695826919810cae590955706622d02047c04701fa010403b808f01fa0cac03b8ddf09e10cae07e86bf0d760cac899804727a61d6c14f8041004a01dc07a81fb1b2e4fc4ac1808d2cf221fc14c80ff07f60cbc1788d4f19c50cbe02084c311e90cae3a788ba811f0554047416989de13b42e383ce81fb03f418e804724d60a7c03b9001004a03d40b4898d06560cbc43f9683248105a614c8047053e142403b9001119e13ec2e1926301fa0c74935802501ea553c44488f3248205a419883dd10fe01043ad9577224523ce03b829f200223cc250848b12320c945dc48f38d3233f2467c04700ee0a7c80080fd063a233c19888c72481233e02383168b8703f40238077053e400446785c32aad233e14f80471642031c07e926b00ee400401280f505324fc42e1887f296a16be2d7857e8b870cac198898d2baa4902284c5c3130103f607f829f008e03f44c6802500ee142469b8b551c69142614f804701fa263403b8341112503f6023807701fe224c07e82030a1103f607e82990eee0b240fd829f118e0cec03d8f12912738d446145c38942170a444c48b094232ba436c6950be21bd2432c53308d600ca2b6c9d5094a2b4a015c02b019600d21e4ced507d63b821e3c4830c7611fc1e383c905c615b241cca2123c2285a2b6c5bf0ada0a82411c54f189920065668ad0819f033ca788a428c1720e430547eb8f8620841448a4b0c22208cb2147df80aa02323ebc3b700011e7614d833925451cbe1ab96c08dff00944c846ef9e0a09d477246d18dfa14dc63346cf894647c2366c779053628fa364d0eb00010e26902913507111ae664585b10ea21f24150468f84ba3622099c03b026643f484f44dd83e205dc0bc84dd0e4d18166a58d270369161e0f8800b037206f488280a1031600fc64b4577810a17e226ec077001600fc49593de893314d46c7441389322dca1e1c47f052a120218fc2411bb10bbe146957c85b70bbc6434083a93634b203ec23704f5011e18f804700ee03fc14c810300fa020c0128405280e0b6c19a833b0e7e316c46142db80ee011c1e18341004a0c7c20280ff0532040c07e807d0106230c6c4965709ba11a473f83bd05b50f0e03b80470532009418f840500160e0407f810301fa01f404183471b12595c26e8fd107863374377431f863e104c07f8299128d104e5ab8077008e0a642098ddf2cae535c1a0831f08720a7c06e85030fd5104e03b80471bbe104c19d91ad18b5109e1019568882701dc041807d01fa040c023829901fe00941c08ddf068e104c26e8d8888271acc368963086af11541ab431f863e03fc0128379a15e42fa18fc077008e03fc6ef8299020603f403e8083004a0a7c18f841306f22d5c2138577235a08a413d8237126250a213dc27b04ee09d4720457780ee03fc68c88c289bb002c6a38a4d13321e74b3b442780160e041a0833b28ae3e0c37783572cf2351c4cc835e86f301dc6ef837929ad104e18f8077008e03fc6ef800b07020a6403e8083004a0a7c2c185751a220de4a6b94950aae302468c841304be557a209c00b1332104a1bcc0ff11e50c7e03b804701fe377c1c08299053e0c7c2c186672036198c9e494d7222e362218fc077008e002c07e85ab1bbe3dbc1e580ff004a0e8403b829f1b1250a411b82030dd205ac1a0827b084e3a5a13dcf2904e6392211dc6490735011e02380ff0d2508be60e8790829f19247314095845e15f433d4047863a231c18e8103225a011c03b8299063a040c03e8083053e0c7c005809515f62a6457f814f159226641c1874d0ea20d84b2b82e3091e2baa0a7c7650c320db437f8c62812b01dc18f804701fe0a64012829f065a0c9c0a78afd157a2ab4434827b15e6175c27b8095091e2bb204ac68f0129053e03b8103063a0e0c3a8874d0ec60c7c193800b008e0a6403e8083053e053c5468ab90c4e18642eb823b0c962abc431899906c21f64124965723f60b8c55a414f863e053c1bb836d04f601dc081831d07061d34196800b01fa01f4041802506f2) (q (ReplayFast.packedGroup 6 0x202c3be938508e24e9476c804f20e20572027c0f71dae3ac406a92b110161df49d28ed90b6e013c1dd84d3072a0f2462182dc8793035407b8ed71d624ac4405877d1dba34cc76d84c10773157476f42dd9dc609ac1498eb681ef03547588ee3089e03dc11d8ee081ef00c46e0823d1dc61004ad6803f04e103561f48edc806300c40328ee30b3a03547708d7307e609ac75b80f72746202c40a880d0efa1e3c3bf8edd12c63b5cb03823b1d6103de771826b1d6e035477083f30b3a111430d8ed90f86595c4b98eb081ab3b8c286815d01aa3b74032823d1dc60a841458289051a0dfc1c08e7104ee38bc07b82c917bd03de005835701ee5b045ef40f78b4e1bac8bd85112c86258206acedd07e200c40328ee30c9a193c000844f21e620543c7826b1d6e03547588e7101ee0b7497d8e2f02b60b241dc96790dca55a21dcc0a3043e0a6c0d540d5a68a0a2400b83d701a90e2e2d48450847b3b8c01b843908ae10fc22784531c5e3b6476a8edf01fe25e48c984bf098a370476d86ef0b360ee475883c91dc219241fc85b3137608f42ef827d10a6595c1c58eb6879325ec2a3824e877300dc771843f1db21f0c0ae4037806e011c1dc840f01ea00dc0238dc107aa0ee476a8d751d620a6407943b987b600dc0238dc1005e0f5407a83e707fa3b7476b804b094e3ac473885b700e61e1c3be83b9274a0f22253c03707b60f9c023829f1dc600043f5815c87cf011c6e0802f07aa03d47718ee10c9236841f38eb11dae09ac4b243db84e23b8a1e4c47112f23b6201bcee3006e03fc138c2771c5d00de01b8dc1053e3b8c76e83f704e23b843248d73174509c614f85a90e4a16a414f94970bf239c489b40379dc63b541e48037004a370414f80f507b638bc8dd82711d6e25146b38eb087b73b8c0128dc1053e03d46ba8eb10e4a15cc410815d84d63ada01bc3c91daa0a7c07a8ee31dc21924632803701fe37044ab8c3902ba11c475895e91dae35cc1ed4037853e0f2477186491daa03d4717864108d200dcb2b84a7051211c45d18eb101fa08f46e043c99daa0fb41e480251b812596b038eb692c74ae498284fd2655251e4a3827304ee3fe24a3cead04ea39ea3e2c0b71621122e3fa80b70f8a122c55d49458b820a2475e81fb054124fe329899c91f70a5406a48e7890a00520a7c29f000217cc048402181fe00946ec88a911ce0fac01b802501ea244c0a784a708e20082473c02501fe19ca46ad4071ffd140613a850091a72594a9248cfa53e0e84521406d86fe1a5a035ca3100d601b44eb47e3853e01dc54247dd89ee564a011c03b00451f6e20a860482bb0fcc11e815c8f5b0d042fb474b8742009a0dac1f503691d16850872381fe2e32044c047011118b61ea95ad07b90aa6086906080470aa401145618e463bfa27fcc75167606ca245c5d714710c061bf90e901310a4e88b96572c3e335a142d3332c3e445a140c05707fe023206fc049047a00c41f98bbf0c364f9a04cc099062e002c14c81fb053e0a1407e8d351f3a0a0406f83f711bd0a160fd82990702002c1428099062e01dc14f8d8901fe237c0369000850b0a7c24588d503560a4a140c00b053e3a441918f9d01bf122c1304099862e026419a820307c1026627f831700160e0414c81fb00ee1d2c31681d70132501c1eb92a322422354278893b064638d4531898f068215841bb893e8133002c18e8077053e03f4800893b24c6079406f848f17ba30dc313821101320a041248267114d026609d848f0fba1f6c3f8884f0602496c3a2924101321be463940df98de2f8461e837d01be084409d82848c5b1d2c18b829900ee0a7c3168c6f15a62f8461e837d01be084409d81ed050b1eb4142474b89fe002c14c829f02fe03f449d9263030606143168c7d189e150c617462d853e0a6418b84ff03f633e400580fd1276498c03b90010c5a3624191826f017e031459d85fd0dd6242c1a086f91d1e0f841bb86192d4118b6005829f091609847ce8d348b2f0c2467c44ff853e2c82245c077001e007c9f880a311410e1e5788596862f0a6418b848b070e2514b2b800b00ee03f424784a1127629fc5858bbd173a23ec30c83a11dc63f7c7e6812916b9122e18b8381053207ec14f848b179e251c2a6942889170a7c5dc824916d647ec3f1862d2cae1d9c27f9429091647445d144ff853e2dac1be965700ee03eca4288e7257a087c352874b0dfa2f1cb0f88d323ca46ac2a3811709fe12c42a18cf4862f0a7c18b9428870f258c4a343179b120c5c07f80fb03f6233c1c3496584ea3152467c29903f60e046c480fb053e0d0419d807b062e233c37596c11fc10e1e191800b00ee0a7c4a295690742233c0628875070e169c6ca49638a9a25124a3c00b07020a6403b873d2b3a1cec3a4869b0d220d1c3838d610646366c18b4945853e50a248ccb912ae20da2280c2671d750c5e2808323062e123448c450180ee29fc5ce8501064524fe6b9894507c123ae005855511d624ce3488c6c912f1f643f68896925f09dc6d9491980ee0a7ca05486f922e2cea192c3250422091a3efc0410fbd19fe382873a8aff0c0c1da43e588a63a9443784531d4a246471b80cf087219fc28393330afd0ee602583e5077124662628eaa90df12fc74c406fa56e001c03740cf9232033c497467f85ca166c32c9089104a) (ReplayFast.packedGroup 6 0x237c1fb84cb067e0cd41bf8e3505e21cf4b548e2d037212c44cf44e19e12125a26fd61308fd0c96aec87d306490fae76882751d9903561f580d4899f1b84665878280c3172c0308c6884b7160c0eb81dd121619ec12d836088e7193c18e8c8a88db11b422c86f088db002c779434d8362030c05e886e83d7011c45041c183e6481c0058ea3037906260c1824b234104ee14d96568227562c0128bf681f31e4c3dd40b588e6299439a813b168a13f40e0829f13de2c2403386bf03d647043d2882b09be12a43d3883f0f521e5ca2783af027a1aa4481846d2b2644343c4853301ae076458b80f906fa02d43d1876b29c2044c6d3850b0cb20d342e885d3168e20a44139075031215bc5a68629254111ce0e0829f0ef211cc2e790b708d911ce0fc81c10ef21cd43b5829b162e2c2409d8b4508e6200c5948339070511ce09d8b4509ee1cd20e0c13b168a1cd427b8b49131e2d2435f873502762d1435486c316123d8c36e8881105e01dc0fd8a6509be138425483af0382011c239853304025824a6b90e90c76464c20486b1099d07065a486bf0e6a04ec5a286a90d862c247b186dd110220bc03b8a6509c20ebc43c87d90f562cd424688af1686070414c9609162e188c8cf826b10cd1afe4b786bf165125be39a832716111afe35f898114c91afe4c38734827704ec59a86bf13de0a7c2508b488d7f263409dc99112de27bc39a8b09130a2994033846d077a571c8868b1703ba04ec59486bf216504ee19886ab2d2204ec108928c93232d244b7898f894a27ba4b7c29f0402039c8d383bd008e07ec8749193080d1cd64c78b4b16120d0439a470d8ae215cc4b7441d8a6600cc20e84b118f21c324c7cb4b118e27bc4c784a51691263e5a5898f1686094414f898d13dd263e14f849113dd26362518b34930f0cc45844985829a07e40bb8b09067e1cd61018b1e8d031dc401383a50e6910660e784188a3f1d341af451d9496147428f8680930307e40a58cda92ff303c30c8c0a92f71cec34d870492e706b480f4965863202424b1c5dd05e117966dd82751b65084e2f2827504252586028848692af12140ee84f08f8f167c01c871f0f8d25160058bf291531534567485989d638d2336c5830cd900be017951c8d9f27cc2a0853914a90f8636783e090af2094a1b43cf8d26204c162c0a32459099617488c5204508061e78f64823701dc17486670ee60dfc14c811b060a215c2d58201098a026487b8749058a0e9c1d0870704ca341c6c448578d3601dc1bf829902360cec3b9829f05d2199c1008099008e21d2100c2011296039c1ab411b85d2199c9ed811b068e3f14217485381ea214a06fcda501be36c2429c8d31bc2237c97a8049108f36946b5482180020094150449f893e34623fac6ff00010976145825c8fd700642ee478f8aa20b1633381f50ee60e0c3a482e9240e0b1235dc0fb0d751e3603b81bd2d56161c4e38af921891e1e900891a8c2b1854676468b8d161a744a5444388860b7c7e447838b4e14442c7476d83f24a523b0c4c508d51d7649c924c861b0c3400046c5810a28b209ac13506621e0a09ac13515c11a0ea508c170c3e30c2320c7572cb241a2310c00d002e290230dc3b72bc5177e01f81b10a1d173601f81788b6f1bb49a0438d808e0e322cec1f3130e417c1784293852636222cdc6eb0bf9155e90285cd0cfd14361b8847182520012218c47111510c7e6ec831f0861129e11982411e7511c611982411c8d11b64f78491168511463b887090955107691584b12ae9105e4008ba517462e9c3b680772a5e29ec20b87f5138a1ec441f883b16e621f414c8b650c4e10744348b830622211c355927920c910765d38b8f0eba1b149504417882e2e3c5d3807714f607b4a97868306da35a4368853d1742265c5cd4417831e25fc25e43f3a92a155a1f8cd4b08d909963b0826487cf02dc59e43db8236456a1e4c07705410f0e1f7968487771d5467743b996420a7c3a14389971a53d2176c1e528590b760f88b588503052c84e42718cea4cba11dcbf91fb90576020828081ef4204623409d92ba5952039c1f11b0500c691d9657078500b6319923b05d900160058ee3047a00c476a80051dc216a41ed802d0b8201cc04e81e1176a3b7c6e0915714960e2457289150e3e08fc37786eb1d9902760188ed507420572039c0311daa0f6c021823d009d00b60188ed507b6010c11e802d009f117cafc402d800a3b840188ed507b6010c771823d1db210fc01683d507fa3b7404e93df08c60ee2016c0051dc200c476a86ff1ce20f6c02185a9047a3b8c0f0826b1d6e028c0498071189a41a448a400581ee3b7c0278dc1005e173c6b98ee30b3e00c476a864907f209dc2298e2f04d63adc0168ed90c0608ec429885910ae205c3c6885d0c421c7c37784c31db6550c20b841d000a1244039423b809e37042e78d731dc609dc717826b1d6e028c03880311daa03dc0168043047a024c626906927be0fe4324859f2606368c76b8eb1074257a207bc0f702bb3b8c0188ed5047a09dc1358e2f1d6e010c9ef40f780623b540ae8ee2809f00c476a8ee3009e03dc0aec46304e103de76f855d1db9013e771815d00623b54020823d1dc609dc9ef8e2e80633b8c1388ee300623704027805504d64cd475b40d5889e08ea027ceb101ee3b5c06a8ee32562))) (q (ReplayFast.packedGroup 6 0x214a173c8df01ea464c131c8d32a8e378497a422fa80e1714242416996ae0a6419d829f0bfa0ce40b4826f034b54bc191416986720cec184830b280e540c1914113801633dc87b408f80ee307a00ac08f02d2131417381a501fa06f42618015119e568c90a8d890cd2098c0898ff104ee39d20d2c0ff02d2131404782e7002a1d145c683a12976238404881ad034a36ac48a8a3715ca14dc6b841a582ba0f620b4c2e701fa0b9c00a81a511c20ee4467891513124cf4ac5956f1e462b9438f8d712472118c0b441a58742023c17380150e8a233c99e88c3128e0a740b4c6cb217d023e173801502d2023c72f88ce82d305740b482e7002a01040d283ad0b5608ba0d2c32b05ce0054a8a822f0986011c173801514860c640d2432b85ce005419580471486281471e831910910cae94b822e834b290c1bd8d9909d505a60b483a105ce005407f8bb51c7a24520b4c04105ce005411785ab098613141d08169011a015471e9535000a3fac84a8fe3034a167c1c44169801623d400b800b24ca05a42758c0903a21d5490292ef04b60baa173c32b07fe48ec1d080470806010400582e700fe0f1c8868481090a18dcabb88fd180238f44c543c786560b9c1ff923b0806339402382a1070242da173c32b07fe011c201804100160b9c8cd8481199e1212173c32b00820b9c90c808885cf0cac173800b00820ffc1d283c7008e127a1e3d611129a12d461a42e78742011c02082e72a290e2616c94648657002c195848b078e12cc1d485a90ea21d6c020822f011a03fc5c68389166625cc04844b38082280c0f0894b1666132c25d84b301d62a7a1e3c32b0916010400583c7259215cc0ae800b08fe582461a90c317d206b462043c78082118c22f8b3308fe2fcc26584b5078e4b42245c32b0b56280c5998af88657122c2b983a909ea0cac55b44f580820a7c1fb448b80820eb4245841f08ba002c37f815d011a223402980550c6644d44a58ccf2922147ca4484f48a3f3f9c6b8953489eb2d6c9338e8489170104599808c88573e446c44423a1ae12043328667024108be179822e87bb0c8c461846327bd08be65d86f5045d0f4e21090d6865703fc1958d88879f001416c94f2863f015c4b0416b83f20e0c3a88319001605ac2e683d3063e2be40b5431f83f20e0c005816b0b9a1d4418c807712a653c494f42db80ee05e420c850e82d705ac0fc83192c3a0f3c16d817919ca10642fe80410ff254d41ee91bd07d20c7a1e7c07706320f3c55b416b8e4e05aa1e9c077002e254cad7929e879f07e418c807700160f3c6b1842b253d0f3e0fc83830ea20c6403b800b1b124a7c8b690690846358a16dd61d063242540fc80770ffe17f416d91bd2b2e200216dc3d3054105ae16d816b0632587403b85fd00023fa4691848b245a39ca16dc16b03f258743ff9535079e077c16d862318390f3eb0e83190bfa07e40a38179130238f44768c1925460a242e982c682d705e403b8d232c3a0c642fe851f03f2250c27a922d19ca174c0b584190ff20f3c4619535086209e425345d383f20e0c3a6841906c1147eb0e89430a3e07e418c89430d7e01dc3ff85d28d7f303c1bb8b1c8ba7174c1ba89ed094a2cf22e9cba7065a1e0484a451f95ae1e421b3c5d314750b6e0fc83830e9e458418c961d0bfa250c03b81790832348c28f86bf06ce0fec71e913320d60b6a35fc17900161c9c01f8a2c8cf300147638f1307de3de2314c16518650226044808c8037003400d8019295622821ecc07707a60f2206dc3d901b6462c958414b82964f6a311c1f913023394811460b80fe02144cc45d3894a320a2e8c9e901690176b2f805d20e607440eb93450002009433c8d3c8ad318e4000406b898a21d2034ca3100d601a453e453da1f612aa282d5e72bd90e2e14f838a89bf28545094499837a00cc64a44959a9a428a190c3211485114eaad84531bad107624c8bad0a7a2f2a1fbc6332b5d0b0e15f8a8105850b86164872f18390ad65de8b9302062da211ed4071bad068616f82e10ddd04b624a850482274db443240d387ee034c26f80bd01f604041d082b508060ff400582f105e6068408b8ea3298a04b41798077053e0c5c08988df0a020c8c0b180dc822701dc14f823d022655ac06e81631b1504b614f8071025a1f5c15dd6430ad1034e1fb83a129564c2402184df0202341c15a897901a6107400584df00ee0fdc1fe85a9097e0bc417983050576056220ec3f7074252ac984804309be0404683800b01a601dc14f84030b521cf40008341066a17dc0ac85bd083a5aa226fc3f709be100c19f81788b9721cc3a086e52c85137e15a88cf09be0fdc1d0800b056a0ff402185a90be617a41bd9471085a34948d6892521b61de49ef87cb12c5137e1fb83a100860b9e9ef83228577344c27542b585e60fdc1fe85a9056a2ffcb5387ac856b16a402183f707fa137c2e5800b08be0b9c05282f1056a0aec08f8d251296132c2a3965921860edc2bd86c10c15172e0058c35173e0d04a40404f8086013a26fc3f707fa58242dd85a9053e17dc3a8875b02e505466bd80430b52584c26f906900b6516400581508ac30c5c45d450b800a1c842b0415182a203aa27eccdf01261f22270c3230aba5aa21fbc3f706821fd21fbc5a90bfa17ec2de84e10b5217ec2de85fd0fea1bfc4ba84970646) (q (ReplayFast.packedGroup 6 0x1bc55242b983b20ae21a9c1d906a502060ec8080803300642e145c580de50620d2c29f03491646924818f0cde0d6a2c5c1f514a116263af887e8157073c05543c5801a0f122b9c85f03c514b624e8d6c8a53343455344a7894e244a292c1d3176d08b62d3822c80c7063403142458016091228fc1e917e1068e43681a28a3b15f46ac42b9839e0ae21a9c1cf06a502060e7808086970d2c684423387d609041198eb2898f01bc048412d8a4a04b426344b58cf60bc2233c00b253e107c60684b50ae20ea4233851d0eae46d429493671351147620f90592b6a0764b1244b5883e06542c28c5107561192236d2d10001115605b8a1c831302ec2e8411b82362f442368b13096a2f3414f8a0d016e0ddc5bc829b16da036422a8b97289206243d744558a3e115428e451f896a2f3414f8a0d09462e9424e8bb102362f442368b13016e12445dd83770ece074c0fc9169221a2a1c5e483bd28a6467228ec4b5179a0a7c506849117761de424e8bb109462e9414d86330a3a595c28f906929e20764b3b451d896a2f3408d8bd108da2c4c14f8a0d016e12445dd8779093a2ec42518ba505362db431983770ece2de4496871517920614380919d114a1ebc419852d100a1c3c8ff84d71785115625a8bcd053e28342488bbb0ef212745d884a3174a0a6c319892d08aa147428f852d8c6642dc1b487131a51147eb2b80310bda42da28ec4b5179a0a7c5068491177618cc3bc845509462e9414d892d29e2147447f93ad2cae23ec2b98383216e3734296451d88da12d45e6829f02362f445898a0d016e12445dd863329e248b414d8b6d06ee1d9c5bc9269179206148ce88a5026e237c0ba815f150d12d608d8bd108da2c4c1bb876716f207a430c849b21aa12842478bb103f62e945dd85e30532011c07390e911fe2db405980c5020650ac5cb8bc911e2107c38a80ef12a1046e25a8bcd02364352282c69f265d046e282877303f622ec03783170532011c07390e911fe456c08d932e8a0b12d45e68625172e12d45e6846d16264354250848f03f62e945dd8299008e17fc5b690e9179202cc13444f5a84a1a2478744b5853e283425a829f141a1fdc14f8a0d09ea128c5d244f58ee218cc4968cf71116087a236c4f521aa11b45e6418b831611840dc44f5853e2f34250848f09362e945dd8bb1008e324a236c29f141a11b425ac49d176111b614f8a0d125a07d42a7920708da0e842379245018212440149219177511b614f8df717490d462a78586846302cc35a91b883971414af58b7281bf037c7d881cb016a07ec1188ae301be2b7c30c88e30942037414c8acb01ce2a44023810511fe007444f8ac0803b02f406180e703f649a420a8efb049e245c00e41cb83f608c457180df15be18643b2854103d20ddc25080dd05322b2c0738a91008e041431381cb016623fc560942b24d22b72165d0bb05e108c653e80df15be08c42eb85d915c20b2c565423188da0dfc1a88ae10b1208c21a8c23101be2b7c3b4846d063a1dcc19a8ab30d560d4414c8a910c4e225c108886310f2192c36b826b0cea4b1c37d873688db037caa78fb086a3037c7d842cb8d22238c16540df81be08c6550820314f9037e118829f13ae11b4570876b01be567c34f80b5129e02dc5bb8add233a0dac74d8ac081bf0a7c25a846d15c2275c53e833515661aac18e8ae30ed607bc118829b06fe2a441088351158212ec4af853301bd12ee06888c2896b2b8c1188779053e275c64580d1096a02d2236c231053e275caea83410d3202d4876846d15c612d605b83771ce508c63bc823115b608ec1a088dc846312ec3268231000212d42008ad9090a074c49e8231897617cc92b864d0bd229f419a8ab3096a2b641de95c7046200c45488211108d12ee3bc829f13ae42dc2488ad8896b0a7c24889d6896734ec49a449f93ea291224ac0a32975122e2f2827704e6382a240c01f01461f22205c55118990fee07f80d087b30fac16f8f9a878f030451643ad8c1a18441db43898816386c1fd43698bd23aba1aec02515890cae32687828617515c31b863b12d90c06b0480fc83131f643fd818885cf011c8744263a3321bac000422fa38a55143284213843e442c2f386f2841f353424a8ea683532adcb538742834b18d4319945e82d3032402240df8d5622ac41f87f110fa23dca80409987ae292c28e8461203d01be03b806f05320264b2b80e711fe04bc9f8830080df2d5c04c80e703f60a7c037820f02d217f41a086610dd60c040a882990702037ca7882e30dbe0c8c2ae96a908c2596206fc29f0eae1cdc1ae832304261574b608bd3181e302c0818bfa80df0a6404c80e702d208bc13780df06020a6404c80e702d208bc1c081a505c61404037919304c501be46f81fb01ea22541858a03252e0c8c2c882e102c601ba0d2c30100ee0a7c0d48895034a3784ac441a981be0c042808077053e098c0d284632d5244d40d48e4309422c42131c07711a63784a0992ec81bf0c0414c809901ce05a411782e72a7201dc46f88a70092037c13181a508c65aa489a858b1c85098e46f80f504c5037e46f87572a720a6403b80f5112a49240d288d32a8e378406f8b6506d22e3a0d2d29728ae0692173c2990132039c0b4822f2a720c040fd82e311be229c02482e7112a0c2c83f857320a20814861430baa8e) (ReplayFast.packedGroup 6 0x1d6c02783a90c290036089829b067e0ce41a281f9001a003c008822900f205bc01f804105290abe27a8934852b0a6c3bc88c3035a0ed46c48071070e595c0d58261043e578c977888b242a0a541578269016a0dc433c42af88960ac4857827b04ea08dc16f827322e63a2214acd892cae09ec5ed82b10b0208dc85741ad9b12251c0388261052a578c17087910d960de20c4d3ad290a578c328407980f206240648439008607e494a829b06720034114801102260cfc1a29105239e1cb435688e9035a54d43888f131cfa3f1a0d6c1ad0f3e098e0ef8322835b09bcb298263230a1144454418980f2010c0fc929505360ce400682290022003c0898779067e0d1403b80d1035a06241da89491df61654843906b04c609bc1c4418980ee01e4068804303f24a5414d8339001a08a40088113067e0d143cf8f390826077cb298e9080f30a6c0898779068a0624157800f00f10626007811305360d140c48079abc601e20c4c04507560a6c19c833f03124824007855513561a3a0c4c01105360ce4022818903f24a5419f8345037a132c40d85a2831307e494a833f06720d1426283b52412168a089c189004e0cfc1a283390226103c0c48027067e0d1421592ef05860a6c0fc816f07b910ae0c48779068a0ce419f802702260abe27a865082271de40fc800b0bd219343c185111a3a0f8c0898d3109824a54b59808517810626161833f05361de419c834503f210bc2f491210c9a1bfc1fe8a6b0c12347490483a100ee002c94a85ed2d820abc0c4842b118639146db82350abd10ae1d283a7074212fc2aa842b12d1182608984c5194110be161829b03f210bc0b787790ca218bc1ee442f85860a6c3bc81f90bea10ba2d1c8c30b5a2c342af83b11aaa0012217c40d2b461944335862f1b520f762178d8885870cfc19c834503f201dc00585a307420e9c3a280d1138e4c3c9ef96270f1a0b0c04e96c107ba35f424e88508b471de419f83450016009c2d185ff20d64bbc19585f5081e10146cc931d010a1c8c30445ff8a9a044a2d1c0270ef20cfc1a280770e8a034420785950c9a34722cac5512d56431221dc7770875158617486708ab703fc162432983b2074c67286968643009455b840106410a96005801d03ea1ff42d88775053e0a9432890b719022452152c775053e392c2f986eb034a5b04118c9fb09462dca0d2c1a50c89071629b891e824f1ed440382310e01007600e898b024e2f3c3b3801d141607bc4008f71074219945e381c516221f141bb87010a761ebc33a8833155620120e2c127179e00747b88801074219945e385370a9e119421081f5071e1814b544127824e1be42ad4127838a2a1486e81c5150a049c1768b110652156c90e8b9516fa0dc44a1833921ee1cf45c492c10e120a942d18f7c8ab700744c54329803a15344c542ed8aa2161a0e2c01d13161534ace800b003a056c09381c514161f145888b7d06e2002c00e815b024e0714588811b27f22f1c50585ff2d1507161d0854d054207d43b9959f2d720d1c90e9207226a569487b855b0d361c1c38283f121f1049e5d1801d0946282a00ec01d162218ec5e787e301ea0ddc3b381c5118e046c14c87b10a0607345b58b7d107e20ec3d387f110fa1fec8f98b9510d22e2435582ed2d22496ca2183290db2049c0328cbf0b29071631d8bcf003a2c441bb85610fc6079403b8005038a0d0408d85030db9158600e8b110c7615045e7401da91600743f188c70236140c0f6829911761d443a6863b179e2ebc87281491ad22e54924965705c650a200ec06f008e18ec5e7807700160a641c0856116d6225446d80e721ca23fc00e889f172918ee3b986c11622152cb5c85510c7601bc0e08561018e1bc61e0824e8d831b045be850d0fc506de0f981d9036d1bbe3b181cd0a0623e236ec33517121b045e7876b11f222aa360d49b00ee553c4df82990c760c5c03780fb2cb623fca0883228d7f003400b822312b1069615f81a518f500b6a03802c8d6b1c8c91643558c220d52359c4a30942277a33dc8c31a960c8a2e8d18d18350c7eb2b94b5063d0fde40083f712290f961f28ea881ef03dc7b74455808e324c17d83bd0f7236720b9c6b30d321ddc0b942ed86520bb2134c54d0aa20a7c0c48a1d01a20a6c5ea854d0aa202d42a28c1504d22ff4385932f1266130446184a31a92214460196b3092230420c4c5d1031211520f5c01f001e07ec0f5443b92b61bda20ec9771fbe10ec7e641498a6619ec20e8689240a002c0fa877308725aac0de8559132a1cf489a81490d221e1c02183230f1a35120a4d205226a3f243c38148883b14cc33d8439083a1a260c896a28cf736b4299853f161e1c2490a849b162119be89c8f3f008201540144669874219962a191c88c97153441b463baa9e18de0fd806f05ce0c5a2bdc5f30c610f7e2bd83de8c631dd4318933c8c4f4a7c46784068c4b343c53b462189ee49648a787dc8bdb002c310444b887236bc22545e78982048214ac1d9052a26f42b945678b06159a2f2d04319ce42522e9d695111d173613a950c89eb002c27a45798af21c322cbc63312890eee3a683ba878709041e1457183ae165a292c0770a49018e0eb8062815b332c056451d81fe43aa240c5710a390d76007848084bb17cc1ae40a7814e0972017c03d005d0bbe32682ee8b87))))) (q (q (q (ReplayFast.packedGroup 6 0x4532129c16900ba0e84079423b866a094a10bc6eb00ba08ecb21829b02d2085c09283a105864af47d342c3850e14746c4428791be058c1584217847608ac02e8169024a1bac18e83352c860a6c10b829f0d3e2424161828714fd0b0e24889c913c627344d189d2850f2ad45768aeb15260a1c56142178dd608ec02e822b2c860a6c3bc829f066a049433a8a6f1a3255a459b8567009a2ea434f81e908ca02dc42385330422158c55e8aaf06ee085a11dc381045605a402e800b0b4e0e84346869f06d2163c68f853d0a861324291846484570174375818d040f45ec0dac6eb25de41ac17e418d82d20e8400586eb0b4e15343b99135240a1d2433f8e9529d616fc2e08347063646b40e881dd1ac90176375805d24ad048e068848a80bb1bac02e8169077a323c02e85bf0dd6169c09141558dd64854a13834680bb1bac02e869f24ae46b41a3405d80ba130c0b481550642101a0aac12500ba1bac92b84b1098605540b4829f080e147424c8031191d01760aa89ad024a02d40b4800b0dd60c742d384c925960e9c68c84eb09da10b43aa81d700ba32741af967d08522dfa0aac1690016049437585a7098213142aa925718f251c469284ed03ae05542989141080e25ac6c441698dd6169c2fd85bd0b7e06d426084eb1c6a04942cd829f097606d437585a70bf6578c00585bb045a150c103818d02d20ba4327853d0ba611a4191829b031106d610381b5031a1bac2d385fb0b7e16f4af1800b024a13242fe8497053e08ac46180d108ca02942918436845738d411d875d08ca4e5c2374207836a05a417486eb0b4e17ec2df86390bfa0a7c103848b05261d8403442078b4e1bac09285fd053e17ec2df85bd092a130c42c8322836b1bac2d385fb0b7e16f421c81b509864a5c2758892836b063437585a70bf616f409285fd08720a7c06884971cfe56a452c418d82d20ba437585a70bf616fc2de857d2bc6002c7b7803103b207741ad95030cf505a637585fd0dd6169c2fd906b0b7616fc2de95e309260d1ca63867a824b05a409286eb0aa2002c83592ef03aa45ea0b4c1250dd6169c0b485f700161bac0ea827f25dd05a60fa81250dd617041a3838f240e4dacb55927e824b1bac2d382e900160494af185fb0b7a16fc2dd8169031a08b4260854709d607d419a8a35053643ec1188efa831b063409286eb0b4e17ec0de96ab189a4e3468b81f50d1235920c6c1250c721bac2d385fb0a9e490c10341698dd617f4092c125037a05a4375806b024a06d43ac818d05361a3a035c5a7064201aa092c1690dd6169c09283210bee21d402184c5040f018cb514125824a08ac16183bd040e5842115c5e90c9e05a414f82e9123a0a6c1158745121e211c46f8235140902760058043013904960fa86eb0bd2002c0ea8583053e05a4174832b098a06c4458840707be1bb4092830d03ba437c2b9837b06450c36326864f0c8230ec24b830d117d0cae2f4800b03aa160c14f96ab19d2156466984c882d30e840b4854f08ca1a249b684e085fb002c0ea41698016169c17e816907fa0e8c211845d08be06f217ec025080248ec15082c388024864886816d15e105a600585a705d21bac0b484070b7e21d431985a70c9e0754288842101ee179c23242b18a020012152ca1f13e2293c0d689d88547401c21f9012852b107486d88b684ff48141f140a9948611fc74a80a884cf43340824263866a12d2125c00d0121062e06480f10c7e0d2c0c59068848f1464797966d23c5022e9b3808b180e48b2118ca4d0355077e1a082a4825b04b414f84bc83ab193c19541ad86ea11c20a1c5510d221cf203cc0bd0186242c22a400d82260a6c3bc833f067207e403c81430b9e077c00686512b4618bc9e494a2801b050c089829b03f200340ba81ad0645003619c81130286173c006829b0ef20d1403b816f0f3a56b411890b70646211ca9a81d5247108c66cc84f0835b173c1a281f9029a05bc2b8826f2a69050e0a182030359077e03b83b520462c0c8e741ad80f20034089833f06720d1418e81ad02362e0c35580770cea07e43b586d71102210c0ef953507ee4a520efc11b00ee28040f787790922564c5ce85330c66586428886a3126a1d24af1867a835b0d1408d814300f219d40068113067207e418e8077035a1b6c0ef887905460ed43f68b03094627f48a89295140d077e7898142835b01dca59814d252a2c0cad683b52bca4664763414382260cfc03b8231068a0cfc3c880790cea044c14d8339063a01dc0a18a1b17de2f4c35580d9042206b436b887910f61f643f6884f10c209fc17e87470492099c125826b05462fec394915b181d06b619f83450359050e1a2833f0f2201e433a8339063a01dc2518a170d56050c3b586d682870ce403b833f142e0a6c508821103f20c7443c88830fda1f540a182471442019494a41ad8ed61e4203cc079067e044c3bc8339068a07e40ef81f9068a0ce419f811300f20a6c3bc807702de348c58181ad1185077e46191cf252a077ca9a82e10c9a16b203cc33f001a044c14d8339068a07e403b80791b5e034429293df252a24a4b60826280f30cfc006811305361de419c834503f201dc03c86b519be4d9c65380930b2e1ab4114d6c107c101e603b800b1256431428795ad0bbe07640c789290bc25b04060800b0646077c3a084d10eaa) (ReplayFast.packedGroup 6 0x23404f80cb00f609d400240cb84ea383204fc2751bd102366e48e2b1bda01ee16a87cf254a2ce40a940639ac23622028c7f500f601bc375834106761ddc005806306fe01447258151034a08a2031c7f500f601bc04686ff0b521c94a4b85f906fe0144150835d0086032c03181b880f702343fa86ff0dca0cec37585f307fa027c0928299224201ecb5594d3120d01ee04f81250eee07ec07d829906820cec8c994d700f65b041d086e8824b0a0c0fa96ab0ab2334a04fc73d06820cecb0e81bd013e0a8491d82a4813f1ddc0058299027502363fa86ff0dca0cec3758777001602342f983fd013e0a64092813b83d646ec4dc8d88824b07ec14c834106765874231804301f612fcb1890790a8e24a41278121ad821ba204fc08d07fa17cc3fa833b2c3a0484231804319a64f7c25f81b3013e0a842e48cc482431fd4375808d07fa17cc372834106761ddc150923b143e5b046c48097851a2dc2046c5a903c201463fa806f0dfe0d0437585a92c3a1ddc1bf85930916072c6c482e1075a45b2007c017001e0222019c7d1014a5652015c051006600ac00d85a7290217dcb21914d00021fd404685bf004a3cfc190923b1e6a1b2401f81f510e21a5a028c0330c9e19340908125053e00ac00d809700023cfc09d8473245a100428885a700160da41e980510c2611bc26088d72abe26d4026413b8016193c3268511012e0da4015812100360004092813580a2184c4094051853e3cfc232846902da014c0288c3b245904960928121029e39fc327864d0a22002c2d380970036000420090d7005600cc09d8155026a0e5a0aad095053e323a09dc1250242053c73f8097003600042008033005646b409d815524ae42520aac29f1e7e23bc14d81c88277049414f8033005604ea0a7c00b0c9e1934288809706d2184c0928d8882770decaaf412580360004015829f20f5048600d87f4812f0a7c015801b160d00ce00d80330056053a019c033011b006c41040338056006c2b4803300361b8435f8097011a0c8400040978056006c0b68000811b0e842f5846904fa025c37086e70036169c2678ccb05220c52019c08d0bd6169c01995912476048400d827d012e1b9c1c181d3211e068a090c6e10dce006c1778212811b00ac00d8568805701dc005801b005604840bc803f011a348c51693668243006c2d38121005616fc2fd81790b7e2f0412e8576824300ac03b801b0b4e00cc37f85931a46339424281210bf617f42de849721720ee2090c07704ba4a7a019c01b000100aeb0e802b00360c62015c01b02f202142018ce500ee002c2d3914d064252040fc81771ac624dc15084fd052e09549e7401b80360cfc01586eb0b4e5204375802b22f600cc375802b0016590c11640338dd600ac2fe86eb0056006c019833f22f500ce2d3801b00ee00ac37588992c8652042fb85bd0b7e00cc00d86eb0b4e00ac03b83a1024245ec17688750d6a11ba090c33f003500ae006801b80560a6401586eb053e590c00d80cd86464eb4461402b803605a400581250dd60c7433a85cf005603342f481d502760554299823b0646230c16281970242046a0cbd56b032e09d411a8e24832f09d479b418d86464af4461415587421194212842126da0c8a09dc125003612ea090c6db229e2a0a066c6eb0b4e17dc015812506fe006c0b48335024204ec1d384c318f2230c98592d702b2033209dc12106421bac2d3819682431bac2d38125003605a41d0832311860b1443a40a987e20c8a015c6eb0b4e00ac8bd88990bee5204b21818d0b7a16fc019c00b015100ae3758347003605a400581250bd207540da85ff07c609fc0688307098a3a847898268803705a400586eb00361a7c015895502aa316a015c5a70dd6453400d81690d3e0d1cb218f5118b5006e3758207005610e4092801b053e03440198e7f00d704ec6c4403380360a7c092802b087205a406885e90016169c26284c300d626cc019820e80d705a41fe801b053e0494015843901a226b4149401b8d1a26b4015843902d2002c37585a706421ac4b2185bf042e0e9c261801b00d6233c090848080d707ec646966904cd006e37581690d62085c2618c79074e01ac2df85a7005610e419083350d1a26b4005812521ae233c14c81fb0036587c1c080331a3e08c4b54401b83f60e0429e801b1c75085e37585a7005610e4190819790ea05a2035c6eb005610e4035816880bb0c6c4f1402b82d21bac01586b10b7e0174115964311e60e842de85a72902094c10b82e910ea3cfc1c084ab06fe065c4588f3512ae01342529422832f0d6426a82a0805708ac174821702d217a4161800b0b4e0eec1af819703b205fc1228249053e587c164805d07aa049437586750b9e075432785830c2603dc19a8e5109a60e8434f91d108ca02cc1628533098200ac17e8325061a5a04195806713d627dc45a89e686570cac1ba82751b910dd66f58d38865709d470b4325800a2f8c0b183991bd2380c405865f10ad0c3618683770637140c52d430d8a06046c03383771962312c1928bec85fb0bf4493837714ce12444e442fd85fa27244f189dd03d20c6a17ec8e505fa1f84186849115da2b9c18dc7670a750c3652f91fb14cd0bf63da86c70922299a161c00b22b20752129c21704560ba42d385c104a60a24122421784561bac2d382170476)) (q (ReplayFast.packedGroup 6 0x2b4a0a0c137167a32141bb876703d2045463e919d04ee1b4209cc13902d62b4a09fc137167a03641a0833f066a56746418ad3187a1bbc6424139a7fa13e40b98c76826f036409c813718ca036408a81bd027e1dccacf89951816110c94b873c827f036408a8c7d026e319429a8c850ea60db47f8413783ea03640058137190a050c3a4946129621c1c272813f15a64ff433d413f8e0e24dc1e4840b2912181407680c905b904de005814103ea036409b8937071e313c09f8c0b2d460cfc20c413f82ee0d1419c813e8283008449d413795a607b408a8c7d0a6e1bf40fa80d9147204dc60595d512be4ff462781c506da20ec8c187fb0cea0b2a09bc0d9026e04e61c78c4e826f2b4c08a8c7d0a6e0dcc4908c8306920b240fa80d9240e1ff48ca8c3c822348d43c7873c81b3057455b811518fa153c59e8185147207bc0d58c850ece14cc4c9929f07ce0ddc0d7899b0a76228c3d787b30f6a187430b88330f2e46e44028411095219642418be101b2229443b81370222135c09c815f095a31dc41488272c1a598427781450ade0ebc64186a5043218ac36585b8827304e40a08ad3130230f20d5c1ab147201bcaa741ab8a9a497a08ac115035506d6384854521ed06ae51c815d804201bc000413b883e14bc478411581ea497c2a18466820f09d41398e8881ff04ec6dd40fd804210341dc4089853e007424782b48103009401082991ca601ba023c0171e6900960008021808e01bc0408021008e5a4c012911e81030084012968306010086aa7802500ee03f407380ff001e0a6459280210f6e0a7c250801c804301dc023808901fa0a6446a943301fe0204012829f020e008420b8672820f0c4423b88cc8113011c03b8e350795020614c8077008202240ae800f010203fc01280fd063e16ba040c0810082011c0128077001e1f9c0ae808900a603f4180875b03563d4c4a08310810303fc0ae8081247603f2040c0770082022400780fd063e34f2025c2f5022900ee6b7840e80070de47fa8003007600547e5804b089e36c412380048007041c01d80151f96169402586b50e8a3fd40f582a1033e10e40fa8db101020a2c00280031fee09941548f7e820f3fd40da8db080773fd41069539020e00ec02585cd0542013c7e7420d8076012c8338db0820f3f2ca96825c80773fd46d881b506f1000e0028003212220543e685a100760b94125820c8007001484888150f4216841ca804b04be3e647fa82e51b620de4162819f000604cc0ad8107098e57c4202425f863a001400a8fcb00963fd41bc82471b61012e12f801504963fd42cf825f002a36c40408c7104be005470480f5215654a40258f272c0e3f5a12fc25f1c1203fc1bc425f9f960fb40328ff504bb113c12592fb1b62020616485cd000a3b1c16c82e501023e647fb866704b24f7459d425985b23e641728ff7059209648b686131f8a4bbc3c780d1092a5b0a12cc37f04c9094e3df9334849739dca9c8ff506f236c4124c28907ae027a123c2c51f3216c41e690671c7909162f98e5e8463308c2488a28845b366400591d3248a0e8418980c10d421cc41164033887200ca116c00b0a9e0c4c060840508ca13243468057210259c425c896a80670a7c01993d92b2908ae1a982f0845311ac25f8468843f42dc1dc421787020cfc19c89bc8427091c2aa420f90920002103c1d5000107ae01f862c83c3002c66a91bf26cd075e00584b2839307240eac29f12c9072614f824a836b028c03d41b38da640a20d5c63f2c910696359856c832f28a429b8a22829b0f3c16b82df07d5052e1a2814b227e01dc005814d0bda05e402084031ac61bd42d5800b0eee10ec15085d104b1053616d804102f1052e1a2814d0cce05dc34c814a829b065c0bb817919ca1bd468d814d1eaa239a0cbc33d032e0d0c8704197868a332437f817882d3501c1594155860a408a0a8c507103e14e458a414f8d6e0bc209dc2431d5104969379252824317542ec811a823b05f4015954681df1b7c1aa85b6813f028c04f40cb8e464f1a058c3030fd64cc2055c2a104c24eb40f5409f85ee06ac1c0821e811b0c0c1bf838114a501ee3bc80710ca1017e45c961d0a39014626084ee8053587401485690052231c2f982a100be27042f885f30eee00a41c181d31172231c01580512c3a002c000881d0d920c847d3908e80bf00ac02f807b187e4b3203dc02b00a2133202fc029005617cc2f885eb0eee0e0c0e788c700a2002c6908361099a1dbca3b40298056014419d83411536027c3bb81fb0532014403d802b06820cecb0e808d099a009420385f30dca002c0148ccb08fa4262014c025080e17c42f585f30dca002c02f8121071a22542f18465117a00a405880fb0231017e17d82e701ce116c07781191d46017c59d8559096d027e03d86e506820cec01580510eee002c26681bf011a027c1d6825f051a426204fc07b0be60a8404f833b06fe1ccc11c8341005601443cf8a1e813f0cec1a0802b00a201ec2f984cd037e02342f581d9023a0a8404f80ab0b06248c23d851a81570144015833b068201ec2f9879f099a1ddc15086e50016426431f8a1e813f0eb4693408d80f61b943bb800b09e6142469081d701560a341db407b867600ac028879f00a200ac0be806f2c3a18e41a0833b0d86072c26681bf11be122c1d68d4b0692) (q (ReplayFast.packedGroup 6 0x8408440b583f60204984804b0532031c03e80b50d3e156419b8b3a818f1d2495e96a8816b0204012806f00420a64a5581692a124c243b9807711d601f419a80b50d3e51040ac83630e6d02d6012829f010201bc0108299295605a4a8480372c8602ac04cc8df010708d4423407d80ee0a7c06e82010a1a1ba2025c55d009601f4073836e80fb1574299829901020a7c03e80bf0132020c5ad4099810201f405f85330532123c04c8b1916a6186429b8b4f185e222444f8b2e8133123c2ae85330532150429c8cab01072224934818c80fb0a7c10085410a7e3242025c7730a66012c06385330096020405f8533004a1dcc037873b0e1235bc09b404b8102008414c80250e924af40378037295605a439e801b04dd00de01b804b00fa14cc0a48bb3016a14e43f98bac80fb0a7c025942901ce04b401b801d0102009403b829911fe0e04b54849b1766037c05a850d16ea526cb2d802529360cd41a0808305c653c4b049659117d012e040802503f60a64037807d07aa0e0407280e711fe009405f8439004203d446f96a908c6026402540e580fa00941c080c700de19a407740c78102031ca1289830e79031e2a68089804a01bc073800b090225ea01bc719006e03bc6d6829f003a0204012829900de01f407388ff24d219a48728919018d01f618b8024806f0204012803701460a64b2b94b505c60c5a01bc02500de00841ea8719053e0074040802501ea126c18b803711be5aa42aa846108c6292c025c11d11a65004423403785321c6414f801d010202cc03b92690112012c03e88d9053e007424d8021000e00dc14f801d0936058c451817f0306040c5c840818042020414f81fb00520414b2180e51b11047e010840f02b902060408021004a34d431b410f800e090c001410d804210240ae410b804200e2084c01b1349040e2a1813a820326dc71a40fd817a00841e286ba803f007c59282bc81f3352c306891a81df054440f8bca81b70a7c55840c789362d9a04dc0c701f90246061834d18b101f658a8b0102062c12025ca73020629e201ec07d06f100e630384572ab5008e011829f093a2722011c49b14d9004e01080908013001c00480050026000c00a8fcd07863e6a009c003002a00842cc8fcd007a0fbc1ce880b101a418c3bf80131e52562c2d98da325da190c16482d105423e0413e821b037d004e00a8fcd0042158402a8f8105a204343cd906102b6067c28e8f3f26723622004c0050006001c00a8fe5001216647e6803d07de0e74405880d0fca1dfc00180151f9a0fbc2cc802100263ca4ac58da325da190c16882a11f020dfc7b880f104ca08e2009c0151f9a00840098fd9080a036c581857f1f01004e113905b00963e02004c00500063f940878f9b0b32090431440078026057c5eb8df10036134424585330026057c7058bd71be2006c07784611c0237f41c285a51c1a362c0518df1028a373c227803d073e202c00282e5102a1f3401c81011bd21e8440b90630efa02cc6668e0507d24e946ff8109004615ac32986590caa195c701811f05f2138c04f827d000e04cc09881e50012060404d80f88013180c914841b030a11d407c40078012001c08592290442144c3f782fe8047113c1cf8811109a20543d0880b102e180c1c287bd004619f435385b50e3a1c6c3e0884b107620d40a980090216043c289922882a704cc0e6813082031f94086878b0cb608546c240ef830e004c0af8dfd007a382c2278bd71be205cc00d8e0d1b1603bc30c839f102206ac426800505ca054c36182ba81df057c6fe8e0b089e2f5c6f88013030e00741018d8b05ee00f40b98e010c06006c70685a500160e7c41888110e3221340d5807702020b8c39584db1bfe03bc70285031d2e19f41d6893e83572dbc15041879c16004c0af8dfd007a113c5eb8df102e6006c3268027030e362c9d684830771061e30d861111bd05ce00d8e0d1c1605cc30988de82e7430c96985071c0619641cf880b104a12bc002415f9c1624bc00980431c16362c051802b1c1a034c0af93df092a013c231890d1c0e1c7c0028c4d05ca04bc118415f8026382c01580d31c1a362c14f815f271a0ff4002803105ca1ba20afc29f0026382c01580d31c1a362c17b846308be243470382e30e3e00141728c3118460e84246897e8027122c46f801302e63664000815f0006382c324859900864f7c17b84950272013c21c84632c06067c70080051c0e180c0c395390512027a0c3c7c71c1a16ac2618e0328ca0b2416892cf1bd105ce0af88df0026122c02180a327be12540278463189a04bc57b415f853e000c705864902be0514a9c801c82bf0a7c73b801c8027382c6fe803d2a5a237c001864901aa113c9e88dcf102a203440782890f9a1dfc42e848b275a18040098719028a39dc6f8826d2a361e5436182c925de38320a2c48b0492362a031c06300560aba031c139265e0a6c0318d2e8287003418c413982720a7c9f641418a3a000209cc1390e7904fe0068346827300ac0eb413788ca061c23741158a9e5aa44118b2481b307e43ff408b822a036409b8b3d2b3204e4037813f1472302c1f383711cea337c04580051ab6304cb548e07025204ac1058203005615fc12c88091e4904e606c81392b3a04dc09c894315a62cf42868c0a827304dc59e8c85028204e40b58c0b035a) (ReplayFast.packedGroup 6 0x64000815f001e10042d8816d0c9e00acb538b61204a0a54031821285c7013c6c442dd8056009a14ac5ef04a20a7414a842128b211a2130d13504c10b6e0fb8cf283d707acae5817c85ab0b3c75f400b801632d200fc01f27d90b2e00f8966832f007c0cb41a5803e06920f0c01f03c10b1600f8ae48587007c4434123803e048a15ec01f06cd017600f805c8577002c39842a5803e0a920e5c01f03950ad600f83288567002c32542ab80161892154c01f07ed0a9e00f86268547007c005866e8353007c0d442a1803e48e214fc00b078d0a7600583688533007c24f429580160f4a149c00b06150a0e00f8494809f007c027427f8016182a139c01f09f909b600f86ce84b7002c12d4269801619b2133c00b0d01099600f83e084c3002c2ab425f80161a2a12ec00b0d89096600583ba849f002c16e40f7801603da125c00b0899091e005867e847b007c467406d803e01b2118c01f1071089e00f86b88443007ca5d421b8016211210cc01f0b19085600f8b02841b007c583420b803e35f20d1c00b034508160058d028403007c1bd41fb803e2e020f9c01f14d107ae00f8ab683cb002c62840eb801603aa0ebc01f13a1073600f89d88383002c49c41bf803e20020dbc01f19bd06d60059080835f002c49541ad803e271a0d5c01f1229063600f84de830f007c14e4183803e2812034c01f00d1060600f936682ff007c527417d803e290a0b9c01f143d05a600f904082cf007c4f8415f803e44e20aec01f191d054e0058d4482a3007c4c5414980161fa20a2c00b1ac504ee0058818809b007c0264133803e3dc2098c01f194d04b600f9066823f002c4ce411d803e4f7a08cc00b13410436005895c8217007c987410980162532082c01f2569040e005843c81fb007c94f40fb801644aa07ac01f246503ce00f923c81cf002c3824093803e024a068c01f01a1039600f82a081c7007c4ef40e1803e286206ec01f1451036e00f8a16818f007c51040c5803e273a061c01f140d02fe00f89e4817b007c4ff40b5803e274a055c00b0b1d027600f8a108137007c4f14099803e28f2048c01f1489022600f8a24810f007c4e54081803e276a03ec01f13c101de00f8a0e80df007c4e4404b803e295a01bc01f1445009600f8a088043277400fc03703e6007c0c88204803f00dc0f98021009643a405e80250186039c037801f0872093c03b81b1001610f4266801b023d01de0ae801f087200dc0f9802121d21bc4483404b803e126c00f843900fa03ec02590db006e009405e80c3001601dc14f80dd00de07b42448ca90a6a02042a88c3b069a32bc14a890b188a1d9c1b985c70aca1ba441f8341120a511a040c06f003e0cbc151404b806e01f405e80c3001601bc00f843903e606442a38433087a012a03ec06f003e10e401b81f30042041452c8e7f01c2393a037c03702ba07cc01083a700de53f48dd84d91b0501be005803703e6057400f843901f60094037801b0102132c08c80bd07160e941d3829f0b963a8c14c807d070233a437883f2810300dc0ae801f08720094037801b01a602f41d3807709fe002c48b8029068d01be00f843902ba0e9c01b81f3004a008403b829f081a01bc2a884bf098a020405e81b100161bb407d80911d46167403080b5068e1a0caad849b03bd02060ae8021081a00dc00f8439053e583ca14963d021501be01b81f3004201bc0db810480df0574010840d074e01bc01b801f087207cc07d80bd00420a7ca14806108a501be01b815d0782070200fc15d00de007a03ec03700f3151c344406f910a00da00fc03703e60084043815d006e07cc0128021053e030c05e80fb003e0a6403780612446026c025833b02cd01be01b8025003e0c5c0ae800b00ee037c07e80db09f2008414c829f1d2203340149642803f00dc0f9815d004201bc206811f07820e9404e815d077a0efc1e0803703e603ec01280bd01860c74010829f001601844ae8ea301220a641c081b9022e007c27d859d0a8e5b045c286832ab501be01b81f301f600940ae829f0036002c240806f005222642fb83a51b2a3ce2037c03703e6008403c90e880970084203815c806f009401b808100fa01bc14c804b08c603cc0128077006e00a404483470096020403e802105320a7cb2193ad1132002c05f80c500de07ec04c83c50e7d0266005808108c602ac1538099004a006c07d80b5822e5b02055c0250036038c853409980ee24041914089804a020403e80370036012c231817d00420a6414f80292c864eb403783d501ea0b24423952911bd012e0408299053e00dc0149643275a012cb544037804a020403e80bf009601bc0108299006e022411e8d6f02190226012808100fa01bc0108463081d01f6012806f00420a6401b808100fa039ca5588ff02d209bc01081fb00fa039c040802500de022404c950909020a7c01485f70b5202ac59d8899053223fc2aa9269018e52ac0b4803700ee098c1a390f102ae5b04341890117ee0aac24d8a268157031c797409980fa012c0738081053223fcb54407d853e00940378021053200dc040807d001600a4b2194ab015605a404c407d80ee0a7c06e8089004a01bc0108299006e1034a03955b00fa0d0413788b30a06291a044c1b50ee602d407280890e790396012806f01021dcc06394250e6e30a417140c7804a)))) (q (q (ReplayFast.packedGroup 6 0x340fd417d801a07ca0b9c00d03ad059e00681cc82cb00340df4153801a05fa0a8c00d02f90526006817282870034818413f801a059a09cc00d113104ce0068150825b00340994125801a04b2091c00d2c850476006942282270034a064105801a041207ec00d01f903ce00680f2820300342fe40e5801a0392071c00d01c503be0068bf481d7003456340b9801a2a5a04fc00d188902460068ae881130034652407b801a0222035c00d1551018e0068c2480b700345774051801a29b2025c00d0095011e0068c308073003457a4033801a2bf2016c00d196d009e0068cbc804700346154019801a38d478981cb2042388a007c00d034a0e8406f849d0936038a006c00f005a003414d8b62801b081c013829b004600b46c496570b86003401980390032003ca978e350b5a0ea4af19459038208a427540338066003a01cc3350047011c011805b005a06ac0a180132ab6181c13c95388047008c01c404780b617d2011c05b0bea016c028963504ca006402d82af25de41ac011800f005a18d46dc8db5008e005c2ba8f35098a11ac0a48f13220a0402028c05b004600640168303061e00e43338051054209940d5832d0d25011e007802d20d61a8c97790cf0b56011a028cd990032003c0168633126a41ac35180590b561214237805108d900e602d80390bea099201cc05b12fa17d401c405b80b6003c00c94590065017611a827a80b7003c01589890056016c01c826480b700b40188d888073006401682a1058a19dc4a34033805a0a6c59f4023803204fc0ea8019027e000200cc20700521dd485b85c5067600b42d681aa801f008c016805b1b120064007848a8033009c02e80190072016c0198063067601ac0c1406381be140cb3e80670121017602d8039005a0724034848a8073008c3bc821f00b6008c016805d00c60064011829b04da00e2031c01900460a6c031805b004e00cc016833b017246b4a0380398072060a035c023005a01942d6405d9b12003e007807a80b700340194023804600cc006805b013e17cc05d8027805a230a011c05b013e0e9c1fe85f30c9e1934019801b235a094409f829d004613ac276875503a20bc2011c033013e016c2f4801b097e099c0068033013e17cc02d83fd235a04fc326864f04a200640c18027003601ac016858b118626bc4a381230046058c033850b00b9027e02d806b035200a4a2c405b804e1934019801b00d600b4022809f03520ee402d967f01d5027e16e8032804f00cc00d8027039100ce035802d040e00640198e7f1aa2027c0c387f50366044a019c2070032060c019809f030e0cc40a180de8067081c12282070032061c01990950a5a0a62019c20700320a6c0c681830ef200b44568033030e00043288db928660b2c19382111e42034e13b8e3e813f09141034039805a00e2035c06b005b00b40e4857b005a027c2d881430a39027e069809f005a1c8c077822d214103be065802c81a7027c09f80d3001a568c6cc802d0e46057c0b693ef00f64dac92493c681a700b4391874b2141027e04f802c819b34b4131409f8036009e37f8026805b000404f801b005a17bc2f485f3001a0a6c3a582130086034c08e80cd04020c8a066c13f2cf23d2412c849681070b6c14b402d8536020c000809f00364484016830304765b0413240838536027c01495e3275a000400688df010654bc0664083813e00a414d95e3275a020a04fc6310002027c2078125027203bc18182490536040419140ef813e103c3bc90b701de06aa09cd5a3013e103c3bc829b216e062472a826f0355033e0678243046e374c2228dd081df03bc051826e81df01ec137409f85361de40008d99216e027c07781ad045e09bc0c140ef9b32000414d809f0ef21944ad180ef03ea010c092846301823134b55813902a63b1403084470645054e1378153064504e614d87790c860cec0ef8e5504dd03ae075960a81df010c06880932b46118c8c9813103c20604ad1813906c209a4b54826f01dd049600680008177216c100402381be008c6a680bb1d4d044e22080cf205e0f9207ac0e501ea0ba4000866701fa00ac0898ce50249044e0008133039a044c6c488c30d260a240b2823281eb0bac00d823d01ea03f4207840500ae0cfc0b640f582fa362423480f5052a445a07ac17d1f4e3622047c05505124cdc047800e808301047d482751f290106000804104ea0052020c00100821bfc15486f50bca0e8407a8019030d0aa626286bd2129010602086ff0fbe129c15442e780860472171c5cf076505c63488c6d00523e0a0a5c17102950a7e3b5862083a3055c0e84295ac3e174a12dc0c9053d03661a280d883a3074412d426da546488a134c0630d9909462ba8268849707641254145835e30ea057c483015e0512106cabf04d905760b5820c826b28ac07e4127824e2242055c6630e2602aa092c08500fe26040fc811711822272089c15f001e00fc0a0816d10920ad40fa8c8b00a610543a78959058d00ce18c85ef115a00643fa80010802193c326802b235a09a414e89a7000200cc84a813502b9006609280190226339488684010be9044e089801884270b7420741258032044c0bc40ffa9e24f1a00cc0190be902e602692572ad2049405c861f01fd0066128801928b25a9c01882e280330b7400c87f50056134200cc7f50c66) (q (ReplayFast.packedGroup 6 0x78c0ac838101ca0bc414184e7012d018616496c1068e0c145d5403180b6032c0db833f03f20ce400580312d821ab417b821680630cfc19c81f900a200e400d906b2046016c065876d03020d6c141840f01fa0f44018405b80a200e40fa838f00b60184005806f06720e0412982f700d60b8429481450ff2300400d96551e260a1476381332ab606cc06785d7022501be030800b00b60e3c0fa8051068e01ac61d88c502ae109c789406b85160392030c05b01ca0a2c1c7854f00b607d41c78c3b067e22c419a810b035a056403082f100360732030c10b067e0cd40d6815905ce0e04072809705d2139a02dc1f500b60cfc19a80e5071e22c477d819324921d5c0308c3b052e1ccc3df89b10a9e0732030c0f1072603240a8405ba4921d3407287571df60e3c0fa835701e2153c0a8405180b60cec1a2834100a207d41c7802900d63bec2c880610cc2208c085406b81ca22c41458c3b0a9e042c0d681cd02b1014602d834100160d14028850d04060752031c4a500390146028803280c30d04005833b0eee00a41ad83b50b11016e3bb8c8b2c3a050202ccc1d05e6002a028c4a5004100e6385801f21ed00de0b3804d01be49142a781f5006e0304072923b01e2120c0308137047100de02680df23a60692019c04d01be00dc01c805900a2153c0b381a5001e474c232870301ea00cc29b81f50316045202cc1670a72061401080b701be0694007805900661d9c1bb927d233a1ebc41991b9100a104425484832c4202e402d84d71149016601080b70a72153402c87492d861c040758411086900de02680df00c600dc0db806b0b0a199420f83a907560792035c0210922024201bc0c103ea00dc0b34063809a037c2a1846b08de107c0c6405986e20dac005850501d5013624e8020808f080c005402181c6011c0d2804d00de0164010853903d2018c04d83a10a9a0d3cb6187490166104405a851523ba465a031c04d00de016401080e306ee049c91f405981c6126c0b381a50cd2037a026c04d034a038c24d816701be003c2a7831308ca1a5434281b50842047c498404d81c6011c0d2804d004219a40b3404d80fa01ac04086a9009a01640058063013619dc07186fd0a6e01ec44888430fba070c1b9864680d70164005854f03ea018c04d806b004214dc1b981d71fe101ee031809b0a6e1bf402c800b12e201f2035c54f032212c459180fa80c701f407180630bae021a031d5a50056154408880b500b2002c1b2800280b3016403181d7013607d42a796a312be064405a92750041018e0fa94b10aa651843b9869d0222481490381bd2486039c07280f9018203b4596405981c6011e24d80de804715344c4869b048d002e07281730292002c00e807b03de05f402c923b0906571c01183af0842018c04e879103062e1c03580c5008e03d44a1817f063a0ce429c829f04e21e62062c07b038a20fc416898123c203ba04ec00b00c605f403d81712c3a1ddc02380c50286019c09e81c5107e1e9c0d1831d24c101668d88172806f46d43ab85490322471c20f91eb032a092c081848680230104000400b894a002c3c88777001605f4070879102e6052406d80c70cd200dc15980dd074204240628169027a004418e886d0346160c21080f70906119406b809d0a9e0df470e817e80231e440b9814901b6031c3348169018a0acc06e819703da22ac41f882d0f4e0e8484a91c100ca2d8420784070bd617c41db811f003606641d780f7036a18441ef8c43002208c402c82aa821305240b9817d00161e44084886d19ca068c2c180f68213002c0bd40e18f220524014829281b75744ae785790211002e252817302fa05241d080e1077a55ec9d589311a4a101c06d85cf00ca002c3bd80c481c312940b9817d029219a401b83a102da5b0c070853901ea05fa070c17d02e60e840b696c30822153425280c70d521b0c10581490cd200dc81d864902aa20fc41d887d10661b5428a86750e7203820aac17d02e620f40aa817e82db1294361820b02da05cc0be81490cd2065c01b81bb0a9e40ea0ddc0dd0dfa147c0bf416d894a186406e41558aa603d48f74075843a012403a412180520402069c5db0241014e0ee81548083014c1ec816d01a6014c02083d525da0784253416d80a60fac200802b1f7e0b94072923b05e60522069c68700a7034c0298041072a03940b68401037e00ac91d84690a2e4db469e416d84ee399a029c0d304ea00fc40980a30126078412e803f02da017c0298003024606ea069c04107aa09d432481eb0736034c78b81e180820e544e189811091034e0f083d5008219240f5839b01a6581c69e41eb889e01020f0c2e30081077e20289c3210506ee072815f0a3a0e4c0fa87db044d04de1c7911681eb152c0fa80f521ee44d40dd88d1009e032409b9207040906ee90291350a961dcc0fa8995015a06ea0edc54f0991075e04d861901c5026604c86190115031606284a500d5026604584a50131075600e84a5017d0486090801c81eb15342a28551266603446c4400d801a03d20e8c00d0419052e006814a839b00340f54135801a04d2045c00d0115069600681a48397003416141c9801a0af20e0c00d054906fe0068320803b003400e41b3801a22ca0d5c00d054d06a600683c8831b003411e4189801a08620c3c00d21c9060e00681da82ff) (ReplayFast.packedGroup 6 0x4cc00f81ed003a18641bb80e5025a571c8d880c3004a13e436840278266093490e8021004e154ca3081710e0e046c281805b074202a2013c02103aa002c094871100090086010803714ba007e0138001033e016c00f8027006202dc007803300f6181c031403380b6009c207819f003e00c46c4837f0702101c014802b02720394035828d008a0b84026800b10d20bc4115809709d20adc0ff4031801e000400c837f0066103c2038029024603942df8d4b009e3414018403387420342016c0450275009e02d80b7094a127424880270052003c0cf80e5003a00b4b418431007e09ca016c19f0682012c01c4027894a007c02d819f01ca00cc0a980270c7e571c07f802d09ee230a019c4a500b600740728491093a019405b800f03ce067c1bb8039006627144518841038e309a01cc3d5001e032c033827b055a3dec2008e6c8067010401c8033010a07e401d80f3064e13dc04f969b011100ee05782388073056c198806f0239007e01c819f265e007ca128059009a01ac0658d88803f00e439e80010076007c6c4403b86fe1dcca128459265e029c03e40398056016c0cf80390076437400580830196250a041c3710006056c0cf83d5001e54e400381a904fa001409580750106211a01dc0390076016a043c2870645020e141840e80771a44015819f0106059c019803b00160dc40018e850c92021c0328008810700ac0cf8083011600ee12f80ff29e200ea041c00d011500e602d80b7010600e434f808b8a1a002a01cc34f0071021e207840d01760ef40c64083805628cc007827b06f20f540ad90dd00160dc473c82ad0c92035410480671012122a040ceb3046a371a03ec04d05c24cbc85a814f001501ee09083fd0dfe039491d81aa80bf017c02c407187aa016a02fd5b100bd01beae380f280b7008c072404f801e56e2011c02300e201bc0ae805b0d860404001804f04ea28ba027c07d00e2008c361810100de0de4027807b014604bc082407d80d601ea02dc0230d8604042e184c7042a0de44c0800b0032016a03dc071001e08e4082407182ca008c36181010116175c001800f01fa08e42419117003242ba037c6c301a501a6007848b006a01d413d404b86e2002a011c04b0046171402c802b00d2008c02585c500be5a0c3bb961d003242a46cb85dc804701a4011806f08f2013c0728483020901be014804a80d3012c011806909160fe4014837880d3008c46183f507d20de403386ff020d019e00a8e6b04ee3f3202dc2bf1d8d012e01184a10946012a02bc0190eb1015616c8004804707240b8809901ca03f40b2923b0046003c090955a8047003c00985c500ae036495784a6801f04946c4805501ca0a3c02d837f07020a44288806103fa003c015802300ce416c357840901f9019e02d805506fe0394147838105221444030802b001e09240fe88df0046088c19c830903ee15640f1806701a230ec224840f00d1019e03380c90219019e00c81b7033a1484232406185d2232a02ac0190cba016c02f866700aa00ac00795470032234c40982b100c210e446f8de102c2215440a878500ce0b245e2819f036e0b1c17a823f0665019e00c905526d6076c0db405f85d6053400540558032016c02a884900be03944a181f9051e05dc4c080952cba0bac835406180460344030884905021abc0a840618562204c46f816102f200e2007c00f041e003c02d84c5004605e40b589430832023c26185870a560744b54400f8046003c19c86af0319003e12483230562212446f8163001d016e072801905220a3c026c05907020dfc033402380b60134052802300aa4f1c01f884901ca07c40d7810d051e078a011c0e5051e0a44026801900b6117c3e18bd710260e041bf806100ce1444037830903ee08940f1860f0a4e008c38b406fa0b6102409a406785c2033400540618056170417080b105e2002a02dc0e5051e0a443e18d89014a57fc06881ad000207d464d8381010602b4b2c81b8809b1f0c6c44039809a037a018c12d027e059c0a983770646237c5fb80670c32072a00cc019031e02849e38001033600c41ac958500720d0400580710dc65b0201cc0190336063c018958501424f1c00081cf220a08840ec803905925b047898347070201c400d8d4110d500e600c819b031e00c4ac2835901424f1c000818103b2002c178803901ca0e0403882570d42086c03d40398032063c05093c70002066c018958505e2006c01d40318032063c05093c70002073c11081d900b603940188757052e00e4242905b10d2002c170801b081e080c0b24039803207640c78181014208849e3803900621d5c0728297220a03f444d8869038100c600c819b0142016c07281d9031e06049e38001010618fc971910501a2088423280e501a21184241803080b700640c780a1278e0e0400040198032000402d81f5191622c43a684dd06c1016e00c80010282156c0fc88c106c101461d081de8033006403580e501e2016c0e981dd019605d4018c3230562237c0b18166803300c402d80d10872032c028806100360dfc0f1806f10d20c140ab800b00323c4c68c840e80df006c0c081b7068e0ed40ac835f06b6094c35080ab15460032030c05100620184005833500b6032c072806f06c21d5c14b905b00f712140d5406f80b606dc0c0805100620184005833506fe))) (q (ReplayFast.packedGroup 5 0xd4763800700ea0036008800d05be2322006c0110019001e0088003000e0b7c1678dbe800b0684008894704ee0012008c0030002000c00a8019001601ec1bf801d0cce004200ec37f0006008c00a80430032002c03d81a1003a007c19c9105239e046408b80a30d59008e00c800b002a01ec0118027004a188c1f5801f05be0072012c003002a00640118667001601ec1bf801180a605d400f8011011a0a3c03040238032002c0d096a104ee069a008c01d05be004200cc01500f6002419f8021003d00560018025002a002c101801f000200a40fc8339027229d200ac025005603940018009001e008c1ea8341066a0dfc1c0801502720a2c1468353012e098c0f18255003200b2012c0e50006008c000837f0702008400f833f067229ac31e863f198d008600780031a690076001810e8023000c00840158006234c4238087059a237a008c08104862b52004c003000100161698f8080070094005800300b6004400e800500f6005416f82cf0342002476386491d9100262d5801f029603941ff807b0cce4b3c48884c50ee60a3c13040058022000c00f805b00fe02140b780050e8a032c411824e800b000c008801f00b60094019802100fe021403980050e220ec413f912e800b009400580110006016c01980211e2600ac032800500120b4401840218056007c0428667006e03944c0891100424b041ed82c101d203c4835875505764c7201bc345003d00ce0088003003e009400581a12d825a84002898101ca0b9413580211ead004602d80250016009c008403184ee396a013c2d700a90096012833f004d0096001805b004a0ffc0c4402580b6004401280030062009c1ea82c921ba061cb0e811b25da404436990168063016c013800301ca02140fc8147069604b2013c003003d0096001816508020622010c28b05723002006c00d0009000e101800f0042002c001803d067e00ac17940218006008403d82a30079008600180210056003c01e4021808e057c00182f305e20e0419a837f1b12039404b83530516308427381e28027004c16f8f7880270b54002400d85a23c42001c00300b6004401f80e501961d141bf818b06a201b40d88047001a523a001c00300260c740b540038042090418e80251092129c13a8002804b0c7401283fb00ae2604085805e804b039401f831d04b6024c0fc807f004204c415a89810ff20142010c31d0056016200fc01d094a009c0108537003e02fc03c80248043009c00f802103da007403180bf0c3200c400595d50236140c6b48057017900c600e861906e63fc42a78132804f009c00e84a500ed007e0138031003e01da018c02100b6) (q (ReplayFast.packedGroup 3 0xbc00f815b0022039413e90bd000e3b1c038805b00ea33fc0064001803e0004002c33f00150006001801f220a056c000801101ca09f41bf8ec72d82595403880d100d10006001800101ca10e40088005002a003c009c01300160bc400d802080270044b6080070036090c763400f8022007c0ad833f00e2002c00980070b4a0e4400780490019005603d845f09060084096400586fe0394002801500320d0419a802102460074aee873320b6005c91d8d80803b000c02e848a8033011c0024015800a01ec01040058022007c19f800b002a006c0d08005209d005600f833f001601c4072827d001e007c0ad80110006) (ReplayFast.packedGroup 0 0x2400080110025000600f80010036001400896c08003007c00080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36445 : (runProg 6 (evenMask 217) (s36445,get4 s36445 0) p36445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h74 h82 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R Z7739 u118 118),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4774 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1854,Z5530,Z1854,Z1854⟩,⟨Z2700,(R Z6831 u94 94),Z2700,Z2700⟩⟩,⟨⟨Z178,Z3863,Z178,Z178⟩,⟨(R Z1151 u24 24),(R Z4931 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2025 u104 104),Z5782,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2991 u42 42),Z6995,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),Z4142,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1366,(R Z5058 u84 84),Z1366,Z1366⟩,⟨(R u48 Z2260 48),(R (R Z6128 u74 74) u94 94),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3136 63),(R Z7169 u74 74),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4496,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5234 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2533 113),Z6580,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R (R Z7586 u94 94) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7788 u108 108),(R u65 Z29 65)⟩,⟨(R Z943 u17 17),Z4820,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1900,Z5564,Z1900,Z1900⟩,⟨Z2774,(R Z6874 u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z225 65),Z3915,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4970,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5815,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u106 Z3011 106),(R (R Z7029 u108 108) u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4220 u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1397,Z5110,Z1397,Z1397⟩,⟨Z2331,(R Z6276 u108 108),Z2331,Z2331⟩,⟨Z3195,(R Z7341 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z678,Z4600,Z678,Z678⟩,⟨(R u106 Z1749 106),(R Z5272 u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2549 49),(R Z6688 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,Z7644,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R (R Z7848 u108 108) u118 118),(R u65 Z65 65)⟩,⟨(R u18 Z985 18),Z4870,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u40 Z1928 40),Z5617,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2855,(R Z6921 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z282,Z4028,Z282,Z282⟩,⟨Z1283,Z4993,Z1283,Z1283⟩,⟨(R u106 Z2168 106),Z5902,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3068,(R Z7098 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z529 15),Z4358,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u96 Z1433 96),Z5156,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u48 Z2364 48),Z6412,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3233 63),Z7424,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4704,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1798,(R Z5300 u84 84),Z1798,Z1798⟩,⟨(R u113 Z2624 113),(R (R Z6737 u74 74) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z7688 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),Z4909,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1959,Z5753,Z1959,Z1959⟩,⟨(R u113 Z2940 113),Z6973,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4084,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1306 18),Z5027,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2214 u47 47),Z6044,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3099,(R (R Z7125 u74 74) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z579,Z4416,Z579,Z579⟩,⟨(R (R Z1497 u94 94) u95 95),Z5191,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u48 Z2467 48),(R Z6496 u94 94),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7466 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4749,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1825 40),Z5470,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2671,Z6783,Z2671,Z2671⟩,⟨Z3542,(R Z7711 u94 94),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7745,(R u1 Z12 1)⟩,⟨(R u22 (R u18 Z881 18) 22),(R Z4779 u84 84),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨(R Z1867 u104 104),Z5546,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2719 49),(R Z6836 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3873,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1156 88),(R Z4936 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5790,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u106 Z2997 106),(R Z6999 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4178,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R Z5064 u84 84),Z1375,Z1375⟩,⟨Z2300,(R Z6148 u74 74),Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z7298,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z643,Z4556,Z643,Z643⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6600,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7624 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R (R Z7810 u108 108) u118 118),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z4825,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1907,Z5576,Z1907,Z1907⟩,⟨(R u63 Z2821 63),(R Z6881 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3982 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1239,Z4976,Z1239,Z1239⟩,⟨Z2083,Z5829,Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R Z7034 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z471,(R Z4234 u84 84),Z471,Z471⟩,⟨Z1404,Z5118,Z1404,Z1404⟩,⟨Z2342,Z6292,Z2342,Z2342⟩,⟨Z3199,(R (R Z7351 u94 94) u118 118),Z3199,Z3199⟩⟩,⟨⟨Z690,Z4620,Z690,Z690⟩,⟨(R u106 Z1755 106),(R Z5277 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2570 113),(R Z6712 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3436,(R Z7650 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨Z1932,Z5650,Z1932,Z1932⟩,⟨(R u40 Z2871 40),(R Z6930 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z291,Z4046,Z291,Z291⟩,⟨Z1288,Z5000,Z1288,Z1288⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5980,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3080,(R (R Z7105 u74 74) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z543 79),Z4368,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,Z5162,Z1447,Z1447⟩,⟨Z2383,(R Z6432 u108 108),Z2383,Z2383⟩,⟨(R u63 Z3241 63),(R Z7432 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4733,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1810,(R Z5305 u84 84),Z1810,Z1810⟩,⟨(R u113 Z2635 113),(R (R Z6746 u74 74) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R Z7693 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z159,Z159⟩,⟨(R u22 (R u18 Z1082 18) 22),Z4915,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5760,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6980 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4098,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1318,Z5033,Z1318,Z1318⟩,⟨Z2235,Z6064,Z2235,Z2235⟩,⟨Z3110,(R (R Z7132 u74 74) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z587,Z4436,Z587,Z587⟩,⟨Z1507,(R Z5214 u84 84),Z1507,Z1507⟩,⟨(R u49 Z2511 49),(R Z6520 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R (R Z7481 u108 108) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4754,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1829 40),Z5497,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2679,(R Z6807 u94 94),Z2679,Z2679⟩,⟨Z3563,(R (R Z7724 u94 94) u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R Z7761 u108 108) u118 118),(R u65 Z21 65)⟩,⟨Z922,Z4799,Z922,Z922⟩,⟨Z1871,Z5551,Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R Z6843 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3878,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1162 88),Z4957,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5795,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u106 Z3003 106),(R Z7011 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4188,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1382,(R Z5070 u84 84),Z1382,Z1382⟩,⟨(R Z2317 u47 47),(R Z6168 u74 74),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3164 127),(R Z7321 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4570,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5249 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R Z6624 u118 118),Z2541,Z2541⟩,⟨Z3392,Z7629,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R Z7817 u118 118),(R u1 Z39 1)⟩,⟨Z969,Z4859,Z969,Z969⟩,⟨Z1919,Z5585,Z1919,Z1919⟩,⟨(R u127 Z2837 127),(R Z6891 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3996,Z244,Z244⟩,⟨(R Z1260 u17 17),Z4981,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u106 Z2110 106),Z5837,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3049 127),(R (R Z7057 u74 74) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4252 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1414,Z5136,Z1414,Z1414⟩,⟨Z2347,Z6316,Z2347,Z2347⟩,⟨Z3209,(R Z7375 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z706,Z4644,Z706,Z706⟩,⟨Z1770,(R Z5283 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2597 49),Z6719,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R Z7665 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3791,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1031 22),Z4891,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u40 Z1937 40),Z5671,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6940,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z297 u86 86),Z4062,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u18 Z1296 18),Z5016,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5992,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3088,(R (R Z7116 u74 74) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z551 79),Z4386,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5169,Z1471,Z1471⟩,⟨(R u106 Z2393 106),(R Z6452 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3250 127),(R Z7440 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4738,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,(R Z5312 u84 84),Z1815,Z1815⟩,⟨Z2656,Z6769,Z2656,Z2656⟩,⟨Z3500,(R Z7697 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3847,Z163,Z163⟩,⟨(R u22 Z1086 22),Z4920,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1977,Z5766,Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6986 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4114,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z5045,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R Z2240 u108 108),(R Z6084 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3119,(R Z7149 u74 74),Z3119,Z3119⟩⟩,⟨⟨Z608,Z4464,Z608,Z608⟩,⟨(R u22 Z1517 22),(R Z5223 u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2525 113),Z6536,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z7573 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4760,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1833,Z5512,Z1833,Z1833⟩,⟨Z2687,(R Z6818 u94 94),Z2687,Z2687⟩,⟨Z3575,(R (R Z7728 u94 94) u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7768 u118 118),(R u65 Z25 65)⟩,⟨Z935,Z4814,Z935,Z935⟩,⟨Z1893,Z5557,Z1893,Z1893⟩,⟨(R u22 Z2768 22),(R Z6851 u108 108),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4964,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u40 Z2043 40),Z5808,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u106 Z3007 106),Z7024,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4206 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1392 u95 95),Z5094,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2327,Z6256,Z2327,Z2327⟩,⟨Z3177,Z7333,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4584,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1734 u42 42),(R Z5257 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6668 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3412,(R Z7640 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3756,(R Z7843 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨Z978,Z4865,Z978,Z978⟩,⟨Z1924,Z5611,Z1924,Z1924⟩,⟨(R u127 Z2847 127),(R (R Z6899 u74 74) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4012,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1268,Z4988,Z1268,Z1268⟩,⟨(R u106 Z2116 106),Z5862,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3057 127),(R (R Z7077 u74 74) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4332,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1426 96),Z5151,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u48 Z2352 48),(R Z6344 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3226 u94 94),Z7392,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4686,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1788,(R Z5289 u84 84),Z1788,Z1788⟩,⟨Z2619,Z6728,Z2619,Z2619⟩,⟨Z3460,Z7682,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,Z4902,Z1065,Z1065⟩,⟨Z1941,Z5696,Z1941,Z1941⟩,⟨(R u49 Z2920 49),(R Z6944 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4070,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1302 18),Z5021,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2197,(R Z6012 u108 108),Z2197,Z2197⟩,⟨Z3094,(R (R Z7120 u74 74) u94 94),Z3094,Z3094⟩⟩,⟨⟨Z562,Z4400,Z562,Z562⟩,⟨Z1493,Z5182,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6472,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7450,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4743,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1820,Z5441,Z1820,Z1820⟩,⟨Z2666,Z6776,Z2666,Z2666⟩,⟨Z3536,(R (R Z7703 u94 94) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z167,Z3858,Z167,Z167⟩,⟨(R u22 Z1096 22),(R Z4925 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1989,Z5777,Z1989,Z1989⟩,⟨(R Z2986 u42 42),(R (R Z6990 u94 94) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4122 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1356,Z5050,Z1356,Z1356⟩,⟨(R u48 Z2249 48),(R Z6108 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3123 u108 108),(R (R (R Z7165 u74 74) u108 108) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4478,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5229 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6556,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7578 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4767,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u40 Z1837 40),Z5520,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2696 u84 84),Z6826,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3587,(R (R Z7732 u94 94) u118 118),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z7742,(R u1 Z5 1)⟩,⟨(R u22 (R u18 Z875 18) 22),(R Z4775 u84 84),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1860,Z5542,Z1860,Z1860⟩,⟨(R u49 Z2706 49),(R Z6833 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z180,Z3864,Z180,Z180⟩,⟨(R Z1153 u24 24),(R Z4932 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),Z5786,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,(R Z6996 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u88 Z396 88),Z4155,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1369,(R Z5059 u84 84),Z1369,Z1369⟩,⟨(R u48 Z2261 48),(R Z6132 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3140 63),(R Z7171 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4502,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5237 u84 84),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2534 113),(R Z6584 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R Z7587 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z7806 u118 118),(R u65 Z30 65)⟩,⟨Z960,Z4821,Z960,Z960⟩,⟨Z1901,Z5565,Z1901,Z1901⟩,⟨Z2806,(R Z6875 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3974,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z4971,Z1235,Z1235⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5816,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3013,(R Z7030 u108 108),Z3013,Z3013⟩⟩,⟨⟨Z460,(R Z4224 u84 84),Z460,Z460⟩,⟨Z1398,Z5112,Z1398,Z1398⟩,⟨Z2338,Z6280,Z2338,Z2338⟩,⟨Z3196,(R (R Z7348 u94 94) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z684,Z4604,Z684,Z684⟩,⟨Z1751,(R Z5274 u84 84),Z1751,Z1751⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6696 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3430,(R Z7647 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7852 u118 118),(R u65 Z68 65)⟩,⟨(R u18 Z986 18),Z4873,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1929,Z5623,Z1929,Z1929⟩,⟨Z2859,Z6923,Z2859,Z2859⟩⟩,⟨⟨Z284,Z4038,Z284,Z284⟩,⟨Z1285,Z4994,Z1285,Z1285⟩,⟨(R u106 Z2170 106),Z5930,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3071,(R Z7101 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4362,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1436,Z5157,Z1436,Z1436⟩,⟨(R u106 Z2379 106),Z6416,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3234 63),Z7425,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4708,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1799,(R Z5301 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2632 113),(R Z6738 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,(R Z7689 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,⟨(R Z1074 u86 86),Z4911,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1968,Z5755,Z1968,Z1968⟩,⟨(R u113 Z2943 113),Z6974,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4086,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1307,Z5028,Z1307,Z1307⟩,⟨Z2229,Z6052,Z2229,Z2229⟩,⟨Z3101,(R (R (R Z7126 u74 74) u94 94) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z580,Z4418,Z580,Z580⟩,⟨(R Z1499 u95 95),Z5192,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 (R u40 Z2471 40) 48),(R Z6500 u94 94),(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨(R u63 Z3265 63),(R Z7474 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4750,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1826,Z5473,Z1826,Z1826⟩,⟨Z2672,(R Z6788 u108 108),Z2672,Z2672⟩,⟨Z3543,(R (R Z7718 u94 94) u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3632,(R Z7746 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 (R u18 Z882 18) 22),(R Z4781 u84 84),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨(R Z1868 u108 108),Z5548,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2738 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z189,Z3874,Z189,Z189⟩,⟨(R u88 Z1158 88),Z4952,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5791,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2998,Z7001,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z411 1),Z4182,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1376,(R Z5065 u84 84),Z1376,Z1376⟩,⟨Z2302,(R (R Z6152 u74 74) u108 108),Z2302,Z2302⟩,⟨(R u127 Z3154 127),(R Z7302 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4560,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6608,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,(R Z7626 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7812,Z35⟩,⟨(R Z965 u84 84),Z4829,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1913,Z5578,Z1913,Z1913⟩,⟨(R u63 Z2824 63),(R Z6883 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3984 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,Z4977,Z1247,Z1247⟩,⟨(R Z2105 u42 42),Z5831,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3025 63),Z7035,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z476,(R Z4242 u84 84),Z476,Z476⟩,⟨Z1408,Z5125,Z1408,Z1408⟩,⟨Z2343,Z6300,Z2343,Z2343⟩,⟨Z3200,(R Z7352 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z691,Z4628,Z691,Z691⟩,⟨(R u106 Z1756 106),(R Z5279 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2575 113),(R Z6713 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R Z7655 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1025 22),Z4880,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1934,Z5652,Z1934,Z1934⟩,⟨(R Z2881 u24 24),Z6934,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z294 u86 86),Z4050,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1290 18),Z5012,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5984,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3085,(R Z7106 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z544 79),Z4370,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,Z5163,Z1452,Z1452⟩,⟨Z2384,Z6436,Z2384,Z2384⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7434 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4734 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1812,(R Z5306 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2636 113),Z6764,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R Z7694 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨(R u22 (R u18 Z1083 18) 22),Z4916,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5762,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6982 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4100,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z5034,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R Z2236 u108 108),Z6068,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3112,(R Z7133 u74 74),Z3112,Z3112⟩⟩,⟨⟨Z588,Z4448,Z588,Z588⟩,⟨(R u22 Z1508 22),(R Z5219 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2515 49),(R Z6524 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7484 u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4755,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1830 40),Z5506,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2681,Z6812,Z2681,Z2681⟩,⟨Z3566,(R (R (R Z7725 u94 94) u108 108) u118 118),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7764 u118 118),(R u65 Z22 65)⟩,⟨Z925,Z4804,Z925,Z925⟩,⟨Z1873,Z5553,Z1873,Z1873⟩,⟨(R u113 Z2745 113),Z6844,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3879,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1168,Z4958,Z1168,Z1168⟩,⟨(R u40 Z2040 40),Z5802,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3004,Z7012,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z424 1),(R Z4194 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1388 u95 95),(R Z5071 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2318 u47 47),Z6244,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3165 127),Z7322,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4579,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5250 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),Z6628,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,Z7631,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7833 u108 108),(R u1 Z40 1)⟩,⟨(R u18 Z972 18),Z4860,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1920,Z5586,Z1920,Z1920⟩,⟨(R u127 Z2840 127),(R Z6893 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3998,Z247,Z247⟩,⟨Z1262,Z4982,Z1262,Z1262⟩,⟨(R u106 Z2112 106),Z5855,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3050 127),(R Z7065 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4314,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1415 u32 32),Z5137,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2348,Z6320,Z2348,Z2348⟩,⟨Z3215,(R Z7388 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z712,Z4648,Z712,Z712⟩,⟨Z1783,(R Z5284 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2598 49),(R Z6720 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R Z7679 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1032 22),Z4892,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u40 Z1938 40),Z5678,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2912,(R Z6941 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z298 u86 86),Z4064,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u18 Z1297 18),Z5018,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨Z3091,(R Z7117 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z555 79),Z4388,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z5171,Z1490,Z1490⟩,⟨Z2394,Z6456,Z2394,Z2394⟩,⟨(R u127 Z3251 127),(R Z7441 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4739,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z5421,Z1817,Z1817⟩,⟨Z2662,Z6771,Z2662,Z2662⟩,⟨Z3508,(R Z7699 u94 94),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z164,Z3848,Z164,Z164⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z4922 u84 84),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u40 Z1978 40),Z5767,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2961,(R (R Z6987 u94 94) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z349,Z4116,Z349,Z349⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z5046,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2241,Z6088,Z2241,Z2241⟩,⟨(R Z3120 u108 108),(R (R Z7150 u74 74) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z612 u74 74),Z4466,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u22 Z1518 22),(R Z5225 u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2526 113),Z6540,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7574,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4763,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1834,Z5515,Z1834,Z1834⟩,⟨Z2690,Z6819,Z2690,Z2690⟩,⟨Z3577,(R Z7729 u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7774 u118 118),(R u65 Z26 65)⟩,⟨(R Z939 u17 17),Z4816,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1894,Z5558,Z1894,Z1894⟩,⟨(R u22 Z2769 22),Z6853,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4966,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5809,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u106 Z3008 106),(R Z7025 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4214 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1393 u95 95),Z5100,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2328,Z6260,Z2328,Z2328⟩,⟨Z3182,(R Z7338 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),Z4586,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1735,(R Z5268 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2546 49),Z6672,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,(R (R Z7641 u94 94) u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R (R Z7844 u108 108) u118 118),(R u1 Z44 1)⟩,⟨Z979,Z4866,Z979,Z979⟩,⟨(R u40 Z1925 40),Z5612,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2849 127),Z6917,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4016,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1271,Z4989,Z1271,Z1271⟩,⟨(R u106 Z2119 106),Z5867,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3061 127),(R (R Z7080 u74 74) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4336,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1427 96),Z5152,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2358,Z6348,Z2358,Z2358⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7395 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z721 u94 94),Z4688,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1789,(R Z5290 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2621 113),(R Z6729 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3462,(R Z7683 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1069,Z4903,Z1069,Z1069⟩,⟨Z1943,Z5701,Z1943,Z1943⟩,⟨(R u49 Z2921 49),(R Z6960 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4072,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u18 Z1303 18),Z5023,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2198,Z6016,Z2198,Z2198⟩,⟨Z3095,(R (R Z7122 u74 74) u94 94),Z3095,Z3095⟩⟩,⟨⟨Z565,Z4402,Z565,Z565⟩,⟨(R (R Z1494 u94 94) u95 95),Z5184,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6476 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7451 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4745,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨Z2667,(R Z6777 u118 118),Z2667,Z2667⟩,⟨Z3538,(R Z7706 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z172,Z3859,Z172,Z172⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4927 u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1990,Z5778,Z1990,Z1990⟩,⟨(R Z2988 u42 42),(R Z6991 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u88 Z382 88),Z4130,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1362,Z5054,Z1362,Z1362⟩,⟨Z2251,(R Z6112 u74 74),Z2251,Z2251⟩,⟨Z3124,(R (R Z7166 u74 74) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z616 u108 108),Z4480,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5230 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6564 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z7583 u94 94) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4770 u84 84),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1838,Z5522,Z1838,Z1838⟩,⟨(R Z2697 u84 84),(R Z6827 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3589,Z7733,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z7743 u108 108),(R u1 Z8 1)⟩,⟨(R u22 (R u18 Z876 18) 22),(R Z4776 u84 84),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5543,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2707 49),(R (R Z6834 u94 94) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,⟨(R Z1154 u24 24),(R Z4934 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),Z5787,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z2994 106),Z6997,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z401 u104 104),Z4156,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1370,(R Z5061 u84 84),Z1370,Z1370⟩,⟨(R Z2266 u42 42),(R Z6136 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z7172 u74 74) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4506,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5238 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6588,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7618 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,(R Z7808 u108 108),(R u65 Z31 65)⟩,⟨Z961,Z4823,Z961,Z961⟩,⟨Z1905,Z5574,Z1905,Z1905⟩,⟨(R u63 Z2814 63),(R (R Z6876 u108 108) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3976,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1236,Z4973,Z1236,Z1236⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5825,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3018,Z7031,Z3018,Z3018⟩⟩,⟨⟨Z465,(R Z4230 u84 84),Z465,Z465⟩,⟨Z1402,Z5113,Z1402,Z1402⟩,⟨Z2340,Z6284,Z2340,Z2340⟩,⟨Z3197,(R Z7349 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z688,Z4612,Z688,Z688⟩,⟨(R u106 Z1752 106),(R Z5275 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6700,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3432,Z7648,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3763,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z990,Z4874,Z990,Z990⟩,⟨Z1930,Z5629,Z1930,Z1930⟩,⟨Z2860,Z6928,Z2860,Z2860⟩⟩,⟨⟨Z286,Z4040,Z286,Z286⟩,⟨Z1286,Z4996,Z1286,Z1286⟩,⟨(R u106 Z2179 106),(R Z5960 u74 74),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3073,(R (R Z7102 u74 74) u108 108),Z3073,Z3073⟩⟩,⟨⟨Z536,Z4364,Z536,Z536⟩,⟨(R u96 Z1439 96),Z5159,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2380 106),Z6420,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3237 63),(R Z7429 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4726,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1800,(R Z5302 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2633 113),(R Z6744 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R Z7691 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨Z1075,Z4912,Z1075,Z1075⟩,⟨(R (R Z1971 u104 104) u118 118),Z5758,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R Z6977 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4088,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u18 Z1308 18),Z5030,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2230,Z6056,Z2230,Z2230⟩,⟨Z3106,(R (R Z7127 u74 74) u94 94),Z3106,Z3106⟩⟩,⟨⟨Z581,Z4422,Z581,Z581⟩,⟨(R u22 Z1505 22),(R Z5212 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6512 u94 94),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3266 63),(R Z7479 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4751 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1827,Z5479,Z1827,Z1827⟩,⟨Z2673,Z6790,Z2673,Z2673⟩,⟨Z3553,(R (R Z7721 u94 94) u118 118),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7757 u118 118),(R u65 Z19 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4782 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5549,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2739 113),(R Z6838 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3875,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1159 88),Z4953,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2036 40),Z5793,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u106 Z3001 106),(R Z7007 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1377,(R Z5067 u84 84),Z1377,Z1377⟩,⟨Z2303,(R Z6156 u74 74),Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z7304,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4566,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5246 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2539 113),(R Z6612 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3357,Z7627,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7813 u118 118),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4839,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1917,Z5579,Z1917,Z1917⟩,⟨(R u63 Z2826 63),(R Z6889 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3990,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1248,Z4978,Z1248,Z1248⟩,⟨(R Z2107 u42 42),Z5835,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),(R Z7036 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4246 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1409,Z5128,Z1409,Z1409⟩,⟨Z2344,Z6304,Z2344,Z2344⟩,⟨Z3201,Z7359,Z3201,Z3201⟩⟩,⟨⟨Z694,Z4638,Z694,Z694⟩,⟨Z1761,(R Z5280 u84 84),Z1761,Z1761⟩,⟨(R (R Z2593 u82 82) u118 118),Z6715,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3449,Z7657,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1026 22),Z4881,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u40 Z1935 40),Z5664,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u88 Z2892 88),(R Z6935 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z295,Z4052,Z295,Z295⟩,⟨Z1291,Z5013,Z1291,Z1291⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z5985 u94 94),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3086,(R (R Z7107 u74 74) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z545 79),Z4374,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1469,Z5164,Z1469,Z1469⟩,⟨(R u106 Z2391 106),(R Z6444 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3248 127),(R Z7436 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4736,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1813,(R Z5310 u84 84),Z1813,Z1813⟩,⟨Z2645,Z6767,Z2645,Z2645⟩,⟨Z3496,(R (R Z7695 u94 94) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z161,Z3831,Z161,Z161⟩,⟨(R u22 Z1084 22),Z4918,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1975 u118 118),Z5763,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2955 113),(R Z6983 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4104,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5035,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2237 u108 108),Z6072,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3115,(R (R Z7135 u74 74) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z590,Z4450,Z590,Z590⟩,⟨(R u22 Z1509 22),(R Z5220 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2518 49),(R (R Z6528 u94 94) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7486 u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4758,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1831 40),Z5508,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2684,(R Z6816 u118 118),Z2684,Z2684⟩,⟨Z3572,(R (R Z7726 u94 94) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7765,(R u65 Z23 65)⟩,⟨Z926,Z4805,Z926,Z926⟩,⟨Z1886,Z5554,Z1886,Z1886⟩,⟨(R Z2750 u118 118),Z6845,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1171,Z4960,Z1171,Z1171⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5804,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u106 Z3005 106),Z7013,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4198 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1389 u95 95),(R Z5072 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2319 u47 47),Z6248,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3166 127),Z7324,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4580,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R Z5255 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R Z6656 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3394,(R Z7633 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3735,(R Z7834 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z973 18),Z4862,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1922,Z5608,Z1922,Z1922⟩,⟨(R u127 Z2841 127),(R (R Z6896 u74 74) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u22 Z250 22),Z4002,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1264,Z4983,Z1264,Z1264⟩,⟨(R u106 Z2113 106),Z5860,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3051 127),(R Z7070 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4318,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u96 Z1421 96),Z5148,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u48 Z2350 48),Z6328,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3224 u118 118),(R Z7389 u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4676,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1786,(R Z5286 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2607 49),(R Z6726 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,(R (R Z7680 u108 108) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,Z4897,Z1063,Z1063⟩,⟨(R u40 Z1939 40),Z5679,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2914 49),Z6942,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z299 u86 86),Z4066,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1298,Z5019,Z1298,Z1298⟩,⟨Z2191,Z6000,Z2191,Z2191⟩,⟨Z3092,(R (R Z7118 u74 74) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z556 79),Z4392,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,Z5178,Z1491,Z1491⟩,⟨(R Z2398 u112 112),Z6460,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3253 127),(R (R Z7442 u94 94) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4741,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,Z5422,Z1818,Z1818⟩,⟨Z2664,(R Z6774 u108 108),Z2664,Z2664⟩,⟨Z3515,(R (R Z7700 u94 94) u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z165,Z3849,Z165,Z165⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z4923 u84 84),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u40 Z1981 40),Z5774,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2965,(R Z6988 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,⟨Z1341,Z5048,Z1341,Z1341⟩,⟨(R u48 Z2247 48),(R Z6096 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3121 u108 108),(R (R Z7163 u74 74) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4468,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1519,(R Z5226 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z6548,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z7576 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4765,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u40 Z1835 40),Z5518,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2694,(R Z6824 u108 108),Z2694,Z2694⟩,⟨Z3578,(R (R Z7730 u94 94) u118 118),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7785 u118 118),(R u65 Z27 65)⟩,⟨(R Z940 u17 17),Z4817,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1896,Z5560,Z1896,Z1896⟩,⟨(R u22 Z2771 22),(R Z6858 u108 108),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),Z4967,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5810,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z3009,(R Z7027 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z450 65),(R Z4216 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5105,Z1394,Z1394⟩,⟨Z2329,Z6264,Z2329,Z2329⟩,⟨Z3188,Z7339,Z3188,Z3188⟩⟩,⟨⟨Z669,Z4590,Z669,Z669⟩,⟨(R Z1736 u42 42),(R Z5269 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2547 49),(R Z6676 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R Z7642 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3759,(R (R Z7846 u108 108) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨Z980,Z4867,Z980,Z980⟩,⟨(R u40 Z1926 40),Z5614,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2850 127),Z6919,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,Z4018,Z275,Z275⟩,⟨Z1280,Z4990,Z1280,Z1280⟩,⟨Z2135,Z5872,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R Z7096 u74 74) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4348,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1430,Z5154,Z1430,Z1430⟩,⟨(R u48 Z2362 48),Z6404,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7412 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4691,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1796,(R Z5291 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2622 113),(R Z6732 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3463,(R Z7685 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),(R Z4904 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1955,Z5705,Z1955,Z1955⟩,⟨(R u49 Z2926 49),(R Z6971 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4074,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1304,Z5024,Z1304,Z1304⟩,⟨(R Z2211 u47 47),Z6028,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3096,(R (R (R Z7123 u74 74) u94 94) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z569,Z4410,Z569,Z569⟩,⟨(R (R Z1495 u94 94) u95 95),Z5186,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6488 u118 118),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3258 127),(R Z7459 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4746,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1823 40),Z5465,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2668,Z6781,Z2668,Z2668⟩,⟨Z3539,(R Z7708 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z174,Z3860,Z174,Z174⟩,⟨Z1129,(R Z4928 u84 84),Z1129,Z1129⟩,⟨Z2015,Z5780,Z2015,Z2015⟩,⟨(R Z2989 u42 42),Z6992,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z385 88),Z4134,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1363,Z5055,Z1363,Z1363⟩,⟨Z2252,(R Z6120 u74 74),Z2252,Z2252⟩,⟨(R u63 Z3127 63),(R Z7167 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4490,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5232 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6568,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7584 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4771 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1847,Z5523,Z1847,Z1847⟩,⟨(R Z2698 u84 84),(R Z6829 u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3591,(R Z7736 u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7744,(R u1 Z9 1)⟩,⟨(R u22 (R u18 Z877 18) 22),(R Z4778 u84 84),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5545,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2712 49),(R Z6835 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z1155,(R Z4935 u84 84),Z1155,Z1155⟩,⟨Z2029,Z5788,Z2029,Z2029⟩,⟨Z2995,Z6998,Z2995,Z2995⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨Z1371,(R Z5063 u84 84),Z1371,Z1371⟩,⟨Z2295,(R Z6140 u74 74),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7296 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4510,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5241 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6596 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R Z7623 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R Z7809 u108 108),(R u65 Z32 65)⟩,⟨Z962,Z4824,Z962,Z962⟩,⟨Z1906,Z5575,Z1906,Z1906⟩,⟨(R u63 Z2815 63),Z6878,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3978,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1238,Z4974,Z1238,Z1238⟩,⟨(R u40 Z2053 40),Z5826,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u63 Z3023 63),(R Z7032 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z470,(R Z4232 u84 84),Z470,Z470⟩,⟨Z1403,Z5114,Z1403,Z1403⟩,⟨Z2341,(R Z6288 u118 118),Z2341,Z2341⟩,⟨Z3198,(R Z7350 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z689,Z4616,Z689,Z689⟩,⟨(R u106 Z1753 106),(R Z5276 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2569 113),(R Z6704 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,Z7649,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨(R Z995 u24 24),Z4877,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1931,Z5640,Z1931,Z1931⟩,⟨(R u40 Z2865 40),Z6929,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z288,Z4044,Z288,Z288⟩,⟨Z1287,Z4999,Z1287,Z1287⟩,⟨(R (R u106 Z2183 106) u108 108),Z5968,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3079,(R Z7104 u74 74),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z539 79),Z4366,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1444 u84 84),Z5160,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2381 106),Z6428,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3238 63),Z7431,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4732,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R Z5304 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6745 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R (R Z7692 u94 94) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z158,Z3828,Z158,Z158⟩,⟨(R u22 (R u18 Z1081 18) 22),Z4913,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R Z1972 u104 104),Z5759,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2947 113),Z6979,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4092,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1311,Z5031,Z1311,Z1311⟩,⟨Z2231,(R Z6060 u94 94),Z2231,Z2231⟩,⟨Z3108,(R Z7129 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z585,Z4432,Z585,Z585⟩,⟨Z1506,(R Z5213 u84 84),Z1506,Z1506⟩,⟨(R u49 Z2509 49),(R (R Z6516 u94 94) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7480 u108 108),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4753,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,Z5486,Z1828,Z1828⟩,⟨Z2678,(R Z6791 u118 118),Z2678,Z2678⟩,⟨Z3560,(R (R Z7723 u94 94) u108 108),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7760 u108 108),(R u65 Z20 65)⟩,⟨Z917,(R Z4783 u84 84),Z917,Z917⟩,⟨(R (R Z1870 u104 104) u108 108),Z5550,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2743 113),Z6839,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3876,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1161 88),Z4954,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5794,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3002,Z7010,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),Z4186,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R Z5068 u84 84),Z1381,Z1381⟩,⟨Z2304,(R (R Z6164 u74 74) u118 118),Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R Z7305 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4568,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5248 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6616,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z7628 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3722,(R Z7815 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z967 u84 84),Z4841,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1918,Z5584,Z1918,Z1918⟩,⟨(R u127 Z2834 127),(R (R Z6890 u74 74) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3994,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u17 17),Z4979,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2108 u42 42),Z5836,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),(R Z7055 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4250 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1410,Z5130,Z1410,Z1410⟩,⟨Z2345,(R Z6308 u94 94),Z2345,Z2345⟩,⟨Z3203,(R Z7368 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z695,Z4640,Z695,Z695⟩,⟨Z1765,(R Z5282 u84 84),Z1765,Z1765⟩,⟨Z2594,Z6716,Z2594,Z2594⟩,⟨Z3451,(R Z7662 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1027 22),Z4882,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u40 Z1936 40),Z5669,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u88 Z2903 88),Z6937,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4054 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u18 Z1293 18),Z5015,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5988 u94 94),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3087,(R Z7114 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),Z4384,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5167,Z1470,Z1470⟩,⟨(R u106 Z2392 106),Z6448,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3249 127),(R (R Z7439 u94 94) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4737,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,(R Z5311 u84 84),Z1814,Z1814⟩,⟨Z2647,(R Z6768 u94 94),Z2647,Z2647⟩,⟨Z3498,(R Z7696 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,Z3842,Z162,Z162⟩,⟨(R u22 Z1085 22),Z4919,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5765,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6984 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4112,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5044,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2238 u108 108),Z6080,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3118 u108 108),(R Z7148 u74 74),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z599,Z4458,Z599,Z599⟩,⟨Z1510,(R Z5222 u84 84),Z1510,Z1510⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6532 u94 94),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3291 127),(R Z7567 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4759,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1832,Z5511,Z1832,Z1832⟩,⟨Z2685,Z6817,Z2685,Z2685⟩,⟨Z3574,(R Z7727 u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7766 u118 118),(R u65 Z24 65)⟩,⟨Z934,Z4813,Z934,Z934⟩,⟨Z1892,Z5556,Z1892,Z1892⟩,⟨(R u22 Z2762 22),(R Z6846 u118 118),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1181 u95 95),Z4963,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u40 Z2042 40),Z5805,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3006,(R Z7014 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z446 65),(R Z4202 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1390 u95 95),Z5093,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2326,(R Z6252 u94 94),Z2326,Z2326⟩,⟨Z3175,(R Z7332 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z4582,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1733 u42 42),(R Z5256 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2544 49),Z6660,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R (R Z7638 u94 94) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7837,(R u1 Z42 1)⟩,⟨(R u18 Z974 18),Z4863,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1923,Z5609,Z1923,Z1923⟩,⟨(R u127 Z2846 127),(R Z6898 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4010,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1267,Z4985,Z1267,Z1267⟩,⟨(R u106 Z2115 106),Z5861,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3056 127),(R (R Z7071 u74 74) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨Z1423,Z5149,Z1423,Z1423⟩,⟨(R u48 Z2351 48),(R Z6332 u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7390 u108 108) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z719 u74 74),Z4684,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1787,(R Z5287 u84 84),Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6727,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7681 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,Z4901,Z1064,Z1064⟩,⟨(R u40 Z1940 40),Z5685,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2917 49),Z6943,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z300,Z4068,Z300,Z300⟩,⟨(R u18 Z1299 18),Z5020,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2193,Z6008,Z2193,Z2193⟩,⟨Z3093,(R (R Z7119 u74 74) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),Z4398,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z5181,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6464,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7443 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4742,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1819 40),Z5429,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2665,Z6775,Z2665,Z2665⟩,⟨Z3531,(R Z7702 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z166,Z3854,Z166,Z166⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4924 u84 84),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u40 Z1983 40),Z5776,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2978,(R Z6989 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u40 Z366 40),Z4120,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1343,Z5049,Z1343,Z1343⟩,⟨(R u48 Z2248 48),Z6100,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3122 u108 108),(R (R Z7164 u74 74) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4474,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u22 Z1520 22),(R Z5227 u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2528 113),(R Z6552 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7577,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z789 79),Z4766,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 Z1836 40),Z5519,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2695 u84 84),Z6825,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3579,(R Z7731 u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7787 u108 108),(R u65 Z28 65)⟩,⟨(R Z941 u17 17),Z4818,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1899,Z5563,Z1899,Z1899⟩,⟨(R u22 Z2773 22),Z6860,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3907 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4969,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u40 Z2046 40),Z5814,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u106 Z3010 106),(R Z7028 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4218 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,Z5106,Z1396,Z1396⟩,⟨Z2330,Z6272,Z2330,Z2330⟩,⟨Z3194,Z7340,Z3194,Z3194⟩⟩,⟨⟨Z671,Z4592,Z671,Z671⟩,⟨(R Z1737 u42 42),(R Z5271 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6684 u108 108) u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3418,Z7643,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R Z7847 u108 108),(R u65 Z62 65)⟩,⟨(R u18 Z984 18),Z4868,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u40 Z1927 40),Z5615,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2852 127),Z6920,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z277,Z4020,Z277,Z277⟩,⟨Z1282,Z4992,Z1282,Z1282⟩,⟨(R u106 Z2167 106),Z5890,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3063 127),(R Z7097 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4350,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u96 Z1432 96),Z5155,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u48 Z2363 48),(R Z6408 u94 94),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7423 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4692,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1797,(R Z5298 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2623 113),(R Z6735 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3464,(R Z7687 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),Z4906,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1957,Z5707,Z1957,Z1957⟩,⟨(R u49 Z2932 49),Z6972,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4082,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1305 18),Z5026,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2212 u47 47),Z6040,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3097,(R (R Z7124 u74 74) u94 94),Z3097,Z3097⟩⟩,⟨⟨Z574,Z4414,Z574,Z574⟩,⟨(R (R Z1496 u94 94) u95 95),Z5190,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u48 Z2466 48),Z6492,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u127 Z3260 127),(R Z7463 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4748,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1824 40),Z5467,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2670,(R Z6782 u94 94),Z2670,Z2670⟩,⟨Z3540,(R (R Z7710 u94 94) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z176,Z3861,Z176,Z176⟩,⟨(R Z1150 u24 24),(R Z4929 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2024 u104 104),Z5781,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2990 u42 42),Z6993,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u88 Z391 88),Z4138,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1364,Z5056,Z1364,Z1364⟩,⟨(R u48 Z2259 48),(R Z6124 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3128 63),(R (R Z7168 u74 74) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5233 u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2532 113),Z6572,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z7585 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4772 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,Z5529,Z1848,Z1848⟩,⟨(R Z2699 u84 84),(R Z6830 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3593,Z7738,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36445 ok36445)
