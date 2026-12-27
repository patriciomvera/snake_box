import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s21755 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043483056850111528976) (lf 90117) (lf 90117)) (node (lf 2751782921) (lf 1116991671687970868) (lf 2751782921) (lf 2751782921)) (node (lf 2007257) (lf 6936777487219280986120) (lf 2007257) (lf 2007257)) (lf 2105567)) (node (node (lf 3154255887) (lf 8043591147639215128600) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 1044957718224109576) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990819) (lf 101162317971468) (lf 1990819) (lf 1990819)) (lf 3359007)) (node (node (lf 7896026202252887867526) (lf 8043600157037493141532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 122610043371558) (lf 35737953542169) (lf 35737953542169)) (node (lf 62129856946281) (lf 6936777503711955402790) (lf 62129856946281) (lf 62129856946281)) (lf 3473751)) (node (node (lf 221207) (lf 1008923970718318632) (lf 221207) (lf 221207)) (node (lf 103916332548252) (lf 12818677834) (lf 103916332548252) (lf 103916332548252)) (node (lf 13872528070710125199416) (lf 891813888537444408) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 89620667007004))) (node (node (node (lf 172037) (lf 1116971880478507024) (lf 172037) (lf 172037)) (node (lf 837765199679471754) (lf 1135007169977516086) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709622509721) (lf 846751502910849032) (lf 123709622509721) (lf 123709622509721)) (lf 8658067553)) (node (node (lf 1187983) (lf 1134990677303099416) (lf 1187983) (lf 1187983)) (node (lf 7852236853) (lf 12818399244) (lf 7852236853) (lf 7852236853)) (node (lf 15638257863) (lf 127550328897548) (lf 15638257863) (lf 15638257863)) (lf 3309867)) (node (node (lf 119307280490633) (lf 9298122869240100470812) (lf 119307280490633) (lf 119307280490633)) (node (lf 1116994424628740248) (lf 122606955888682) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7986896979) (lf 945847188461338662) (lf 7986896979) (lf 7986896979)) (lf 3162467)) (node (node (lf 1826967) (lf 837768490630152236) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601568) (lf 127558315868264) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9445854497302812360888) (lf 9003056044246666379320) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 95668450738220))) (node (node (node (lf 1122313) (lf 9150593946049359642640) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 1117024657037197376) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718605853) (lf 9003056017858387312648) (lf 68725718605853) (lf 68725718605853)) (lf 3195139)) (node (node (lf 14161436819) (lf 9298275989428408090648) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 134148203995148) (lf 1499191) (lf 1499191)) (node (lf 136355549880550) (lf 972875385979420692) (lf 136355549880550) (lf 136355549880550)) (lf 3391803)) (node (node (lf 10537361555) (lf 136347495268392) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 122607895134264) (lf 138001260109979) (lf 138001260109979)) (node (lf 13724936103172250566708) (lf 118758665191466) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3228021)) (node (node (lf 10805780625) (lf 117653516058668) (lf 10805780625) (lf 10805780625)) (node (lf 180326886850568) (lf 134155384815724) (lf 180326886850568) (lf 180326886850568)) (node (lf 16846315707) (lf 1098981670956793916) (lf 16846315707) (lf 16846315707)) (lf 1135002774548742190))) (node (node (node (lf 5033271307) (lf 963853888912687128) (lf 5033271307) (lf 5033271307)) (node (lf 16107552912) (lf 122606687084582) (lf 16107552912) (lf 16107552912)) (node (lf 12987084341976450695200) (lf 828755793682972684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375377)) (node (node (lf 12147990677) (lf 927827290380140572) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925158) (lf 1044940126843371540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13429788193594314407980) (lf 9002857866071852417044) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539273)) (node (node (lf 51131384569877) (lf 1135007169977434152) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 122610043633734) (lf 68723570860077) (lf 68723570860077)) (node (lf 16712130775) (lf 1098976173398507570) (lf 16712130775) (lf 16712130775)) (lf 3359103)) (node (node (lf 30239724216359) (lf 1080987063388209196) (lf 30239724216359) (lf 30239724216359)) (node (lf 16175079569) (lf 972858892499451912) (lf 16175079569) (lf 16175079569)) (node (lf 1153060609606975676) (lf 127550597431370) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1008919577168183374)))) (node (node (node (node (lf 155659) (lf 810727101253877776) (lf 155659) (lf 155659)) (node (lf 3825541129) (lf 8265105214304626065460) (lf 3825541129) (lf 3825541129)) (node (lf 134154915823764) (lf 9002812823478508863496) (lf 134154915823764) (lf 134154915823764)) (lf 2056415)) (node (node (lf 9731956875) (lf 9297969744653746339864) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 1098953083654496264) (lf 1482805) (lf 1482805)) (node (lf 860261) (lf 1044938474622779404) (lf 860261) (lf 860261)) (lf 3195173)) (node (node (lf 10330428900450345598996) (lf 927827290380304412) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279119897) (lf 1044957720237375526) (lf 66524279119897) (lf 66524279119897)) (node (lf 1657386792662171752) (lf 828753595867791398) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178845)) (node (node (lf 86441664369572614215221262) (lf 1080983764853276712) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551150149788) (lf 134148203995210) (lf 138551150149788) (lf 138551150149788)) (node (lf 136905775456441) (lf 1098979471933390904) (lf 136905775456441) (lf 136905775456441)) (lf 1008895937198424092))) (node (node (node (lf 2617434119) (lf 819734301314039824) (lf 2617434119) (lf 2617434119)) (node (lf 8633913991695749628042) (lf 1116994970222854202) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711884953) (lf 972886380290555912) (lf 16711884953) (lf 16711884953)) (lf 8658034753)) (node (node (lf 1204243) (lf 8043744270026546003992) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 115455096930316) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577781959) (lf 134148204101644) (lf 16577781959) (lf 16577781959)) (lf 3359023)) (node (node (lf 119309428072601) (lf 9298167905236374257692) (lf 119309428072601) (lf 119309428072601)) (node (lf 94902964506261946789871642) (lf 105015306436658) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16846332147) (lf 1044926379995136038) (lf 16846332147) (lf 16846332147)) (lf 3178861)) (node (node (lf 2214830097) (lf 1008905279020367916) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 127558314950748) (lf 680003) (lf 680003)) (node (lf 9445854496202495295672) (lf 9002902924058358759484) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 10939269164))) (node (node (node (lf 1677860873) (lf 6641530511643681980440) (lf 1677860873) (lf 1677860873)) (node (lf 11142328850567594819598) (lf 9298167932724164952142) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1567320846287716380) (lf 846758097832804364) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3285391)) (node (node (lf 83417800140907063963435012) (lf 85766202261532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855654) (lf 1004396185324437524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16644964585) (lf 828743700263141396) (lf 16644964585) (lf 16644964585)) (lf 3350935)) (node (node (lf 12550627475) (lf 963869282075574312) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 101161244287032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980582645) (lf 1098971775352274986) (lf 16980582645) (lf 16980582645)) (lf 3252619)) (node (node (lf 1368227) (lf 136347495432236) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 801715503818178568) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9298289549712696230074) (lf 972892981521170502) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1008906383028650038))) (node (node (node (lf 93468824289419) (lf 1134990677302902808) (lf 93468824289419) (lf 93468824289419)) (node (lf 32439284424723) (lf 860268901815189512) (lf 32439284424723) (lf 32439284424723)) (node (lf 1153045214564909216) (lf 93464662720524) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522833)) (node (node (lf 5838675991) (lf 1080949679992438812) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 1099000914557960212) (lf 1515577) (lf 1515577)) (node (lf 7584211023) (lf 118757188665364) (lf 7584211023) (lf 7584211023)) (lf 3293515)) (node (node (lf 103914386186389) (lf 1116994970222805032) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 1044957722384859206) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781975) (lf 1098997068280528946) (lf 16577781975) (lf 16577781975)) (lf 3506559)) (node (node (lf 10847144907794660253702) (lf 1135039055815114796) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12470404365078690807826) (lf 9002677715489687502856) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140754468896956) (lf 1098993765584830546) (lf 140754468896956) (lf 140754468896956)) (lf 5756068777307456864272)))) (node (node (node (node (lf 1335431) (lf 1116971880478474256) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 9150666023434607001652) (lf 1400875) (lf 1400875)) (node (lf 8191327264458147414166) (lf 972878683709046792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023615)) (node (node (lf 11745222791) (lf 8855256894083166552088) (lf 11745222791) (lf 11745222791)) (node (lf 3557187605) (lf 105014500835340) (lf 3557187605) (lf 3557187605)) (node (lf 1892455) (lf 1044943972181000204) (lf 1892455) (lf 1892455)) (lf 3326245)) (node (node (lf 84122774184073) (lf 1116978477548437532) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279021593) (lf 1098983323579875366) (lf 66524279021593) (lf 66524279021593)) (node (lf 16175194345) (lf 8560118003799113007142) (lf 16175194345) (lf 16175194345)) (lf 3318163)) (node (node (lf 1564833) (lf 1135030259721961512) (lf 1564833) (lf 1564833)) (node (lf 516143) (lf 122609640112210) (lf 516143) (lf 516143)) (node (lf 136905641238745) (lf 118759604584504) (lf 136905641238745) (lf 136905641238745)) (lf 98966985670696))) (node (node (node (lf 11208302727) (lf 9297996761853464100880) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898317) (lf 1008919572671742016) (lf 33538124898317) (lf 33538124898317)) (node (lf 104576584825608357357961242) (lf 945830695786921992) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050873)) (node (node (lf 5570207763) (lf 9298122867041077215256) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 12818546700) (lf 103916265447573) (lf 103916265447573)) (node (lf 1908841) (lf 9002758786880050085908) (lf 1908841) (lf 1908841)) (lf 3309875)) (node (node (lf 7969822190145161576596) (lf 100059182366760) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399648939) (lf 105015306584114) (lf 103916399648939) (lf 103916399648939)) (node (lf 16846315699) (lf 1098969576329019430) (lf 16846315699) (lf 16846315699)) (lf 3285391)) (node (node (lf 4362346521) (lf 100059853537324) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 134148203995228) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255332411) (lf 972892980850081852) (lf 8255332411) (lf 8255332411)) (lf 123156241842220))) (node (node (node (lf 84122371432583) (lf 8043483061248158040088) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419407) (lf 9150593984532266614870) (lf 11745419407) (lf 11745419407)) (node (lf 778327) (lf 1098959680723648524) (lf 778327) (lf 778327)) (lf 3350935)) (node (node (lf 10182836931262867980292) (lf 1008892084880736284) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 1004411578487455764) (lf 101717107957911) (lf 101717107957911)) (node (lf 7449960523) (lf 828743702544842772) (lf 7449960523) (lf 7449960523)) (lf 3473729)) (node (node (lf 14698373275) (lf 1135006070465789992) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026805) (lf 1004418178241675324) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135043461982863540) (lf 828760195219259442) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3473785)) (node (node (lf 3020234757) (lf 1080977167783411756) (lf 3020234757) (lf 3020234757)) (node (lf 1843407) (lf 118756382703624) (lf 1843407) (lf 1843407)) (node (lf 68727329235005) (lf 1098997069622706246) (lf 68727329235005) (lf 68727329235005)) (lf 1116994973108994106))) (node (node (node (lf 80999653353768227677749252) (lf 981868287690637336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11289920815357093109778) (lf 1004411577682149384) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 876647) (lf 118759201587212) (lf 876647) (lf 876647)) (lf 3293461)) (node (node (lf 10268893319) (lf 6862999529118679597084) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136309) (lf 1004403883113906214) (lf 66524279136309) (lf 66524279136309)) (node (lf 16175194347) (lf 81371108966420) (lf 16175194347) (lf 16175194347)) (lf 3490127)) (node (node (lf 846764701413228692) (lf 123151745286184) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 33538661785629) (lf 115455096930378) (lf 33538661785629) (lf 33538661785629)) (node (lf 2039929) (lf 1098976173398786098) (lf 2039929) (lf 2039929)) (lf 837759150552727568)) (node (node (lf 127005875364007) (lf 819754092523339828) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309215443) (lf 747672311108517896) (lf 16309215443) (lf 16309215443)) (node (lf 1007735) (lf 127557845221480) (lf 1007735) (lf 1007735)) (lf 684626312492679184)))) (node (node (node (node (lf 1409359877) (lf 79169132527632) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783114616842) (lf 981884780365217846) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 15101272279) (lf 9002839845076273135624) (lf 15101272279) (lf 15101272279)) (lf 9445859000902036996286)) (node (node (lf 1224996691971784716) (lf 981868287690801176) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825639445) (lf 122607492284428) (lf 3825639445) (lf 3825639445)) (node (lf 7047274535) (lf 14496268300) (lf 7047274535) (lf 7047274535)) (lf 3375401)) (node (node (lf 119309428007063) (lf 9298086840443081441308) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614297241) (lf 122606955610154) (lf 136901614297241) (lf 136901614297241)) (node (lf 2105585) (lf 972886382303821862) (lf 2105585) (lf 2105585)) (lf 3473761)) (node (node (lf 1564827) (lf 837765192095219756) (lf 1564827) (lf 1564827)) (node (lf 70922862567481) (lf 115455969452114) (lf 70922862567481) (lf 70922862567481)) (node (lf 141303956185273) (lf 1044936275599786040) (lf 141303956185273) (lf 141303956185273)) (lf 119857706909736))) (node (node (node (lf 11208417415) (lf 1134986279256588304) (lf 11208417415) (lf 11208417415)) (node (lf 7315234829) (lf 1135026961187029056) (lf 7315234829) (lf 7315234829)) (node (lf 1126021967331868826) (lf 1098997065461956616) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17249018081)) (node (node (lf 12013707411) (lf 8855446045267516456984) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675520925874) (lf 127558314950668) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7584161833) (lf 9002776801278559600660) (lf 7584161833) (lf 7584161833)) (lf 3424567)) (node (node (lf 3959660571) (lf 117653515894824) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 105015306715186) (lf 138001394393259) (lf 138001394393259)) (node (lf 13724936103172250681444) (lf 846770195682263082) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3482023)) (node (node (lf 6510092321) (lf 102258876825644) (lf 6510092321) (lf 6510092321)) (node (lf 126458200121478) (lf 1099005865245966440) (lf 126458200121478) (lf 126458200121478)) (node (lf 16980599019) (lf 118759873151036) (lf 16980599019) (lf 16980599019)) (lf 810743601377476654))) (node (node (node (lf 10201669766) (lf 810731499300388888) (lf 10201669766) (lf 10201669766)) (node (lf 16174669969) (lf 9298276025712291807322) (lf 16174669969) (lf 16174669969)) (node (lf 1827031) (lf 118758396182540) (lf 1827031) (lf 1827031)) (lf 3244301)) (node (node (lf 10537312403) (lf 810733698323677212) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 1004418175557320724) (lf 100617327796375) (lf 100617327796375)) (node (lf 137454927306922) (lf 972880883537641492) (lf 137454927306922) (lf 137454927306922)) (lf 3375433)) (node (node (lf 18143888187405) (lf 963870381587218472) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 1099000917242314812) (lf 33539064504365) (lf 33539064504365)) (node (lf 7986798647) (lf 9002857882564526833714) (lf 7986798647) (lf 7986798647)) (lf 3219847)) (node (node (lf 1315106069726691332) (lf 1080981565829988396) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 16174932113) (lf 1098953083653816328) (lf 16174932113) (lf 16174932113)) (node (lf 114852675792889672121417788) (lf 127557845188682) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 123151745310784))) (node (node (node (lf 9887652997285959254020) (lf 1134990677302935576) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133603213615283) (lf 122610043125768) (lf 133603213615283) (lf 133603213615283)) (node (lf 1925351) (lf 945857082320945164) (lf 1925351) (lf 1925351)) (lf 3473689)) (node (node (lf 14429642899) (lf 8264952078723155656732) (lf 14429642899) (lf 14429642899)) (node (lf 31339772715033) (lf 105014501130278) (lf 31339772715033) (lf 31339772715033)) (node (lf 16040943791) (lf 1098959680724369428) (lf 16040943791) (lf 16040943791)) (lf 3293523)) (node (node (lf 270363) (lf 1008919572671741992) (lf 270363) (lf 270363)) (node (lf 103916399665309) (lf 6376095818) (lf 103916399665309) (lf 103916399665309)) (node (lf 113643749955258445950943288) (lf 846777892263657528) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 819744752580083736)) (node (node (lf 1035923583015338118) (lf 927840484519837748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1777875) (lf 6789167505832317108232) (lf 1777875) (lf 1777875)) (node (lf 115457138689183988937637950) (lf 134148204101724) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 702640709391581200))))) (node (node (node (node (node (lf 155653) (lf 8264843985735028801552) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 1135006070465888308) (lf 7046766631) (lf 7046766631)) (node (lf 1777813) (lf 972875385174114312) (lf 1777813) (lf 1777813)) (lf 2105535)) (node (node (lf 5301739535) (lf 8264952076524132401176) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 105012488142856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133056612319394) (lf 1098979471933243404) (lf 133056612319394) (lf 133056612319394)) (lf 3440927)) (node (node (lf 1253401) (lf 9150404801462079504412) (lf 1253401) (lf 1253401)) (node (lf 66524816023605) (lf 105014501277734) (lf 66524816023605) (lf 66524816023605)) (node (lf 70926084186217) (lf 801732000385220646) (lf 70926084186217) (lf 70926084186217)) (lf 3490135)) (node (node (lf 221199) (lf 1080981565829988392) (lf 221199) (lf 221199)) (node (lf 138551150198964) (lf 7248535626) (lf 138551150198964) (lf 138551150198964)) (node (lf 136905775554793) (lf 118759604437048) (lf 136905775554793) (lf 136905775554793)) (lf 837759151358033948))) (node (node (node (lf 2617319431) (lf 1134986279256424464) (lf 2617319431) (lf 2617319431)) (node (lf 1053944579064422562) (lf 9150593966940080570422) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 136903762043033) (lf 8560136001704948105224) (lf 136903762043033) (lf 136903762043033)) (lf 8658067521)) (node (node (lf 10805715081) (lf 7896134288639582126104) (lf 10805715081) (lf 10805715081)) (node (lf 7852171285) (lf 6375948300) (lf 7852171285) (lf 7852171285)) (node (lf 15638257831) (lf 7248510988) (lf 15638257831) (lf 15638257831)) (lf 3326251)) (node (node (lf 119309428007061) (lf 8855419025868775440412) (lf 119309428007061) (lf 119309428007061)) (node (lf 136351858475160) (lf 1099000916034355242) (lf 136351858475160) (lf 136351858475160)) (node (lf 8255332435) (lf 118758396624934) (lf 8255332435) (lf 8255332435)) (lf 3309923)) (node (node (lf 1826959) (lf 98960341893164) (lf 1826959) (lf 1826959)) (node (lf 11806492703664705568800) (lf 14967046252) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9445854497302812229816) (lf 1098979471933669432) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 98966985670700))) (node (node (node (lf 1140924423) (lf 9298167898639304491024) (lf 1140924423) (lf 1140924423)) (node (lf 61026049810471) (lf 1135043453861691456) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725987057693) (lf 1098953083654602760) (lf 68725987057693) (lf 68725987057693)) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 85764860084252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 134155384815628) (lf 31339772796967) (lf 31339772796967)) (node (lf 136355549880550) (lf 8560090972305744085012) (lf 136355549880550) (lf 136355549880550)) (lf 3440955)) (node (node (lf 10537361547) (lf 138546786959400) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 1004418177973239864) (lf 138001260044443) (lf 138001260044443)) (node (lf 16712114419) (lf 93465736871978) (lf 16712114419) (lf 16712114419)) (lf 3277173)) (node (node (lf 15100813465) (lf 119852807749676) (lf 15100813465) (lf 15100813465)) (node (lf 22012559368) (lf 666607512983797768) (lf 22012559368) (lf 22012559368)) (node (lf 16846250203) (lf 1044938474891575356) (lf 16846250203) (lf 16846250203)) (lf 819754099167117364))) (node (node (node (lf 5033517067) (lf 1008889885857480728) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 122608834625599) (lf 16107552912) (lf 16107552912)) (node (lf 12987084341976450695200) (lf 846770192460890124) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440913)) (node (node (lf 810733705035423890) (lf 963856087935975452) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653869361651925142) (lf 1044957719029415956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13429788191944845590572) (lf 891794097328144404) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162443)) (node (node (lf 51131384569869) (lf 102258876825640) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 108864469696582) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712130743) (lf 118759201931314) (lf 16712130743) (lf 16712130743)) (lf 3383707)) (node (node (lf 30239321546759) (lf 1117015860944044076) (lf 30239321546759) (lf 30239321546759)) (node (lf 131956429406352) (lf 666607517815701512) (lf 131956429406352) (lf 131956429406352)) (node (lf 1153060609606975676) (lf 134148204101706) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1135024762163740739)))) (node (node (node (node (lf 9518817189505810874372) (lf 819734300642836496) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7046897705) (lf 8265123228703135580212) (lf 7046897705) (lf 7046897705)) (node (lf 1761367) (lf 6936804508817045258248) (lf 1761367) (lf 1761367)) (lf 2056383)) (node (node (lf 9731956871) (lf 819738699360550936) (lf 9731956871) (lf 9731956871)) (node (lf 3825639475) (lf 1099000913752653832) (lf 3825639475) (lf 3825639475)) (node (lf 7852630117) (lf 103361341259788) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 10330428896601853558792) (lf 963856087936139292) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 91266713378854) (lf 35737953443865) (lf 35737953443865)) (node (lf 1657395039200723052) (lf 7748461264554416341030) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244381)) (node (node (lf 1319067) (lf 1117012562409111592) (lf 1319067) (lf 1319067)) (node (lf 532543) (lf 134155384815690) (lf 532543) (lf 532543)) (node (lf 136905775325369) (lf 945857082992246840) (lf 136905775325369) (lf 136905775325369)) (lf 1134996726765027356))) (node (node (node (lf 4765048839) (lf 8264961079325340647440) (lf 4765048839) (lf 4765048839)) (node (lf 4094009387) (lf 1135009369000771642) (lf 4094009387) (lf 4094009387)) (node (lf 136904298930329) (lf 118756383211528) (lf 136904298930329) (lf 136904298930329)) (lf 8657969249)) (node (node (lf 1543675923) (lf 8265105198911463276568) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 122609640030220) (lf 103915996995733) (lf 103915996995733)) (node (lf 16577781927) (lf 6789149498030877360148) (lf 16577781927) (lf 16577781927)) (lf 3506479)) (node (node (lf 119309428007049) (lf 9298239962830412316700) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558541550665754) (lf 122607492481074) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443662547) (lf 91266713616422) (lf 16443662547) (lf 16443662547)) (lf 3244397)) (node (node (lf 4362346525) (lf 1080962874132037676) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 12818677852) (lf 1630279) (lf 1630279)) (node (lf 2056315) (lf 118759872872508) (lf 2056315) (lf 2056315)) (lf 113260637044780))) (node (node (node (lf 2751602697) (lf 6715317487938654404632) (lf 2751602697) (lf 2751602697)) (node (lf 11745452199) (lf 8265123247394833252438) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 118757188075532) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 10182728842672787832836) (lf 927827290380107804) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 1004400583371014164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925227) (lf 7748461254658811691028) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 14698111123) (lf 1008905279020367912) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 1044957721445335096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139104933028021) (lf 6936804531906789441586) (lf 139104933028021) (lf 139104933028021)) (lf 3375481)) (node (node (lf 1400995) (lf 138546787123244) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 828737101985054728) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2072701) (lf 118760544108614) (lf 2072701) (lf 2072701)) (lf 102265520652346))) (node (node (node (lf 24740152582155) (lf 810731499300421656) (lf 24740152582155) (lf 24740152582155)) (node (lf 63225878470707) (lf 860278797419986952) (lf 63225878470707) (lf 63225878470707)) (node (lf 843877) (lf 1044928579017981964) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 3691175955) (lf 1116978477548273692) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558581) (lf 860285396503117862) (lf 35737953558581) (lf 35737953558581)) (node (lf 7449960527) (lf 1044953870738718740) (lf 7449960527) (lf 7449960527)) (lf 3342667)) (node (node (lf 103914654638229) (lf 113254932676648) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221912093) (lf 108864469827654) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781943) (lf 1098976173398655026) (lf 16577781943) (lf 16577781943)) (lf 3539327)) (node (node (lf 10847144912192706764806) (lf 1135043453861691436) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12470512451469747699730) (lf 6789149491433807593480) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1056887) (lf 127557845188700) (lf 1056887) (lf 1056887)) (lf 684626310882066448)))) (node (node (node (node (lf 1204363) (lf 1134986279256391696) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 837769590544482358) (lf 32438747504683) (lf 32438747504683)) (node (lf 9076798002144061571222) (lf 828737104401334280) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1958111)) (node (node (lf 13892968591) (lf 9150404799263056248856) (lf 13892968591) (lf 13892968591)) (node (lf 7852171315) (lf 122606686879756) (lf 7852171315) (lf 7852171315)) (node (lf 7449944167) (lf 108858899480588) (lf 7449944167) (lf 7449944167)) (lf 3162407)) (node (node (lf 101715094462613) (lf 1134992876326354972) (lf 101715094462613) (lf 101715094462613)) (node (lf 94298575369917379513745432) (lf 1098969576328912934) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1974511) (lf 828753598149492774) (lf 1974511) (lf 1974511)) (lf 3375457)) (node (node (lf 1826977) (lf 1117024657037197352) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 1044950575089516626) (lf 1564859) (lf 1564859)) (node (lf 136905641238713) (lf 1044953873154637880) (lf 136905641238713) (lf 136905641238713)) (lf 100066497314856))) (node (node (node (lf 13355786375) (lf 981863889644290064) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 1117005965339246656) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825607806998102042) (lf 118756383358984) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249050865)) (node (node (lf 5570453523) (lf 8265123213309972791320) (lf 5570453523) (lf 5570453523)) (node (lf 134702859493557) (lf 6376095756) (lf 134702859493557) (lf 134702859493557)) (node (lf 8121032807) (lf 6567806583544469602324) (lf 8121032807) (lf 8121032807)) (lf 3326259)) (node (node (lf 7969822186296669536392) (lf 102258474057768) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916399648923) (lf 122607492628530) (lf 103916399648923) (lf 103916399648923)) (node (lf 16309182643) (lf 9002812842170206535722) (lf 16309182643) (lf 16309182643)) (lf 3375473)) (node (node (lf 6509830169) (lf 1008906378532012076) (lf 6509830169) (lf 6509830169)) (node (lf 126458200178887) (lf 134155384815708) (lf 126458200178887) (lf 126458200178887)) (node (lf 8255266875) (lf 8560235109484052758588) (lf 8255266875) (lf 8255266875)) (lf 131952334995500))) (node (node (node (lf 83572548509830) (lf 8264843990133075312664) (lf 83572548509830) (lf 83572548509830)) (node (lf 16040452263) (lf 9298167937122211463254) (lf 16040452263) (lf 16040452263)) (node (lf 778319) (lf 765703198936973324) (lf 778319) (lf 778319)) (lf 3178761)) (node (node (lf 10182836931263069331460) (lf 1080949679992406044) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135802102669491) (lf 105013293170708) (lf 135802102669491) (lf 135802102669491)) (node (lf 7181262891) (lf 9002839851673342902292) (lf 7181262891) (lf 7181262891)) (lf 3506497)) (node (node (lf 8043618171440365453450) (lf 837769590141796392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 122610043551804) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023543) (lf 9002839868166017318962) (lf 2023543) (lf 2023543)) (lf 3506553)) (node (node (lf 6778363945) (lf 1117005965339246636) (lf 6778363945) (lf 6778363945)) (node (lf 1974479) (lf 74772964802568) (lf 1974479) (lf 1974479)) (node (lf 68726792364093) (lf 108858899660870) (lf 68726792364093) (lf 68726792364093)) (lf 1135009371618508858))) (node (node (node (lf 9887580933094851559428) (lf 1008889885857513496) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619602099) (lf 105012487864328) (lf 102816619602099) (lf 102816619602099)) (node (lf 942183) (lf 1044932977064558604) (lf 942183) (lf 942183)) (lf 3326229)) (node (node (lf 12282175639) (lf 810733699129049116) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 860290894061338662) (lf 35737953558569) (lf 35737953558569)) (node (lf 16175194343) (lf 1098959680724238356) (lf 16175194343) (lf 16175194343)) (lf 3162451)) (node (node (lf 103364831715482) (lf 131948912050216) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723570810925) (lf 122609640030282) (lf 68723570810925) (lf 68723570810925)) (node (lf 70926621122665) (lf 972880885953560632) (lf 70926621122665) (lf 70926621122665)) (lf 89619861864464)) (node (node (lf 127005875298439) (lf 9150404814656219037748) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430134419) (lf 8560036922513145774088) (lf 14430134419) (lf 14430134419)) (node (lf 1007727) (lf 1099005866923688040) (lf 1007727) (lf 1007727)) (lf 7895891089861657165840)))) (node (node (node (node (lf 73733) (lf 981863889644126224) (lf 73733) (lf 73733)) (node (lf 10994736881380184383498) (lf 1008906378532094006) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16711885015) (lf 846751501702889480) (lf 16711885015) (lf 16711885015)) (lf 2105473)) (node (node (lf 1224996691971784712) (lf 1008889885857677336) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7852204085) (lf 122607894986764) (lf 7852204085) (lf 7852204085)) (node (lf 6912794663) (lf 127557845188620) (lf 6912794663) (lf 6912794663)) (lf 3424553)) (node (node (lf 88520954912905) (lf 8043744272225569259548) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614280857) (lf 1004418177033715754) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990771) (lf 118758396477478) (lf 1990771) (lf 1990771)) (lf 3490145)) (node (node (lf 1826971) (lf 95661806960684) (lf 1826971) (lf 1826971)) (node (lf 11806208975238779568160) (lf 122609640243282) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141303956054201) (lf 101162318266424) (lf 141303956054201) (lf 141303956054201)) (lf 123156241842216))) (node (node (node (lf 13355901063) (lf 8265105194513416765456) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 1080987063388209216) (lf 59927477723149) (lf 59927477723149)) (node (lf 137453853434010) (lf 1044909887320719368) (lf 137453853434010) (lf 137453853434010)) (lf 17248952545)) (node (node (lf 14161191059) (lf 9150593950447406153752) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 12818677772) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8121032745) (lf 6789203541226405904404) (lf 8121032745) (lf 8121032745)) (lf 3506487)) (node (node (lf 6107144219) (lf 119852807585832) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 122607492759602) (lf 138001394393243) (lf 138001394393243)) (node (lf 13724936103172250681396) (lf 972886382572257322) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3506545)) (node (node (lf 10805813401) (lf 927843783054671916) (lf 10805813401) (lf 10805813401)) (node (lf 1035945575865442438) (lf 1099005860212703327) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16980599003) (lf 1098997068951617596) (lf 16980599003) (lf 16980599003)) (lf 837765199141748782))) (node (node (node (lf 10201727113) (lf 819738698689347608) (lf 10201727113) (lf 10201727113)) (node (lf 1425552) (lf 9150666047623862812768) (lf 1425552) (lf 1425552)) (node (lf 1827023) (lf 1044926379994693644) (lf 1827023) (lf 1827023)) (lf 3260685)) (node (node (lf 99516339658901) (lf 819740897712635932) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418983) (lf 122610043224084) (lf 135801968418983) (lf 135801968418983)) (node (lf 68727060930605) (lf 846758099980615700) (lf 68727060930605) (lf 68727060930605)) (lf 3424585)) (node (node (lf 51129505521685) (lf 1008906378532012072) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064504349) (lf 108864469549126) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986667575) (lf 972886383109128242) (lf 7986667575) (lf 7986667575)) (lf 3375485)) (node (node (lf 1315106070263562244) (lf 1008926169741606956) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1974497) (lf 6567707497755597504520) (lf 1974497) (lf 1974497)) (node (lf 139105067245757) (lf 14496399434) (lf 139105067245757) (lf 139105067245757)) (lf 131952334995520))) (node (node (node (lf 9887652997286160605188) (lf 6715425574329711493144) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102816619585683) (lf 105012488011784) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990887) (lf 118759604289548) (lf 1990887) (lf 1990887)) (lf 3490073)) (node (node (lf 12282159239) (lf 9150395794262824747036) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 122606687174694) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911023) (lf 6936741474914936373286) (lf 16040911023) (lf 16040911023)) (lf 3342675)) (node (node (lf 270359) (lf 1117005965339246632) (lf 270359) (lf 270359)) (node (lf 139100906021045) (lf 14966030410) (lf 139100906021045) (lf 139100906021045)) (node (lf 13872528070710259515448) (lf 9002857885863061717048) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1008895936929988632)) (node (node (lf 1035927981061849222) (lf 981883680853590068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2007251) (lf 765686708410073096) (lf 2007251) (lf 2007251)) (node (lf 2105595) (lf 1099005860212736104) (lf 2105595) (lf 2105595)) (lf 702640709660016656))))) (node (node (node (node (node (lf 548869) (lf 9297861653864642740240) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 9150512901047276126260) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443449493) (lf 8560090965708674318344) (lf 16443449493) (lf 16443449493)) (lf 2056439)) (node (node (lf 3154239495) (lf 8855247886883911794712) (lf 3154239495) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 122604674187272) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7315726437) (lf 118759872757772) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 31337759285257) (lf 837755296893321244) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 122606687322150) (lf 31339638497305) (lf 31339638497305)) (node (lf 13577380161132323242088) (lf 9002812839971183280166) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3391835)) (node (node (lf 188431) (lf 1117010363385823272) (lf 188431) (lf 188431)) (node (lf 1135011022429913244) (lf 14966161482) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 136905775554745) (lf 101161244377144) (lf 136905775554745) (lf 136905775554745)) (lf 89620667170844))) (node (node (node (lf 4764803079) (lf 810727102059282448) (lf 4764803079) (lf 4764803079)) (node (lf 1053937981793255562) (lf 927843783054721082) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16711950553) (lf 846751503984590856) (lf 16711950553) (lf 16711950553)) (lf 8658034801)) (node (node (lf 1187977) (lf 8265069170114444247064) (lf 1187977) (lf 1187977)) (node (lf 103916265447603) (lf 14965882892) (lf 103916265447603) (lf 103916265447603)) (node (lf 16040911047) (lf 127550597431308) (lf 16040911047) (lf 16040911047)) (lf 3375405)) (node (node (lf 101715631349897) (lf 9150566931048665137180) (lf 101715631349897) (lf 101715631349897)) (node (lf 136351858458776) (lf 1004403883919212594) (lf 136351858458776) (lf 136351858458776)) (node (lf 7718199347) (lf 1044953871946678310) (lf 7718199347) (lf 7718199347)) (lf 3342691)) (node (node (lf 8191210140627507527822) (lf 927840484519739436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 134155385634932) (lf 581699) (lf 581699)) (node (lf 9187586568371679461560) (lf 891816086486958140) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 100066497314860))) (node (node (node (lf 1677795335) (lf 702645107438092312) (lf 1677795335) (lf 1677795335)) (node (lf 11142112669538808283150) (lf 9298140911126400680014) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1567320846489067610) (lf 765693303332175884) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3227907)) (node (node (lf 1220629) (lf 810733698323644444) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 860278798225293332) (lf 31339772796951) (lf 31339772796951)) (node (lf 16108036326) (lf 9002812830075578630164) (lf 16108036326) (lf 16108036326)) (lf 3506491)) (node (node (lf 12550643867) (lf 819754091852234792) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 118760075100216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980549875) (lf 1044928579286925354) (lf 16980549875) (lf 16980549875)) (lf 3309941)) (node (node (lf 15100813457) (lf 123151745286188) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519692063694914) (lf 747672307484426248) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250171) (lf 1098981670956924988) (lf 16846250171) (lf 16846250171)) (lf 837768497676632116))) (node (node (node (lf 11476787339) (lf 1080947480969150488) (lf 11476787339) (lf 11476787339)) (node (lf 1966224) (lf 105012487356424) (lf 1966224) (lf 1966224)) (node (lf 1585337444088922144) (lf 891806189405683724) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3457297)) (node (node (lf 1237015) (lf 981870486713892892) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 81371108990996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13429788193594314358828) (lf 9002902902068126203924) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3244363)) (node (node (lf 85837127663781805736280084) (lf 1008908577555300392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977645) (lf 122608834805830) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577880279) (lf 1044953872751984690) (lf 16577880279) (lf 16577880279)) (lf 3408255)) (node (node (lf 56628540153895) (lf 1135030259721961516) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 8559955857719852957704) (lf 1728595) (lf 1728595)) (node (lf 140754468946108) (lf 118761349414994) (lf 140754468946108) (lf 140754468946108)) (lf 1008926174237950042)))) (node (node (node (node (lf 1138823) (lf 79169132494864) (lf 1138823) (lf 1138823)) (node (lf 7046766601) (lf 9150593965840568942644) (lf 7046766601) (lf 7046766601)) (node (lf 12617996332616565440534) (lf 828737103193374728) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2023663)) (node (node (lf 11745239183) (lf 8043600154838469885976) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 81370235961356) (lf 31339638579221) (lf 31339638579221)) (node (lf 893029) (lf 1098981670956531724) (lf 893029) (lf 893029)) (lf 3260709)) (node (node (lf 10330428900450345598984) (lf 981870486714056732) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023593) (lf 105014501408806) (lf 66524816023593) (lf 66524816023593)) (node (lf 1657395039200723048) (lf 972878685722312742) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277149)) (node (node (lf 1319063) (lf 1080987063388209192) (lf 1319063) (lf 1319063)) (node (lf 516155) (lf 122610043732050) (lf 516155) (lf 516155)) (node (lf 141303956283625) (lf 945857084065988664) (lf 141303956283625) (lf 141303956283625)) (lf 10939105320))) (node (node (node (lf 9597689991) (lf 837748699823554576) (lf 9597689991) (lf 9597689991)) (node (lf 3020251149) (lf 9298086856935755857978) (lf 3020251149) (lf 3020251149)) (node (lf 1117015867454570648) (lf 74774039052296) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 8657969217)) (node (node (lf 1812111379) (lf 8855401009271242670104) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460787) (lf 14496292876) (lf 134702859460787) (lf 134702859460787)) (node (lf 15503777959) (lf 6936723450620822208532) (lf 15503777959) (lf 15503777959)) (lf 3162419)) (node (node (lf 6789122479188201341064) (lf 9298275991627431346204) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550600218) (lf 1004418177570586674) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443662515) (lf 1044926380263669798) (lf 16443662515) (lf 16443662515)) (lf 3260781)) (node (node (lf 6509830173) (lf 1116991671687872556) (lf 6509830173) (lf 6509830173)) (node (lf 5839118407) (lf 7248535644) (lf 5839118407) (lf 5839118407)) (node (lf 8389615707) (lf 1044938474622894140) (lf 8389615707) (lf 8389615707)) (lf 117658683621420))) (node (node (node (lf 2751668233) (lf 702645109048705048) (lf 2751668233) (lf 2751668233)) (node (lf 11745452175) (lf 9150566962934502342742) (lf 11745452175) (lf 11745452175)) (node (lf 794719) (lf 1044916484389896204) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 10182836931263069331474) (lf 963856087935942684) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123407757334) (lf 1004406080929234964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315742795) (lf 828743701471100948) (lf 7315742795) (lf 7315742795)) (lf 3408193)) (node (node (lf 12550627467) (lf 1080962874132037672) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 122607895412792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16712114357) (lf 7748461271151486107698) (lf 16712114357) (lf 16712114357)) (lf 3424633)) (node (node (lf 1466531) (lf 963883575726948396) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 846751500762972168) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329366109) (lf 1044953874094161990) (lf 68727329366109) (lf 68727329366109)) (lf 981886984287633466))) (node (node (node (lf 24740152582149) (lf 819738698689380376) (lf 24740152582149) (lf 24740152582149)) (node (lf 11289668611578937106450) (lf 1004393985495842824) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 876645) (lf 93465736462348) (lf 876645) (lf 876645)) (lf 3195157)) (node (node (lf 5838921751) (lf 1134992876326191132) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813353) (lf 1004400584578973734) (lf 31339772813353) (lf 31339772813353)) (node (lf 7449927727) (lf 118757188796436) (lf 7449927727) (lf 7449927727)) (lf 3359055)) (node (node (lf 846764701413228692) (lf 117653516058664) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311917) (lf 122608834936902) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577650871) (lf 1044932977333436466) (lf 16577650871) (lf 16577650871)) (lf 89619861667856)) (node (node (lf 10847144912193109417990) (lf 1008901980485582894) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12470512453668770955282) (lf 6936723444023752441864) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1056879) (lf 14496399452) (lf 1056879) (lf 1056879)) (lf 684626311150501904)))) (node (node (node (node (lf 89070240874630) (lf 810727101253910544) (lf 89070240874630) (lf 89070240874630)) (node (lf 32438613270539) (lf 8264979114614571089974) (lf 32438613270539) (lf 32438613270539)) (node (lf 9076798002144061472918) (lf 8560117987306438590472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1958079)) (node (node (lf 1187857) (lf 9297978751853001097240) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 105014769303564) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986815079) (lf 1098987168514752524) (lf 7986815079) (lf 7986815079)) (lf 3211559)) (node (node (lf 101715094462601) (lf 8043708243428550230044) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 1099000915765919782) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248952553) (lf 9002839861568947552294) (lf 17248952553) (lf 17248952553)) (lf 3408225)) (node (node (lf 1269911) (lf 1135039055815114792) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 1044957723190165586) (lf 1564855) (lf 1564855)) (node (lf 136905641107641) (lf 118759604715576) (lf 136905641107641) (lf 136905641107641)) (lf 102265520603176))) (node (node (node (lf 11208351879) (lf 1008885487811166224) (lf 11208351879) (lf 11208351879)) (node (lf 4094009357) (lf 1135020364117164096) (lf 4094009357) (lf 4094009357)) (node (lf 137453853434066) (lf 1044953869933412360) (lf 137453853434066) (lf 137453853434066)) (lf 17249050849)) (node (node (lf 10134659219) (lf 9150566928849641881624) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 14966030348) (lf 134702859460757) (lf 134702859460757)) (node (lf 7047274537) (lf 6789167512429386874900) (lf 7047274537) (lf 7047274537)) (lf 3359031)) (node (node (lf 7969822190145161576584) (lf 4295327784) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 1044940128856637490) (lf 138001394393267) (lf 138001394393267)) (node (lf 2007157) (lf 6936804527508742930474) (lf 2007157) (lf 2007157)) (lf 3441009)) (node (node (lf 4362346513) (lf 1080963973643681836) (lf 4362346513) (lf 4362346513)) (node (lf 117661570228358) (lf 127556167499880) (lf 117661570228358) (lf 117661570228358)) (node (lf 8255135803) (lf 118759873019964) (lf 8255135803) (lf 8255135803)) (lf 136350381572140))) (node (node (node (lf 83572548509830) (lf 9297861658262689251352) (lf 83572548509830) (lf 83572548509830)) (node (lf 131403384971407) (lf 9150593986731289870426) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843423) (lf 828753594659684364) (lf 1843423) (lf 1843423)) (lf 3211529)) (node (node (lf 99516071190675) (lf 1116978477548240924) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 81370236403732) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040943787) (lf 846758098772656148) (lf 16040943787) (lf 16040943787)) (lf 3522881)) (node (node (lf 1286173) (lf 100059853537320) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 1044957721713770556) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121147479) (lf 972880885550907442) (lf 8121147479) (lf 8121147479)) (lf 3539321)) (node (node (lf 3557138437) (lf 1135020364117164076) (lf 3557138437) (lf 3557138437)) (node (lf 1695889) (lf 1044909887320064008) (lf 1695889) (lf 1695889)) (node (lf 114852675792889672658419772) (lf 1044943972449714246) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 113260637044800))) (node (node (node (lf 9887652990688889487364) (lf 1080947480969183256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133602945179827) (lf 122604673908744) (lf 133602945179827) (lf 133602945179827)) (node (lf 942187) (lf 1098976173398310924) (lf 942187) (lf 942187)) (lf 3375385)) (node (node (lf 14429659287) (lf 7896017197248293535772) (lf 14429659287) (lf 14429659287)) (node (lf 35737953558553) (lf 1004406082137194534) (lf 35737953558553) (lf 35737953558553)) (node (lf 16175194319) (lf 1044916484659019796) (lf 16175194319) (lf 16175194319)) (lf 3227987)) (node (node (lf 103364630364308) (lf 136347495432232) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570810909) (lf 14967046218) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528306077753) (lf 846777891189915704) (lf 66528306077753) (lf 66528306077753)) (lf 89620398538776)) (node (node (lf 819750800901554310) (lf 837768491032854580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698569875) (lf 747672312182259720) (lf 14698569875) (lf 14698569875)) (node (lf 974959) (lf 134154915053676) (lf 974959) (lf 974959)) (lf 8264825971336519286800)))) (node (node (node (node (lf 1409392645) (lf 1008885487811002384) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 1080963973643763766) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564384921) (lf 7748479262460251439112) (lf 14564384921) (lf 14564384921)) (lf 8658067577)) (node (node (lf 1224996691971768328) (lf 1080947480969347096) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 108864469516300) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040927463) (lf 14496399372) (lf 16040927463) (lf 16040927463)) (lf 3457321)) (node (node (lf 101715631349909) (lf 8265105201110486532124) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717040857240) (lf 1044957720505810986) (lf 101717040857240) (lf 101717040857240)) (node (lf 7852679251) (lf 1098969576328740902) (lf 7852679251) (lf 7852679251)) (lf 3514795)) (node (node (lf 1237135) (lf 1135002771930857516) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601592) (lf 1099000918718709842) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835801273) (lf 1098979471933538360) (lf 136904835801273) (lf 136904835801273)) (lf 123151745310760))) (node (node (node (lf 13356032135) (lf 8265123208911926280208) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856059404) (lf 1117015860944044096) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 68725987057755) (lf 74774039199752) (lf 68725987057755) (lf 68725987057755)) (lf 1157563659344281824)) (node (node (lf 12013723795) (lf 9298167903037351002136) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574676) (lf 7248535564) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 108807751488355205487820840) (lf 6936777493816350752788) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277113)) (node (node (lf 3959644171) (lf 123151745122344) (lf 3959644171) (lf 3959644171)) (node (lf 102816351084699) (lf 1099000916571226162) (lf 102816351084699) (lf 102816351084699)) (node (lf 13724918087124272316468) (lf 891806191956049962) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3539313)) (node (node (lf 10805813393) (lf 1135009369000722476) (lf 10805813393) (lf 10805813393)) (node (lf 7047012361) (lf 1099005867393450088) (lf 7047012361) (lf 7047012361)) (node (lf 16980598971) (lf 1044938474623041596) (lf 16980598971) (lf 16980598971)) (lf 95668450885678))) (node (node (node (lf 1138699) (lf 83567179005976) (lf 1138699) (lf 1138699)) (node (lf 1966254) (lf 9298240000213807661152) (lf 1966254) (lf 1966254)) (node (lf 1843297) (lf 91266713174028) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 10537345173) (lf 837755296490553372) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418967) (lf 81370236551188) (lf 135801968418967) (lf 135801968418967)) (node (lf 13429788193594314408036) (lf 8560136008302017871892) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457353)) (node (node (lf 33537050976269) (lf 1080963973643681832) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 122608834658374) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712130803) (lf 9002902918560800620594) (lf 16712130803) (lf 16712130803)) (lf 3391869)) (node (node (lf 1315106070263595012) (lf 1080983764853276716) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1843345) (lf 6789068426640514777096) (lf 1843345) (lf 1843345)) (node (lf 141304224719037) (lf 134154915053642) (lf 141304224719037) (lf 141304224719037)) (lf 136350381572160))) (node (node (node (lf 1140973579) (lf 810731500105793560) (lf 1140973579) (lf 1140973579)) (node (lf 133603213631667) (lf 122604674056200) (lf 133603213631667) (lf 133603213631667)) (node (lf 1892515) (lf 101161244229644) (lf 1892515) (lf 1892515)) (lf 3391773)) (node (node (lf 14429642887) (lf 9297969746852769595420) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136281) (lf 1004418176765280294) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040714415) (lf 8560054953404329705510) (lf 16040714415) (lf 16040714415)) (lf 3359063)) (node (node (lf 270351) (lf 1135020364117164072) (lf 270351) (lf 270351)) (node (lf 139100906021021) (lf 127556167467082) (lf 139100906021021) (lf 139100906021021)) (node (lf 13872496543863466164280) (lf 972886383511781432) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1116982327987077144)) (node (node (lf 8486322024707295297670) (lf 1008905279020466228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728661) (lf 765686710691774472) (lf 1728661) (lf 1728661)) (lf 2105591) (lf 6862891436130552741904))))) (node (node (node (node (node (lf 155655) (lf 79167790317584) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 8043744285419708792884) (lf 57727112241161) (lf 57727112241161)) (node (lf 2007189) (lf 801715507710803976) (lf 2007189) (lf 2007189)) (lf 2056431)) (node (node (lf 5301985295) (lf 9150395792063801491480) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 1098983321566609416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852597349) (lf 103360267517964) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 84626873552489231146975240) (lf 9297996768450533867548) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279119913) (lf 1044940128051331110) (lf 66524279119913) (lf 66524279119913)) (node (lf 13577380161132323242088) (lf 6936804525309719674918) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490139)) (node (node (lf 778255) (lf 1008926169741606952) (lf 778255) (lf 778255)) (node (lf 138551150198940) (lf 134153237332042) (lf 138551150198940) (lf 138551150198940)) (node (lf 136905775456473) (lf 101162318118968) (lf 136905775456473) (lf 136905775456473)) (lf 981874339434151964))) (node (node (node (lf 2617368583) (lf 9150395787665754980368) (lf 2617368583) (lf 2617368583)) (node (lf 1053944578863022218) (lf 1008908577555349562) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101272217) (lf 9002857859474782650376) (lf 15101272217) (lf 15101272217)) (lf 8658034785)) (node (node (lf 1319057) (lf 9298086838244058185752) (lf 1319057) (lf 1319057)) (node (lf 101716973740181) (lf 115461539381260) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040911015) (lf 1099005860212703244) (lf 16040911015) (lf 16040911015)) (lf 3457325)) (node (node (lf 119307817394313) (lf 9150593952646429409308) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 1004411580500721714) (lf 1531963) (lf 1531963)) (node (lf 16577896691) (lf 118758396756006) (lf 16577896691) (lf 16577896691)) (lf 3211625)) (node (node (lf 2214830105) (lf 963869282075574316) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 127556167467100) (lf 614467) (lf 614467)) (node (lf 9445854497302006923448) (lf 891816087560699964) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 102265520603180))) (node (node (node (lf 22541666230281) (lf 702645107706527768) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567594852366) (lf 9150593980134220103758) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1567305453124927516) (lf 828743699054886924) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3260675)) (node (node (lf 29139004497941) (lf 819740897712603164) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508531) (lf 1004393986301149204) (lf 65424767508531) (lf 65424767508531)) (node (lf 16644907238) (lf 6936804515414115024916) (lf 16644907238) (lf 16644907238)) (lf 3522875)) (node (node (lf 14698127515) (lf 98960341893160) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 122610043519032) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139104664576181) (lf 9003056036550084984874) (lf 139104664576181) (lf 139104664576181)) (lf 3342709)) (node (node (lf 1008894837687255184) (lf 131948912050220) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12175256455500754599946) (lf 765686706262343688) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846119099) (lf 118760543961158) (lf 16846119099) (lf 16846119099)) (lf 98966985769012))) (node (node (node (lf 11476885643) (lf 1116976278524985368) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 122604673400840) (lf 1466419) (lf 1466419)) (node (lf 15101272225) (lf 118758664650764) (lf 15101272225) (lf 15101272225)) (lf 3490065)) (node (node (lf 3691192343) (lf 1008892084880769052) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 122605479493652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1957999) (lf 1098959680724090900) (lf 1957999) (lf 1957999)) (lf 3260747)) (node (node (lf 85837127663781805736280076) (lf 1080966172666970152) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 1044943978019749958) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577880247) (lf 118759202062386) (lf 16577880247) (lf 16577880247)) (lf 3441023)) (node (node (lf 10847144912193109426215) (lf 1117024657037197356) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12470512453668972421186) (lf 666607518889443336) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139105000128700) (lf 1044953874899468370) (lf 139105000128700) (lf 139105000128700)) (lf 1080987066810892384)))) (node (node (node (node (lf 1204359) (lf 1008885487810969616) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378440712) (lf 9298167918430513791028) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12618104422856248573974) (lf 7748461248061741924360) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023647)) (node (node (lf 11745222795) (lf 8264961083723387158552) (lf 11745222795) (lf 11745222795)) (node (lf 4094074931) (lf 122605478772748) (lf 4094074931) (lf 4094074931)) (node (lf 958565) (lf 118760543928332) (lf 958565) (lf 958565)) (lf 3309861)) (node (node (lf 10330428900450345582600) (lf 1008892084880932892) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524816023577) (lf 122606687453222) (lf 66524816023577) (lf 66524816023577)) (node (lf 1657395039200706664) (lf 828753597075750950) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342685)) (node (node (lf 1319055) (lf 1117015860944044072) (lf 1319055) (lf 1319055)) (node (lf 516151) (lf 115455097012306) (lf 516151) (lf 516151)) (node (lf 141303956283577) (lf 9002956965054864048184) (lf 141303956283577) (lf 141303956283577)) (lf 4496654376))) (node (node (node (lf 10134560903) (lf 8264979093723850162192) (lf 10134560903) (lf 10134560903)) (node (lf 7315234859) (lf 9150593969139103825978) (lf 7315234859) (lf 7315234859)) (node (lf 51133398278219) (lf 972892977360420872) (lf 51133398278219) (lf 51133398278219)) (lf 8657838145)) (node (node (lf 3422724115) (lf 9150548914451132366872) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 14967046156) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076870068535266164902) (lf 8560036929110215540756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195187)) (node (node (lf 7969714099905612644488) (lf 98959536521256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124557991190806554) (lf 122610043469874) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16577880243) (lf 9003056034351061729318) (lf 16577880243) (lf 16577880243)) (lf 3342701)) (node (node (lf 2214797329) (lf 1135006070465789996) (lf 2214797329) (lf 2214797329)) (node (lf 56630687948871) (lf 14966161500) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389615675) (lf 1098981670956646460) (lf 8389615675) (lf 8389615675)) (lf 119857706909740))) (node (node (node (lf 79790579942186610048679940) (lf 7895909108658213191704) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 9298140915524447191126) (lf 16040452267) (lf 16040452267)) (node (lf 778331) (lf 81371108376588) (lf 778331) (lf 778331)) (lf 3326211)) (node (node (lf 10182836929063844724740) (lf 981870486713860124) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 891817739512496148) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315742763) (lf 8560117993903508357140) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 14698111115) (lf 1116991671687872552) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 1099000916973879352) (lf 1548349) (lf 1548349)) (node (lf 16980549813) (lf 828760194145517618) (lf 16980549813) (lf 16980549813)) (lf 3449251)) (node (node (lf 3557138473) (lf 1008919572671741996) (lf 3557138473) (lf 3557138473)) (node (lf 1071978770998018190) (lf 891787497707765768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329366077) (lf 118760544239686) (lf 68727329366077) (lf 68727329366077)) (lf 1008908582051905594))) (node (node (node (lf 24740957921293) (lf 83567179038744) (lf 24740957921293) (lf 24740957921293)) (node (lf 11289920813158069854226) (lf 860285394489851912) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 942181) (lf 1098971775351734284) (lf 942181) (lf 942181)) (lf 3277077)) (node (node (lf 10268893331) (lf 6715425576528734748700) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 860288695038050342) (lf 31339772813337) (lf 31339772813337)) (node (lf 7449731119) (lf 1098997066267262996) (lf 7449731119) (lf 7449731119)) (lf 3457359)) (node (node (lf 87971467575444) (lf 119852807749672) (lf 87971467575444) (lf 87971467575444)) (node (lf 68723839311901) (lf 1099000917913403462) (lf 68723839311901) (lf 68723839311901)) (node (lf 9150697582724241866934) (lf 9003056040948131495986) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 89619861700624)) (node (node (lf 100617059360903) (lf 1116988373153087534) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698602707) (lf 972868788104249352) (lf 14698602707) (lf 14698602707)) (node (lf 1056863) (lf 134154915053660) (lf 1056863) (lf 1056863)) (lf 6641512492847125954576)))) (node (node (node (node (lf 872488965) (lf 819734300642869264) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 927841584031465526) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798001593970114710) (lf 828737105475076104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1827007)) (node (node (lf 1224988445433233416) (lf 963853888912883736) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4094107701) (lf 105015306240012) (lf 4094107701) (lf 4094107701)) (node (lf 7047274567) (lf 14496120844) (lf 7047274567) (lf 7047274567)) (lf 3326247)) (node (node (lf 119307280507017) (lf 8265069172313467502620) (lf 119307280507017) (lf 119307280507017)) (node (lf 136901614297269) (lf 105014769565738) (lf 136901614297269) (lf 136901614297269)) (node (lf 1974505) (lf 8560136018197622521894) (lf 1974505) (lf 1974505)) (lf 3440993)) (node (node (lf 1269903) (lf 1135043453861691432) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 115461539594322) (lf 1564847) (lf 1564847)) (node (lf 141303956185305) (lf 1098997068683182136) (lf 141303956185305) (lf 141303956185305)) (lf 10939269160))) (node (node (node (lf 13355835527) (lf 1116971880478670864) (lf 13355835527) (lf 13355835527)) (node (lf 7315365933) (lf 1008926169741606976) (lf 7315365933) (lf 7315365933)) (node (lf 122060489244826) (lf 118756383490056) (lf 122060489244826) (lf 122060489244826)) (lf 17249018097)) (node (node (lf 10403094675) (lf 9298140881439586730008) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163571348) (lf 127556167467020) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8121098345) (lf 765693307761541140) (lf 8121098345) (lf 8121098345)) (lf 3408183)) (node (node (lf 7969822190145161560200) (lf 113254932512808) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916399583387) (lf 1044957721042681906) (lf 103916399583387) (lf 103916399583387)) (node (lf 68727597867123) (lf 828755797172748330) (lf 68727597867123) (lf 68727597867123)) (lf 3457393)) (node (node (lf 6509830161) (lf 1116992771199516716) (lf 6509830161) (lf 6509830161)) (node (lf 126457663250566) (lf 127558314983528) (lf 126457663250566) (lf 126457663250566)) (node (lf 16980599027) (lf 1044953873423073340) (lf 16980599027) (lf 16980599027)) (lf 138549404860460))) (node (node (node (lf 9664798854) (lf 83565836828696) (lf 9664798854) (lf 9664798854)) (node (lf 8781505959233624260750) (lf 9298239996915272777818) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827035) (lf 945847186716147724) (lf 1827035) (lf 1827035)) (lf 3178765)) (node (node (lf 10268876947) (lf 1134992876326158364) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 122605479215124) (lf 135802102669479) (lf 135802102669479)) (node (lf 16846250155) (lf 7748479269057321205780) (lf 16846250155) (lf 16846250155)) (lf 3547567)) (node (node (lf 15944730714125) (lf 927841584031383592) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 122608163848252) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121147447) (lf 846774592655032370) (lf 8121147447) (lf 8121147447)) (lf 3187075)) (node (node (lf 1315106070263595048) (lf 1008923970718318636) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 16175079631) (lf 74774038544392) (lf 16175079631) (lf 16175079631)) (node (lf 114852675792889672658288700) (lf 14496268362) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 123156241842240))) (node (node (node (lf 9887652997286160605194) (lf 1116976278525018136) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 102816485367955) (lf 1004418174752014344) (lf 102816485367955) (lf 102816485367955)) (node (lf 13060808272824844976194) (lf 846777889042399244) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3424537)) (node (node (lf 12282159251) (lf 8043591149838238384156) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 1004411579695415334) (lf 66524816023607) (lf 66524816023607)) (node (lf 16175194287) (lf 9003056024455457079316) (lf 16175194287) (lf 16175194287)) (lf 3277139)) (node (node (lf 103364831715476) (lf 138546787123240) (lf 103364831715476) (lf 103364831715476)) (node (lf 68723570745373) (lf 12818546762) (lf 68723570745373) (lf 68723570745373)) (node (lf 70926621024313) (lf 8560136028093227171896) (lf 70926621024313) (lf 70926621024313)) (lf 89620398571544)) (node (node (lf 1035927981531652258) (lf 9150422829054728552500) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970954113170) (lf 9002758780282980319240) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 909407) (lf 127550597431388) (lf 909407) (lf 909407)) (lf 9150269686876188377104)))) (node (node (node (node (lf 106501) (lf 1080943082922672144) (lf 106501) (lf 106501)) (node (lf 129205167055019) (lf 1116992771199598646) (lf 129205167055019) (lf 129205167055019)) (node (lf 136904298930391) (lf 972880882732335112) (lf 136904298930391) (lf 136904298930391)) (lf 8658067569)) (node (node (lf 9731956873) (lf 1116976278525181976) (lf 9731956873) (lf 9731956873)) (node (lf 4094074901) (lf 122608834625548) (lf 4094074901) (lf 4094074901)) (node (lf 16577798375) (lf 134154915053580) (lf 16577798375) (lf 16577798375)) (lf 3162411)) (node (node (lf 101715094446217) (lf 9150548916650155622428) (lf 101715094446217) (lf 101715094446217)) (node (lf 136351858475188) (lf 105014769844266) (lf 136351858475188) (lf 136351858475188)) (node (lf 7852679219) (lf 972892979373686822) (lf 7852679219) (lf 7852679219)) (lf 3539297)) (node (node (lf 1564823) (lf 819754091852234796) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 14967046236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445854497302812360920) (lf 1044936275868319800) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 136350381572136))) (node (node (node (lf 7305658333200028598407) (lf 9298140877041540218896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1135030259721961536) (lf 1433647) (lf 1433647)) (node (lf 53332555816989) (lf 1044909887589253128) (lf 53332555816989) (lf 53332555816989)) (lf 3162371)) (node (node (lf 12013756563) (lf 9150666008041444212760) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520925844) (lf 14966161420) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 136905372803303) (lf 7305712375291212873748) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 6107389979) (lf 131948911886376) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 1004411580903374904) (lf 138001260109995) (lf 138001260109995)) (node (lf 13724936101522781798452) (lf 1044928579018244138) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3178869)) (node (node (lf 15100813469) (lf 113254932676652) (lf 15100813469) (lf 15100813469)) (node (lf 22012559430) (lf 134148204101727) (lf 22012559430) (lf 22012559430)) (node (lf 16846315739) (lf 103361341521980) (lf 16846315739) (lf 16846315739)) (lf 1008901984982138926))) (node (node (node (lf 2885787659) (lf 927825091356852248) (lf 2885787659) (lf 2885787659)) (node (lf 16107552912) (lf 9298276029010826690656) (lf 16107552912) (lf 16107552912)) (node (lf 1585320401457348640) (lf 1098969576328445964) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3326221)) (node (node (lf 12147957909) (lf 85766202294300) (lf 12147957909) (lf 12147957909)) (node (lf 7010591510958326464662) (lf 122605479362580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13429734148749317144620) (lf 846758101054357524) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490121)) (node (node (lf 51129237020685) (lf 1116992771199516712) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 1004418178912763974) (lf 33539064438813) (lf 33539064438813)) (node (lf 16712130791) (lf 97863783235634) (lf 16712130791) (lf 16712130791)) (lf 3416479)) (node (node (lf 1368103) (lf 1135026961187029036) (lf 1368103) (lf 1368103)) (node (lf 1974417) (lf 6936642379230459625480) (lf 1974417) (lf 1974417)) (node (lf 140754468946164) (lf 127550328897610) (lf 140754468946164) (lf 140754468946164)) (lf 138549404860480))) (node (node (node (lf 1140973575) (lf 7896017195049270280216) (lf 1140973575) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 1044940126038065160) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1990891) (lf 1044936275599491084) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 14429905047) (lf 819740898383806492) (lf 14429905047) (lf 14429905047)) (node (lf 35737953542185) (lf 118760074952742) (lf 35737953542185) (lf 35737953542185)) (node (lf 1974385) (lf 765703203366191142) (lf 1974385) (lf 1974385)) (lf 3424599)) (node (node (lf 778273) (lf 981902372551442472) (lf 778273) (lf 778273)) (node (lf 139100905971869) (lf 127558314950730) (lf 139100905971869) (lf 139100905971869)) (node (lf 13872528070710259417144) (lf 891813887463702584) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 89620666974236)) (node (node (lf 3825541159) (lf 1080962874132135988) (lf 3825541159) (lf 3825541159)) (node (lf 16443400341) (lf 6789203534629336137736) (lf 16443400341) (lf 16443400341)) (lf 2105583) (lf 702640711002193936))))))
set_option maxRecDepth 524288 in
private def p21755 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ce437746dd8e721b72353c7390d4d1a7639c869c8dff1d3c37f46db8e9e1b6a3a1c75f0eb91c163af87048d831d7c36046858ec61a12327c7630c9d1bf63b186fc8ddb1d8c37646bf8ec61afa35ac7630d691cc639887428e1b1cc438646bd8e621af2385c7490e151b963a486e48cb31d2432c44778eae11da31fc7570c7d1bce3ab86f28bf31dac2fc47258eca17e2391c7690bf11c863b385f88d0b1d842fc44778e4211da341c72508ed1a06391847683131a140c4467d8d060622327c6810311002e327800a8c97192c00546478c8e002a322c64500151906320800a8c7f18fc0054463835a113423187150ebe19f409c81650eba16bc2eb87130ec61afc14a832a9c8b122c722432f871a0cba194c38d06510cae1c6832a865b0e341964433889e10ca218c44f08611036228840c881f114420743cd88a60f321e3c3a7078d0f2e1d383ca878b0e9c1e243ed87520fb2230c44d08c1117e226845e9d37072c74d4e9783723a5a748c3931d21139622b84e49d0b07247424e7188b239c273fc3931cfd392e3178e4a9cdb134c7364e578a66395a71cc48d1c7106fe0df84689c5b073471645b5871a16d212bc39704ad0f3e22d83ce8443072c110422583960892111c1cb044510d622b84349c1b073470642e1872a0b82172c39505c90b9e1ca82e6869b0e4c1a6434787260d1a1a2c393068907ee0e481fa83ef07240fb41fd839207f2113c1cb044d383e0e58e0e84ff073413f4283839a0a0a0fac1c903e9105e22c8416882b116420a441388b2104a16fc39505bd0b8e1ca82e2850f07341434281839a0a02142c1cd050908a60e5822888231164208443988ae10e221bc457086d10ee22b843a9d330c6474c4e2788b2389a0bbc1cd02ed38be1ca8e2e9d431c5c33bc74f0ced3a7e23d85508d371d3c34d47038d761c7438146b98e9e1ae274ec03503493a6e126806504490eee3388744812300f425683ba811f024404780149d330e542b180f305c53a5e226862f08c13a560a7808903493a2e0dc8e8a9d2707040964e918b7a0d1a232c44d08c913ce25184c689e313cc27884829d1f0e5407982de97cb1c5c3a6c74f0e992f8e5f18be510ba0bdc42d4be5861e0bf44aa4be386220bec186888a97a7308c5ea815d17c92f0e7478bd302c2058c5e14bd397c605745e94e8f97be2f340af8c209d1b094c288825c92bf17f430285de9127257c4494e8b889a18bc2308e4f1c210d261c983489d13062c0ca812c8d471b24351495f9d120c2c17a895e9d1325d417c8a1e9d0f064c0d0812c9127224c43382f3113d014e00780529d0b00c40fd4e838956129c30c4e81837604b273fc5bd069139f60e081349cf7072425181f69cf30204124434b87260d2a73bc3930b7a0d2a73ac14502e5382601181ec89f313ec27c84828437017c10d49f38d3e195a443ce09110e39d44f8830f13e539d617a82fd1401221e704888710f60bdc43e4e738c0a17ec2d34e7181ea104a737c18b032a04ba736c063043539ae0c58195026939a60588021054638a471080ce8ce31c443384e678a2a144430c46738d9219ca732c47908f61722709c4ad1c250e86310838b03720db41d04e638c460e7a730c48b0b9e138a72fc48d099e017c71c82191cbb1a7c3434e5b9ca218c430c4e598b12166430c46ad80c6086209bc7570d5904ce099818d026d395e06083f685970e3c1654e4b8716392a354c7630d51395638a8e538ebe19f2728c5b90b6e120a0fcc1c903f1384e0e48e128987164c2614e4f8da61c6e38e871a9c9b0e3c1798e4b83720e8a2dac5b5027e0caa724c3930b8a13c430c446988aa11a2723c4570726171c30c41778a660304141417582ea062c0bb47598912076a32ac7590ca93916150823703b916a62de86188b4b16a42fe85a49c8718cc2ef4e418e561a2a33ac6fd0ec619d271fc20d03b138f62e684e29c77173429f4e39803e08e40ee4e37899a137a71ac1bb026138ce19b81a48e571d24395425f89fe097a718c1bb070138be2b680ff05c51b8e052805682371b8c3ab86868223046c08881a49c5b14c42e382849c5702c40684e29891e0a8c0ee4e278ada03fc2094e258752147405883ec9c470344710c68d0cdf1cc433745838b06163430c44e58b7610e2270c5870b2e1862236c4e508da138270fc0b5034a044c07140b7899a138a05ac0b7016a0692703c6ad0eae1cfa2f4c45b09fa0f3a2f3c5e70bf617a2357c1cd055e381a002c00500021aba34bc51f04dd194632886968e6717e428687610ec61cca393c7570dc51a7e3ab869e8def133c10c46498c921bda321c6430e4d387628f82708d5f13341e446958d2a1d643574e1b8c9a1a8270cc6e30eae1ca2374c7590d291a4e28b84c48c9b193437446658eae1a4a07ec71901f71ce433240f981f203f400a40f781f603dc00a4e1781e203bc00a4e158102026a709c03d03f538461c583a09c1f019412682289c1b0a9c05c82829c17382c18182eb05fe257a705ce0b143e0bb44ba4e0b85e20c1c4aa4e099c12382c18482f11115382e7048a1f05de227a704c30305d60c044494e07817214b41414e05831a06540b94e03831e065c0b94e01854236726a5ce011a960a6c1458d589c030a5c7004d4b9a963806150828f1aa5352e6a582931af537fe00d8021003e2f0a6fec1b9073d) (ReplayFast.packedGroup 6 0x133457c4b078cb21a2a57fc8f311e20d5c47e4af380422bbe0678e210eb12bae0108ac5819e38840ed4a6b8b4210042d349499106220421e888891f70774381c53d058f1cc434642c5958a0e54162899f161a08e454842c595fe0e54162831d05d22bcc562859d0256108c5838a6b041a0ef44a4855b01da3cf4381840e858b2bcc56286030c222bbc58882c50852168a162caef058a082c1048b0714d60e5c05282638a2e098a162caef072a0e4c7aa8f1515d60b1c1628ac51622180c0c888fb1eae11a44a54f5795e62b1406e8549118a25442218b0291f72b144a38af30b220484211842b160e29ac4a4894b037218bc1de88fb081d3d565628aef16222bcc0cf8191085204c27a9c0fd1e7d2c4658882f305f221f2588c85905ea251a579cac5072a1da418f8aef05ee0bec4a34ac59ea62bac1c9839505160a44149828f15de2b145888af3063a0c7c06e854907093d4e1c9839505023c542968ac505462c427a8c395072e00c40fa4685871a16bc3424ee1836a3b82297c5310a5d17662d785d88a8b151427c4713838603d423485fd08291c0607a812e8ddf020c38086fd0dde1c4c1e685ed1e7d3d3e0d98f4d821219dc38b84649e9718c42a485a29e9318e40df4f4780a200527a2ceb507453d0e2b582e69e8318bc79f49ad836e26b279fc1b708c93cf62ad80ed05993cee34886829e7312dc4c649df82c2058c62548e591ca277c21f88ec91cb10f422188e49e6f12dc4cb4f3581fe105a799c43d10a93cc60d9810c9e5f05040b64f2d81c205b2795c6271ddf06cc7774f2988820f2a77fc14506f205b2759c393028a0692413c049104d2306460843d11691a9e1448f151a951a960dc8eb2847b084c1a9823d0d4a1a9c35486d1048e17b47084e7f828a39fa04cceff01fa026235dc0ed0ab6062435d82ca9e4f19241f64f25836e3bae775809a9e470fbc2094f21804607aa78fc04902193c7626b82269e3706b477f4f19828203640b74f1781d2062278ac0b904fd3c4e07f84149bfb18846fe4f11830a026a787c3ef086d3ade00780e29d2b052c0d24e5f9cbe026a231c44308c528461b58a00941b3ad47254a0581661daa500ce1102ce27de33f86d2935b020c04c48fb8dfa1c4c23247698ed20f7c3b483dd11f5253e0a08143002923ee50688fb0372280247dca0d0ed228443158eb7140a23ec0de894f140226b474a873d1cea1b544fb83531d6528163b48a110c56253c50089ad1d2a0dac39e86d51d65209e073810c8ed31da41ed8a11104e18b45004827904e28140da8a00940b209c3b483d1140a020c50884e9129e19a625c804b0cd11da61328827141a06dc500894f0c5e3bac3b44f0d8bfa18142f24f0b8cbe1cba2b2c5650c3114be297861889df13bc1234f098c861a22783c6d30e3611921a5c5c506953c161f784390c0a104a781c5bb0bc93b461b78ed089db0d8c2764f018c1a095a77fc4430c42118277ece110bb23bee3a186cc9df3084c1964ef78e421bfc2074ef58092026a779c0dd02653a9e753850a9de306dc0248eef88ca3a840864edf8c5a3b7a776c049013a3bae07e84649dd306740964ee78cf604323b1c3ad0ab3156c076840e89db16bc09c838d088618840d6844d0e261c5435f8e530e860cb4195816502ce17642eb876300be133c28f80af09be1ca434f813708ee0864137855909da1a12772c0f305c53b8e04183cd077a1432770ce111d6a026276fcebb1dbb3aa42854c6798ce08e46a04edb80961d9a76cc18f033a04ba76bc0f305c93b5625181f89da704ac02d4ed18c463842767c14708753b36025809a9d9712b41dc4ec9810613a404d820d0a193b1e24682391c723b1672084e29d8706ec06e816e9d83060c75fc22d06593af60a8850f8b8e10ea284c50f0bda142275dc1ab1d7318b47084eb7929e0d3c5008eb7141a18bc0dc8e110da6199c75c88271d761da602587689d77099475cca01069e253c75b8a0d07be28041a781b9129e18bc70886d10e6e284474ac3d51d293ade1ee83db07a2209c5088a05009606d431680831c22026c75ac6670da51da604d80830ed13ace3178e109d6303ec04d4eaf8c5613a4753850c9d5b1cdc2864eab8b7610ea754c6d50e793a9e73184648cf719ec3694ea5875a0f02751c89300ad3a5650284b909d2143273cc4611cc71c6c39d4e5f8dda1982726c0a500b538f60e1842708d1092627782488cd3026c334850c9c7716b42184e29833a04d26fec4610bb21d0c38a4be381fa026a449c02d005e06923b5c64b0d011da61e98a048e47062439146698cd21cf23b3c08301351d9622184608d8f1b1c38f47638bae122c2ec4761891638ea3afc48b1c791d7622b8e948eaf0e4473c474f97c6224a3a4c38b1cc51ce611c8e5e8d5b134c356471d804238a2388c62f1c990e8e1c583a2848f0e441234707836a3852166c38f059909261c88248848b0e4412243c9874e0f22164c38f05911b5e1c58dfc873f0e2c1cf439d87160e721cdc38b07350fae1d483ea87cf0ea41f343e987520fa236ac6d70da91b1e36b86c68cd31b5c33441898e3a062233fc71d0cfd1bc638e86f08dbf1c7438346678e3a199a364c71d0dbd19ee38e867a80171b2400546918d921a4232fc6c90cbd1ace36486b28c971c44325465d8e22197237cc7110df11cde39c87368ddf)) (q (ReplayFast.packedGroup 6 0x22a4446889905ee153445a48a988aa115c454889b111e0bdc2a688ba915310f4450889505ee153446048819752115422c84571106220421e88890a92225e2168ba090ff2d2c14c8ae3109f10145d047f388aa116422b87f3169622b445488ab175210fc21e884f1162225c2a4854f10fe22ba44bc6090c02116430785a10bc622bc1bf887f90fe0c0c44b48f58b4210b2277c08709dd22b63f98b4b08aa116422b8ba9123e2b8c4568a4b11ea24742208a53140e0a6450448f583363b0a456c19b1d861fcc48f8ae3175222b447a8a078c1218044bfc54f0bbd23d65a5829911e9247e5d48b4b08b2115c06e80df14a222b447a829b177a152448f843f149a0c1c4bf491f923e0c1c46648f588b2115c503843f11e922b64e6845908ae22b2528c0df1696115422c8a0914a2101414d8bbc94a3180422a84590c1e169c5288307130122b6527843f12411fce45687f3175218045db860908b2066c22b8ab91d8608e44e68b97087e057c5278ae3080e177a5cbc45911c5273622c8457087a110c48d48ad8fe622b422a84591076115422c819b13ae2ae4761806f123922b61ef88ac9383398c28648ad85d2115422c845b114627644eb89cd0c5613a4286873d0daa392c4e048a3976e08e455c47f385d2115422c845b114622ac3f988ad09d218ac286873d0daa392c44b47f388b221841ef805b0fe6012c5404b939d5a1b425c3cefb0bad2e06018811f1ebd02ee05d83f696fb116422b80a9016202bc5558a990a660fda5bbc2a303b52dae54f809115252d9e01983b496c715540748629061e0e8c36786770dfe1d34086840f077a15fa5adc6230b5a3bf259cc03d1d9521464288f3310a52cd631b85a68b5318cc2d44b31864e089a594c24b03f129fe0308a7e8e3b08e438e4b1f8d820caa58bc22d17f92c3614982a317b52b8623a83ec956308d45584ad38cde196a567c47f044d2aee7118e388d631be43584ab78b7610d2558c29f02ba388c0ee4aa780c201d2550c7391a8d04a6094811903490f2603084cd0791086e267823304351ba61de8dce8c831ba43204a7b8ada3cd234ac6e90d1115ee314839f0eaa15ea0f3ca7b0d0e076c237846b04de1a540f34a7b8cca04dc53d4215842e085454ec1e303ca1daa500c1ab140102ce059852507d92a5e1ab89a28eab1b543aa4a958e621cb2543c62907452a0e21783ec94f7079c239826e94e719940f44a6f8a7a0eec06844df899e137a534c023020a013a502c51709810ffe2ba853c858b003c7af42298d72198a0fec23903b1018e539801b14de28141ff848900c62ce454b8b29166208e4266806103b21a1c347868b0e4e19743958a6880c729bc539801b07fe0b1473d8393072a0e5c7ae8f6b05121d64343868f0e4e19745418f7b050e02a4009800f03fa11e41148063150e08e453d83a700c2192c03c8025159d29ee5378f5d14e6006c1ff82c51ed60a243ac86870e4e0e4c1ca8a83050e004c1cb800f03fa11e41148063150e08e47bd868f0cba2c5c5bb8a7b15a52a0e539801b14de0ffc1628f6b05121d64345872b0d0e1c9c7ae8393072a0e5c23d851b08fe14b40fe800d0452018c543823915062c5c5bb8b87099e1d7a543cb9717022eac58f806109a629fa541c2390d161cac347865d0d0e1c9c539801b07fe12241628e7b074e133403083cb09c611dc03c8441092e2d8a031cabb154e2a845588a95099a018c53f4a73858a3db45394a7f885e0f2a53dc15f1e7929ce5028f6f058929be50283ff058a08347a88f6d14dd299672084de940b2a0c53f8a0507fe12241628e7b14ca076453d86870d1e1a2c54e8b5b16c61c9c32e872b156d29a61e58079088202da532c2c51ea22a0c53f8a0507fe12241068a6514e607741498291150e101c5344a7b858a3d445418a7f140a0ffc24481d914f629cc5324a7b877a0ffa539c68b0e561a3c32e86870e4e29fc50283ff091229ec5398ab7816e13347944a8387fe0b1473d8b6b1ea20ef45414a7f858a3dfc53f822d04722c7a53fc2c51efe2a541178aba940b0b147a8801b003e29921ffc2c51ea22c345da8b0d156e29fc00d848d04723e2c5be806107fe1a1c347868b0e4e197439583cb00f2138c2208ba687ff2c347c5848d058a39ec5b3802500360e941ca83971c7207dc7b68491166a0a4c1488bb915c20ffc5c9852514093e2e2668b7c9f1315c41914f81899a3e027c3c59109813e16216851d0ae214f27c1c29b03b53e0627f84de9eff0e4c1ca839715f3088c57c82209efb190c25e4f7b87260e5405c82869ef3048402a4b11962225127bbc0af019d3dd6214831c9ee710142d34f7188fe15427b7cf5114dd3c2678484bc9edb0e4c1ca839703ea003c143847b03ed3dae1c98395072e3da6140827f08f6003c0fe4f6780be01d278ac2c70ec12c3658682c4959f2a74567815f16c52bbe057829115dd39ee1ca8397095a00f40fe4b0d872a0e5c73d4b0380420a640828aee95f311e400681fc952312340ee8e41016d0b165818a91003e0b14343868f0d161c9c32e872b161a2be42468f15047202dc794c0611e5201e2162ca91058a0a2471c8b0c93ef27dc0b24f6580c21a3c32e80789ec700cc1dc4f6180c201e27afc0a500a93d761c983951eb7030429982869eb32c1c03a4f578a5a0a027aacf0b00f13cf602f80789e2b) (q (ReplayFast.packedGroup 6 0x20c27483cc959b17fc30385de958b18c42cf475d83821d747a384571d292ae62a685a4951f06b40b343bb80420a8c1dd404588d6064c0cd84b108020fec5578b8d0d4603140b784b10d462e7c0af845908ae116c0228b74950702c45414a8185520a0a536c0b1015e2cb2295c45908ae14ac1fb4a618a5a154252ec0211c46076a45ac22d0d59228e14c81da8c9b10bc5708a7e8a6714cc57e8b0107fe100458a8b05090e14745498afb161e178e266864c8a670fe4580446b896211ac54044b586fa178a235c4b5116a11ac45144b5816202bc55c8a5d0a6612d2451cacd14da083400d848903b61a34398845508b22c0c5628a8f020610b42b885951146298429e446b916a0a8c2354ae3859e0c7a566c0a510e22bdc564c03100ad2ac60108ab09573116422b80a901620fdc52e4a6188b2115c28e851f14ba395c25a4573826e11dc13884cb166112d622c845b09690ffe24b8499116a12c42b9849709320ffc235c40111450ffe15184970932124425883ff116a2ae457b847314da11ac2b9c40314a511ce09588ac88d7125c24c8ac9114622d45308495092611ac239844b0032298c343868f0d1a1bcc33887310ae60fe452e457381620fac06783ed0a7a14fc07485730b5a3bda564c4970932100445a4a63841a076a530c45908b6298c0488a60858f0b1c0ed4ac78a920e22538c021019d246e39584dc896b2c9c0488aec87ff0ffc24b849911690ffe24c8497151e29c445984b514da246c00c8a5d01620ffa52ec45908b62bf40488b5e9237246c2588a5c9237126424b8a8f0c02183c25888a30b4215d43b4891b14a6037c563491b8c02183c25885a1096a115422c80c51d0e10b225ac60108aa116430784b1096a23d620088f4896b29c4459849710e22d7c564891b004202c42358103019e19bc34684b503b52b260908ac694e3126424b84910342183c1718ac912362b3457b8ae300323a145384ae38932125c5668af70342183c17184911d0a2b2448d849709322a3c5668b27015e29b41ffc105092e12642358473019e19c4200874507fe228a566c49115712b2624c849709620314540c6a3150129b622c845b14e202445364ac7880a12c4300845508b2183c47a4ab988b2116c1d94a8f88b2116c59f809115e12a0622c845b16d5194e332865294bb10145294a57859e0a02529c6a3151d29465e08bb30ba62d62526c301021219ec1cf4a09970a10bc5cd492b941224aa525c51d0a79282652b843f14b9281e24c8023040e07a24a4c4891c7d247e24481d891830ac41c44881837218bc1d18e4f1d2d1a8e351888115be230456b491b88b2116c24c8497158e024456848c195d2001456d848707f22b6428e891b15a2125c460491b88b2116c1d98491118319342668ae69103220435188c107fa00142018ba5090e2e3428e8005123e22d424c891a923f125c48dc64d099a2e8a48acba50aea2d1a460c40316e922de0908e4c8d03020c792464d874e29fc3268680916b116422d8b0101222d82456c03100b1228e22c845b162a02445b7489781720a12446c0a507c522062018b9e90ff2c140488b648d47064c0cd840715be2b5c0b786a315cd1fce244801f03b902ce21780b28d471a8c1fd8ad88d471334002842f14fe1bac37387270d46192439480b3159621fc5648239090a02dc2e585d3159a0cc43f9487f800a1214119821b016e0c9c2e585d3159a1fce1568384855f14b405c82af05091abe16786ae8e431d343904005918200121ddc51d077638aa002c005174221c45b48ab908b2064c0cd845708b60fe42018ba9172a2b8c0b7815f16fe01162178915075a246a002cb7f15722a0400b8bbd000a0e9c0308ba917420fe42018b9515c6147421780b107da01143248646875f2f942bf426f84663cf2002c8c1177a00145ca851d16fe2e84201826f17522b8c373842f01623c9a137c005172a2dfc5db84cd175229fc55c4005976e23045de848b16fe13341d3826f0fe6068422c819308ae395c1fe8b3715c6147c057829507f22ea4097876110e21cfc3a28b690e4e11dc33883af000a033a438c45908b62d9a427c52d050909be1378871176d09be427826e90e3220443884551752115c137885110fe064c0cd8ae302e20acc4468879115a225a438cba9114621c2456c22f05222c741988b36912f0acc1c1426f975222045de826f111a225c55c8293166e22b41168b1d115f0cc41c148ad975222b4438c45510e210f4439487188ae21c2456cba908ae2204137888d177a22dc1498b371166247c5ca489797522204137888d177a0a845aa426f84de2b8c5d4845508ae2204070885084df2ef45d4845508ae2204428815510fe064c0cd80c502e2225c14482a5166e02bc28f8021091e03243358671026e1d14137853d05823e2244bcba911022ef4151888d88aa115c4a44881912e2ea44578ae3111a22b44408291166e22cc5ca84570a9222d448fc42f16fd225e22a84590ae2225a460c401174122ce22c84571cad22be42788ad8c1218042ef48ab86620e02446c88d10fd22a62a785e287770eec29f488d8c1218042f282b30bbd21fe22a86010c1e21fc2d08459112d21fe5d4845508ae21fc440888d0a9e214642888a91166110c45b48a9887e110445e488d90fe22045a58ba90326066c79681a10c1e115c1bf82ad05c6) (ReplayFast.packedGroup 6 0x3f9e11c8fe6a01730d41018bee978f08e45e34fe784023f9a804cd41045a3272803d0071a5a080461f5007841a080c5fa500584023492801c8d306d624fa800c97111a20dac49e4fff9f963ae27feca3d05f6286a7fdc97112b60bdc4c74ff9837206b44644ff7809a04325b1c1b116c53f2e7548fca97e32fc41018c3a9feb080462d4ff38412080468a476b80561daa7f8cbc504062f527f7c30d05f626c25f9c4891bf52fae6888beb041607fc5f94beb97d63052688c209041a080468844a7894e07e25f5c20317d53fb628f853e9fd7147429f4bed9fd6308c1018bec9fd708041068d16951f06b45474fe99822080468645478c0e17fc2f0854709e125764ae899299fb08341008cfc978f08bc5e34fe7845e314a7f2c22d1a892c5e58b8bd698cf08bc6334fe384723b127e4c48d03b53aee30385ff12fd38ce7e48e32972718b45c98eba9fc3037c7444f939f2610b27d9c2391b3d38ce7d98e329fbf08e46444d39991608b469c482d8c5220b41d14fdd8aaa0e7a7edcf6b096e27027ecc4b70a193cd62448f349faf18b41d14fd58aae0b227e9cf071c953a9e3158ea69fa306e4727c62f08ca393c3524fcf8a9616827e6c54b0b45141e31685071d523ae279ac22d1e693f2e316850a9f933ecc0d881ab10a50fce1f9842c886316b409d844108610fc61f8848290730d8c41c4b1f832a06740348e16905b1d542be47fd805607aa3b2c0e102e9187630e876486c71ff43ff836310591ade58f86b69f8f151c15e435d86b60d744894fbb8c523eea3fec35706de1ff2486c43d12193f160dc846480f7189c2aa807a9f87155c17b839e9f8306dc7714fbf991e0ef464d4fbd803e312a7ddc61d147d3ee629682829477189c3148a3a873f18a41cf4fb7811600fa7dac025004634627d9c1b9035a06cc4264fb19cae1022252c4a5076528e6489843f14713ebe6e58deb077a30ca7d6c35106ce0da44834e339136069c48746158c2a184c3638f991c653d9e01b83b6881f15541d68f67081d3eae26a82249f53019c0d24f27853637d2363c4d5044519463288746865306b409c8f6b0d8e0ca2750cea108bd3c4e24e84c484eb0c5413a467d86021da2084c10911b20d544d0410986ce0d4446e40c78c42031c221810889cb3c4c33e4461832a139220fc41f173d04260d384610e2e1c5433b8e531e4e04221f8c41d07e13e9e474836f13d13e961ba88de9abb039c0d982ef1ab93e8e17b80769f43389c18e4f9f81e60c6473e427584ea3b92076c55b01d9160625b84bb127d0fc61f88e708afb16042f5857c9f3b06b43ff4f9b81ea10747914e238aae189c7114a8f951e117a7ccc06504492e5e0738b96997f0c3c65f4f8d9f1a10b2777c0e70c423bba7cbcf97061e0c0c4354f9790de0c244d14f95816229727c9c3f9082d3e461b788e69f1f12ec1e14f8d87de29ea7c5c33104453e2631384649c5f09cc7174f7f81fe0b9a5aacb4b16aa0ef45864f7b836606bc4074e558c4e264a547ce55151d3dbe0c584388daf110c1b786d68a0b06cc2824f6d832a0b9a7b5c62b08c93d9e0c283cc8a0b18ac28284649ebf18ac7774e7b9cf60f0a7aec0ff05c93d465e38c65077a31aa7a6c677104d29ce53986869e93006c00f8bd69e8f32945eb83bd19253a1e1be85e481db03b47434ceb99d60a446b24ea5817e3a923a4c1ab06de1d22382c7050d993cd600f8f331ecd000600f80011e672c1c0ec4ce399c60ef467a4f318b3a1322083c0c7020d2c365868be905223022796c11b07953ca619882ba821f00840ec410b821e05ec0854f2783020592789c6b90595118e31084629dfb0cc41c3495d92e60bdc4ae4efb8622227277bc03903f53bb6432897305ea2572771c62700f53b460a8834c9d9700f40fc439f873e3ab63aa857e9d4b0ccc142402f806200bc1734e9d8c4e3a5e0d984649c7f38fc4db82eb13913a5618089349d0f0eb4752840f0dfa1b62742c3f914f524e649c89369cf71b743a84e63866e089a49cc3ad127132fe0d88cbe837f109c0df4e3f85e20c0c4d84e23835a01ea6aec0c71e99351e1d6840e998706e465f40e381720a0a05ac0b501c51b5e74b8e4f0dad32fe3178f070dad0ebe2ba8df480f70ebc23240778aae15fa000c07b000201da390c7210afd141638c87370a0926f665f836906a226f265fc9b906ba272a5f2c0bd05052f6e01983b6977b25dc1bb88c89773034400480788d2f02bc34b4bb79286230c1b78934976b00341124abb803e2aea35dc4510d7529a60d78eec840b08145344aef80422bba413c1af104d118e1ae8462966302fc5984a638912298a0fec01f03f9228e01088a28b530e4c2d44ba184662e824a4c36b1d751c4e00d8948884310843894bab83563b4236bc62f0dad2c262128f488a6714cc5844ba987060e245d3c14506992e8602f86f6973f15b4789449f893a127c30c4b2989462ca2165c55705952e5e02682f91e612e5601d83b496ff06540c6816e96d700dc0d24b69853e0a3c6604b67862e07da5b2c49903d12d565aa8293052233925aaccbf054635725a5cb4b1ade0a8c6614b4b85260a4467b4b379d0607ec0788e9c9663066c0cc8b1d8a5e0a123f4c1ab036a06c43f44b038e161bd257dc4e901061b4c36886670de21cdc771809a942306b43178a1095e3136c30f850a95c3)))) (q (q (ReplayFast.packedGroup 6 0x188c7a249f793ee40ba845c54d01be0c6c15f4165835604ec0b245d78b5a188c2eb508983361862843c23918f542162b182e0a10705141a246f181621bc2840c3df09893cee24684cd1e76077283fc6570e4e29fa83ec2a1053e33ba83dc01b091a29940ec4e5f84e60b8416f86051cbd3f3630285fb0b4533163188fcc938318ac82084e913811ff624d87fc997b32f46624ff5841a3fd283cd00717e2174c5f6507789d23a9a276cf1b08c613b2215c1c308551d8e31a8e3c8ddf0eb43778762a0eb06540c681708bd3024c2f4506f8376036c0b84f8188323e02358d0110d613ca679482be9ec712a42b68f62a08710747385037888606b46fe502b8c6240aa7f5c30105de25523fcc6d70ff10c261848946998333bc1498cc09fb3158c7a54fad8c62169a358c93d126a230c36b89428ceb18342ff85a6875f0ebc6f8440d81d2043433a840c88471ac4138441381ea158421184129f530bec4f84f89836e3e2277bc0f31ded1fb67d48807009a1fb27d4c04b0092215a7bfc56d1efd3e0631a84689e1708040fe4efb8a2e13226acc00d0dc532f614982a1054632f2662ccc505220a7c6ac4cc599c20a3c6624ec58ac6410a2b2cec503b10d7657f8fad06ba24121fac4590ac905f629782868297052c1fa8436813b0ccc1434097812e05f404e419f8c4a1b3c368874d0e6e3f620c8c191033e04ba72fc19506912806311813b08822802570c1b50106397c5704bb583ee07d423c8bb4992b08840328fa898db0c347254bb38a9616925d7c57519292c1e1158c6c80e3007c0ee8b0700e12e461868efa917f22fc1858a4096f711e42604b33839640da171c56305c5190632081e8960b0e5c56fc25d07be096a55ac48d14ca07f253ec393072a0a9c13f488d8b22131a43fc1b1036a1fd2349c0f3072a186476b82e7062a0d0459844e3899e138a32ccf0b1e79191622c845b20dd009655a801f1fd619145c8851708b6009453e8455111919165bd8645091a2eba322cab5003e3fac0ec868f0d161974395806108aa116c03a809507c63e045d7402596f619145d9848f156a007c7f5802517220804582864b89461a4a012c061074e009400f8feb08aa116c0ec86870d1e18fc32e8b330d4601d404a90748c8b1914012c45908b6008c012887e8c8b2dec55a83a700c219145998ade8c8b007c7f5845508b6192c322868f0cb21c4c03a809520ea0012261c4a30a2e130a83ac51707c52b7e2038ade9fd72ad411c8bae858f123c1638fea966702c40578b329723001410180d317662e4483a82a3097623ea83ac6a315692e4628f851d16672ccc4598b90a0e714741f64a7394e60762838c39709f618625e4cbc905262f62837c4a1076541ae0a7906aa0db05442e38348a0d7052c00a5069863604ca2dfc5bf0b86120a765c24b1d951be637c8744a0cf017c10c4709878a1c242224f8384163e0a1f3c51d089e11441f34445889e11342e68444878b114c22784cd0789419610588a29607057c1f48b03088d418e0af844687d3113c22880b107d141861e387098e4e1c2282fc0511cf9417626683ca89cb199479040ab815a02ac05784e4a0b70e542b18618876f00f41db505986fe179a25fc4bf0905415e2b085a0a0ab04ac0918b54895b20240248858876f12b41db4e5d9cba07723f7c04d00961fba78ec3391e39414e297828091f7123c47d5051875a291248cc3ad123114a625181fa8a4f14a4293861882cf06a41bb806f02cd413e2de834c9d9b06d41b68e10968f06d4766424988523d2a043c08704912d165a38b4503493e1e3178f86a09b1b4c38d8f3e9fb33f642fa857ea09718b47c350498abe157424150478746061436786771e3d3d160da8f44a08b0c6c264504386323b5a7a2cf4501353c7e0d78f1e9ebf01347af50418c563cfa81fc6310bbd40f61878e4aa0770ecc25284a90c3118e6737816e885718e42158468a07312dc4a650378392095a780cf0105cd40d61ed903387ba0992818c037076940be0da8e109fb318947ec440f89d2189425b850d0e6a1cec37f840e9c4303cc09646f18042076c71080c8881f1bc42074a9789d23ffa4d0c9a1152e26ba816c03300ad3ab675683a2a05715242d0502983663daa7edc6251fb5409e2a785e6958b15245624fd38c523e1e0dc8fd29dbb12fc7284df381e60c92069c045000903363168edd0739000e0698003019937466f983bd1ba1127624e8f86911f0c2c179888ea04b243c51f8441146d0eee24783ba840b00641024fbb8c4e3eea51dc6251475298e00d8a6283fb12340fe42758ace09d2767c5bb1d9d3d762b68f5c9d9712b47654e7f86fa39fa27ac4fd09ea0972811cd930406343220bc4170859349610581ff1a4934561018d14a043343c1018d989a7334e4631c23718c53f967f28ca498c708e41178c62a03f18bc4ba5009821a19ee33d839a894f00c42534439832a10e2004c15f01a2002403941ed805607b2633cc672011407618688ba9ffb2f0c1068bed17a63fd40ae8201195d288e7fe82f3061a288a5f8cbf1041a0804694501b94360be444d4e79943a0be444e450b8c5639e42854fcb9f963f5a7f3cfe7178d4066026889ca02f08d4636501581be04ca809c93512820bdc4985011926a215c1878940a01f403c10481ff17e9403e60b82011a254036640822d1a6d) (q (ReplayFast.packedGroup 6 0x36c7488087213a1e12043c08707ba03340e681cb01b63a443b783d90ee1033612081cd0396036c74880cd1a721e9a066c34704860904043823d0276113c00881a9010207340e580db1d220e440e4864f0312033436586ab0d8a1e94817839b0b6a17b41618756839307340e484e70f4a3dfc3d680e906a1139e07383518ec61dda1a3c243010e036c1a8823d068e1eba11ec1a9002202040e5806f18c608f21a8c0db039a072c74883470f9903360088081072207340e4864f03121b2c355902f073617b431482e9048e421406687d0868f18d47814243839a072c06d8e910f960f643d4424184820d541af87a8848307340e580db1d2242743e5408789ce021c0e681cb01b63a4484e87a8810f139c3d88781035a07340e580db1d221e9c09c8351048609043d480110d4a1b2c354808707aa1eaa120c011068e07340e48f7f0f5a1ea43c686a503fe080c36982411fba1ed21a3c3470f49139e1a881cb1a7207340e580db1d220044109878306d61f2a1f0c2930a3e23ea1a8c4e7039a072c06d8e91002208fc3d487b104b6097484e862f06a21b2c35483e089cf072c63182590396405a1ecc1cb06be34e21a2c3d908860d121ecc787087a1e221a2c4410fc9036e1a283d901b607340e5836d06ee1efc841878487b3036c0e681cb0fbe0d141a9836b0fa6420c3c5434584b2036a121c011047e096a06dc34501b6004411f87a90f6e1e343d387b10c460d5c0dc86a50d9e1b2c33b86a902a2096c121808707b1090e354801104860f8627783d987b21eaa121c1cd039200440f087a50f62113412186850aa60b9c17080e501e60ba47fb877686a307340e48e11073a1a940d882e90f361db43bd4345802208fc0a883e104b509060088391039a07240f082410f4a3dfc76287ad0eee114478b4151802208fc12e40db8f6e07340e58345028a1e0406d836f0f51036e00880db02a20d1e0f0878c81b7036c3d241518392073468081cb19f60d140a283470b56054419387a90f1a1ebc3c082f3088206ac5008b8716b6007c149848f1cba086a12cc1cb1a71036e0e681c903960d1c1a286051ed9033610987b4802340d406d87d706a240d406d81c90c3e033412c879b09ce00440e580571fcd0d4681a80db0392187c06682590f36145c0088057200d03362738351206a187c37e80db0fc207340e487e709d20994052879b0a1a06c43bd8607019a0ba43b6c2f31d1e1f22303c0db206a1e6c0e481cb1fcd143681a861f0dfa036c3f084e909ce0d440e481cb1fce3ffa273d03501b61ec21a8c0db206a187c1a787bd0f9e1f5c1a987b081b7187c06d808d1666139c1a787bd06a21ea43e587bf06b23aec3e3435186a20d4c1b683650fa63aec3e243518f4e0d5c1a887b71d761e8a273c6070c3e036c0468b3309ce09643b687b30f5218ac35286d10e6e12e4286476d8c0e187c06d81c90396029412c847d098a42ea303c61f01b6023459986070f1a1e5c3bf81b91f9e1e5206dc0db0ef2036c3b681b71c9e1e5a06dc0db0eea12c428b8fd10c3e1bf43b987d513821f6a3bac0db03922e9c5f582e919861dcc0db861f0dfa1f5485e877c8463349481140db8c3e08c40e681c90eea18bc7e2871f0daa392c17482ff01b642143c847758eea08c23bec7db0c56410438c80fb0e6e3b223bac61f069e1ef43e587a90f7e0d643e3854b0bcd08c630f86fd0392072c3be87750ef21e4c3b987d50fba06dc3138f890e3203ec3d48bc7046226b23c9c7750ef2187c0dc862f08ca1c7c36a8e4b061a0bfc06d87688ef3187c1a787bd217e1e5a3bac77d039a07243bc87970f3e330c65f82e905ee1dd474787928efb11f450247798c3e1bf40e48ba717d60ba466187730faa1f7415bc1b70c4e012c5e34231846233f206dc34f039a0724174830b061a0bcc15b80db1d1e42143be40db8ef2036c85247918f220bcc3e150bf8f2a0d4c3c650bd8392072c3d485170f2e2e9c85dcfe7200d2e9e00880568f3315242d2477f82a21ef45d38799069e1dfc21f8e8aa1730dfc837504fa09e0e02766c6231d9942de0418f44a16b03840b74d139a26080c6cf4ba7839a072c5d34afb836a18b457d50a5869e1ef484e87a90f0a0d7c3e5509da13a1e041aa87a6a13b0d4c1b587829feb020c3764d47836a3f5a3e0c1cd0392072c0ca81971e011efe3d487df06c21f2a3dec1cd03960d141a381970c0e2cca3ddcff51fe11ee60ce82568f430d5c81746fd812613f4599461f8dfa1e8430f8e4f0f791e863de81b90dfb40d43df461f8f421ef41a9836d06ca1eec3e086fd0f71175e22085d68bab187c26d85d482a3054485246fd839a072c1bd8e908ddb18a47a243cd875a1bb437e83cd0bea351a7a0d09d1e8142ce3138076a163092c12e4889910a136c4444f639ec63b5a857c60d0bfe167a856c55f095d2e1e3118b87073942ae2e085c5097d42a61c483448ed7126c3b550a7835a06ac0d48834a14b07340e585c706991fa63f4839a95f72bec7eb50a38daa3f5a850c0a504c93d3e3158f4ea13f158c1244f0783723c1a7e7c3531c9d3bae3188fce978f020c7754b17978e2c5a84ec0fd0e0d426e2b182e4a1330d54708509783623f5a84ac4bb05f63f02659ccb3052632e2849c30506221da2826c621209a3b32783c6211e0e0e82848c2f71fa5423e0ca8130a11b) (ReplayFast.packedGroup 6 0x77c23580050946131427f848f09ba13345ae402b8722001c0158b81089614cc002444b8c96001a1ffc4f3000d01160ef84c301a500ae1ff802b000a001c27985710b260e4420483e5031222cc304860115b61ec40aa81610bbe0e245a9402b800e0e440ef84b1008a294c2048ba511660a8c01543ff8722001c22583ff08e62e942e68ba288e7077c30b86090c021dbc26380d287ff1534225847305620ffa239c54d090e11ca29eca8b0b9a2a12015c0050912294c1c88b2f155e00ac057815f09762972225c44b05620e4415982a50512001c56d853d09e600145d28b2f03ae02bc3a287470ce21a445388a63020622b453c453d8896121e2b882b107220acc144802a8897064c0cd87ad090e14f4062816102e2112a29ec39115b6038424387ad0722112c0b18aae8a670ef453c448787222d4a239c39108b2115c7d882bc8897116422d891912410ffe2e88a508723001c239800703be1034002846b07220fe41de83ff151629dc243851d14ce2a142f18a74881b145c798439183be185c30486010ede223406940078722001400383e18b263bea1c8c007008a080c20083fb02372e345d18aaf16ea13340fe811b14fd09c621e88ce842f047c02d418988ae11643d18e570f4a2b62015c40911662b6c557815f0f61001e0c4802b000e1914568840316c1075e24782931fd90626015815b82b62b9c2018ba282b7180430485df08b2115c22d815b08060fe457485cd03124144527418995b210bc56b415b8c0218242ef8ba508ae116c2e68adb07fa056c3d4905082b7116422b87a9149d02b61d68a48805700ac055c48d091e2f02015c0c50c0218242ef800700562c545e080ab11661e8c0568239158502b64598b3d015e00840ee868f0ce202b406840ab8042031422a845908122e742ce842d0162040c0958a8b04022bac144829f0f422d6405581d90d1e19c406580ad82be2b0a055c22f115e2c8a015c0c5000e115422c82a300560f94058851d08121674216810314e219ac33886f30e8a2a0c3b08b8480570a8c01086010c12177c0158afd161e22cc57680af0a3e1d8439f87450e8e04dc338869104e20344722832702aa0e1c57a402b8546180430485df000e02ac01585cd015a1d8423a851f1d8e062455540ad8b9a080415180c505d21cfc3a287470e8219c4348872b1c7202b40ad847509ba13fc264859d081206264598a9882b719145be802108b2115c0688a7102b6062454f849b08ee13345958e5716e502b615180210e8e1a440ee822f0e8a19c439f81370b9a0804057851f0d2e034453881e503c6056c0c4863f00ba02b20c4c459074a10343f140ad88ee15cc2668b18805719141518021018a2e6c0278b6d116602bc28f83a50056126c05683e10a7a1cfc09b84770c7e09c410b805d0ae62c82056c5711df502ae151802103b61a3434587310e5602ac2e68b9b07f22e8a055c53f0a8211d428f8571009e137427f84c8800f001c299404f88b2115c59d8e571735008e150823703ae1a3434587310e5614fc23a8e60800f0014244800505d211640c9819b08b6080c0038ac30d46057c062816f174a0fe45ce83a901622ac4011804f01562a2c4388b6f11960eb446640ab8092000411c8bc0809f11544298cc31099008e00f81030256032c545866d0cde008c32a868d0c8e013c03581d8800f001410182e9000e02ac5298403155d02ae06282a300422df40ed8aeb0d1a040c39880ab07f22aba055c45508b210247c28aaa800f001410183ff08aa11640c9819b08961a8c0af801f018a0a8c0b78a5d03b6001c05780ad0d0e1a3c34686650ce219743988b6503d6000c0048391010206bc0c480ab123a27342a047b7900a200421e88028f6b3dd418f47b39cae2d0a3d8cba5165e123c01080af0a3e29ba3d7c1230b3a0c922e8c5cd0ba22d5a3d6c6090c0222a23d5c7ab047228223d5caab085e2a923d4cb75085e2e323d3c00d00ad1e961518b9c8f471e84574829315951e86151829116791e7e0b08b508f371e1c50747978a92257a3cac2e505ce0c5414247938c423bc23c8c2a3189d1e36654822d1a911e2e31884ee8f13037c834478791f211045054247848e17cc77c409980de02623c2cdf305cd1e0e1518cba8f0310a42d2477f8ac2168a3bec1bb1d860374847470588821c120b3ce5302cd1dee70b812e807700ec5b5477980de3b823bbc1bd0eeb253c0b7477383763a240b647718e3e1b5481e476f83be3a0c25180d28edb0dfc0a3906e8e93115c2c1895f0c3111861f784611e451c1609d8e3b0e0a1d221f6c0b107d91d5e23e84a3094200fc00a433b86760e1237ec41908d2063479146bb894613121f0c8fb07c20a8c56546ab8b9a11b2342c203199d193e117823918a518d621f8a1084b733fc1168c5c819b004411f80cd04b5187e0d890088c3b18141a646159efe0c8a303c54d057517b662a820318fd175e0cc90888b6b188c3d0450d86de175a282c557212913be2dd85de89cf12247c143d981062d1a11ec24f04790d463178fc4813b02fc04e43478912419212cc0f120bd090e0dc887e848302e453e408f847e00440474009803a002211ec4d50c29031e1ba80c6839313a42824189871e1aea0a8c1a70c39036e3148fa2819b0f7c0a84087810e036c0ba84070bcd021e066808704b21e02066c1cd0396))) (q (ReplayFast.packedGroup 6 0x235a3cfcd7b0546331a3c8c117024e032a3c3c57519191dc64a780ca8edf12242468ca48e8b06f40a2816e8187065c0ce80c28e8318c4396ce510bbd1c0e2748b928df3153456346ab9c2e38d2351ce3f133e268c17b87688d2f0e24349cefd057519be336868e8b7f16fc21a466d803a19c432e8bb88cd7362c0af8c788cab123c0108b768c8f39043554645891a123c67c4411803e3ccc30c40f981f2104230cc01f154d185e28e87028c27184430185a2808b08e4022460f8472133455a4609899a3cb2300c7911951178e1518dba8ba3069414145a9870642d41c345a78b4e324c1168d3c8b4f08bc11c8c648a23144478943438686089a2cec797031101e672680a50a2e16741f1400380c2057c00e807915a6000a2cec3db085613222c1c48b0b9a1aac54a85408ae70e4c85580ce81a302c40af801d04ba19ac068453d80c2011229cc2370a6708d464e409f813e032a297c0dd0eed14ae66082a3052235a2293c38103ae0e22271c3531fa113860c78ee8898f0e5407980ca89871dc474e40d58632427a047c0d5011d12fe0e0808d0195127e02381af06163b9c6a3448787de10d2239c4f90073023c12b4035807200d4065446b8a2e428222dc0670195041e0d58301020d00ee70589450ed20bdc4a34005800a00ea22cc00520a502d600280b488af00142704129800a04a222ac005192905f6002817c8897001483843ed800a1a4a1ddc00516390e460028526868b001481d42fd800a3a8a162c00520b504460028110853b001459b4295800a127a10bc0051ccd075e00285a8834b001429741a3800a3aca0d0c0051125066e0028e828327001472c4189800a396a0adc0050b05046e0028e4881a7001470f40cf800a1862065c005034902b605282168157145c82240918d2238e202cc0311da9013e7ac87f2808b38e4015c01f1eb1009618d8e4c801311ec2624005800a0092003c013044d0016022810308aa001c02c8459085a013c0038009000a0ff40564007808a040c048802b11660f94004860f000e18042d0800503120aec3b483f9122902462008090815327ec4fe843d1405024600480070c1e068406981df05ca0fec00380090c02183c2d38a53008a013c0c9819b08ae05bc55787a902be249417e8900809f01140818009000e180422a84590c1e23d40554045800e068c0d081930336013c022840116890116004804f008a101c5294045800e183c0d08009009e034c0ef82e5000a080c24488a305322bac34780a90ce214ac53680450a5a0e42027c009000e032c529804f169e2a6c048866f0d1a1c745a6404f8012032c52980050912082c14c834715de2bac347868d016219c4398800302be2b0c2ba85410b9a013a065c009000a100c1fe80ab015b082c08d40ab800e068c0d0819303362d12048c00708b2115c0af801d0196024405887b31649024600380af019e0a3414a8b4e80b3002400386010c1e3dcc2d0402b8012001c300845508b2183c2d0842d08110026004802b0806001c048805901562a1202cc0590056100c04880ad058a075c0ad8ad683af002453a415b800e04145a040ad8122002401584030802001c29e80ab0b9a2d3c0828ae881572b9c0828b4c812300ac20086010c12177c0c981a10806001c004812d08aa066c22b816f10a101660c981a10056100c0038009025a0fe420086450c12180422c845b16be2b645a18a77020a01642ef88a7075a22c202cc02b07f210045ce85cd17350026015805907f2100c2008645000e024459f8b6f15a22d7c57b829d004200240ff82c6812300ac02c815b0122002405680aa81230084003860f03420b9401583f908022d0c3d28b9d15fa2e6c24781ff0b9a076c01186870d1e1a343458b510cca19c4398872b0ffa14fc2a081d70122146c17e8b2d163629c419880a9050d056e015840102b5016601884f308520162056c2c50056100430086090bbe2e2c058845508b6147415183bb0ec21cfc379907307d610fc05642c58056100430086090bbe100c322800708b2115c22d842f148a293c1d68b3f16de2b4414e851d15061be43b040ab801200ac201840117822b9c1dd815f157d00260158401015600ac2018401000e00240818429058a2d3c574829901622bac0ff84f316290b1600385cd068a02c415182c515d62a6c0ff84f315250d16015840315cd0b1600f851d00560fe405882a31cd2033c33586f30f560fb212ec7270de61932004c02b08aa1164216857108ae066c201819302de0d1420080070c26068c0d0860f00b60b14456809505ca112c235828905760afc14383270662095c0048473099612fc12e40098e7e292c33586570056100c2008ae900122b0a239c02b0802191434f847315862c8c10d8bc088e70ea428e85cd08ee2db424d8b0e88d700ac201840108aa115c1ff82830f45112e23d908087ff1e1c221843d11ed0e4653880a914da0ab41414091845e138a022ca71000602c43cf402b800e068c0d0819303362d14325864516c22c040158ba315b60a6401081ff08b2115c2468fc90d0e19943fe82c3165e395c5c680b114ba057c557402b818a19145b0840702b5001e015845908b6001c048804516de123c0ef846b000a0ffc2b8845716da17341c8872d0e6214e40eb851d164e395c5af43918056116422d8007012201145b78b6d0b9a) (q (ReplayFast.packedGroup 6 0x123c6fd491398c6244a587c33907052c1e16883330195253e0e6894e8a4b18342924a21817a288256cc85b05d62172301c6110c061682446c88d15b12c061828fea95fb07c48564af7928e3e1c4a54af5934621ac185892e95db3ee42968a01817e02f45008280913f1da425d903891170c1417f886e90cf0c1417f82ed111519f674a88568613227c4338309061e19f2184c30912e92bae2ed8a4895d30b142e04ae786ee0dac5014adb858a0c72446c4bb111a290256cc88d12e52b468248cc494df063c1e7489586160bcc44a48f19932057467445558aaa1f4a436c86d14dd22fe45f886511e225ca45fcb91117d2a7e23c84c490db21b44d882f910dd1ace15f86b305752a0654f886e949318142fd859e92af217c4ab82f512d523c61878992911b12e425b89748f2b188c85b45ff88ba17fa2b9c6370ae51de61b587788b8703cc3ca41098b86042225fc88d097d170e1b288f0890f170c24349f78a5a2a020a7c14f086d14c62988a4880c7077c03141a9835227da526c1b114992ad611c8ab48c7306ec31c4547810e151a538c29f0542334a507ca712021136606684d8813b0aec04e82be91f3283c568836906de23e2569cad3113627f4182897095af0bfc18288a095a72b4c18082ff10c52b4e441830b1295290e4b683ad12d524867dd862114850c46569892106160c4451e4ad392e2263c187886295a327f41ba890e941f24a451f8367141d288605f80ca922318dc2d042fb92220bec47f495392c6254c17b89688fa7288445045558fa621a21cfc1ab1f860e7c2aa895895972da466c82911aa9136627884d8956327bc0f08a1e9517388c46f49bd8ac23eb243bc3691285028e7cb88770cfa272204fc0a3013d0fd61fa80ce83f312fc0fc49a19dba064a43cc9af1562268a439c9bd13410b8e1718872897f2a2c7d289ca85c721bc43c86d7108d07e617189a8806b3bdc0e08035097e07e254dca9b13892b1e15d837b050d0c1e1838abf13912a4e549886e93d7110c4f5486d86160bcc4364ac38e3618bc74b4abf85fe0c343b44ab186de2362557c0a5025d17862de85e095570c2c7c34aa59f0e278a54fcf8710e52a6e7c889e49533402c1069004952721e41b7884695170da41b388ec950b2a14105820918452a166bb820d18152946528820b03fe345a541cbdf040232b253ec62907390b8e4d189af0dae236216cc2b5055a0b641714a79a09e0e224dbcfef13920bcc4db4a77885a15b47c94a759b260834608404f803e013a538ca7113920c2c43b4a71861a0c444374a6f926a215c17a893094db08240ff8bee8337077c0fb806380c6066a533c9a91f0e268a1d3c3a71e752976437804d1269294e3a2838294a3341c1018d76949f30841068dbc80d3065403480f694972234479836d11f90d7e1af88f294930d0405f828691e30d4c1b588f0948b0af477f8286944325dc17c8a209457304c1068d9894233c243ac4a0b81ce187a504c86312e20bd44ad4a0587120e1c3ebc2730fad227e8498a0505fe0c1c44f4a058ed20c44186887c894f13dc2534a018726032a01dce0b007527ee2a4903e918f235446382f7119127360578aea938334d41178d7892c308bc11c8c6a928b0ab453049139a7208d458345398a7232123f2c389070e0a943f248ad9a6e08ac6bc48a9915222b44828361122524ae467876b84122c5a1d2c3a50ed5248e1048c368a6714cc6dc4921a03a226a3aace4b0eaa42ca48ecbcb0472305a48cc2351901245611b823918ed24364c88fd112ed241e3d1905706891ea619287a892030edc1d98b951e8523ee7bf83b7173d23de1db8f7e90cf216442e830310cd23d611c8bd08dd330dc3748df0807700ec3b4830d1f51233e8068239045e3182466d0871b2922ce20e870091632fb411b900686bb22a41ae48af83de0052456c35306da241a454c36b06ee0d7c51548a7807e253a2f0c6330bc1224e1c881a5057922361b2837106e6244a43fc0671cc521c610f83310ace0b9a3f3c0130441136626c8482852b0a5426247b380ce089a3b0c21f070d1ace13983868bff24ac221843d124515a630685ff0b45046e1c980cf023615a2292c6050fcd108e3598d531b1236746c780af0166149421146b38f6602c428e83eb0df61bcc359873f1c3a35443b08d4e8f6736346a68d8b015e147c3b08e071c3911563d98454901741242cf46078886243216cc2d90c0d200615587e3070d088e26b82228fcf13642b347e58b8e3b421a6ce8906990406006810084470ce411143b9993615d464f41c989b60722002c00507711f8e0de816e8fc3181419a82e68fbf158c18b8eea8fbb18c416247db81e200fa3eac7d50fd51f5e18a8ee48fab0bd440547d385ea25822e0c19b03f515a62e0848287eb0fd42b484828fa33efc5e847cf8092226a3e6c1b30fe117162e284828f8b089c23c87c48f4b1e9461b45678ad6159c2414397847e00441cb821d066e385c065443ba0d610ea3e5c2270f9311fc14347c785660e223e2c47f0add1f0e59c8b548203004c08047bf834a38323dec33707011ece19b80ca8f63162c2cd80ce8f5b0e5c70b84be8f570ddc450408f831e0674047812c8f533d7421644179ae636dc2ba8dba87e70fcc20b47878f0e32223d2c10519d905c60cb818f02e11e8e30285fb0b411e865de836b06da) (ReplayFast.packedGroup 6 0x203a3fcc80d101e1fe4409486b90323e1c40e4869809242da034c19d00d12166497885912a1219e4c88f8712ed0dce1b9897706ca2542257c5bd0701046e257811a90c30d841b68a2486e70dcc1b6894690bf110452a485986ee2312138c44304e11f4e456823713811eb656382be8c8f10fc44041dd891a29940ee45c998320a8c5ee4569891a191c0ec4555874215a45884507936e404a261c4b913cd12a63e988950aa90c4626b85c880030004188903287733ecc63f431187b60002155c3b7095109665108282842f07c476b400180023bcc000813304b20ee415582170002099473e80f3062224f44a0893f126a24c417b904a8623000415582651cfa03cc09984c315be00041558265038204cc188850710b10c461558001042e04cc1328e7d01e60c42155c3d30556096400081330773101c2d242ab800204cc06e8adf09ee000428382ab04ae08fc10b83b707720d3c39ccc670d2b24f47e889348773096410b80010266244c188893d128224d45cf8fd30fa224e469d83030e72373a155cadf049608fc12c8001042e04cc42f82ab1d1e1eb41a788cd1c1600ec7fd8695056a3f441dc897490bf096410b800102660c447ae84a90a66250449c8dcd1852373c68c848d003612cc7da8a7286230c443d6c93d128224d4848893086230c4439b45a99bda08e464c45299ea626b212ccb370002096477d8f9f0a5216a428b885e8b53072c28b8a9f1df6412456f8b37000207040998f9f042e39ac3d6821d01be3d2c20385a90d4e14cc497485b8c0a157426c4507831e38a210bc21700022c14735850710b5217e789854090b3037c400c39707010016250800485570aac4554305860a2f2a283c4a3006a2cda183cabf060e268a261c8cf0623037c01d4305841a31fa0e4c93d1f0e24d2000c001060a2ae41828217039224f442b8941098624d2182c4b10392145c26284a310b624f442b893f036618ac23283050e2e1b6c1e183d50fd90c1649e893f126e06cc75741c98622000455c885909620c44182800110b62334633853303962a7c43f8ad104ca0d3c1ea850703924214139880083933bb450485550392255a42dca6d1fd112a67ae83b3172a12a4172483da0ee232a188c85b060a085c6338533119a20241a7883d117e1d3c1888f5d1fa20f544ba896b081e25b21dcc23907711a566f88c371a4e298c34a8a0690b70c14264483d860a099227ec4fd10790c1600083050a2e2ae2182c30510b32024633421794ea082c10b430587be145c54c88cd062214cc1a78fd112ea2174182880c907b024c12b480984962b7a3fec24b17691fae113854085c3159c1704737922a2464599428794420a1a2a0c2650a822b7a2eac209187d150605082568a771aec807446f8a8211bc29d456996022b62288c24f1f5513ce1b48cc28743219c1d0887d05e621ea1d0c30b05f227c2145ccab04022f7210fc4411079085e1048c3481472cd413240018002085c0518c1109e6217a10bc00106122332000c217043e00046088d930fda006c38980950d1e19746c18aa718f5000610f821700020f7c5954001843e085c26284a31fd21284251892f127a215c49f862b182234346be801b009236542468c7b03b21a1c00086651aba1ff210fc8cd042f085c10f828b07421fb4105851718690e8610f863707422fac33a8e7300c60b140fb824b18cd0e8628b821e85170f7c10fca6d0412082c35d8c34842f0e8410b821f125e15242b4421f8742085c14586751ce619f428888630fd617544328637166a0b142b0885b10c2087c3f545d58a6a410438a87190e861cdc40483730baa2bc2288ce730cea14d47bd830112e2152458085110c6e0b12288c97706e621a2145c3a1042e14443f6828a8a23085c1d0892305162164024880e851716345828511052e0a64145815b0722307c5f08c03066a225a42cc535060215247bd897706e6145c43443a187be085c435892f129621644a681b31ed61c7c36a83a10a9225421d0c3a1128d21ae10b867d10d6248e431880906e63f4442e486b8a6a0c044b8854910d60dcc4bb486b86020f7c0d9886992e625dc7b584db0e2a3a9c3a185d58be61752404c54910d1085e10b880910d613ce53a84f31fd121ae6ca8c11210e217e3f6894107be16042648d92860b189c18248098612085e10b8d97182236442d28fcd207e36542e6880907be421c3f64809898a128c7f489951322412c4bb46139826173460b4569929620244a888590c420c160248a69047230da10fc6ef07a6217a10bc30510d63f3481f80cd0b4a184c1c18265042e2b7c31b90490ad2087c5d443059f9a19f4435903f07be0d3c182889d124622241858a0309b627fa44ec94b1fa2251a182c5a509623c9c1ef838315ea0c1417f8ad709b6227257ac3df069e0f546338507066242c48428b008a0f21a4432886310be217426d81b909d2141a2b4c6130ad23f341628b2c90d72cec2998c1115ea21ac026892e967714cc33e4af59ae60a846cb488b94420a1233ecaf5111619f259bc51704c92cce63b82391af12cbe6e483bd1bcd2cb62e8817701721022595c7ed18212c9e6598291054634ca592cd63052233a2591c23519492c867c389c6963b326c11c8df0915322a458dcfdf1b8514e679c898e8a6714cc11c8538963333b41488d66808b326c0228df0962b))))) (q (q (q (ReplayFast.packedGroup 6 0x273c20789e282ef12ec25c8a00825f05dc0978a3b203d06462148427083a00d40c8808d15bd064608c81c1047a0d3c1ef9045062a0a2409582e9160a1ff4065833710fe0e1c26585b90b96257c067861b02ee1eec763900682ef04bc7fc8cc3111a25644ba412f931e23444b8898d096e0e7a078cf870a7103be07881c1014a3b640778e6f098e1c040c8803507be0fdc09784b11e260024264819304b216ac65e89ab134e267c4d184510ab60e3c316873309d20f544d2412f81e20a740e080a5025e3b6407780871cde131c01a83dd0bce2c7c20487fd02ee223c836828e87ef03bc29940f1853a0704052812f1db203bc0438e6f098e0f7c82280f1163d0d8e48987fd11610a7614e80ef006a14cc1b1892e853b03bc18d82e907be0a742998941118624fc49a86290356178a14ec3df0a660a562c0894081df029414a83df208a03bc14e81c1025e033458f429d83823b6473784c701e31ff454c40ef814a0a5414482a507be4114077834f07ba1ce2077c1c1025e03c40778e6f0e023b6401a81031bfe2b7c1ea8397076a102414e86e913fe0e1c2e6848d1d560fdc28d853f0e8e1a447e44543994e2a846fd44c192c23f92240c1db1f922c5214ac1c1014a04bc0788ed91cde131c0c8803507be0c7c1c483810c6216f42e0829515be42bc1cb854088570e241c085bd207d0a766748deb15de358a0fac1ff1a5100d62008407006a029409940358802101c01a8639006a101c0e08051019a1dd20a7c8e510bd00d60528401080e070401a85430a9a0c644a5842b07f6163c2c985d1029e2b2c01a854d0ba20e220a7c1c105d2040c1ef80cd0ef6053c1c480a9053a07d443b40a98f3602a482585fe806b0f7401a429d949e355c66d8aef1b7901166d68dc30a7a322201ac0a507be00d482282a908020fec2038103008a282c6f5820d1865011620084071cde0fec21b8401080e070401a82b3010e04bc078870107be411414485d107f620f41ea83b5120e1ba402285d30976253201ac5d10802101c1ee83df1d3e13042a884811ee22984174853503820c7c2b3839501e600d4097819700821d744fb883d053a1e6c67584bb1e710a7614e85fe941733a46f28deb164a02c457949f789922c9444f8dea8ba315240e084010a9e101c18f80f3155d01160e080950ef60174022429d896e39ec2be41f59db2070473784c7025e03bc4fb80f1032203345f8877b1dee0a740fa8e65043a42a2121c2430ba12566232807b0e2e25643a690b29277090c49d81af1069261e2208443130d27ce1178c6e93b7391c169906c9277090c2e8889a925b188423248fd927624f421e89428c0f181c51c4823936222044d947b988f207c47a182270f711f365738a4a8ba306dc3e641f9897e07e213fc27f0ba1206e40d881d087a208a1ffc56b08950a3e5f887bb17da0a3c1ff816311f9223e5f887bb17da0a3c0b18afe906330e41498c02900b327c1498c708d4f2f7c1068cdc8727223c80d40c38412082c61d403984ae030c01c429790620a5c40240e38d4e038c6a583930349241e6da8db1190a36ac0688cd8912f1e7c44b8d4a8047173c01143f187ea0fc2353c6a70f3d21c627d8afc8a7b08e429e425589aa095216cc31705b11d2631887488c07180c483448b839621c2011c48b0045249e5118ffa924b0bd4505485f93ca276c22088e6907b217c493892d087a2492071c79f01c6352a13cc8d1107a234a13bc27904ed086602f8f3d13e60862482cb2113c10d661b8810906b22412522c9af11b2110c4d441f983f229145254a558a22033a06cc0d90029217e42f8443087e2962522cae703f12896512837106ce2712512c8e706ca243a4fac9b11f0e26ca140cf2f1489001e00380ce817f0a0c14080bf1ced0d7e08489f506be268a12ac2551f31280652d8f871481201614d8dc08f3f2014538879e87eb17f41fa4839836e3e72418ce011ae9201614c8297053633822f1c19f07450d8e83e85e286ab20e41b1883106aa2012150cdb5054237ba2f1c5e319b11c16752816e8b7f0f9438241f38b7e10dc0f9906a93ff374461c45678ace0c7a08fc11f00a927c61698335019d09fe1c9827e86770e141c980cb0676033a42fc85f14bd27564cb898f088623523c2c2cf1ed1159e2b3878486830b4416983410bae032a4e0cc41040234ba4ddc20d04062fda272c49909c91e163c2831e851f0a3c5f641138226032a1a0c0cb0682222a07bc0f705cd26de0cf9096851f0a3c1508c09041a35ba4a6cf37132924e649c8fd688e706cc83b427784ee11ca4a5ce0d050603bc09749399d521422308c61105420a3c6b446119b760a4c6aa43f58c0a183430883f4925328041414903862a3932183c0dd1d010c0e1838302918f27544df835713750d0e0338342800f135c19f800702f91dce06e877285f7231c17d830d05e6240a1b6ca9b06da28fc1bb890e86db0db41b58928813306dc04c492395be144c12b4303926a2504181892e923715644b6445b80ca116a48cc91b0d15215605c83ba8f571eac42a884c8f570dac3d548a79c0a05cc70188a690e7153c721435d86ba21ca43bc373125e21dc49a4915809206dc5f18e96919b211c17a88da9197272c7c389e490ab0db442a4311867e0c4242dc55f10b51f563ea880c915b012442e4895899e077243dc80d1986) (q (ReplayFast.packedGroup 6 0x13e413044c38f46177a25fc2ab14f50e7e00f8f65073d127e40a804b125d0466810820b02310d961b38365054105ce0b782b102e511a600a831c88b3029400043d7836e38521a0c34112510eae0ba82fb05410a3e0668589134215cc1c141a383460a3a17fc01504c90a861d58847002a099446182a111be11641d58847002a1fec1eb88e70c5e42dc1e988e08543237c15083ab108e0ba417982ff11b62364234830d11d511a62b18fd9140a422a1ebc8df08b20eac42380150ff61d8c1eb88ed0f2a2382213c04100010a861d58847084e0a8447344598756211c00a84690ff50a8646f82a111b60eac42380150ff606dc25f88ed125a1c7c36a871111850a861d58847002a1fec0db84bf11da24b438f86d508ba11644758563093e0a8222cc8df0756211c00a87fb036e12fc476892d0e3e1b5422c44bf91be130c4618f87061a12fc47544c39186236c46f82f31f0d12fe2b183ab108e0c64124449f91be0eac42380150ff623b40c885b50fae23721d5c3ab093e239a23ec62108fa1e4a252c719030a3ac224fc8c31556237a23ec1851e490eae23e87fb11be0eac47180e911860c2c78f849f0cf223a407d83d9097d11f646f81b10756238c1ef88e911860c2c84b86cf0cee107e0748ff687570eac1ee87fa8757040c23e88eb07b601241e888e911c2237c5708afb0756107c466447d894a11f43fd44bf87ae2382252c3df11d212dc46f830f136d11f646f847b835e0124314830f208e3d12234c04b11850f360418767079a198222ccc6d11851146228862b1ca911464c68625131d089611280ce881f3c7452a43f7988a08bc62740fd81fa025a1f8c05b00010fb61f786fd08d218147b743b1819e0b4c22c439f803e07621cac12b1c99015e007805686bf0ec41f8435b80922a020fbc2d703ed0d6648d8954833f202454c414d833e0d641ee82e9057a09cc3b285e707be03c44548015029a1ac21acc28905d20a940cf83d507ba0d6c47b835886b70f7c1ee80f1012a0d647428176833f0054191414d802a0f7c0a68a81120a0a740cf804d212e2f4c46f4359802a0f7c04a842d067b03c40bb433396c6260a0faca8103ea2412194c4031491089626b82248623110c4e542fb85f6277c47842fb99b232140af8db485db17d477141779be205dc64d42a191ce3f4446f41f583ea3d3c4e241f58c5a2932065c2d103ea032a14ecaa513910a567d389c68293326429e8dd682130d6c1b389b8806b042401a814906bd0a3e44582e683d7069418880ce82d312640f5411382d2044a12cc48d1fc607f20bbc53d1bb103c6446817701e1094e23e84c48187030c515423d85fe0bb44d84211832226a45228e8b134507e60338a21067a1f2a0fac067067a2b3c44541f39d123b0a0c8c4bf032107062a485e68263107407a813083231f3443c414d852a1604261414993720d6c46f413586ba2fb2097c797158901ee59c825709fa129201ac35906bd00560e08015006a029406e8b7f00f504b66cc8ccf02be31fa08cc1f5204100d6052803480f704d4201812c808b130458b803d877a169a01ac01500020f7400a80350382107421484031d26388401e81cd163e0f7c04a84c90ffa2fac03d879f0bce0afc44f8859008901ee108826707be0d3c198807b124e0bec4ae832912a502a619887c91f1501466cc8c13077a35fa01ec01508063a4c0e08e21085200d41ef8095057600f40438d4b0bce2c7c264889f0ffa01145f58858807b0aec0e084e11d122b7c4008a78802b00540548051007900fe58280ca807b03342974039845a08bc30040158152037401a81c107aa05d476186390e8a2dfc78c841d08520fe400a82a5129e0a14571847b07663eda00ac0dd02ea3b0c31c8429083a10340a1819703823c645bf8745206a0f54174810307be025400a80cd02ee2b7c3bb8b4b023208fc01c803f216207bc260831f20b2232c2a185cd19ea37840018ca4807300f41d984a508f2089c01c4015825e033400a412f87be0d3c0a4812f1f6d052617490b10d2a08f42608cc3111904be1ef803d0766129423c87ea8247301c1498c4281af27fc097829318060ef46ad40d39bc60a4c6af40a987ba00d405480d301be0ff406b81230291046608c8ca08293179c29981490c220a840a78e2d086905262f389af148a37b46f785cf1b69034e05080a901be00d40e080d2825f0a4c6b241199bee14f46ef40ef9ac60a4c6f740d3960a2b7c460838101a616f40a680ef207e0c7a077c7c107120e045668397029222bc12b40a983222b7c077812f0f6a0e5408c81c10142032c06683df085213241fc812b084e1074174803504a6179c0fc8bed149e2ce416781f316aa02a2129c38907022b341cb8149029a22bc2a0423d931e25c44c68a7d096e067a0c8c3df01de3cc4050812f025604642148427083a00d417481c107be2c14065831f15ee2b7c0c88cbd059e0b4c2f388770c7a1a541f6824f122506461c08333066e1f0c780412f87be03bc8228315025604642148427083a0ba401a81c103220f7c03d82bd01422c1456f80cb0a6204bc12985e70c7a224c031856f0bad04be83c8ffd0bce0d8c476407b825e40047fc8f8712da25d4446807a832303bc2148427083a06441a783df208a0c54174812f07aa08f4661888d098227d454589c8847b05dc26089d713c2) (ReplayFast.packedGroup 6 0xa4403a442f85261e0a207c4af0bbd0fbe5f3864517ad0eee09c832a876332d46668ccb188e19e4664439192ea3e1c4c7434b868217b21a2c1ff041634b21a0c1ff0416316a143cb05050d0406582810083472c140d142fd960a103a168cb050761032e58280ca854f2c141a0428f960a2c1a0fccb0503f107ae58281ea84fb2c144f84007960a001a12acb05111509265828a2084832c14574409f960a027a112cb050f2107d658287b083e32c142ce41e9960a184205acb0501690756582845682532c14094417d960a05f20d2cb0507750686582839083272c141a24189960a0bf2088cb050221056e58281a4823b2c140d040cf960a033a089c13b0c69035679183ef0871034e4308a2d06a628d205fc29b040d02ee0d78ef4814702fc748405981a63b1474c8319002a016405d82af014616442c68133160a015c14283bb094e002202cc0590632158c00a80d51222099206acec50ac600540668e8d0225016674c827d01aa3b1418c80cd0852028c251811d090613e426a834b00b239aa051c4290632158c00a80a2823b2c1425185c502b5044e2b9826481ab0c642b180d5028a092450240d581a603541c140ef828a0e0a069c0d3211503960f88ade81a73a6415680bb8ac60c6400a82650852168a033c1050c95017658285d2800b2c1415885b5000a047418f832502261ef42634005960a2b7c11f82b10f5e02b4404834f044a03140e582e90b2616242cc8193051e103c19c826500ba019c1c08383012a0054234815502d640d476785cb0b6e3dfc17380bb000a03940c4849101a607d453340d383d2034c0ea80ee81a7034c11c8c9683d32bdc0f4804d11ea30da0f4c8851106412c43e40ef839e03bc41888051f6a01cc32b865b0cca1c340f48449085e347a112cb0501720a9c2c782550b32180411280070326215412082d10fc109065828599054e064c42a85bd160a0a9c05c858f048221544ed81ea84ab0a9c05c858f023a0954153831e84ab2c1416880cb08b63a6c12682550a2a2dea08ec11d06490bb67ed84b705d91ab658281bb0ee11a9e20d85611e4507160e28f808d0b2c1400a812705f9192e3428cdd1892192c2358bde8c9701043428cdd0d4e192c54146a799b61ab466f468599be12c434286a719b63124356c25919a91a163428cdf1892335466d825904062b246564225960a2ca4125800d00c60892342c685189202945ef8017012a337c66a8cdb099a2a9c32b865f0e4e1cbc53f875f19ae0fec1034685989208e466f467b8cf608d411c8dc48cf732a411b8c8c8b0312ec2c04255960a0954112460b815e0322002c6050c163f340028e711f41058e3428caa82c3058466f8c4f02c633c233cc4d31cda386c53f464582be30f231ec3df002a21920a6c3df099205320b0c63d02c20574651463d9916057c6df45cf800636ba236c5cf08da2a54237463b836a155c2c0403980722c9a316ce510bc9090612087be84b3123412c4199832e06622c7c60d0b1d0fb620c83ec848724ec22e82428c5706e422e8e33002a20e2312c087114d09de0e682768c2316ec3a4460f8f562a4a304c857002a201a303c2ab173d04c606e8130894b1294795436fa0aa035a138c8fd0f422434138898711a10d9e1b7897712a20d9c46b4601849e2b7a122c6a9048917fe30285fd12fd041e0d883670cf6041a2fac1bb0ee90d6e1ad886a8bc710a402d45d79d6a40ba1e5c2bb1e523d6a103cce719e633e462882070c8a0962103c3cb08d62fa410382010d7632c21e5cc5119ce33e42eb81fd0d0e1c9c11c8cf709120f2a2ebc5d70bea2fa212cc06103fa18242668239073e110412c45d799f2314467b8239090a083438986870e4e175a103ccf9040e32e426785e30bfe2fa427f822f20f5081e2ff8be90a2e33dc1038ecb077a33922f1c5e30bfe08345f445ff98a217fc27f8ce70c1e33e22ffc46b0beb33dc1058cd3072a33ba2f1c51719ed174e22b81930001081e6288cb10ba6006c103891f0d0e1c9c2448cf90baf339c1e5c4cd00c20e7c12c83cb088233ca2e9cc51047233e22d6c5ad087a37f22e8c175054101ee59c84fd206201ea10fc443043d168e31b85a28b83248c132416d8f6605b20a2c1451d8516d61268ade88ab38dc0308f54833306540cc845483ef00541ef81f710b90d060d283408b4f1e7c3b444738c0e40920fbc97312e211cc4b541bf802a06fc31d82648203040422d40638c0a17f403181f68b1f17f4169827e8b0318a41868eac8adf01a429282e48acf164c264455b891e006c14d820903b5098e052902c80eb01d468282630402080c604846b1add098e63a8d7104c612342ad868b0e561a1c3938d611ad6018405b839f088241722adcc7503fa35c2131cc75047235c203ac2631ade01d42358c0880eb31d413180751add098e56f824b1a66098c2a88c0915be092c699823f0e261a1c34f86ad1ac1154601886e284c708bc6b8407584c635c411c801b0496154469986a10d3e017c32e868700ea012c0fe426384c635c400d80950472156c03a86570d3e2b7c2a8c23f049615422adc0611ac115465d08d3286eb07f455a868908e23df21b7c55106ea0dbc4a34551918a0da4464454392c63e1c4b24141832e05043ab45398b7a3a1a298c70502e9127e18189a50ed220544d1849f1fe914be43f816e89c3))) (q (ReplayFast.packedGroup 6 0x1cdc2ba8b1a87eb0e5452843f18c2e195211bcb1b046e2c8a1e6c64b046e33d2168c6e300660b421e3c62b214e243a060c427182215442138c1108d6408c06043a9880e058a0e1c1c311650e9e0dd80dd11650e7e07a841d1e090e3e5298174871b116c1fb822d196d0e2e3f784ac851f3c5432a402b805607f2145cd8d19a20a2c6d1425b845e22520accc3117ce310c1478c3c82af1e845db412d94de0f8a087c38f07160e3450940d18c9e096a014c65909bd009e0148163004e0294564846b069631f463c828f0032100463d4029804e0fe463d402782c6009c1fd801905460fe46ca82390e3a1a3c336815f1b21009e0b1801d014a2b2423580d1073e0e9c335815f02ae0564096848d04720ea40588b491a1e04646c28499021e13340308687156a18fc23b85030a02009c01485230a420fd21d3c401014a016c3be823905410e7e06880a5159211ac00c8163073e058c00e80b10a3a08e41518abb0872057c0968499074e36121cfc66b04720f1a068c163073e00646c68d9b1b0e0a8c068439f8802365212ec01d02be0972145c28f1b35006600c8c1902c636746c48da3091a11ac0528ac907e20e7a00ccd9702c600646ce8c830516057c6c48f610cae1c9c37983f91b1e0e86058864c873f320c145815f073d0a2e64182391b45058e6238ccd19a2058c12c8cc882c7058c28b828a82c7333c0b183a085171aec235828a82c733446668cc9014a2b240b18258872703bc1c4427b817e1722123c393141106be0d7854905d218c4261824707be09ea123c6310bbe130c0668edd04c906be184837f0ec904e609c8213048d03a607481af00920f320eacedd03a911160c5908e87e334546d041ed893607b21f4c3df1e250ec602c8a66875706d42bd40fd81fa3e221bec6d507e1066e2d087a30ac6066a190c17d05790b9628980ce85bb2f5c11b8bcc85a70a9430a42d1805a0f3a163c48d0caa173448c42af9f7615fa154c4011bf10a3e010828e84bb097432b8f60843f1edc10f883f087e210a147c6550d1e19c434386f305460b1c71284411c5502fe14c80be850b2f446158c3704b230ca124c445034a004c110824884f713242a485e7159a099405380a5153e1aec2a0852f000a100c00041cd8552032c57640b98a660eaa04fc5db13f614b415681cd17ca09ec75280b9002a0c8404f41cd839a0fa416e82d304f614b41568ea50172027e04f8000839b2b7c0e68544850727ec216427b81720a0c29682ad1d4a09ec05380a1109e00fc14782dd07d203fc00a83df093a0f74815842c838f119c0e342838a5a0ab405c828304f7029c050824881cb0f4c13240b9855a02e40298380818336446ca8c7b04b2360a05cc2ad01ca09ec2a4831f055a039413d80c101720cc419380530a92100463382a10d460ec46c8815f18f5039629681cd050a138429682ad05060cc40e680e4850b14b415682830662073427880e58a4a0fa2029c0e506fe0df42ee85db00a60b44132852d039a13c2110c24d0441014e072837d055e14b41bf8285001e07342fa805304ab100400041fb85b612ac0fd800f02f9039613286330a7203948138f5681cb09943198539055e05c483a852d039a3c34316854905ca09540dd832501c90b9615480e581ca0b92222c24f0d8d05fe0bf872087eb05fc39143f182fe17e21f6c17f0e490fa62ee85db019d0c0e23d89c4847b16f425a40598cfa0c0c1f48059047a24d4175893087d324bc4d1867d06060bcc02c899e84831e8c12043c9885a0fc21e2c48707e90e861068bdc8407164477d4187876e29ea06ac3ed0bfa03520bfc3a10406101c1fd83c502fe061a1e2c44f089a2de456a8b0316e1061e5728b8309522eb206ac5fb01a905fe22983c90e4e1ca437586910cbe17dc0bf81870bde123411c81fd0c3219a471b43a1955a080c1d0840515190e8610183fb15520fa437a86e50789080e1d08abd04062acc3848aa2878b2af41e28aa287cf1a442ad43c78e3a0a8c33743a1878e080c28583e7018a0e821f3c50b07ce0ff456a43a196f22b5422283a10e390f9e28583c704062dc41f386f50e1611145bc450b84060f1c22983c90dce1c34222864907ce2e3c22983c90dd61a4438e83fd15b912a60308453089e418425443c7970601841018453089e0f1c37386490e1a0f9c5cc83fd15ca2eb4254c44f089a418a1d0c6910e1d080e5df8ac107422eec5c4820308a60f2437585170d761a447858b12874308e410184530e261a1c39383c91711080e54480a51512080c2358bba84072b045d88b8904b2080c5648b12861714144e242b9814a0ba415c8beb0a16005443687fd0ed50ae61ef86bb05d2000400a850b0e9e165c2c8858715be21b418583a11256093c003900f0572136c1bf84a88a17142c56f81ef037a033400a83df0a2a03843ba4515a1620ba4495867c8a1706f400a83df05d23d741ea800101420f74155842d213642145bf862501c22fac33e800904aa0cc4495430b802a0f7c73c801507be0c2c179889089cf15d478484e689f31f1417e410d81ba18e205dc049035e1c5c38c867701f604340c280ba89ab0f9421844c7836a1602257c4e91dbd129e1ef84c88907136c2854481891a1592207c40f0bcd116e11c83f688af1d64240444999da08e462544399a1631546558d0901a2343a217c42f040e) (q (ReplayFast.packedGroup 6 0x3c42049c42f0536026203ec47b10c501de1ef863d066625ca036c41b07ed01ae3a783230181010e1c081d70711002e18a831b05d206fc00a800b03920bec021806b103a20843aa881680d73e1c4f1863b1365010e40c89b106162722005c0dd03763bfc18a82e9037e0054072800b0c52010c03586cf0e9a3e1c407882b0976036a035ce4b073a0d4c41740438016039418a82e9036a2a1c367874d0d721bfc7c38629037e010c035855701b6131c25985430f3a03ac0368041077a15641d3898080db155c0da8a870da6199c36786b90dda1c1c04b818500fa01b432082cc80d706d454386cb0d7e1b4c3338f87142a256c1a9804b098e1bb404b85f11d81002e072831505d20054005806b12aa012c414406b802a06fc2ab806b101a20d425d86271dc601dc0bd874b0d6a0804166406b8aae01040df804b12e2189c79f8fc10e2e0ef437f83a706b1002e072831505d203740df81bb037225c450d84bb0aae002c10786990d3a1ad43a88fd50afa0abc133853506fe3f1c140400b81ca06fc18a81b91436155c4b884bb144e005417480dd0376077c005826901d6043c2e0813f01d9002e0df81b9062a286c4b887d9144e005441a800b0126019405581e503be0ba407284bb03a2074c2ab828901ba06fc0aa810302da132c54e8683027a19cc03580c9055e0dfc1e6416d802a089c3d987a702522a6209fc2a5050e11fc0b64093837e06e418a8a1b12e207844f680e50976289c00a883505d203740dd851b04d6024c14380ed815635940958c048127024c076400b837e06e418a8a1b12e207844f681df05d2005441a80e503a2074c51380dd09fa170400580ed81da28c2087c6b50e960abc1bf817081db020c13585b101da043c04d817b02e20b2c1a786b6821f198435f832b04560cba076c18102f20b2c1148766801706fc0dc81df062a286c4b881e113da13f451880e50aae12ec3ec8a27021e0ba4005813d027e2a7451b85b309d61db47dd817e801706fc0dc8971062a286c51381e113da00540ef85c101ca12ec27e8a3101da043c005406b8ea61d3436486670782025c0358235074a16cc0f1400b832e06fc18a8a1b12e20ba485c8fbb001628fa0dcc0e5062a0ba400a86270372203441484bb00ee1d4c3648f8e8373189c0db868105da06e42828a1707a628720dcc97307a625aa072c31506360ba406e81bf002a014c10a8a3d106e287c51481b90096084c07280fb048a1c640ef8f3f1ed6186c2138a4106fe42e4786854702e2050c1c8825681cb28f441b81b90ece03945194245837e28f400a88370cc603ec35c87191e7e17ac21382c904ce0fd2109c9ef15620f5c04082130489085602982e91f0e08544204147828e0e7a10aca2f036a0d4c1cd86d30cce0f640728a46801706fc3ec8015106a05542d7836103c61a6c005820e83c7198c3618ebf012d002e0f181d103a616bc1b085570d721d342bc853701d6085419686c50d7e1b0433386df0eb60fb404b806b0472002c54e85d90df61c3c268844707d610ca075c26901d60b2a17dc1c909760a72117c2fb045e08e463441b9837206dc41b43af875e03020ebc95f03ad1136200813288572ebc64844278c5e24821b8c999133a0d5c4cd410986e204220fdc5fd03f5105e3428e4c828306540a042218a921e2a032c06504410dde04f8944833310a43c4418b831606620c1c1970305035620c80d4868b1be421542df8a5e05b2146c3451a25041e18081068283050c0a041f98c62130a0d6c4fb0f71034e06988c68307062c0fc416784e60b7a089c163041607fc6574099840e01d4146842e80a702640299033131d02661bb80539282014c22e811313aa265c46a81ad13260f7c40880991e36060c0b38714835b044c4cb805311aa01fc4a041139282117408984511326014c46a81ad08ca1c7c36a894912e9044e1ef881100a623544a0806f082e262c0898974882f0f7c408805311aa250403783d312f626b407d86d10c6616ec2f2834f0d4a25d2029c9751282014c78389968723093c11385b9019d014e4ba845d12820e4413284e31fa225a41a78052872300540d7839086ef0f6c4c74219803e086203fc377035a110c26d84830be640da021c04300fe3d121fbc56108c10dae1b58fd080a739fc1ef80530bc1041658b88cf020a0e3216ec2dd047208d461243f58a9e03841bf82bc848b091433042fb994608b46a142d188361dfa14cc0a50bc506ce0d984291c9a37fa0d9c0211f7904e62078388821706441c4800c81f31aa435f8138818f2ae42aa40ad8c420a2406380590159031e144805908ba03e443581b31ed61c5c33b904b018e0a842e58103053229740854299851203141c740f989e602e64e383df103102b605d8f3e810f26cc66189b080f303140af85d0806708e4643400d801a02b405c8395001b003405285e3014a016c052800d1592100c325840105a201e40818027057e1e7c1fa8769089a1e1c1fb85750b9e3702006c0a505a201e400685a507f6101c5648298801b0bec20385e705a201e420b83fd010e1b8c0068033006203e4528897b132e26141d68da91b4e17346d242fb85a201e421383fb0dc600c414cca510c9636e40608db105f6123414c42d189ea0b4214cc2991f2911366e18c891b5a09646de4375891a0dd2213c2bf082e16942d343f78cf6) (ReplayFast.packedGroup 6 0xf74052809502ee02445e8820d15ed024622c82e9002e0f7411c8a66811715c4144854d02ee01c40a482890b9a11bc3a386910112298c5e84089851201ce2e6846f01221d1a038cddd0a7a327a034c45905d20f7400a83df012a132419282890679013e6478dc704b2372a00bc04f002e0ba41ea83dd002a01a421683f9097e1d3a034c01705d21162027c069002e0ba41ea80a5002a013c2d2840700e2053400b82e900d2013c2d28407002a02941ea80711ce60f7420387a507f610d44288dec80e30ba433a8e73035e18c45d989bd0fba064c038811e809f100c02783d500e605d41a783dd002a0f7c03581f71fa2218c4bc81b1152d01ce02783d507ba00541ef8e3304f2013c0b0834f07aa0f741ef806b03ee3f44257897880e33d1c1f7814102be338a034c4b1002e0ba403483df0992029420d800080d3013c1ef806b0a121cec38d87350db60f541ee81f706a225e44c083ad077d013e00b82e9014a0f7c29d8017014a17541058017802e0f7c03583d507ba0054034804f03ee3f2c7eb84e90da62b0c4bc406990c6412c42e404f836207da00bc15d02ca02941ef809500d2401c00b8c3f17ae30b40308071009e0a2409182cf08d101c68588b16802f0574034807f002e02948038165012a08346fd8de1091e0184044815500e6195c34f88090982351403888b51cda0a24149823f064e1e146b6408980d20834052900707ba00547198adf049613040b6407f841a3292034c15d07be3cc40528c3702ba00241ef86bb00fe0804695400987be13141298009094e162435d83e907ba0294034808b037a038404481a308d101a60de819516fe38140b9800500d211a203fc3e9094e0f7400a817102f20134426889b00fe10fc0f4889882f300541ef901882e300541ee8e33096224e41ee801507be01347c388b882db00541ef806d0a121cf48518a5c82bb05740b5c4030181057604a80a51b0e320460b801702ba03020b2c165080203020b2c3df0ace100420380a519da32746f68c371be2057c106840107c237c464e80951e6a35046ed8061080e02946ff80730cba1a3c05080a70eb2073458c415d80c2366c0b1815f00e6195c39386f307f20e846c6415184722c5c4048ff0829b15341c74147871e0e220a0cdf7077a374a09fc015029a0c92078c0f1077104f620185a4801b0d240064131915a2032006c3850019026604c8304825b015c0c487a702a5001e1278006823f047c479884905ea23ba08fc11f109a0bac425411f86020bbc47f407f914221bc03f884c821f11ac06cc20307c20002058c0b104b90356190831e80ab033402a811f0be900361ae800c815b00d42de8190807309942a485171c8629242018549015a145c7218a4903f23b4c17485b70b724164318823d206a14c416f8429007102b62a485171c8629240fc8ed305d2179c2db905912be18c411e8513206a06340c781bb02d60c7405682e7101200e601c8a6707162c5a01cc0390fda2c32056c1a514ae004c78e85c0811712840a0816f0fc604b203bc93d10ae24bc056894280d709944b9808b11a618f400a80d90262014c45f806b00ee071406a8419132a26242df8e2681b3263404590031fa1022e06c8995037a022c1a783571cea259a06cc015206a06bc087408b87ba04f2044c1bd032e022404580d902dd04f67e8898c82631094098845880d7040c1918053099201dc20c806a82630f74174810f9f0e2632083cf7902423ada07ec697057d03d64d187691fa626a2076c4d7068503ae11c89f281cb1b8c0728207006234c46fa8ca91c9a040c0958da303fe02fc075846b02be031c37883f91bd103ae1548df481cb22dc6fa40db875e169402940c7891a2fca035c06b018e0302064c289112d02ae46781c88133082c1048bd480db0bfc43a809905fe21d403689d907ba0f4440f80e913a101b6036887501560374150841d07fa410c2098e270bfa279c4da8e3d13c203b407589c6815701b443a80db138e0a84036887501921d8c4f080ed083a220417484450266010403688750ec62784076888105d2107400a881f01563c3c8218f4b13ba0fec4f38e8b027603940ae80fc81db01b443a80cd087e27741e28f9a819301b443a80c913c2108413181c281d70bdc44040e580da21d420e80f501561054064845d002a207c06680e5019a11e439685e70c360d3c0d489c681cb0d7c1f140ab819217f4302856d0ac226d44f3897f13560bc405540dba1420e9a064c06d10ea27a40648443087a0a840a389dc819303244e382951d15032606482e9015503260368875037604c2036c06d0133271c49f8aab13c101b603689c71612279c23d83dd103d01b6150806d13d2271c14a8099136a0bd436b89e101922eac36687430da61b7c33f84410a1a10c444081650a6a0f944f080c50832102204cc06d13d20a844e38bab0da61b7c07f80db13ce106c353809881b701b44f482a1138e2eac369871b02a20c3c4f0841901aa389c2df89dc819303544ee40999c4e13544ee406d8542026406489c71356152c31880db13c201b416889dd05d2191a06dc1c504c903264f380c913c207144e3847b103d03264f38e9d0e3e1b5481e89c6815722044e340998132278415089c706020d94440843f13ba01b465f89e681330a840d381c5138e207c18083650736012436981070cce)))) (q (q (ReplayFast.packedGroup 6 0x3340188adf04a200d408b86ac810b24f44f1830d138900d63be805a8047008c01a85170f02016a01ac08b00b60f7c20380230f4e033420086ab0df1008e008803500760242010c03901dd0046045802100220ad4200844880230244011820b004200d41ef8085040e0e3415d80111e5215d427b805700a618dc0be408581be016a011c0210a2e016c06f802280d318cc2774023989a08e467a4021806a024c28b805b018a021411c828d0042130401184011be1008e15d80110306093411280da8043024c28b808504720a341168021018a00d4144809109fe122403480e50aea139c01184991a420f2c67f406981220d1c34486430d1a1af434786710d0e04dc33284890126145c0428239051a0a24045834f00b6040c27f82ad014a126425e857700d210046b340a584720a340818aef1a05021601a80930a2e02441a0808518b60344052840118b10296062828918be0f2c2ba802318ad021628b876f0122024c1a08021006a022c1a7805b09fe021424c84e7014a0ab46548c9f01d6045c09381830662019401f40a582060a2445186870cca04dc34786710d1a1af4344864309fe126425e857700d2031415d840118e1021628b876f0122024c1a088a30d1e19c401080350512022c02d8103098202147bb8c72810b060c1988065044a326a034c021015e182c16181e702d209b4189808501f21b2c034403580b603cc049909b0122022c28b8ed7014a059c05383db0c1a3d8c03283cf1d1e0ab430285fd1eba0d3c1ef804112fe02a405a8035068208e414640b5992208e46ea40a9808202a410580530aea10ac11c80e48153082c01ac90d14863f44407803512f10296049805b1dae17f4747808b014a029e04980cd0add02961988e3106620922050c2270b81022e02d808b024214ca045c51902ea022c04ac4010a65022e15f808a81270f7c5644091919e1cdc1ef87a71e3a144428c80cf011a2b7c1268093012217fc3de40918122016a049c08d00b60e1c19b80918222009a046c05b01ba009a045c40f02150226214805b87be016a008c011057d01ce4e2881d216e273a038c63714d501b649a8fd3127901ae1258af880d306ac84c406786f2397a030c3d30555017606e81f2806b06d47668eb50ecd00ae2448a108047123c1f8401b891e031a00bc34f1f8500560ff8bf680130c240604007885a0302002c0050806001420080070036001400b83d507ba029400a83df00460d3c00488cf020a08bc07585cd005606bc01a889b10a622e44528703096212dc0fc88ba806b3f44426843f07f22adc44c402b917a3f444504023800e006c00b80a5002a0f7c39b879f02ea0afc2f382dd111206440334009800e006c00b83dd014a0f7c1a7802300121f8c076887f049600ac54f8beb00d6136c4864009814a008c11f81cb000e006c002801707aa0f7400a80950012172c566802b0bf63c742db813900260a241fc87ad05820aac25f842d03e215c43d18491094600d402e806108de1cfc3328239179e07b45e2406184722f6202ec05d040e018410286531c11018668e853d18bd017623783e70e8d00d600c891d087211bc3288e08805700141ea83dd002a0f7c81f828307f2132425f874f01e1008e003800507aa0f740c587e304460054004903f0506102c1fc84bf002222ac1c0888701260c9c211816280230aec79487e7015100263498146800f2b7c002801507ba1004004858b0b36006c20682e9002e029411f808d0022029c00387b50046092c06580f705ce08745bf8035027232f45f68af6804700540528017000a006c20684010012029c00387b5083608fc0088c6300f6051c4388740800f162c2cd8401062e008c15e800718c5008e20d802300f60112011c10105f9006e1ef806d00360a241ee801500b2072454084b9009a0f0c37086dd0daa1c6484b90291389006e1ee802300360d3c34a402380360d3c1ef806d000a0f7400a83b100560ba42008009062e2a04011808701ce24947af89c48057005c1ee80a5002a02540158023179614f4606402b87ba00541d8801b014a283c43682b90ac608240158beb1dd60b64359402b802a0f7471982a107be2b7c06680a1069e01b405284b107d21aec54f805d04ae0b842d5833904ce0f0c36c86e10d7e1b541dd8eb91371006e1ee80a5002a05d41508bc300360824011c04d1501006e002840102ea0f742f38211057e0ba40e44009814a04fa002c06908b2005c05283df012a022c1f483e10d760024002801b1866375c2d48d2300c20804015401b814e0284052801708b201a404583e907c20f7c35d8009000a16642b88015012a008c05a82a70035008e144808900e1006e052801708b201a404583e907c20f7c35d8009000a15c404a852b00e601c2002cbd1192e326462c8c9f0036133410085cd004612046428c67000a0d146258289054a0a3c28f8c7081170254052801700d2022c097809101c2116400b83d5014a005404a831d023e0edc1678123003e08e47d7814902822cbc61741499bb2371c1de8c2a8283133483f8aa682470ff41fd852a823f005422c831d0582005c24680a5012a2a64142823903fa10443438dd909ca346a070c017091a11641ea83dd014a00541ef8bd11936083400d83bd009e0edc62c8499063a01ac1608f210cca1a1c0ec84db06e62432048c45905d2) (q (ReplayFast.packedGroup 6 0x219c1e98f870c4625e446880830ef20722015c5170c6e0f4c2a686028023145c1ed802b006a0094008804907b6055c34a404981021e62015c3d307b600ac02482e9000202cc486899112ee03444be83990a5208d44a140498a2e18dc1ed8049010215240e08aeb0bbd01261ed88668057066428b802b05d200041ed83f90806153415f891102b20d3c2b181311fa2091a015c54d07b6145c7a4828907a618dc2b884ff0036115c34386890d3e190c0a6831b0056124425e8048829b180c00a8d9f077a3602015c3db0a2e0c6c0158049987e04c47c3886300920392015c31b0a2e3d2414483d30ae213fc0158471093212542498497029a0edc5b3824b1e8e34f411f804520cd05361ed814d028a349c5858bf503ea04c42d5862306fa0e8a0aec9bb1381051627b8ade808f271407b89cf13ca011c3ca4143880a05d2065c34f0195025e1748319022e04e404b8a8114ce232c02a89c5211a0da40c2861e825f03e402680b8821f283c087411f80b2043e08b8014820b2b6c19240359c9a002c01a40e981b209c2069c04d0096034a073c0150fa6045a070ca0f011a141a06cc04b02ed033619b812880bb002c02e40cb8382064205bc3b71ece095a02fc015004f05ac013401d88060fe41454015982e033405b80d9019602dc5e5891d17f2017c00a823f0dee1a8432e840701c2058a00acbf9016e0ea405b80d9182a24740668535002a2f2c074821b064e039c3f9868f0d161974395801c81d32f2c48e86a10d3e1974394801d803a304a073c0d9053e0a440398bff06ee04342008b35021d02de05b827b18322f2c00f891d0c262a4460640b798322f2c48e848d07fa304c3098c0f181a133453f8e19016d0076267875f003a0ea460c40e1803a304a066cbcb1826096460640cb90122faa00ec15f003a09ba063c08901770f6c08280bb0096251a05dc08907a627e44fe80bb0d02041205dc6270c421da450180b5814e025c0978425010102ce04080978c62152401c840e810302ec56f8429011213dc0b987df038200e41a7841b044201bc04b8143048e047c3678677014202cc0258049010102ce09f80e7083e036a04bcfd10262013402580b880df02840598247016a01bc33180fb0cee1b441cd889b104e286a037c0a1012e1d9c03783d3122d02d605a80e1124a036a059cfd1019a03e406380b90166032c21f8ea1172d03367e880e900de033404b8a1912de226433182f91e9903a6485884d01d20f4c48440cd80de033205dc08900720704050834f05422b7c27b81730fbe10a4110811710da2a040438139124a02ec4e289c3087e117a0a1c7cf016901c62358070821b18340fd40ef8c6e0902014c2330051038e14480e280ab012423e404f81ba05a2017c38315be09443f0400b8016048a010c51905c9002e00580ef0c6603740dd816f028600840a28adf063e13dc59881ad005e18cc200815c805f03740dd8517037e002c077816f0286008418f814515be18cc27b8b31035a0f4c1a782e9021a23ec5ed8055005e154c4af853502762c640b8813f009e014c1d58a4282e304ec0b881cf053905c625d8cea827703d43b48af709762c72077c0ef024703740ba40cd827610fc54740a1824618ac0508178807f05c401f40c5862a0232050c1b50189001600280a0814b03340524093800a024a0bdc005103504b6002812c826300140984055800a015201cc0050071041e002810682f300141e34177800a087a0b9c0cd03a905c600281c682db00141e44169819a17d20b2c0050b810586002849e80af001402b415d819a1cb20a6c0050485046e066811a8293033421d4147800a1fe20a0c0050fa904fe002887a827300144354137800a0d52093c0cd1015048e00290a6823f00143f44117800a1fb2088c0050311043e0028260820b00144124101800a201a07cc005101903de002881c81e3001440c40eb800a2082073c00510750396002880e81c3001441540db800a1fd2069c0050fed034600288128197001441440c7800a1ffa062c005100502e600287f0816b001441a40b3800a20ca056c191015a1792058c073041a019a057c9eb13c500565f5810f1fe6005460c40a9880e1132039cc2518362f3461080a700ce121400282dd003e09645f680a90c962f0c03984550496097a054cc1b18422f3412c80a7150a2fb416e84cd07fa307453f86e70e4e192439480b30ebe30043578c26814f145c04440a58c0a085c728409b81d61e32049c243053a21ac540835b0606129474e408d81e60232048c3d30c0d023601a830681130014132407f80fe2f5a042c5490f8d020642b884510ba0dac4314079851e11d41634073922601e2033cc891b7a36b4033864b00e636cc1fc8db680e708dc0584067880636da010c3df004100d6011808d006a016202dc3090aaa39cc1624035804602241ed8035010a0f6c0448023006a278c4e2862907be01041e98072806b016c1ef8023011200d441084ff0172040c7c3830d0c1100d601180890122141c044805b004600d40208ed71ec6019c0408f411fa218bc1a786811e1a034c2f48370810306dc4e4862701023e22048c3db0112016c01181b7006a010414e8f870122189c7c48f6301031a0438c89bf01f617a404d80811335024614e8f8713621414036408b836e28343b340898a2e022455c403580b6) (ReplayFast.packedGroup 6 0xa4091802b0ad615b41d9860507b60b743ed83bd1e1a02b40a48da5016209c2015c0f3122600840768ed7007e14ca014c009001a00141ed87a90a65007e28b800507b6058402c8093003a048c00f801113a62724075804b0115007e4f18a250976019a008cfd302720adc4df4009803e144c28c80090a2e15442008407002204cc02d401f85d2004600280110ed2002429a83db080e05d40638af7014212ec416401180120044200840715950046004800d059e154412a4009801a144c28c85e700220b3c16d80210012056c2f3800507b60a5c064833f1c8e244c0bd88fd029e012c01a80e1002900462f383d3076e003428b800507b600246a58cbd05aa0b5c5c080d706de3e4a004c3db000a1da428b80bb001200441b3889c80230c340088fd311f10026002817501ba0c94201800880231544058400d8a2e001418f83db002200ec39b800d003b01b4029400d800a00ec319831f07b61cdc56f84f701ea003407180a903420a8400e805f04960104051810915090076688805e8023004400e8005063e0f6c443873700ed0076002831f07b602a40c8803b0e6e1a52008c3d3000a0c7c00680a9032200ec0248a50801b001418f8e4d110e039c3fe8bea800b007c00680051226004400580290039004600f80051226003401a80a90eca047a002c01f001a00d428b8637000a092c00880010286066a008c005049618dc0a28063019e007c006851702ea101c1944005803e003401a80390022145c0a2863717d6002c0148105063a18140028e0505cd00a600f87650019009658b820d0981007e28b800d15be08fc01a815500220f4c00f900700fe0edc404804500ba045c6168bfd09a6086200fc00d005600d401c80110a2e0f4c1ed80250a2e0034015803502aa00441e983b71012011402e8117005e026427f848d003e00a4018402f808a0acc15282b1036600ba012c34f17d61eec174831b062e009411c8a811196021c777806e805313fc00f848d005100be27f848d005e3d44018c45517f500be27f80291792096a015c00d006a00e40088517028a18dc1e98393005600c41c9802b15be0edc03d80b717d605942b0844b063a06740174031801a00d428b8045003900ae4048b0f020a2faa00ec00d006a0f6c08f80970639003600e801107a60f6c0238adf0496032c00685490712244c02a400d801a011c28b863715be032c00e81450496004407787a3001e00c40f7827f150a02d45d4400d808e00340a2858b0a4e00440068395008e145c015403f825200fa02ac0a10542015407b89cf13ca271402587670c46175a02acfd106220152037c0f7139e26cc4f289c50096020c179908c80ab3f4422f871901f626fc76d80f0808f011c00683db01660342024c3b707b6017c020804b150a04dc0248ebd02ed011e00683db0166004428b82e9072a0c6c18b804706c602c41b6860f1196015409c4047862e0c6c008800d072a0ba41ed80b307a600741db8517069e2024022802505c61f940a788cb10463bbc0234025809601340978cc301b5007600683db0166145c31b8145002201c40068beb03ea162c1e9841b004a1ed4040801d023500960068517002201c40a2802517d607d4042841b02ba401c3dd828906360c5c5f880110ae20f6c27f858301b208ec037408582ba401c5f586370ae213fc27785c701020a2418b838706c611b45f64081870a04d2038c2990019009600680110a2e165414c8bea801b145c31b8025001a29242cf85df0aba157c09384d90ec22b7a006c025010a0032012c0250a2e004405880cb0a9a00940068517002218dc524859f0aba157c03884d91532092c5b340718a2e0044012802b819602c2012c00d004a00ac0e0810a8057145c0a286e3001a3934092811d005a18dc01281150f7a00ac42d859e805715242c2833a801b145c0a286370f3216947398407058a0004726805700e211147dc83890019004628b83db005602d400880810b4a39cc1fd8435013a0d9c1c482711b69027601a80008103004405a802b0a2e0f4c1ed8429013a03e40ba834f010103e61b38081806e24345698fd10c4225ac098868101f1017601a805c8093017c020805080230124040802b016a004428b83d30ae20f6c27f812100160d9c033837519090486174803681030ba405a83d307b600dc05a802b0725012617480b507a60f6c21480368057145c1ed802b0a92070481f80b315d500ae28b83d307b60124040834f121a048401a802b00ba1a5401b809d008a2dfc404909b0282255c1238083209a188448a885c82430f6c1e9804901a3153428b809d122203f442d409d880e04f2038c5170aa201c47628ab9082e10042ae8121013900ce0ab80330d2902a601a877281030f6c1e980490a9a145c2d28403057d0126174831b006f0204433400583d60cfc26b8e0f1c5a004c002401d876e0ed4480800f006e069419f81648023012400e801100460164013801d8a2e012400881450c6e02a400e840100b6030200ec0110a2e169448885630aaa0072054c0490a2e02a43c0404985d202d41e983db10ce0124040c0811f0e188c4bc886310d20392040c97110ba015407c404985d202d41ed814510ce004457b83d30c6e002c18c80a106ce051c024897112d623244aa85ad0dde118c4b7896d0a861584723404987b60ba405a800b028e))) (q (ReplayFast.packedGroup 5 0x74012802b00320af41f0836302ae09c40198dbe803300140068019064500ae00d801115be244c1268005001a0c8c0c181290a6500968138008803b0044004801b1d7a2b7c27b8005001a0c8c06f814b0a32025406a401b800a0034191800b00120acc00d8069070e1f94012800d003600241588005064639bc287401b8022001400683230012006c1bd85170056009400e402b800a0034191800b07b62c5c074822e804b16d4066401d833e0014006832300160f6c13885a8803700140068323001600441c385cb00120ac46ff82a505662b7c11f81030512145c721801d0036076c346868b0e621cac01285b501da04a40158207139a01d2015c4ff1fda14fc23a84dd1acd009600d8dff03b61a3439886870cca13fc04d838d162e08bc26080451fda01e45038e131a05007628b800d00220074803806b004900760a88239041a1eec03584c08023001400683230016002417483db00560acc158801d00220f4c28c851706f613bc00b81250259000e0178de11bee32940018cf4805f13fc12d81dd099a34fa015c009204e00461e983db000a0ba400e800d0646002c150806f002227240578880803f0e5c1c3401781420a8414e8139097600440258bd3138a005c4d9401981be0022006c009062a240c174800507b600341a7801905ba024a00cc019009a012c06980db1fa602e200cc05302623e1c03e80e4801b145c004831512060ba400283db001a01cc058813100a604fc661807c801b145c1e98009062a240c174800507b6003440483b7008a024a006c00912060ac46ff800507a60c541ed82a50566145c27f82d3085a240454c87d10dd227fc11c85691f5d00260068809000a00241928e4d0612233c08740098032002c002831f001a0b5c0048adf09ee149a00ccadf0012007c02e8019001a13dc40483810712010c2de8405013e0d3200fc55100190066000802300b20302006c00d0a2e00640208023003e08c4014c00507b600a200fc3db000a003428b8019004600d41508041020e007c014c053020224f4313868107a624da00fc34b0226057c08c40198a2e0034004834f07b62fac44e800d0002100420180bf001a058c1518018801b029c00282e900120d3c1ed800d07120e042de83d30042154c00f8695053a04e400884c71389007e0068009071218cc00f80290802103a014c00505d20f6c0e7813a803f0034004801f071218cc1e98005063e0e042de8adf07fe00842b683b30a2609f407982e907b62bdc014848b18cd00a62009054803f0014192400d800a002c192400987a6007c0148009004604ac2994009801a002400f8517046e146456f8913049a) (q (ReplayFast.packedGroup 4 0x100c15d85130a32000c0be8013057e0d3c1e9800507b61a5400382fd09f2257c20e874f006d00460058adf0006002400283db011e0944032874f17d602aa006c0230006002c0028507004d001e001816509822c5c709803c80070034001800b000e3d7420e800b1c9a005408b8809119d001e001800b004e00341fc800b00c2000c1ed80050016001c0048fe1002a03140288437003603a2006c0030016002400283db0022001c00690148023002c04840038006002c00c80110012006e43980a515bd00661e9800b1eba181c1fc81868007002c00283db000602341e982ab002203fc53b86068023002c00283db02d9000e001800b004601040148e4d01e6002413a805707b615440b385c3023208c4302814f07f210d2001c0030016002400283db002209cc717816d1d1e3f8477288090c390046005800100120f6c00883d305560114201840101f9004627f82a1128624cc49e878f09d9000e1ed8005003200440058beb07a60aac0048289000a0f6c404800112563e3415080af0206037c25d8dff0005006600580c2802320f41868472801b009c005c005001a0c8c005800915be00646ac80570aa20494371802d02ca044400882b3003e0e5c0348152802300140068323003204ac299801080330044002800d0646002c00483db0036) (ReplayFast.packedGroup 2 0x890a2e002c0068adf0a26146400580090002100c20082bb057e056c00183351e52008426c84ab04ed000e004800b0002100420182bb0a2614641e98003000a0f6c0be800f017a001c5f58e130ffa04341f9892b009e141c00b40078022002400580010802))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21755 : (runProg 6 (evenMask 217) (s21755,get4 s21755 0) p21755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h82 h84 h86 h88 h96 h98 h102 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u98 Z1951 98) 102) 104)
  have u110 := (R u104 (R u102 (R u98 Z1961 98) 102) 104)
  have u70 := (R u104 (R u102 (R u98 Z1963 98) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s21755 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z973 18),(R Z5540 u96 96),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z6807,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z308 15),Z4974,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,Z6020,Z1283,Z1283⟩,⟨(R u113 Z2538 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3460⟩,⟨⟨Z562,Z5122,Z562,Z562⟩,⟨Z1406,(R Z6276 u44 44),Z1406,Z1406⟩,⟨Z2860,Z7321,Z2860,Z2860⟩,Z3721⟩,⟨⟨(R u15 Z731 15),(R Z5299 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z6622 u101 101) u118 118),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z3097 u44 44),(R Z7658 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4797 u86 86),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1070 u86 86),(R Z5607 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2275,(R Z6835 u110 110),Z2275,Z2275⟩,(R u63 Z3267 63)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5011 u96 96),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u18 Z1306 18),(R (R Z6070 u70 70) u101 101),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u113 Z2623 113),(R (R Z7031 u70 70) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3524⟩,⟨⟨Z606,Z5182,Z606,Z606⟩,⟨(R Z1443 u96 96),(R Z6344 u118 118),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2926 49),(R Z7386 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3765⟩,⟨⟨(R u79 Z753 79),(R Z5328 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1630 u24 24),(R Z6680 u44 44),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z3119,Z7686,Z3119,Z3119⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨Z141,Z4899,Z141,Z141⟩,⟨Z1141,(R Z5750 u96 96),Z1141,Z1141⟩,⟨Z2358,Z6882,Z2358,Z2358⟩,Z3319⟩,⟨⟨(R u65 Z452 65),Z5056,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R Z6099 u70 70),Z1341,Z1341⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z7102 u44 44),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3591⟩,⟨⟨(R u79 Z645 79),(R (R Z5206 u84 84) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R Z6464 u101 101),Z1492,Z1492⟩,⟨(R Z2991 u42 42),(R (R Z7481 u44 44) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3845⟩,⟨⟨(R u79 Z789 79),(R (R Z5367 u86 86) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6712 u118 118),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u127 Z3163 127),(R Z7729 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4931 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5890,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2477 u44 44),(R Z6934 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3392⟩,⟨⟨(R u106 Z504 106),(R Z5080 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1389,Z6158,Z1389,Z1389⟩,⟨(R Z2777 u38 38),Z7127,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3660⟩,⟨⟨Z690,(R Z5246 u84 84),Z690,Z690⟩,⟨Z1509,(R Z6584 u44 44),Z1509,Z1509⟩,⟨(R u127 Z3050 127),(R Z7611 u101 101),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3880⟩,⟨⟨Z922,(R Z5412 u86 86),Z922,Z922⟩,⟨(R u104 Z2076 104),(R Z6743 u44 44),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3225 u118 118),(R (R Z7815 u101 101) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4770 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z984 18),Z5573,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6817,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z328 79),Z4978,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,Z6027,Z1288,Z1288⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6989 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3489⟩,⟨⟨(R Z588 u44 44),(R Z5140 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1410,Z6284,Z1410,Z1410⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7335 u101 101),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3742⟩,⟨⟨(R u15 Z741 15),(R Z5304 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6627 u101 101),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z3106,(R Z7666 u101 101),Z3106,Z3106⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4827 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1075,(R Z5661 u96 96),Z1075,Z1075⟩,⟨(R u106 Z2284 106),(R Z6851 u44 44),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u63 Z3271 63)⟩,⟨⟨Z406,Z5042,Z406,Z406⟩,⟨Z1318,(R Z6079 u70 70),Z1318,Z1318⟩,⟨(R u113 Z2634 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3536⟩,⟨⟨Z610,Z5189,Z610,Z610⟩,⟨Z1468,(R Z6418 u101 101),Z1468,Z1468⟩,⟨(R u113 Z2943 113),(R Z7392 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩,⟨⟨(R u15 Z760 15),(R Z5336 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6692 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3123,Z7704,Z3123,Z3123⟩,(R (R Z4270 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4907,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1154 u24 24),Z5834,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6890 u70 70),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3324⟩,⟨⟨Z480,(R (R Z5062 u84 84) u96 96),Z480,Z480⟩,⟨Z1363,Z6112,Z1363,Z1363⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R Z7110 u101 101),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3613⟩,⟨⟨(R u79 Z656 79),(R Z5229 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,(R Z6477 u110 110),Z1496,Z1496⟩,⟨(R u106 Z3003 106),(R Z7488 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5371 u86 86) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),(R Z6718 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3175,(R Z7782 u44 44),Z3175,Z3175⟩,Z4454⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),(R Z4936 u84 84),(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1247,Z5958,Z1247,Z1247⟩,⟨(R Z2503 u110 110),(R (R Z6942 u70 70) u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3399⟩,⟨⟨(R u15 Z519 15),(R Z5085 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,Z6168,Z1394,Z1394⟩,⟨(R u63 Z2814 63),(R (R Z7163 u44 44) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3668⟩,⟨⟨Z703,(R Z5256 u84 84),Z703,Z703⟩,⟨Z1513,Z6592,Z1513,Z1513⟩,⟨(R u127 Z3061 127),(R Z7626 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3885⟩,⟨⟨(R Z940 u17 17),(R Z5416 u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2105 u42 42),Z6747,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7842 u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4782 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5584,Z1023,Z1023⟩,⟨Z2237,(R Z6824 u44 44),Z2237,Z2237⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z343 79),Z4988,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1296 18),(R Z6038 u70 70),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2594,(R Z7006 u70 70),Z2594,Z2594⟩,Z3496⟩,⟨⟨Z593,(R Z5146 u96 96),Z593,Z593⟩,⟨Z1414,Z6290,Z1414,Z1414⟩,⟨(R u88 Z2892 88),Z7340,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3756⟩,⟨⟨(R u79 Z745 79),(R Z5309 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6660 u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z3111,(R (R Z7678 u44 44) u110 110),Z3111,Z3111⟩,(R Z4198 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1084,(R Z5728 u96 96),Z1084,Z1084⟩,⟨Z2318,(R Z6872 u118 118),Z2318,Z2318⟩,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z415 1),Z5046,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1326,(R (R Z6086 u70 70) u110 110),Z1326,Z1326⟩,⟨Z2647,Z7067,Z2647,Z2647⟩,Z3560⟩,⟨⟨Z614,(R (R Z5195 u84 84) u86 86),Z614,Z614⟩,⟨Z1478,(R Z6434 u110 110),Z1478,Z1478⟩,⟨(R u113 Z2956 113),(R Z7397 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩,⟨⟨(R u15 Z764 15),(R (R Z5341 u86 86) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R Z6699 u110 110),Z1808,Z1808⟩,⟨(R u63 Z3137 63),(R Z7718 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4298 u86 86)⟩⟩,⟨⟨⟨Z172,Z4916,Z172,Z172⟩,⟨(R u88 Z1161 88),Z5858,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6900 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3328⟩,⟨⟨(R Z484 u42 42),(R Z5069 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1370,Z6136,Z1370,Z1370⟩,⟨(R u49 Z2712 49),(R Z7116 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3617⟩,⟨⟨(R u79 Z660 79),(R Z5234 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1501,Z6512,Z1501,Z1501⟩,⟨(R Z3013 u114 114),(R Z7576 u118 118),(R Z3013 u114 114),(R Z3013 u114 114)⟩,Z3862⟩,⟨⟨(R u18 Z876 18),(R Z5394 u86 86),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z6726 u44 44) u70 70),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3196,(R Z7790 u44 44),Z3196,Z3196⟩,Z4506⟩⟩,⟨⟨⟨Z268,(R Z4947 u86 86),Z268,Z268⟩,⟨(R Z1260 u17 17),Z5996,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u49 Z2514 49),(R (R Z6966 u44 44) u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3418⟩,⟨⟨(R u79 Z543 79),Z5103,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1398,Z6248,Z1398,Z1398⟩,⟨(R u127 Z2834 127),(R (R Z7168 u110 110) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3686⟩,⟨⟨(R Z720 u110 110),(R (R Z5264 u84 84) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1517,(R Z6607 u101 101),Z1517,Z1517⟩,⟨Z3071,(R Z7632 u118 118),Z3071,Z3071⟩,Z4002⟩,⟨⟨Z961,(R Z5510 u96 96),Z961,Z961⟩,⟨(R u106 Z2112 106),(R Z6775 u110 110),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3237 63),(R (R Z7846 u44 44) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4740 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4788 u86 86) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u17 17),(R Z5603 u96 96),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u106 Z2269 106),Z6828,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5007 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u18 Z1302 18),(R Z6052 u70 70),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u49 Z2598 49),(R (R (R Z7027 u44 44) u70 70) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3508⟩,⟨⟨Z601,Z5171,Z601,Z601⟩,⟨Z1430,(R Z6320 u101 101),Z1430,Z1430⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7365 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3761⟩,⟨⟨(R u79 Z749 79),(R Z5315 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1619,(R Z6667 u118 118),Z1619,Z1619⟩,⟨Z3115,(R Z7682 u110 110),Z3115,Z3115⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4858 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 Z1095 18),(R Z5746 u96 96),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z2344 u110 110),(R Z6877 u44 44),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z440 65),Z5051,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1336 u82 82),(R Z6092 u70 70),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u36 Z2666 36),Z7081,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3575⟩,⟨⟨(R u15 Z621 15),(R (R Z5202 u84 84) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,(R Z6442 u118 118),Z1482,Z1482⟩,⟨(R Z2986 u42 42),(R Z7442 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3830⟩,⟨⟨(R u15 Z768 15),(R (R Z5352 u86 86) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6706,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u127 Z3152 127),(R (R Z7725 u44 44) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4314⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z4923 u84 84),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u88 Z1218 88),Z5868,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6927 u44 44) u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3375⟩,⟨⟨(R u106 Z492 106),(R Z5074 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1381,Z6148,Z1381,Z1381⟩,⟨(R (R Z2750 u101 101) u118 118),(R Z7123 u44 44),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,Z3652⟩,⟨⟨Z682,(R Z5241 u84 84),Z682,Z682⟩,⟨Z1505,Z6532,Z1505,Z1505⟩,⟨(R u63 Z3036 63),Z7587,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3868⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z5405 u86 86),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u104 Z2066 104),(R Z6730 u70 70),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3201,(R (R Z7809 u44 44) u101 101),Z3201,Z3201⟩,(R Z4539 u96 96)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4951 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1268,(R Z6012 u44 44),Z1268,Z1268⟩,⟨(R u113 Z2530 113),(R Z6976 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3436⟩,⟨⟨(R u79 Z551 79),Z5111,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1402,(R Z6262 u101 101),Z1402,Z1402⟩,⟨(R u127 Z2847 127),(R Z7172 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3704⟩,⟨⟨(R u15 Z726 15),(R Z5288 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1532,(R (R Z6615 u101 101) u110 110),Z1532,Z1532⟩,⟨Z3093,(R Z7641 u118 118),Z3093,Z3093⟩,Z4070⟩,⟨⟨(R Z966 u84 84),(R Z5534 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z6781,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u63 Z3247 63),(R (R Z7851 u110 110) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4751 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z974 18),(R Z5541 u96 96),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z6813 u44 44),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z309 15),Z4975,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,(R Z6022 u118 118),Z1285,Z1285⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R Z6981 u70 70),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3463⟩,⟨⟨Z565,Z5125,Z565,Z565⟩,⟨Z1407,(R Z6278 u110 110),Z1407,Z1407⟩,⟨Z2870,(R Z7330 u118 118),Z2870,Z2870⟩,Z3722⟩,⟨⟨(R u15 Z732 15),(R Z5300 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6623 u101 101) u118 118),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z3099,(R (R Z7662 u44 44) u101 101),Z3099,Z3099⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4798 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),Z5648,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2278,Z6836,Z2278,Z2278⟩,(R u63 Z3268 63)⟩,⟨⟨(R u104 Z397 104),Z5030,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u18 Z1308 18),(R (R Z6071 u70 70) u101 101),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u113 Z2624 113),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3525⟩,⟨⟨Z607,Z5184,Z607,Z607⟩,⟨(R (R Z1445 u84 84) u96 96),Z6348,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2929 49),(R (R Z7388 u44 44) u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3773⟩,⟨⟨(R u79 Z755 79),(R (R Z5329 u86 86) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1631 u24 24),(R (R Z6684 u44 44) u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z3120,(R Z7687 u118 118),Z3120,Z3120⟩,(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4900,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1142,(R Z5752 u96 96),Z1142,Z1142⟩,⟨Z2364,(R Z6883 u118 118),Z2364,Z2364⟩,Z3320⟩,⟨⟨Z455,(R (R Z5057 u84 84) u86 86),Z455,Z455⟩,⟨Z1343,(R Z6100 u70 70),Z1343,Z1343⟩,⟨(R (R Z2695 u84 84) u114 114),Z7104,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3593⟩,⟨⟨(R u79 Z646 79),(R (R Z5207 u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,Z6472,Z1493,Z1493⟩,⟨(R u106 Z2994 106),(R (R Z7484 u110 110) u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3847⟩,⟨⟨(R u79 Z791 79),(R (R Z5368 u86 86) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R Z6713 u70 70),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44)⟩,⟨(R u127 Z3164 127),(R Z7730 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4933 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5918,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2478 u40 40),(R Z6935 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3394⟩,⟨⟨(R Z506 u66 66),(R Z5082 u86 86),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1390,Z6160,Z1390,Z1390⟩,⟨(R Z2778 u38 38),(R Z7143 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3661⟩,⟨⟨Z691,(R (R Z5247 u84 84) u96 96),Z691,Z691⟩,⟨Z1510,(R Z6586 u110 110),Z1510,Z1510⟩,⟨(R u127 Z3051 127),(R (R Z7623 u44 44) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3881⟩,⟨⟨Z925,(R Z5413 u86 86),Z925,Z925⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6744 u110 110),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z3226 u110 110),(R (R Z7817 u101 101) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩,Z4691⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4771 u84 84),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z985 18),Z5577,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2189,Z6818,Z2189,Z2189⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z331 79),(R Z4980 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1290 18),Z6028,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u49 Z2546 49),(R (R Z6990 u70 70) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3491⟩,⟨⟨(R Z589 u44 44),(R Z5142 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1411,(R Z6285 u118 118),Z1411,Z1411⟩,⟨(R (R Z2883 u24 24) u40 40),Z7337,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3745⟩,⟨⟨(R u79 Z742 79),(R Z5305 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6628 u101 101),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z3107,(R Z7674 u110 110),Z3107,Z3107⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4834,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1081 18),(R Z5662 u96 96),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2287,(R (R Z6858 u44 44) u101 101),Z2287,Z2287⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z408 1),Z5043,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1320,(R Z6080 u70 70),Z1320,Z1320⟩,⟨(R u113 Z2635 113),Z7056,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3542⟩,⟨⟨Z611,Z5191,Z611,Z611⟩,⟨Z1470,(R Z6420 u101 101),Z1470,Z1470⟩,⟨(R u113 Z2946 113),(R (R Z7393 u110 110) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3813⟩,⟨⟨(R u15 Z761 15),(R Z5337 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R (R Z6694 u110 110) u118 118),Z1765,Z1765⟩,⟨Z3124,(R (R Z7707 u44 44) u101 101),Z3124,Z3124⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4908,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u88 Z1156 88),Z5853,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2401,(R (R Z6896 u44 44) u70 70),Z2401,Z2401⟩,Z3325⟩,⟨⟨(R Z481 u42 42),(R Z5065 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1364,Z6120,Z1364,Z1364⟩,⟨Z2700,Z7112,Z2700,Z2700⟩,Z3614⟩,⟨⟨(R u79 Z657 79),(R Z5231 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,Z6484,Z1497,Z1497⟩,⟨Z3004,Z7567,Z3004,Z3004⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5372 u86 86) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),(R Z6719 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3177,(R (R Z7787 u44 44) u110 110),Z3177,Z3177⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z250,(R Z4938 u86 86),Z250,Z250⟩,⟨Z1248,Z5966,Z1248,Z1248⟩,⟨(R u49 Z2509 49),(R Z6943 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3412⟩,⟨⟨(R u15 Z524 15),(R Z5086 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1395,Z6242,Z1395,Z1395⟩,⟨(R u63 Z2820 63),(R Z7164 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3670⟩,⟨⟨Z709,(R (R Z5260 u84 84) u96 96),Z709,Z709⟩,⟨Z1514,(R Z6594 u118 118),Z1514,Z1514⟩,⟨(R u127 Z3062 127),(R Z7629 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3886⟩,⟨⟨(R Z941 u17 17),(R Z5417 u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2107 u42 42),Z6767,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3233 63),(R (R Z7843 u44 44) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4734 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4783 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R Z5587 u96 96),Z1025,Z1025⟩,⟨Z2238,(R Z6825 u110 110),Z2238,Z2238⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z346 79),Z4989,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1297 18),(R Z6040 u70 70),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u49 Z2595 49),(R (R Z7007 u70 70) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3498⟩,⟨⟨Z594,(R Z5147 u96 96),Z594,Z594⟩,⟨Z1415,Z6291,Z1415,Z1415⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7341 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3758⟩,⟨⟨(R u79 Z746 79),(R Z5310 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6662,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3112,(R Z7679 u44 44),Z3112,Z3112⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4854 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1086,(R Z5730 u96 96),Z1086,Z1086⟩,⟨Z2321,(R (R Z6874 u44 44) u110 110),Z2321,Z2321⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z426 1),Z5047,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1327,(R (R Z6087 u70 70) u110 110),Z1327,Z1327⟩,⟨(R u36 Z2655 36),Z7069,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3561⟩,⟨⟨Z615,(R (R Z5196 u84 84) u86 86),Z615,Z615⟩,⟨Z1479,(R Z6436 u110 110),Z1479,Z1479⟩,⟨(R u113 Z2958 113),Z7422,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩,⟨⟨(R u15 Z765 15),(R Z5348 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6700 u110 110),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u63 Z3139 63),Z7720,(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4917,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u88 Z1162 88),Z5859,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6917 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3351⟩,⟨⟨(R Z485 u42 42),(R Z5070 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1371,(R Z6138 u101 101),Z1371,Z1371⟩,⟨(R u49 Z2719 49),Z7117,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3618⟩,⟨⟨Z669,(R Z5235 u84 84),Z669,Z669⟩,⟨Z1502,(R Z6516 u44 44),Z1502,Z1502⟩,⟨Z3018,Z7577,Z3018,Z3018⟩,Z3863⟩,⟨⟨(R u18 Z877 18),(R Z5395 u86 86),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6727 u70 70) u110 110),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3197,(R (R Z7792 u110 110) u118 118),Z3197,Z3197⟩,Z4510⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4948 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1262,(R Z5998 u101 101),Z1262,Z1262⟩,⟨(R u49 Z2515 49),(R Z6968 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3420⟩,⟨⟨(R u79 Z544 79),(R Z5104 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1399,Z6250,Z1399,Z1399⟩,⟨(R u127 Z2837 127),(R Z7169 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3697⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z5265 u84 84) u96 96),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1518,(R Z6608 u101 101),Z1518,Z1518⟩,⟨Z3082,(R Z7638 u44 44),Z3082,Z3082⟩,(R Z4006 u96 96)⟩,⟨⟨Z963,Z5519,Z963,Z963⟩,⟨(R u106 Z2113 106),Z6776,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3238 63),(R Z7847 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4794 u86 86),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1048 u17 17),(R Z5604 u96 96),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2271 106),(R Z6831 u101 101),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3264⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5008 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1303 18),(R Z6056 u70 70),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u49 Z2610 49),(R (R Z7028 u44 44) u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3510⟩,⟨⟨Z602,Z5178,Z602,Z602⟩,⟨Z1436,Z6328,Z1436,Z1436⟩,⟨Z2912,(R (R Z7372 u44 44) u101 101),Z2912,Z2912⟩,Z3762⟩,⟨⟨(R u79 Z750 79),(R (R Z5316 u86 86) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1627 u24 24),(R Z6668 u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z3116,(R (R Z7683 u110 110) u118 118),Z3116,Z3116⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4890,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,(R Z5747 u96 96),Z1096,Z1096⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6878 u110 110),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z441 65),Z5052,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1338 u82 82),(R (R Z6094 u70 70) u118 118),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u36 Z2667 36),Z7095,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3578⟩,⟨⟨(R u15 Z622 15),(R (R Z5203 u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,(R Z6444 u118 118),Z1483,Z1483⟩,⟨(R Z2988 u42 42),(R Z7456 u44 44),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3831⟩,⟨⟨(R u79 Z785 79),(R Z5355 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1817 u97 97),Z6707,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z3153 127),(R Z7726 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4322⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R Z4924 u84 84),(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5869,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6929 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3376⟩,⟨⟨Z497,(R Z5075 u86 86),Z497,Z497⟩,⟨Z1382,(R Z6152 u44 44),Z1382,Z1382⟩,⟨Z2768,(R Z7124 u110 110),Z2768,Z2768⟩,Z3654⟩,⟨⟨Z684,(R Z5243 u84 84),Z684,Z684⟩,⟨Z1506,(R Z6570 u101 101),Z1506,Z1506⟩,⟨(R u63 Z3037 63),(R Z7600 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3873⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5408 u86 86),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6735,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3210,(R (R (R Z7810 u44 44) u101 101) u118 118),Z3210,Z3210⟩,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R Z273 u38 38),Z4966,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1273,(R Z6014 u110 110),Z1273,Z1273⟩,⟨(R u113 Z2531 113),(R (R Z6977 u44 44) u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3437⟩,⟨⟨(R u79 Z555 79),Z5113,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1403,(R Z6264 u101 101),Z1403,Z1403⟩,⟨(R u127 Z2850 127),Z7296,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3706⟩,⟨⟨(R u15 Z727 15),(R Z5290 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1533,(R (R Z6616 u101 101) u110 110),Z1533,Z1533⟩,⟨(R Z3094 u44 44),Z7642,(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4106⟩,⟨⟨(R Z967 u84 84),(R Z5537 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6785 u101 101),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u127 Z3248 127),(R Z7852 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4752 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4767,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z978,Z5564,Z978,Z978⟩,⟨(R u106 Z2178 106),Z6815,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z317 15),Z4976,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1286,(R Z6024 u118 118),Z1286,Z1286⟩,⟨(R u49 Z2542 49),(R (R Z6987 u44 44) u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3465⟩,⟨⟨Z579,(R Z5127 u96 96),Z579,Z579⟩,⟨Z1408,(R Z6280 u110 110),Z1408,Z1408⟩,⟨(R Z2880 u40 40),Z7331,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3735⟩,⟨⟨(R u15 Z735 15),(R Z5301 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1549 u96 96),(R (R Z6624 u101 101) u118 118),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z3101,(R (R Z7663 u101 101) u110 110),Z3101,Z3101⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4815 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),(R Z5655 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2280 106),(R Z6837 u118 118),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5032,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1315,(R (R Z6072 u70 70) u101 101),Z1315,Z1315⟩,⟨(R u113 Z2632 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3527⟩,⟨⟨Z608,Z5185,Z608,Z608⟩,⟨(R (R Z1446 u84 84) u96 96),Z6404,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2932 49),(R Z7389 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3774⟩,⟨⟨(R u79 Z757 79),(R Z5332 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6688 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3121,(R Z7701 u110 110),Z3121,Z3121⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4904 u84 84),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1150 u24 24),Z5831,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6886 u70 70),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3321⟩,⟨⟨Z459,(R Z5059 u84 84),Z459,Z459⟩,⟨Z1344,Z6106,Z1344,Z1344⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z7106,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3595⟩,⟨⟨(R u79 Z647 79),(R Z5222 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,(R Z6474 u44 44),Z1494,Z1494⟩,⟨(R u106 Z2997 106),(R Z7486 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3848⟩,⟨⟨(R u79 Z793 79),(R (R Z5369 u86 86) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1892 u38 38),(R Z6715 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3165 127),(R Z7732 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4934 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5954 u70 70),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6937 u70 70),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3395⟩,⟨⟨Z512,(R Z5083 u86 86),Z512,Z512⟩,⟨Z1392,(R Z6163 u118 118),Z1392,Z1392⟩,⟨(R Z2779 u38 38),Z7144,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3665⟩,⟨⟨Z694,(R Z5254 u84 84),Z694,Z694⟩,⟨Z1511,(R Z6588 u110 110),Z1511,Z1511⟩,⟨(R u127 Z3056 127),(R Z7624 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3882⟩,⟨⟨Z926,(R Z5414 u86 86),Z926,Z926⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z7833 u44 44) u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4773 u84 84) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z986 18),Z5582,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2211 u44 44),(R Z6821 u101 101),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z334 79),Z4986,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1291,(R Z6031 u70 70),Z1291,Z1291⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6991 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3493⟩,⟨⟨(R Z590 u44 44),(R Z5143 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1412,(R Z6286 u118 118),Z1412,Z1412⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7338 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3746⟩,⟨⟨(R u79 Z743 79),(R Z5307 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6656 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z3108,(R Z7676 u118 118),Z3108,Z3108⟩,(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4838 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z1082 18),Z5686,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z2293 u100 100),(R (R Z6861 u101 101) u118 118),(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z411 1),Z5044,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1321,(R (R Z6083 u44 44) u70 70),Z1321,Z1321⟩,⟨(R u113 Z2636 113),Z7057,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3553⟩,⟨⟨Z612,Z5192,Z612,Z612⟩,⟨Z1471,Z6428,Z1471,Z1471⟩,⟨(R u113 Z2947 113),(R Z7395 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3814⟩,⟨⟨(R u15 Z762 15),(R Z5338 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1770 36),(R (R Z6695 u110 110) u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z3127 63),(R Z7709 u101 101),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4910 u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u88 Z1158 88),Z5855,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6898 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3326⟩,⟨⟨(R Z482 u42 42),(R Z5067 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1366,Z6128,Z1366,Z1366⟩,⟨(R u49 Z2706 49),(R Z7114 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3615⟩,⟨⟨(R u79 Z658 79),(R Z5232 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R Z6488 u118 118),Z1499,Z1499⟩,⟨(R u106 Z3007 106),Z7572,(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5391 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),(R Z6720 u70 70),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3194,(R Z7788 u44 44),Z3194,Z3194⟩,Z4494⟩⟩,⟨⟨⟨Z259,(R Z4939 u86 86),Z259,Z259⟩,⟨(R Z1256 u17 17),Z5968,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u49 Z2510 49),(R (R Z6944 u70 70) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3413⟩,⟨⟨(R u15 Z531 15),(R Z5087 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1396,Z6244,Z1396,Z1396⟩,⟨(R u63 Z2824 63),(R (R Z7165 u44 44) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3680⟩,⟨⟨(R Z718 u70 70),(R (R Z5262 u84 84) u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1515,(R Z6596 u118 118),Z1515,Z1515⟩,⟨(R u127 Z3063 127),(R Z7630 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3982 u84 84)⟩,⟨⟨(R Z943 u17 17),(R Z5460 u96 96),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R Z2108 u42 42),Z6768,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3234 63),(R (R (R Z7844 u44 44) u110 110) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4735 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4785 u86 86),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1031,Z5594,Z1031,Z1031⟩,⟨Z2240,Z6826,Z2240,Z2240⟩,(R u127 Z3261 127)⟩,⟨⟨Z353,Z4990,Z353,Z353⟩,⟨Z1298,(R Z6042 u70 70),Z1298,Z1298⟩,⟨(R u49 Z2596 49),(R Z7008 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3500⟩,⟨⟨Z599,Z5167,Z599,Z599⟩,⟨Z1423,Z6292,Z1423,Z1423⟩,⟨(R u88 Z2903 88),Z7342,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3759⟩,⟨⟨(R u79 Z747 79),(R Z5311 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6664,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z3113,(R (R Z7680 u44 44) u118 118),Z3113,Z3113⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4855 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z1093 18),(R Z5731 u96 96),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6875 u44 44),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z434 65),Z5049,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,(R (R Z6088 u70 70) u110 110),Z1333,Z1333⟩,⟨(R u36 Z2657 36),Z7070,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3572⟩,⟨⟨Z616,(R (R (R Z5197 u84 84) u86 86) u96 96),Z616,Z616⟩,⟨Z1480,Z6438,Z1480,Z1480⟩,⟨Z2965,Z7423,Z2965,Z2965⟩,Z3828⟩,⟨⟨(R u15 Z766 15),(R Z5349 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6702 u118 118),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u63 Z3140 63),(R (R Z7723 u44 44) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4920,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1171,Z5864,Z1171,Z1171⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6920 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3352⟩,⟨⟨Z488,(R Z5071 u84 84),Z488,Z488⟩,⟨Z1375,(R Z6139 u101 101),Z1375,Z1375⟩,⟨(R u113 Z2739 113),(R Z7120 u101 101),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3619⟩,⟨⟨Z671,(R (R Z5236 u84 84) u96 96),Z671,Z671⟩,⟨Z1503,Z6524,Z1503,Z1503⟩,⟨(R u63 Z3024 63),(R Z7583 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3864⟩,⟨⟨(R u18 Z881 18),(R Z5396 u86 86),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6728 u70 70),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3199,(R Z7794 u118 118),Z3199,Z3199⟩,(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4949 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1265,(R Z6000 u101 101),Z1265,Z1265⟩,⟨(R u49 Z2518 49),(R Z6970 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3432⟩,⟨⟨(R u79 Z545 79),Z5109,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1400,Z6252,Z1400,Z1400⟩,⟨(R u127 Z2840 127),(R Z7170 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3701⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z5266 u84 84) u96 96),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1519,(R (R Z6612 u44 44) u101 101),Z1519,Z1519⟩,⟨Z3086,(R Z7639 u110 110),Z3086,Z3086⟩,(R Z4054 u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5521 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2116 106),(R Z6777 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3241 63),(R (R Z7848 u44 44) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4795 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,(R Z5605 u96 96),Z1063,Z1063⟩,⟨(R u106 Z2272 106),Z6833,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5009 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,(R Z6066 u70 70),Z1304,Z1304⟩,⟨(R u113 Z2621 113),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3512⟩,⟨⟨Z603,Z5179,Z603,Z603⟩,⟨(R (R Z1441 u84 84) u96 96),Z6340,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2920 49),(R Z7376 u101 101),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3763⟩,⟨⟨(R u79 Z751 79),(R Z5326 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),Z6672,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z3117,(R Z7684 u110 110),Z3117,Z3117⟩,(R Z4239 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4894,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1100 u24 24),(R Z5748 u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2351,(R (R Z6879 u110 110) u118 118),Z2351,Z2351⟩,(R Z3316 u96 96)⟩,⟨⟨(R u65 Z446 65),Z5053,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1339 u82 82),(R (R Z6095 u70 70) u118 118),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2669,Z7096,Z2669,Z2669⟩,Z3585⟩,⟨⟨(R u15 Z632 15),(R (R Z5204 u84 84) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1490,Z6448,Z1490,Z1490⟩,⟨(R Z2989 u42 42),(R Z7459 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3832⟩,⟨⟨(R u79 Z786 79),(R Z5362 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1828 36),Z6708,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z3154 127),(R Z7727 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z4926 u84 84) u96 96),Z194,Z194⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5870,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2454,(R (R Z6930 u70 70) u118 118),Z2454,Z2454⟩,Z3378⟩,⟨⟨(R u106 Z498 106),(R Z5076 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1383,(R Z6155 u110 110),Z1383,Z1383⟩,⟨(R Z2774 u38 38),Z7125,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3656⟩,⟨⟨Z688,(R Z5244 u84 84),Z688,Z688⟩,⟨Z1507,(R Z6572 u101 101),Z1507,Z1507⟩,⟨(R u127 Z3045 127),Z7604,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3874⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z5409 u86 86),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6736,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3216,(R (R Z7811 u44 44) u101 101),Z3216,Z3216⟩,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4968 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1274,(R Z6016 u110 110),Z1274,Z1274⟩,⟨(R u113 Z2533 113),(R (R Z6978 u70 70) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3452⟩,⟨⟨(R u79 Z556 79),Z5114,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1404,Z6272,Z1404,Z1404⟩,⟨(R u127 Z2852 127),Z7304,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3716⟩,⟨⟨(R u15 Z728 15),(R Z5291 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1536,(R Z6618 u101 101),Z1536,Z1536⟩,⟨(R Z3095 u44 44),(R Z7655 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4114⟩,⟨⟨Z969,(R Z5538 u96 96),Z969,Z969⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6791 u118 118),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u127 Z3249 127),Z4756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4768 u84 84) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z5572,Z980,Z980⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6816 u118 118),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z320 15),Z4977,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z6026,Z1287,Z1287⟩,⟨(R u49 Z2543 49),(R (R Z6988 u70 70) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3488⟩,⟨⟨Z586,Z5137,Z586,Z586⟩,⟨Z1409,Z6282,Z1409,Z1409⟩,⟨(R Z2881 u24 24),Z7332,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3739⟩,⟨⟨(R u15 Z739 15),(R Z5303 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6626 u101 101),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z3105,(R (R Z7665 u101 101) u118 118),Z3105,Z3105⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4824,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1074 u86 86),(R Z5659 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2281 106),Z6838,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5035,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1317,(R Z6078 u70 70),Z1317,Z1317⟩,⟨(R u113 Z2633 113),(R Z7035 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3531⟩,⟨⟨Z609,Z5188,Z609,Z609⟩,⟨Z1447,Z6416,Z1447,Z1447⟩,⟨(R u113 Z2940 113),(R (R Z7390 u44 44) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3794⟩,⟨⟨(R u15 Z759 15),(R Z5334 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6690 u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3122,(R Z7703 u118 118),Z3122,Z3122⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨Z158,(R Z4905 u86 86),Z158,Z158⟩,⟨(R Z1153 u24 24),Z5833,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6889 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3323⟩,⟨⟨Z471,(R Z5060 u84 84),Z471,Z471⟩,⟨Z1345,Z6108,Z1345,Z1345⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z7107,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3596⟩,⟨⟨(R u79 Z648 79),(R (R Z5224 u84 84) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R Z6476 u44 44),Z1495,Z1495⟩,⟨Z2998,Z7487,Z2998,Z2998⟩,Z3849⟩,⟨⟨(R Z810 u96 96),(R (R Z5370 u86 86) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1893 u38 38),(R Z6716 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3166 127),(R (R Z7771 u44 44) u101 101),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4935 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R Z5956 u70 70),Z1235,Z1235⟩,⟨(R u104 Z2498 104),(R (R Z6941 u44 44) u70 70),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3397⟩,⟨⟨(R u15 Z518 15),(R Z5084 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,(R Z6164 u118 118),Z1393,Z1393⟩,⟨Z2806,(R Z7151 u101 101),Z2806,Z2806⟩,Z3666⟩,⟨⟨Z695,(R Z5255 u84 84),Z695,Z695⟩,⟨Z1512,Z6590,Z1512,Z1512⟩,⟨(R u127 Z3057 127),(R (R Z7625 u44 44) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3883⟩,⟨⟨(R Z939 u17 17),(R Z5415 u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2104 u42 42),(R Z6746 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7834 u44 44),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4780 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z995 u24 24),Z5583,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2214 u44 44),Z6823,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z340 79),Z4987,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1293 18),(R Z6032 u70 70),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7004 u44 44) u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3495⟩,⟨⟨(R Z591 u44 44),(R Z5144 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1413,(R Z6288 u118 118),Z1413,Z1413⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7339 u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3749⟩,⟨⟨(R u79 Z744 79),(R Z5308 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6659 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z3110,Z7677,Z3110,Z3110⟩,(R (R Z4191 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4845,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1083 18),Z5703,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2300,(R Z6869 u44 44),Z2300,Z2300⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z414 1),Z5045,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R (R Z6084 u44 44) u70 70),Z1324,Z1324⟩,⟨Z2645,Z7065,Z2645,Z2645⟩,Z3555⟩,⟨⟨Z613,(R (R Z5194 u84 84) u86 86),Z613,Z613⟩,⟨Z1473,(R Z6432 u44 44),Z1473,Z1473⟩,⟨(R u113 Z2953 113),Z7396,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3817⟩,⟨⟨(R u15 Z763 15),(R Z5339 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1782,(R (R Z6696 u110 110) u118 118),Z1782,Z1782⟩,⟨(R u63 Z3128 63),(R Z7711 u101 101),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨Z162,Z4915,Z162,Z162⟩,⟨(R u88 Z1159 88),Z5856,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6899 u70 70) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3327⟩,⟨⟨(R Z483 u42 42),(R Z5068 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1369,Z6134,Z1369,Z1369⟩,⟨(R u49 Z2707 49),Z7115,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨(R u79 Z659 79),(R Z5233 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,Z6492,Z1500,Z1500⟩,⟨(R u106 Z3010 106),(R Z7574 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3861⟩,⟨⟨(R u18 Z875 18),(R Z5393 u86 86),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R Z2029 u101 101),(R Z6722 u70 70),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z3195,(R (R Z7789 u44 44) u118 118),Z3195,Z3195⟩,Z4498⟩⟩,⟨⟨⟨Z261,(R (R Z4941 u86 86) u96 96),Z261,Z261⟩,⟨(R Z1259 u17 17),Z5978,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u49 Z2511 49),(R Z6945 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3417⟩,⟨⟨(R u79 Z539 79),Z5102,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1397,Z6246,Z1397,Z1397⟩,⟨(R u63 Z2826 63),(R Z7166 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3684⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5263 u84 84) u96 96),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1516,Z6600,Z1516,Z1516⟩,⟨Z3068,Z7631,Z3068,Z3068⟩,(R Z3986 u86 86)⟩,⟨⟨Z960,(R Z5462 u96 96),Z960,Z960⟩,⟨(R u106 Z2110 106),(R Z6774 u44 44),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3235 63),(R (R Z7845 u44 44) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4786 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R Z5600 u96 96),Z1032,Z1032⟩,⟨Z2241,(R Z6827 u118 118),Z2241,Z2241⟩,(R u127 Z3262 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5006 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1299 18),(R Z6050 u70 70),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u49 Z2597 49),(R (R (R Z7011 u44 44) u70 70) u101 101),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3506⟩,⟨⟨Z600,Z5168,Z600,Z600⟩,⟨Z1424,(R Z6318 u101 101),Z1424,Z1424⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7350,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3760⟩,⟨⟨(R u79 Z748 79),(R Z5312 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6666 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z3114,(R Z7681 u44 44),Z3114,Z3114⟩,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4857 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z1094 18),(R Z5743 u96 96),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z2343 u101 101) u110 110),(R (R Z6876 u44 44) u118 118),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z437 65),Z5050,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1335 u82 82),(R Z6090 u70 70),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u36 Z2664 36),(R Z7080 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3574⟩,⟨⟨Z617,(R (R Z5200 u84 84) u86 86),Z617,Z617⟩,⟨Z1481,Z6440,Z1481,Z1481⟩,⟨Z2966,(R Z7432 u118 118),Z2966,Z2966⟩,Z3829⟩,⟨⟨(R u15 Z767 15),(R Z5350 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6704 u118 118),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u127 Z3151 127),(R Z7724 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R Z4921 u84 84) u86 86),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1181,Z5867,Z1181,Z1181⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6926 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3372⟩,⟨⟨(R u106 Z489 106),(R Z5072 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1376,(R Z6140 u101 101),Z1376,Z1376⟩,⟨(R u113 Z2744 113),Z7122,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3620⟩,⟨⟨Z676,(R Z5239 u84 84),Z676,Z676⟩,⟨Z1504,(R Z6528 u118 118),Z1504,Z1504⟩,⟨(R u63 Z3025 63),(R Z7584 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3866⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R Z5404 u86 86),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u104 Z2064 104),(R (R Z6729 u70 70) u118 118),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3200,(R (R (R Z7808 u44 44) u101 101) u110 110),Z3200,Z3200⟩,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4950 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1267,Z6008,Z1267,Z1267⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6971 u70 70),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3434⟩,⟨⟨(R u79 Z550 79),Z5110,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,Z6260,Z1401,Z1401⟩,⟨(R u127 Z2841 127),Z7171,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3703⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z5267 u84 84) u96 96),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1520,(R (R Z6614 u101 101) u110 110),Z1520,Z1520⟩,⟨Z3089,Z7640,Z3089,Z3089⟩,(R Z4058 u86 86)⟩,⟨⟨(R Z965 u84 84),Z5530,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2135 u97 97),Z6778,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3244 63),(R (R Z7849 u110 110) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4796 u86 86),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1064,(R Z5606 u96 96),Z1064,Z1064⟩,⟨Z2274,(R Z6834 u44 44),Z2274,Z2274⟩,(R u63 Z3266 63)⟩,⟨⟨(R u88 Z385 88),(R Z5010 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u18 Z1305 18),(R Z6068 u70 70),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u113 Z2622 113),(R (R Z7030 u44 44) u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3517⟩,⟨⟨Z605,Z5181,Z605,Z605⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z6342 u118 118),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2921 49),(R Z7383 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3764⟩,⟨⟨(R u79 Z752 79),(R Z5327 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,(R (R Z6676 u44 44) u110 110),Z1629,Z1629⟩,⟨Z3118,(R Z7685 u118 118),Z3118,Z3118⟩,(R Z4246 u84 84)⟩⟩,⟨⟨⟨Z139,Z4897,Z139,Z139⟩,⟨Z1129,(R Z5749 u96 96),Z1129,Z1129⟩,⟨Z2352,(R Z6881 u118 118),Z2352,Z2352⟩,Z3317⟩,⟨⟨(R u65 Z449 65),Z5054,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1340 u82 82),(R (R Z6096 u70 70) u118 118),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2678,Z7098,Z2678,Z2678⟩,Z3589⟩,⟨⟨(R u15 Z634 15),(R (R Z5205 u84 84) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,Z6460,Z1491,Z1491⟩,⟨(R Z2990 u42 42),(R Z7465 u101 101),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3842⟩,⟨⟨(R u79 Z788 79),(R (R Z5365 u86 86) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44),(R Z6711 u118 118),(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44)⟩,⟨(R u127 Z3162 127),(R (R Z7728 u110 110) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4354⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4929 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5871,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6931 u70 70),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3380⟩,⟨⟨(R u106 Z501 106),(R (R Z5077 u86 86) u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1388,(R Z6156 u110 110),Z1388,Z1388⟩,⟨(R Z2776 u38 38),(R Z7126 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3658⟩,⟨⟨Z689,(R Z5245 u84 84),Z689,Z689⟩,⟨Z1508,Z6580,Z1508,Z1508⟩,⟨(R u127 Z3049 127),(R (R Z7610 u101 101) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3875⟩,⟨⟨Z917,(R Z5411 u86 86),Z917,Z917⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6737,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7812 u101 101) u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4973,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1282,Z6018,Z1282,Z1282⟩,⟨(R u113 Z2534 113),(R Z6979 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456⟩,⟨⟨(R u79 Z557 79),(R Z5116 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1405,(R Z6274 u44 44),Z1405,Z1405⟩,⟨Z2859,(R Z7305 u118 118),Z2859,Z2859⟩,Z3719⟩,⟨⟨(R u15 Z730 15),(R Z5298 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1545,(R Z6620 u101 101),Z1545,Z1545⟩,⟨(R Z3096 u44 44),(R Z7656 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u18 Z972 18),(R Z5539 u96 96),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u106 Z2172 106),Z6806,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3250 127),(R Z4757 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21755 ok21755)
