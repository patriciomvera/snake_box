import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s18853 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265123213309972791320) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 1062972121699680338) (lf 12953329809) (lf 12953329809)) (lf 1810643) (lf 3391797)) (node (node (lf 900803498022609028) (lf 105560632983592) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102266796662946) (lf 8560054939110678544396) (lf 102266796662946) (lf 102266796662946)) (lf 778327) (lf 3424633)) (node (node (lf 14161207443) (lf 100063612108854) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977629) (lf 828753596807315494) (lf 35738221977629) (lf 35738221977629)) (lf 16846250187) (lf 105564055535668)) (node (node (lf 12550627475) (lf 122605479329812) (lf 12550627475) (lf 12550627475)) (node (lf 110514274869385) (lf 1062960569982206012) (lf 110514274869385) (lf 110514274869385)) (lf 2105591) (lf 1008885487810969616))) (node (node (node (lf 1597587) (lf 85769423487004) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 6567707497755597504520) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 103367511432038939215151126) (lf 3195205)) (node (node (lf 5167521805) (lf 113257751363624) (lf 5167521805) (lf 5167521805)) (node (lf 135802102669491) (lf 1062926485121630220) (lf 135802102669491) (lf 135802102669491)) (lf 13060808272824844976194) (lf 107212048367632)) (node (node (lf 10537345173) (lf 119854284357708) (lf 10537345173) (lf 10537345173)) (node (lf 12953526433) (lf 990885382684377130) (lf 12953526433) (lf 12953526433)) (lf 1076488969238724782) (lf 107214866939962)) (node (node (lf 121506572230797) (lf 1004411579963850794) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173398212802) (lf 8707809066472044118084) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2105569) (lf 8043483061248158040088))) (node (node (node (lf 13221666949) (lf 7896134290838605381660) (lf 13221666949) (lf 13221666949)) (node (lf 837765199679471754) (lf 8707691939896383438856) (lf 837765199679471754) (lf 837765199679471754)) (lf 66526963769369) (lf 3277139)) (node (node (lf 5301723143) (lf 1008906378532012084) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136281) (lf 1044912086343942156) (lf 66524279136281) (lf 66524279136281)) (lf 6912794663) (lf 107212585238552)) (node (node (lf 14429905047) (lf 1004379691844468744) (lf 14429905047) (lf 14429905047)) (node (lf 11953940559313576148996) (lf 8707854092572713254962) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 70926621024345) (lf 123156241842252)) (node (node (lf 86441664369572614215221262) (lf 122607895248952) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12249124504285601153036) (lf 1062977062656868440) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3457297) (lf 83570937102360))) (node (node (node (lf 1122313) (lf 113254932578344) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 7231790286609372577804) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 51133398229021) (lf 3490145)) (node (node (lf 9731956873) (lf 8053686324) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 882786895388966932) (lf 1531963) (lf 1531963)) (lf 66527500509225) (lf 109962102112296)) (node (node (lf 101715094446217) (lf 1004410478438940684) (lf 101715094446217) (lf 101715094446217)) (node (lf 8486466157489772093634) (lf 1062950674377670712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056413) (lf 123156241973344)) (node (node (lf 2214830097) (lf 122608700555332) (lf 2214830097) (lf 2214830097)) (lf 15034073288) (lf 3408159) (lf 864774698855563288)))) (node (node (node (node (lf 9518817189505810874372) (lf 1008889887468552216) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1400995) (lf 129757338239064) (lf 1400995) (lf 1400995)) (lf 1810629) (lf 3424567)) (node (node (lf 11476770955) (lf 981894675969933352) (lf 11476770955) (lf 11476770955)) (node (lf 3825639475) (lf 7231952416195958210572) (lf 3825639475) (lf 3825639475)) (lf 1827031) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 1008916274136842312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 1062940778772791334) (lf 516155) (lf 516155)) (lf 7584194667) (lf 123158389325876)) (node (node (lf 14698373275) (lf 1004400584578973734) (lf 14698373275) (lf 14698373275)) (node (lf 15638012101) (lf 127550328864828) (lf 15638012101) (lf 15638012101)) (lf 2056431) (lf 900799095143563280))) (node (node (node (lf 73733) (lf 927827290380206108) (lf 73733) (lf 73733)) (node (lf 2751782921) (lf 6789149491433807593480) (lf 2751782921) (lf 2751782921)) (lf 999917328870719638) (lf 3162439)) (node (node (lf 86321394720901) (lf 117655797940264) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651925142) (lf 882782498684698636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925315) (lf 107212584681496)) (node (node (lf 1237015) (lf 8053981260) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 8707773023381373927466) (lf 565315) (lf 565315)) (lf 1657395039200706664) (lf 927848738507571264)) (node (node (lf 720662262378037388) (lf 1062972119015325738) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478159274122) (lf 8560280149878373056580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3187075) (lf 783709901133512728))) (node (node (node (lf 4764803079) (lf 981870488727535644) (lf 4764803079) (lf 4764803079)) (node (lf 499755) (lf 1062924286098374664) (lf 499755) (lf 499755)) (lf 104576584825608357357961242) (lf 3424599)) (node (node (lf 11745239183) (lf 102262634922036) (lf 11745239183) (lf 11745239183)) (node (lf 31339638497305) (lf 8707908114877520871436) (lf 31339638497305) (lf 31339638497305)) (lf 15638257831) (lf 878307490923020316)) (node (node (lf 48929945329673) (lf 1004410478170505224) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 945857082320977976) (lf 1630279) (lf 1630279)) (lf 13872528070710259286072) (lf 963883583041880142)) (node (node (lf 1564833) (lf 122608700391484) (lf 1564833) (lf 1564833)) (lf 12322848423038629232654) (lf 3277077) (lf 900803493190074392))) (node (node (node (lf 79791760533807327459983364) (lf 7516618792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745419407) (lf 6272640659568023879692) (lf 11745419407) (lf 11745419407)) (lf 15101305051) (lf 3178857)) (node (node (lf 10805715085) (lf 113257751363636) (lf 10805715085) (lf 10805715085)) (node (lf 138001260044443) (lf 1044916484390223892) (lf 138001260044443) (lf 138001260044443)) (lf 1908966) (lf 117658683621416)) (node (node (lf 828750302635278484) (lf 105012756414476) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8486466157489704943750) (lf 945863679390810172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17248919773) (lf 5756068777307456864272)) (node (node (lf 4362346521) (lf 1004413780866187334) (lf 4362346521) (lf 4362346521)) (lf 15034024080) (lf 3195173) (lf 7896107267041817853976)))) (node (node (node (node (lf 1335429) (lf 837755296490520604) (lf 1335429) (lf 1335429)) (node (lf 1315106070263562244) (lf 6124949611188743929864) (lf 1315106070263562244) (lf 1315106070263562244)) (lf 120960373522580) (lf 3350935)) (node (node (lf 11476885643) (lf 117653516156968) (lf 11476885643) (lf 11476885643)) (node (lf 3825639445) (lf 8707691942095406694412) (lf 3825639445) (lf 3825639445)) (lf 106390194929471084095537184) (lf 3383707)) (node (node (lf 10182836931263069331474) (lf 8265105225299742343240) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1564859) (lf 801734196187250730) (lf 1564859) (lf 1564859)) (lf 7584211051) (lf 1008913531129298998)) (node (node (lf 51131384569877) (lf 1004411579695415334) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663051) (lf 1062977062656868412) (lf 1663051) (lf 1663051)) (lf 1958079) (lf 981863889644191760))) (node (node (node (lf 172037) (lf 85769423585308) (lf 172037) (lf 172037)) (node (lf 7046897705) (lf 8707610875103090622472) (lf 7046897705) (lf 7046897705)) (lf 53332287348809) (lf 3391821)) (node (node (lf 85771571798154) (lf 123152819290152) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737953558581) (lf 7453376395475658784780) (lf 35737953558581) (lf 35737953558581)) (lf 7047258181) (lf 89620398833688)) (node (node (lf 10268893331) (lf 981902374027870294) (lf 10268893331) (lf 10268893331)) (node (lf 1614019) (lf 828760191998033970) (lf 1614019) (lf 1614019)) (lf 2023543) (lf 105564055928896)) (node (node (lf 990878240020267148) (lf 1004411580500721714) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59929625469003) (lf 8707773038774536716358) (lf 59929625469003) (lf 59929625469003)) (lf 3326211) (lf 864774695634141208))) (node (node (node (lf 11208302727) (lf 95662612267048) (lf 11208302727) (lf 11208302727)) (node (lf 7315218445) (lf 891787498916200456) (lf 7315218445) (lf 7315218445)) (lf 138003407790235) (lf 3391835)) (node (node (lf 13892706439) (lf 981894675969933364) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023577) (lf 765693304540315668) (lf 66524816023577) (lf 66524816023577)) (lf 16577781927) (lf 89620667564060)) (node (node (lf 84628054252200188107210772) (lf 122604674023432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 98531217785703672605851654) (lf 1062950674377441336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8255135803) (lf 113262784872526)) (node (node (lf 1564827) (lf 12818513980) (lf 1564827) (lf 1564827)) (lf 13893197967) (lf 3490073) (lf 981868287690702872))) (node (node (node (lf 110511187370119) (lf 963870381587218472) (lf 110511187370119) (lf 110511187370119)) (node (lf 1573038) (lf 6789167508031340363788) (lf 1573038) (lf 1573038)) (lf 14832853149) (lf 3375473)) (node (node (lf 1204243) (lf 1008926169741606964) (lf 1204243) (lf 1204243)) (node (lf 1126004372998013082) (lf 8707773011286746021908) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1925227) (lf 10939727912)) (node (node (lf 1269787) (lf 1062972117002059788) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 1062957271447273532) (lf 40136939708425) (lf 40136939708425)) (lf 1056887) (lf 8043465042451602014224)) (node (node (lf 6510092321) (lf 1044957722384859206) (lf 6510092321) (lf 6510092321)) (lf 12470512453668972421186) (lf 3162407) (lf 963853888912982040)))) (node (node (node (node (lf 1597575) (lf 927827290380107804) (lf 1597575) (lf 1597575)) (node (lf 10847144907794660253702) (lf 7453115184498247565320) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 48934106488855) (lf 3506497)) (node (node (lf 1155085) (lf 8053686312) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 945832893065166860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 843877) (lf 878307490117713936)) (node (node (lf 86321931657363) (lf 981902372551442508) (lf 86321931657363) (lf 86321931657363)) (node (lf 11806492703664705601592) (lf 8560118005998136262698) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7449731119) (lf 102265520750650)) (node (node (lf 85837127663781805736280076) (lf 1004423674323501094) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081278475) (lf 7748542345840383574084) (lf 50033081278475) (lf 50033081278475)) (lf 8658034753) (lf 702645107438092312))) (node (node (node (lf 10000343173) (lf 963856087936237596) (lf 10000343173) (lf 10000343173)) (node (lf 3959808043) (lf 801715504489578504) (lf 3959808043) (lf 3959808043)) (lf 48934106505241) (lf 3457359)) (node (node (lf 1140973575) (lf 95665565106222) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558569) (lf 8117477196528920117260) (lf 35737953558569) (lf 35737953558569)) (lf 827461) (lf 963877532842246168)) (node (node (lf 12282159251) (lf 1008926170815397978) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 1044932977064640562) (lf 1613893) (lf 1613893)) (lf 16577781975) (lf 1008916280780783688)) (node (node (lf 516129) (lf 1004410481391730744) (lf 516129) (lf 516129)) (node (lf 51132458639373) (lf 8707854105766852788298) (lf 51132458639373) (lf 51132458639373)) (lf 3293449) (lf 963853888912687128))) (node (node (node (lf 11208417415) (lf 102258474123304) (lf 11208417415) (lf 11208417415)) (node (lf 7315365901) (lf 1044909887320686600) (lf 7315365901) (lf 7315365901)) (lf 9224371956382669815962) (lf 3375457)) (node (node (lf 1224996691971784716) (lf 117653516156980) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12886417590) (lf 828743699323617300) (lf 12886417590) (lf 12886417590)) (lf 66528037642341) (lf 100066497314856)) (node (node (lf 101715094462613) (lf 1004393985764278284) (lf 101715094462613) (lf 101715094462613)) (node (lf 127008023060679) (lf 8707773031077955321912) (lf 127008023060679) (lf 127008023060679)) (lf 16846250203) (lf 117660831383638)) (node (node (lf 1826967) (lf 129757338239036) (lf 1826967) (lf 1826967)) (lf 15101190345) (lf 3473693) (lf 7084369463003828371480))) (node (node (node (lf 7379382255801213173892) (lf 1008908577555300392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 7453250294686092181516) (lf 1466419) (lf 1466419)) (lf 1810589) (lf 3506545)) (node (node (lf 10134659219) (lf 8053981236) (lf 10134659219) (lf 10134659219)) (node (lf 4094124085) (lf 765703200144965670) (lf 4094124085) (lf 4094124085)) (lf 15906726091) (lf 1008913530592428078)) (node (node (lf 10537361555) (lf 122605479100436) (lf 10537361555) (lf 10537361555)) (node (lf 48933166948361) (lf 1062958370958917692) (lf 48933166948361) (lf 48933166948361)) (lf 974959) (lf 702640709391581200)) (node (node (lf 15100813469) (lf 1062972121162809418) (lf 15100813469) (lf 15100813469)) (lf 14698602707) (lf 3457327) (lf 8265069170114444247064))))) (node (node (node (node (node (lf 90119) (lf 981868289167409176) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 122610311200856) (lf 15100813457) (lf 15100813457)) (lf 1728709) (lf 3424565)) (node (node (lf 5033271307) (lf 105561169854504) (lf 5033271307) (lf 5033271307)) (node (lf 100067571941522) (lf 8707628891700623392780) (lf 100067571941522) (lf 100067571941522)) (lf 778319) (lf 3449251)) (node (node (lf 12013756563) (lf 864793388137316410) (lf 12013756563) (lf 12013756563)) (node (lf 4362575901) (lf 8560118003799113007142) (lf 4362575901) (lf 4362575901)) (lf 16846250155) (lf 109964249595956)) (node (node (lf 14698111123) (lf 1044957719029415956) (lf 14698111123) (lf 14698111123)) (node (lf 15638012103) (lf 1044950569250865212) (lf 15638012103) (lf 15638012103)) (lf 2105583) (lf 79172353720336))) (node (node (node (lf 7158066364012550996100) (lf 85769960357916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 666607515668217864) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 103367511432038939215052822) (lf 3260741)) (node (node (lf 5167620109) (lf 981902372551442472) (lf 5167620109) (lf 5167620109)) (node (lf 101717107859607) (lf 7305793435686459179020) (lf 101717107859607) (lf 101717107859607)) (lf 1925351) (lf 878287699444989976)) (node (node (lf 10268876933) (lf 119854821228620) (lf 10268876933) (lf 10268876933)) (node (lf 17248559289) (lf 1044928579018129450) (lf 17248559289) (lf 17248559289)) (lf 1657386792662171752) (lf 900827140743299136)) (node (node (lf 88521223348365) (lf 105014769680426) (lf 88521223348365) (lf 88521223348365)) (node (lf 981897982089117834) (lf 990899676335767620) (lf 981897982089117834) (lf 981897982089117834)) (lf 2105537) (lf 8264843990133075312664))) (node (node (node (lf 882786900221427845) (lf 8043744272225569259548) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053944579064422562) (lf 882780298319200264) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 66526426767385) (lf 3342675)) (node (node (lf 5301985295) (lf 100063074762804) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542185) (lf 1062926485121859596) (lf 35737953542185) (lf 35737953542185)) (lf 16040927463) (lf 89620666974236)) (node (node (lf 1253401) (lf 1004393985495842824) (lf 1253401) (lf 1253401)) (node (lf 11953940561512599404548) (lf 882806686598266936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 66527500640313) (lf 123158389325900)) (node (node (lf 1319067) (lf 1004423675531460664) (lf 1319067) (lf 1319067)) (lf 12249124504285601103884) (lf 3490065) (lf 8264925054926368129048))) (node (node (node (lf 22541666230281) (lf 117653515960360) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452199) (lf 7453151215494289850380) (lf 11745452199) (lf 11745452199)) (lf 53332555702301) (lf 3514795)) (node (node (lf 1187983) (lf 963883575726948404) (lf 1187983) (lf 1187983)) (node (lf 94905178124558541550600218) (lf 891794094777925652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 108807751488355205487820872) (lf 109964249595944)) (node (node (lf 101715631349897) (lf 1004411577950584844) (lf 101715631349897) (lf 101715631349897)) (node (lf 7896134315035445444742) (lf 8707854095871248138296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846266589) (lf 123158389456992)) (node (node (lf 4362346525) (lf 1004423676336767044) (lf 4362346525) (lf 4362346525)) (lf 123159128375440) (lf 3473695) (lf 864774699392434200)))) (node (node (node (node (lf 1106053) (lf 83570937692184) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 1044957723861254236) (lf 1466531) (lf 1466531)) (lf 14832672917) (lf 3473719)) (node (node (lf 13624254603) (lf 1008916274136809512) (lf 13624254603) (lf 13624254603)) (node (lf 4094074931) (lf 7453313345080875483148) (lf 4094074931) (lf 4094074931)) (lf 1827023) (lf 3219847)) (node (node (lf 1220629) (lf 109958679593032) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 8707773021182350671910) (lf 516151) (lf 516151)) (lf 7584194637) (lf 8053612596)) (node (node (lf 8043618171440365453450) (lf 1004403883113906214) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490495625) (lf 129749620555836) (lf 13490495625) (lf 13490495625)) (lf 2056415) (lf 79169937899536))) (node (node (node (lf 4630585349) (lf 963856087936040988) (lf 4630585349) (lf 4630585349)) (node (lf 7046766631) (lf 747672308961034248) (lf 7046766631) (lf 7046766631)) (lf 1108007568553951382) (lf 3342663)) (node (node (lf 702640716170477700) (lf 1008926169741606952) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651826838) (lf 8117450174931155845132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925283) (lf 878301993096364056)) (node (node (lf 3691192343) (lf 8265105228598277226574) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 1044928579018358826) (lf 581699) (lf 581699)) (lf 7986896979) (lf 981891934036115520)) (node (node (lf 8117288054694580748428) (lf 1004403883919212594) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132458688581) (lf 8707854102468317904964) (lf 51132458688581) (lf 51132458688581)) (lf 3219847) (lf 83566373699608))) (node (node (node (lf 4765048839) (lf 1008892085954936860) (lf 4765048839) (lf 4765048839)) (node (lf 352269) (lf 7453367386077380771848) (lf 352269) (lf 352269)) (lf 104576584825608357357895706) (lf 3473751)) (node (node (lf 11745222795) (lf 105561169854516) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119913) (lf 6567788569145960087572) (lf 66524279119913) (lf 66524279119913)) (lf 16040911047) (lf 89620667269148)) (node (node (lf 48932092846101) (lf 1004411577682149384) (lf 48932092846101) (lf 48932092846101)) (node (lf 47834058006599) (lf 101160975827000) (lf 47834058006599) (lf 47834058006599)) (lf 13872496543862660726840) (lf 1008919577168183374)) (node (node (lf 1826977) (lf 122608834625596) (lf 1826977) (lf 1826977)) (lf 12322920488879339945998) (lf 3293461) (lf 83567984410648))) (node (node (node (lf 79791760605864921497911300) (lf 8053489704) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 747674507984289804) (lf 16040452263) (lf 16040452263)) (lf 123709890977949) (lf 3211625)) (node (node (lf 1187981) (lf 1008923970718318644) (lf 1187981) (lf 1187981)) (node (lf 855786745484361882) (lf 1062930883168141332) (lf 855786745484361882) (lf 855786745484361882)) (lf 15638249672) (lf 123156241842216)) (node (node (lf 828746454143238280) (lf 122604942458892) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1646665) (lf 107758045659196) (lf 1646665) (lf 1646665)) (lf 1941725) (lf 684626310882066448)) (node (node (lf 6509830169) (lf 1004418178912763974) (lf 6509830169) (lf 6509830169)) (lf 1728595) (lf 3260709) (lf 8043681219631762702360)))) (node (node (node (node (lf 1597573) (lf 864776894657396764) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 6272523563778688778248) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 3375425)) (node (node (lf 13624369291) (lf 119852807847976) (lf 13624369291) (lf 13624369291)) (node (lf 4094074901) (lf 882782497342455820) (lf 4094074901) (lf 4094074901)) (lf 12987084341976450695200) (lf 3408255)) (node (node (lf 10182836929063844724740) (lf 963880279473832008) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564855) (lf 828755793951522858) (lf 1564855) (lf 1564855)) (lf 7584211047) (lf 107214598504502)) (node (node (lf 85835946946058649289785356) (lf 1004413778718703654) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 50033081294923) (lf 7453376426261984362564) (lf 50033081294923) (lf 50033081294923)) (lf 9445859000902036996286) (lf 1008885487811067920))) (node (node (node (lf 4630683653) (lf 85769960456220) (lf 4630683653) (lf 4630683653)) (node (lf 7046766601) (lf 765686707470549000) (lf 7046766601) (lf 7046766601)) (lf 66526963769431) (lf 3359055)) (node (node (lf 85771370446980) (lf 123153356161064) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772813353) (lf 8707754992490189996044) (lf 31339772813353) (lf 31339772813353)) (lf 860261) (lf 107212584878104)) (node (node (lf 10268893319) (lf 1008923971792142422) (lf 10268893319) (lf 10268893319)) (node (lf 1630403) (lf 828760193877082162) (lf 1630403) (lf 1630403)) (lf 8121147479) (lf 107215269527616)) (node (node (lf 990879889489035404) (lf 122607492595762) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 51132458688525) (lf 1044943972181147718) (lf 51132458688525) (lf 51132458688525)) (lf 3178761) (lf 900803493189976088))) (node (node (node (lf 13355786375) (lf 927837185984806952) (lf 13355786375) (lf 13355786375)) (node (lf 499725) (lf 8117477194329896861704) (lf 499725) (lf 499725)) (lf 9224371956933029675210) (lf 3490139)) (node (node (lf 13892968591) (lf 1008916274136809524) (lf 13892968591) (lf 13892968591)) (node (lf 66524279021593) (lf 8707628896098669903892) (lf 66524279021593) (lf 66524279021593)) (lf 15503777959) (lf 107212853674012)) (node (node (lf 84628054252200188107210760) (lf 1004423672310235144) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 98531217821732469624815622) (lf 7453367412465659838520) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056427) (lf 981902379597906006)) (node (node (lf 1826971) (lf 14965997628) (lf 1826971) (lf 1826971)) (lf 16040714439) (lf 3522841) (lf 1008889885857579032))) (node (node (node (lf 110511187370117) (lf 1008906378532012072) (lf 110511187370117) (lf 110511187370117)) (node (lf 1425552) (lf 765688906493804556) (lf 1425552) (lf 1425552)) (lf 1843421) (lf 3441009)) (node (node (lf 3422724115) (lf 119854821228596) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026805) (lf 990873288056700948) (lf 35738222026805) (lf 35738222026805)) (lf 7315742795) (lf 13087211560)) (node (node (lf 3959660571) (lf 1004393986301149204) (lf 3959660571) (lf 3959660571)) (node (lf 57730333745223) (lf 909835981346619452) (lf 57730333745223) (lf 57730333745223)) (lf 1056879) (lf 8264825971336519286800)) (node (node (lf 10805813401) (lf 1062972120894373958) (lf 10805813401) (lf 10805813401)) (lf 12470404365078690807826) (lf 3162411) (lf 1008889885857775640)))) (node (node (node (node (lf 1204363) (lf 963856087935942684) (lf 1204363) (lf 1204363)) (node (lf 10847144912192706764806) (lf 630578720528236552) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 47834326425623) (lf 3522881)) (node (node (lf 15944059559947) (lf 963883575726948392) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 76971720015884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 876647) (lf 89619861962768)) (node (node (lf 10268876947) (lf 1008923970718318668) (lf 10268876947) (lf 10268876947)) (node (lf 96718788228421268288241696) (lf 8707691958588081111082) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040943791) (lf 1008908582051905594)) (node (node (lf 85837127663780156267462668) (lf 1044957720237375526) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99740291233316286277107722) (lf 909834882774548548) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8657969249) (lf 6420169582758764707864))) (node (node (node (lf 13221568645) (lf 981870486714155036) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380318601226) (lf 828737102253850632) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 66526426882073) (lf 3490127)) (node (node (lf 3154255887) (lf 8264979110216524578862) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558553) (lf 8707773006888699510796) (lf 35737953558553) (lf 35737953558553)) (lf 1892455) (lf 981891931351760920)) (node (node (lf 14429642899) (lf 122604673818632) (lf 14429642899) (lf 14429642899)) (node (lf 11953940561512800755778) (lf 1062947375842558002) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 16577781943) (lf 109964249989192)) (node (node (lf 221207) (lf 1004411580903374904) (lf 221207) (lf 221207)) (node (lf 59928551661581) (lf 8707908148962381332554) (lf 59928551661581) (lf 59928551661581)) (lf 3326217) (lf 981868287690604568))) (node (node (node (lf 13355901063) (lf 105557411659816) (lf 13355901063) (lf 13355901063)) (node (lf 1351139265865924620) (lf 8707908112678497615880) (lf 1351139265865924620) (lf 1351139265865924620)) (lf 1810525) (lf 3408225)) (node (node (lf 1224996691971784712) (lf 119852807847988) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12416630936) (lf 828743701202665492) (lf 12416630936) (lf 12416630936)) (lf 66528037642313) (lf 102265520603176)) (node (node (lf 101715094462601) (lf 1004400582834143244) (lf 101715094462601) (lf 101715094462601)) (node (lf 118210990497927) (lf 945857082723811384) (lf 118210990497927) (lf 118210990497927)) (lf 16846250171) (lf 1008926176385433690)) (node (node (lf 8191210140627507527822) (lf 1004411581708681284) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 13893181585) (lf 3490077) (lf 819738703118647320))) (node (node (node (lf 900799099506311300) (lf 900825483422728232) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439284441139) (lf 7748398199865981878284) (lf 32439284441139) (lf 32439284441139)) (lf 1826911) (lf 3539313)) (node (node (lf 10403094675) (lf 864791192066850870) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504349) (lf 8560054953404329705510) (lf 33539064504349) (lf 33539064504349)) (lf 15906726059) (lf 107214061633582)) (node (node (lf 10537361547) (lf 1004410478975811604) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 945866977925742652) (lf 57729259970569) (lf 57729259970569)) (lf 909375) (lf 702640710196887568)) (node (node (lf 10805780625) (lf 122609640079442) (lf 10805780625) (lf 10805780625)) (lf 14430134419) (lf 3506479) (lf 8043744270026546003992))))) (node (node (node (node (node (lf 155655) (lf 981868289704280088) (lf 155655) (lf 155655)) (node (lf 15101075617) (lf 127558314950744) (lf 15101075617) (lf 15101075617)) (lf 14161584277) (lf 3359031)) (node (node (lf 9597722763) (lf 109956263641128) (lf 9597722763) (lf 9597722763)) (node (lf 102266595197074) (lf 801717703512834060) (lf 102266595197074) (lf 102266595197074)) (lf 1843423) (lf 3506553)) (node (node (lf 14161240211) (lf 1008908577555447866) (lf 14161240211) (lf 14161240211)) (node (lf 4094074909) (lf 8707691956389057855526) (lf 4094074909) (lf 4094074909)) (lf 15772246187) (lf 13086851124)) (node (node (lf 12550627467) (lf 1062972117538930708) (lf 12550627467) (lf 12550627467)) (node (lf 13490512009) (lf 1062964968028782652) (lf 13490512009) (lf 13490512009)) (lf 2105567) (lf 79172890591248))) (node (node (node (lf 872488965) (lf 8264925057125391384604) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 7231790284410349322248) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 103367511432038389123694614) (lf 3293509)) (node (node (lf 81000833945388945089052676) (lf 1008923970718318632) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 7453367388276404027404) (lf 135802102669479) (lf 135802102669479)) (lf 1892547) (lf 89620398538776)) (node (node (lf 10537312389) (lf 123152819290188) (lf 10537312389) (lf 10537312389)) (node (lf 1153027620231119008) (lf 1062942977796046890) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1657395039200723052) (lf 105564055633984)) (node (node (lf 121506840682637) (lf 122606955724842) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053955576127045770) (lf 1044942872669519940) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17248821441) (lf 702645112269930520))) (node (node (node (lf 1105927) (lf 8265105201110486532124) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 74772696760328) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 51133398278219) (lf 3359063)) (node (node (lf 9731956875) (lf 100063611633716) (lf 9731956875) (lf 9731956875)) (node (lf 35737953542169) (lf 8560280119092047478796) (lf 35737953542169) (lf 35737953542169)) (lf 16577798375) (lf 89620667072540)) (node (node (lf 48929945346069) (lf 1004400582565707784) (lf 48929945346069) (lf 48929945346069)) (node (lf 13490495621) (lf 891813885987225656) (lf 13490495621) (lf 13490495621)) (lf 13872528070710259417176) (lf 10939662412)) (node (node (lf 1319063) (lf 1044957721445335096) (lf 1319063) (lf 1319063)) (lf 1695823) (lf 3522833) (lf 819738698689445912))) (node (node (node (lf 40133852274697) (lf 119852807651368) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452175) (lf 666609716570521612) (lf 11745452175) (lf 11745452175)) (lf 1567305453124812828) (lf 3539297)) (node (node (lf 9731940489) (lf 981897974504865844) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 909808493555843092) (lf 102816351084699) (lf 102816351084699)) (lf 108807456308923179341512744) (lf 10939367464)) (node (node (lf 6789122479188201341064) (lf 1004413776973873164) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8486430125394151096454) (lf 891820483057057852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2105581) (lf 123158389522528)) (node (node (lf 6509830173) (lf 1044957722250641476) (lf 6509830173) (lf 6509830173)) (lf 13826064528) (lf 3490079) (lf 900803493458673688)))) (node (node (node (node (lf 1138821) (lf 85765396955164) (lf 1138821) (lf 1138821)) (node (lf 434217) (lf 1062977070374420584) (lf 434217) (lf 434217)) (lf 1810581) (lf 3506487)) (node (node (lf 11476787339) (lf 109959216431144) (lf 11476787339) (lf 11476787339)) (node (lf 3557187605) (lf 828739303156154380) (lf 3557187605) (lf 3557187605)) (lf 1843297) (lf 3416479)) (node (node (lf 29139004497941) (lf 109959216463944) (lf 29139004497941) (lf 29139004497941)) (node (lf 516143) (lf 990883183661350950) (lf 516143) (lf 516143)) (lf 1941738) (lf 878307492667850806)) (node (node (lf 1286173) (lf 122606687060006) (lf 1286173) (lf 1286173)) (node (lf 15638012041) (lf 1044956066809086012) (lf 15638012041) (lf 15638012041)) (lf 2023663) (lf 927820693310439440))) (node (node (node (lf 1409392645) (lf 981870486713958428) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 747672310840082440) (lf 57727112241161) (lf 57727112241161)) (lf 1108007568553853078) (lf 3162443)) (node (node (lf 702640716170477700) (lf 119854284357672) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653868811560468630) (lf 8560172032700990390284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1597603) (lf 878304192119652376)) (node (node (lf 5838675991) (lf 963883577471844430) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 1062942977796276266) (lf 614467) (lf 614467)) (lf 8255332435) (lf 1008911880586788928)) (node (node (lf 990879889489084564) (lf 122607492366386) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 59928551710789) (lf 8707908145663846449220) (lf 59928551710789) (lf 59928551710789)) (lf 3260675) (lf 819738698689347608))) (node (node (node (lf 9597689991) (lf 85769960947740) (lf 9597689991) (lf 9597689991)) (node (lf 892971) (lf 882780299661443080) (lf 892971) (lf 892971)) (lf 138003542139083) (lf 3539287)) (node (node (lf 13892706443) (lf 109956263641140) (lf 13892706443) (lf 13892706443)) (node (lf 66524279119897) (lf 747678906030800916) (lf 66524279119897) (lf 66524279119897)) (lf 16040911015) (lf 963877533110681628)) (node (node (lf 48932092846089) (lf 1004413776705437704) (lf 48932092846089) (lf 48932092846089)) (node (lf 47834057990151) (lf 990893079265771576) (lf 47834057990151) (lf 47834057990151)) (lf 113643749955258445145505848) (lf 1008919579315667022)) (node (node (lf 1269911) (lf 122609103093820) (lf 1269911) (lf 1269911)) (lf 12322920488879339913230) (lf 3326229) (lf 927825091356950552))) (node (node (node (lf 79791760605869319544422404) (lf 864791188308672552) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8781505959233624260750) (lf 8560036924712169029644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810651) (lf 3309929)) (node (node (lf 1187977) (lf 117655261069364) (lf 1187977) (lf 1187977)) (node (lf 1126004372998078634) (lf 7453367392674450538516) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15638249672) (lf 123158389325864)) (node (node (lf 828750302635278472) (lf 1004423672578670604) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 48933166964805) (lf 990899676335603772) (lf 48933166964805) (lf 48933166964805)) (lf 140754267504860) (lf 684626311687372816)) (node (node (lf 4362346513) (lf 122608834773062) (lf 4362346513) (lf 4362346513)) (lf 63228026216531) (lf 3309861) (lf 8265042148516679974936)))) (node (node (node (node (lf 1138823) (lf 900805692213231644) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 630578718649188360) (lf 30239724216359) (lf 30239724216359)) (lf 48934106587207) (lf 3440961)) (node (node (lf 13624500363) (lf 123151745384488) (lf 13624500363) (lf 13624500363)) (node (lf 11363464596172608782356) (lf 891789696731414540) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12987084341976450662432) (lf 3441023)) (node (node (lf 10182836931262867980292) (lf 1008916275747618888) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564847) (lf 7231952432688632627242) (lf 1564847) (lf 1564847)) (lf 7584211023) (lf 864793393975787578)) (node (node (lf 85837127537679366701088780) (lf 1004418176765280294) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 43435877294091) (lf 891820484265033796) (lf 43435877294091) (lf 43435877294091)) (lf 8658034801) (lf 79172353818640))) (node (node (node (lf 565253) (lf 837755297698627612) (lf 565253) (lf 565253)) (node (lf 57728185999369) (lf 8560054936911655288840) (lf 57728185999369) (lf 57728185999369)) (lf 53332287348761) (lf 3408207)) (node (node (lf 85771571798148) (lf 8053981224) (lf 85771571798148) (lf 85771571798148)) (node (lf 31339772813337) (lf 7748542315054057996300) (lf 31339772813337) (lf 31339772813337)) (lf 7315693637) (lf 927848735823216664)) (node (node (lf 12282175639) (lf 1008923972329013334) (lf 12282175639) (lf 12282175639)) (node (lf 1663171) (lf 97862440943666) (lf 1663171) (lf 1663171)) (lf 8121147447) (lf 107215269593152)) (node (node (lf 270363) (lf 1044957721042681906) (lf 270363) (lf 270363)) (node (lf 59928551710733) (lf 8707809069770579001418) (lf 59928551710733) (lf 59928551710733)) (lf 3211529) (lf 83567984312344))) (node (node (node (lf 11208351879) (lf 1008901980485435432) (lf 11208351879) (lf 11208351879)) (node (lf 892989) (lf 8707773004689676255240) (lf 892989) (lf 892989)) (lf 9224371956933029675162) (lf 3277149)) (node (node (lf 1187857) (lf 109958679560244) (lf 1187857) (lf 1187857)) (node (lf 106115288719513) (lf 801722103438393364) (lf 106115288719513) (lf 106115288719513)) (lf 1908841) (lf 95668450738216)) (node (node (lf 84628054252200188107194376) (lf 1044957718224109576) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 118211393167559) (lf 882806687940509752) (lf 118211393167559) (lf 118211393167559)) (lf 2056411) (lf 1008923977362178134)) (node (node (lf 1237135) (lf 122610311200828) (lf 1237135) (lf 1237135)) (lf 13893165199) (lf 3391773) (lf 83570400329752))) (node (node (node (lf 110511187435657) (lf 100063074762792) (lf 110511187435657) (lf 110511187435657)) (node (lf 12886327440) (lf 7231889365801174908940) (lf 12886327440) (lf 12886327440)) (lf 15101304989) (lf 3457393)) (node (node (lf 5570207763) (lf 123152819290164) (lf 5570207763) (lf 5570207763)) (node (lf 4362575931) (lf 8707854076080038838292) (lf 4362575931) (lf 4362575931)) (lf 16040960235) (lf 95668450787374)) (node (node (lf 6107144219) (lf 1004400583371014164) (lf 6107144219) (lf 6107144219)) (node (lf 57729259986953) (lf 108857557303356) (lf 57729259986953) (lf 57729259986953)) (lf 1007735) (lf 684626315713904656)) (node (node (lf 10805813393) (lf 122609103208522) (lf 10805813393) (lf 10805813393)) (lf 12470512451469747699730) (lf 3457325) (lf 83570937397272)))) (node (node (node (node (lf 1335435) (lf 981870486713860124) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 8559919828922833928200) (lf 100617059360903) (lf 100617059360903)) (lf 103367511432038939215151174) (lf 3547567)) (node (node (lf 1946296333) (lf 1008919572671741992) (lf 1946296333) (lf 1946296333)) (node (lf 101717107957927) (lf 990868890009960460) (lf 101717107957927) (lf 101717107957927)) (lf 942183) (lf 963877532305375248)) (node (node (lf 10537312403) (lf 117655261069388) (lf 10537312403) (lf 10537312403)) (node (lf 11806492703664705601568) (lf 882798990016872490) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040911023) (lf 1008913531397734458)) (node (node (lf 85837127663781805736230924) (lf 1062972118746890278) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291233317385788735498) (lf 8117477227315245695044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8657969217) (lf 702645109854011416))) (node (node (node (lf 10000375941) (lf 85769423781916) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649227) (lf 828737104132898824) (lf 102816082649227) (lf 102816082649227)) (lf 66526963769417) (lf 3539279)) (node (node (lf 5301739535) (lf 1008901980485681198) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 8707809035685718540300) (lf 66524816023607) (lf 66524816023607)) (lf 7047274567) (lf 1008895936929988632)) (node (node (lf 12282159239) (lf 122609640030271) (lf 12282159239) (lf 12282159239)) (node (lf 11953832472922519257092) (lf 945853784188928050) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16577650871) (lf 113260637044812)) (node (node (lf 221199) (lf 1004413779926663224) (lf 221199) (lf 221199)) (node (lf 59929625468941) (lf 1044956066809086040) (lf 59929625468941) (lf 59929625468941)) (lf 3244301) (lf 1008889885857480728))) (node (node (node (lf 13356032135) (lf 109955995041832) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 6789068428839538032652) (lf 1433647) (lf 1433647)) (lf 53332555817037) (lf 3440993)) (node (node (lf 1224996691971768328) (lf 123151745384500) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 105565532897432) (lf 8560117993903508357140) (lf 105565532897432) (lf 105565532897432)) (lf 66528037642281) (lf 105564055535656)) (node (node (lf 88520954912905) (lf 1004403881369075724) (lf 88520954912905) (lf 88520954912905)) (node (lf 118211393151111) (lf 990893079266000952) (lf 118211393151111) (lf 118211393151111)) (lf 16846119099) (lf 119857707090010)) (node (node (lf 1318945) (lf 1004413780731969604) (lf 1318945) (lf 1318945)) (lf 15101190289) (lf 3522845) (lf 8264979098121896673304))) (node (node (node (lf 900803497552822404) (lf 963875879145439272) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 63225610018867) (lf 765688908372852748) (lf 63225610018867) (lf 63225610018867)) (lf 794719) (lf 3252619)) (node (node (lf 12013707411) (lf 1008906378532192310) (lf 12013707411) (lf 12013707411)) (node (lf 4094124061) (lf 801731997163995174) (lf 4094124061) (lf 4094124061)) (lf 16040943819) (lf 100066497314868)) (node (node (lf 12550643867) (lf 1004411578487455764) (lf 12550643867) (lf 12550643867)) (node (lf 57730333745161) (lf 990902974870536252) (lf 57730333745161) (lf 57730333745161)) (lf 115457138689183988937637950) (lf 79168327188496)) (node (node (lf 12953329817) (lf 1004423677276291154) (lf 12953329817) (lf 12953329817)) (lf 981902380672499858) (lf 3162419) (lf 8265105198911463276568))))) (node (node (node (node (node (lf 155659) (lf 1008889886931681304) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 129755190755416) (lf 1368227) (lf 1368227)) (lf 1728661) (lf 3408183)) (node (node (lf 10403029131) (lf 963880277192015912) (lf 10403029131) (lf 10403029131)) (node (lf 837769598262853778) (lf 828739301277106188) (lf 837769598262853778) (lf 837769598262853778)) (lf 1827035) (lf 3539321)) (node (node (lf 14161436819) (lf 1008908578629353530) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 1044926379994873894) (lf 532543) (lf 532543)) (lf 1941613) (lf 117660831105076)) (node (node (lf 14698111115) (lf 1004396186532397094) (lf 14698111115) (lf 14698111115)) (node (lf 128106595147913) (lf 120952453791804) (lf 128106595147913) (lf 128106595147913)) (lf 2056439) (lf 783705503489703952))) (node (node (node (lf 1409359877) (lf 85767007666204) (lf 1409359877) (lf 1409359877)) (node (lf 3825541159) (lf 6272640657369000624136) (lf 3825541159) (lf 3825541159)) (lf 1108007568553951430) (lf 3342661)) (node (node (lf 86321394720907) (lf 117655261069352) (lf 86321394720907) (lf 86321394720907)) (node (lf 7010591510958326464662) (lf 7748515293456293724172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892515) (lf 878297595049787416)) (node (node (lf 702645114753925252) (lf 123153356161100) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1597507) (lf 8707746001783609655338) (lf 1597507) (lf 1597507)) (lf 1657395039200723048) (lf 107215269232704)) (node (node (lf 121506572181645) (lf 1044957720505810986) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173196812426) (lf 1062957271447437380) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3162371) (lf 702645112806801432))) (node (node (node (lf 2617319431) (lf 981870488190664732) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 1044909887320457224) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 104575551798932480008470554) (lf 3408215)) (node (node (lf 9731956871) (lf 1008908577555300404) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023605) (lf 8707854071681992327180) (lf 66524816023605) (lf 66524816023605)) (lf 15638257863) (lf 837759151358033948)) (node (node (lf 31337759285257) (lf 122604673794056) (lf 31337759285257) (lf 31337759285257)) (node (lf 109964384813188) (lf 909828284765143096) (lf 109964384813188) (lf 109964384813188)) (lf 13872528070710259417144) (lf 13087211596)) (node (node (lf 1319055) (lf 1062972119954849848) (lf 1319055) (lf 1319055)) (lf 12322920488879339946054) (lf 3178773) (lf 864774695634239512))) (node (node (node (lf 40134926016521) (lf 123151745187880) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 8707529812508821061644) (lf 16040452267) (lf 16040452267)) (lf 15101305051) (lf 3162467)) (node (node (lf 9731940489) (lf 1008919572671742004) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109979) (lf 81369766526996) (lf 138001260109979) (lf 138001260109979)) (lf 108807751456828358694338600) (lf 13086851112)) (node (node (lf 720660063086346376) (lf 1004418175020449804) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8486466154191170060422) (lf 909834881834975292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2105565) (lf 13087211632)) (node (node (lf 2214797329) (lf 1062972120760156228) (lf 2214797329) (lf 2214797329)) (lf 15034073232) (lf 3522847) (lf 7600959361861928157208)))) (node (node (node (node (lf 1204357) (lf 819740897712603164) (lf 1204357) (lf 1204357)) (node (lf 827445) (lf 5460866824533992112136) (lf 827445) (lf 827445)) (lf 1613973) (lf 3359035)) (node (node (lf 13624270987) (lf 113254932774952) (lf 13624270987) (lf 13624270987)) (node (lf 4094107701) (lf 8560117989505461846028) (lf 4094107701) (lf 4094107701)) (lf 12987084341976450695256) (lf 3359103)) (node (node (lf 10182728842672787832836) (lf 8043744296414825070664) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581247) (lf 8707908129171172032550) (lf 1581247) (lf 1581247)) (lf 1957999) (lf 1008906383028650038)) (node (node (lf 51129237020685) (lf 1004410480183771174) (lf 51129237020685) (lf 51129237020685)) (node (lf 1044945627757707400) (lf 1062970465587003452) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023647) (lf 963849490866274320))) (node (node (node (lf 106501) (lf 1008892084880834588) (lf 106501) (lf 106501)) (node (lf 3825541129) (lf 8560036922513145774088) (lf 3825541129) (lf 3825541129)) (lf 9076798001593970114710) (lf 3342667)) (node (node (lf 79174300680324) (lf 119854821228584) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515577) (lf 8707745985290935238668) (lf 1515577) (lf 1515577)) (lf 128658297077922) (lf 878307490654584856)) (node (node (lf 5838921751) (lf 8265123247394833252438) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 8707854088174666743850) (lf 680003) (lf 680003)) (lf 7718199347) (lf 1008913531800387648)) (node (node (lf 990879889489084556) (lf 1004410480989077554) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 42336231399437) (lf 8117477228414757322822) (lf 42336231399437) (lf 42336231399437)) (lf 3285391) (lf 837753097467265048))) (node (node (node (lf 10134560903) (lf 95661001654312) (lf 10134560903) (lf 10134560903)) (node (lf 4093992973) (lf 8707745983091911983112) (lf 4093992973) (lf 4093992973)) (lf 121510733373595) (lf 3359067)) (node (node (lf 11745222791) (lf 963880277192015924) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023593) (lf 6789167512429386874900) (lf 66524816023593) (lf 66524816023593)) (lf 16577781959) (lf 1008913529384468508)) (node (node (lf 84628054144109948558278664) (lf 1004418174752014344) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 98531217821735768226848834) (lf 1044936275599523896) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 13872528070709319761976) (lf 113260637323342)) (node (node (lf 1269903) (lf 122609640030268) (lf 1269903) (lf 1269903)) (lf 13893198023) (lf 3424537) (lf 963853888912785432))) (node (node (node (lf 110510650499207) (lf 900819985864507432) (lf 110510650499207) (lf 110510650499207)) (node (lf 12953444497) (lf 8707610877302113878028) (lf 12953444497) (lf 12953444497)) (lf 14832853149) (lf 3285391)) (node (node (lf 1319057) (lf 117655797940276) (lf 1319057) (lf 1319057)) (node (lf 1126004372998078618) (lf 8707745989688981749780) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1908936) (lf 10939662376)) (node (node (lf 828750302635262088) (lf 1044957718492545036) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 57729259987013) (lf 1044942872669356092) (lf 57729259987013) (lf 57729259987013)) (lf 1056891) (lf 6862873421732043227152)) (node (node (lf 6509830161) (lf 1004423676470984774) (lf 6509830161) (lf 6509830161)) (lf 63228026183699) (lf 3326245) (lf 900803496411463704)))) (node (node (node (node (lf 1204359) (lf 85767007567900) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109426215) (lf 7231754255613330292744) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 48934106587159) (lf 3473729)) (node (node (lf 7453250302387237781643) (lf 7516815400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 909804095509331980) (lf 1499191) (lf 1499191)) (lf 1153045214564941984) (lf 734172510832263184)) (node (node (lf 10182836931263069331460) (lf 963883575726948428) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1581121) (lf 828755795830571050) (lf 1581121) (lf 1581121)) (lf 7584210991) (lf 878307492936286266)) (node (node (lf 85837127663781805736280084) (lf 122606687289382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50032947060747) (lf 8707755023276515573828) (lf 50032947060747) (lf 50032947060747)) (lf 8658034785) (lf 79172890689552))) (node (node (node (lf 9463472261) (lf 864776895462899740) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8707628889501600137224) (lf 1400875) (lf 1400875)) (lf 66526426882121) (lf 3440975)) (node (node (lf 1140973579) (lf 1008901980485484590) (lf 1140973579) (lf 1140973579)) (node (lf 66524279136309) (lf 909804096448970764) (lf 66524279136309) (lf 66524279136309)) (lf 893029) (lf 963859940656201752)) (node (node (lf 14429659287) (lf 117655798153302) (lf 14429659287) (lf 14429659287)) (node (lf 1728707) (lf 990889780730888242) (lf 1728707) (lf 1728707)) (lf 7986667575) (lf 963880284506996808)) (node (node (lf 270351) (lf 122607895019576) (lf 270351) (lf 270351)) (node (lf 59929625468997) (lf 1062960569982320714) (lf 59929625468997) (lf 59929625468997)) (lf 3227913) (lf 927825091356852248))) (node (node (node (lf 13355835527) (lf 100059182432296) (lf 13355835527) (lf 13355835527)) (node (lf 892941) (lf 990866690986934280) (lf 892941) (lf 892941)) (lf 9224371956933029609626) (lf 3318163)) (node (node (lf 1224988445433233416) (lf 109959216431156) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105565532897432) (lf 8560090972305744085012) (lf 105565532897432) (lf 105565532897432)) (lf 66527500754985) (lf 10939170856)) (node (node (lf 84122774184073) (lf 1004384090159480844) (lf 84122774184073) (lf 84122774184073)) (node (lf 127007486189767) (lf 8707746009480191049784) (lf 127007486189767) (lf 127007486189767)) (lf 2056379) (lf 117660831318102)) (node (node (lf 1564823) (lf 127558314950716) (lf 1564823) (lf 1564823)) (lf 8781650092016033906830) (lf 3440925) (lf 83570937200664))) (node (node (node (lf 684626317392527492) (lf 100063611633704) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1573008) (lf 7305676342096147333132) (lf 1573008) (lf 1573008)) (lf 15101304989) (lf 3482023)) (node (node (lf 5570453523) (lf 123153356161076) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 8707908119275567382548) (lf 35738222026781) (lf 35738222026781)) (lf 16846266603) (lf 878307492130979886)) (node (node (lf 6107389979) (lf 1004403881905946644) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745221) (lf 1044943972181000252) (lf 57730333745221) (lf 57730333745221)) (lf 1007727) (lf 684626316250775568)) (node (node (lf 12953329821) (lf 1044957722653294666) (lf 12953329821) (lf 12953329821)) (lf 12470512453668770955282) (lf 3359023) (lf 7896134288639582126104)))) (node (node (node (node (lf 1597579) (lf 1008892084880736284) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 8707493781512778776584) (lf 819750800901554310) (lf 819750800901554310)) (lf 103366625961301253300994070) (lf 3178821)) (node (node (lf 42333143965709) (lf 113257214492712) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957911) (lf 1044912086343712780) (lf 101717107957911) (lf 101717107957911)) (lf 942187) (lf 89619862257680)) (node (node (lf 86321931657349) (lf 117655797940300) (lf 86321931657349) (lf 86321931657349)) (node (lf 11806492703664705568800) (lf 93464394432554) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040714415) (lf 102265521045562)) (node (node (lf 86322065875085) (lf 122606955495466) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314768011) (lf 8707773037675025088580) (lf 129207314768011) (lf 129207314768011)) (lf 8657838145) (lf 7895909108658213191704))) (node (node (node (lf 13221601413) (lf 85769960652828) (lf 13221601413) (lf 13221601413)) (node (lf 129205167055019) (lf 8560117987306438590472) (lf 129205167055019) (lf 129205167055019)) (lf 53332287234073) (lf 3162451)) (node (node (lf 5301723147) (lf 864791188308672564) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136297) (lf 990868890010189836) (lf 66524279136297) (lf 66524279136297)) (lf 7047274535) (lf 1008913529116033048)) (node (node (lf 14429642887) (lf 14965997631) (lf 14429642887) (lf 14429642887)) (node (lf 97926681079912863791333380) (lf 990889780731117618) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 135805122822326) (lf 117660831105100)) (node (node (lf 188431) (lf 1004418177973239864) (lf 188431) (lf 188431)) (node (lf 12249124496039062568972) (lf 1062970465587003480) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3375377) (lf 83570400231448))) (node (node (node (lf 7305658333200028598407) (lf 5100699688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 666609714691473420) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 53332555816989) (lf 3473761)) (node (node (lf 9731956877) (lf 7516815412) (lf 9731956877) (lf 9731956877)) (node (lf 12886417560) (lf 8707691946493453205524) (lf 12886417560) (lf 12886417560)) (lf 62129453998121) (lf 107215269134376)) (node (node (lf 101715631349909) (lf 122604942229516) (lf 101715631349909) (lf 101715631349909)) (node (lf 127007486173319) (lf 1044936275599753272) (lf 127007486173319) (lf 127007486173319)) (lf 2056429) (lf 119859854639194)) (node (node (lf 2214830105) (lf 1004418178778546244) (lf 2214830105) (lf 2214830105)) (lf 15101141137) (lf 3359007) (lf 837753101091291160))) (node (node (node (lf 900803498022609030) (lf 1008911876090232872) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11289920813158069854226) (lf 8117333081340843999244) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 778331) (lf 3375481)) (node (node (lf 12013723795) (lf 963870383332311094) (lf 12013723795) (lf 12013723795)) (node (lf 4362575925) (lf 828753594928267302) (lf 4362575925) (lf 4362575925)) (lf 16040943787) (lf 102265520603188)) (node (node (lf 14698127515) (lf 1004418175557320724) (lf 14698127515) (lf 14698127515)) (node (lf 13490512069) (lf 1044946171204288572) (lf 13490512069) (lf 13490512069)) (lf 2105595) (lf 79169937801232)) (node (node (lf 15100813465) (lf 1044957723190165586) (lf 15100813465) (lf 15100813465)) (lf 14832787653) (lf 3309875) (lf 963853891194765336))))))
set_option maxRecDepth 524288 in
private def p18853 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178e34885e28b5b1a442d6464f8d22193a322c6910c8918ce34886328c1f1a4430746058d22181231fc66f0ca916f633e85bc89431a2425043098d120c222f3c6890c7d15f6349857c8bcb1a542be45e38d1e15f2250c667094107062f281c08bbf178c0e045b18bce07022d6c5df038100262d880088b4f16b400443098b4e0022171c30905c5112623f8448883b120420e442189021082212c4810849107e240841e8847120421143c989060f221e3c483078d0f3624183cc87370cb41cd43f7865e0fda248c47d0921123e23e848e98e7121c6394c69862231a25efc48717bd312e1878c4a98af121462b4c51840e3142620c4891881316e1048c5a989b0c446264c2d89a630b2640c1ef186530462cf8c1098570cd46154c19866a3062606c1f9181930261958c0897c70cc45f148fb88e223ea136c31504d90f5e24583d684830824120424584120912121c20904850d1e198834688a7121c22943a9866a0ea21d1c33507450e8619a83a085570c4c15542ad86260ab2176c31105d90bae18882ea844b081c1124221840e0882123c209048d0a0e105828287fb0cdc1fe421f840e087a1b3c33306cd10be244842e885b1224216442b891210aa154c31305510a1e10582868503082c140428584160a121b4c33306d10d96199836486c30ccc1b0436386660d8a1d2c33507490e9e19a83a6884f12242134429891210a2192c30f0649125e242849688b3121c22c4455890e115222bc48708ad2d6619a8b5898df0ccc6374bb384122eca5f4c48917d106ce10581b297eb0c4c5fa4c7f8072314c0934c7d8cba173e34185ce98f7045463ccc3d068131de07a8c5e8c131a0c3044c7582fa06a2639c18717bd31c6028805d071d31be02e84d306d1033e06780cb00450d06194834098db11cc24b4c6b826e0d622eec1e50cca065c30e85dc98d3155c1764c67847e0bb224ac47d092913b626484ec854f0c4c09a82a698cb1974340c6830d01318e26484e898c3014401c807698bf0ca40198113187a0d021acc4890a720d642164c5d871e0f3c1b44c5b866a14142574c59890a07fc2d0849685df0c441774c5783fe125a62ac013003201da629c01700ed08f61438023047a06141784c5180a20892627c4d1099a164a626c55705dd312e2d183248caf19b42dcc6570b7131260fd816c97af081c26482208bef2f5c2fb42f186220bc2623c3110aae0bc2621c17d035d2ece2828095048d2e9625884e68a3b147428d84ae972b0e3c1e9836895732ae45d2837517292ae61bd8371176524562218910887310ec21a843912292aae55c8c4315560eb45634c439572310c1d58aae988b0dec258834098870ec455ccabb15720edc55247d98fb2310c62288bf05a22312622c2bb0582232a621c7d90fae1f1415e87c6988304dc2154bab87660ebc5d54c3f838607340b346258cae18922e5c6570b9530f631385cd8c2217323edc4d30fb530ee18785a5040a0c9261cc45f0f7530de2d1856c986b145c18680bb04bd30ce23e859b092517f6199848b09120da20b7c6890bf905ae0b581c502dd30c608383fc85330c2c14c45b58b6a1882608c307182130be015833e985b0a743ed4c2b81160e8a614c4890276008c0bc81da984f1a442fb419588fa124c0ca8c258cb6175634685d49847166c23e8515079a149c610cbd70c6502d62a984ae816302c400680b48447081c11147db840e1f6a60fc1bd01b130760ba844a9837145c10a82609833022c1d34c1789f2143260ac47d03e230442498c138c3219863318660982307c418f4c0f826a07f416a816c981b121423a84968367041c14141b18362070c0d94c0b89660842604c4c100960d4a603c06b0d1717a42dac68b0b69301601b80e70159300e07580ae9803094c5a5433b86520cea5fdc03717f50d0e194834297ff07cc0b44bfd8156067c0d181da810303940404bfb81ca02ba5fccadb17ef0a4c5a54bf58a7a05041544b17962e092c5464bf197e22d825f9c0ed00f52fb60438bec8c5b18b4344861e97e3093412b8b1701122a325f7c25715192fb600a800d010a039c03c8beb82ba055c0ed4be98a7a05042154be7822a2f962f585c98cde17222f0c1c10ca21a342f04be3807e0d1a5f0c12d0a66054c2a685d18ba2198c342467f8c0a1a4433f4bdf8aaa1152040c089015501fe040800b00fd190619a864097bb03e40ed8159024d19062828095074903ee0448263048903e607d80f903b517c632085f097b7122c28f83d69797082c5e54bd984c609ca5ebc6910ce118a6344862c8b5316a431446418d1219a22f9c6890be516be2d786408cd712f41a845ab8b5619aa5eac5950a912f4e34485f097a307ac23e806309262f3e06e85c18cbe04f633b85c0827704ec09f8022827304f409c8022979b04cc098802291f715540bf84548fb70174112431d860e0c72158c7db058e0ac416188768fb71f6c47d82b311051f6e15b82cb10d91f663ed8bcd059a0adc3ec4bcd8fb623ec15a87e28fb70b1c15882c50fb52f2e07e8282979307140e681ae923f1fd44938435123d2d660bd817f074d2d4e5e48b5907762d4a5e4c3b5075e2d5a5e2c17d17892f1e0e381cf035d29461b7837b06ee29425e2c0fd05090cf6194833c941f00a4018802f141d2afe55f8ac307722efa55fc3bb076e2afa5e1c1f10635) (ReplayFast.packedGroup 6 0x362101cccb068107e628a80bd17f906e60fc88f903720f7447488e10a2a15cc465859d04060d2c31986711939080e0fc80eb11f215cc465859d03720f74474851511c2080c28585250cf6186c656830305ea33b4419434b8ae6232c0f487d703c620cc0db88f903f206e41ee88e90a2a23841a583cd079623bc1a48391072604dc479842d02fe11ac2c384568ae707e40dc88e107ba23a41ef88d70406121447c830f04de038c45c886b061a030c26f850b0a4619e4338863b184e0d2c6758c1b19ce23bc47988c504720504464818903b511de0548c288373238447c88f70b3607e423b81b7037207c40f588cb0fae03b413788b910d6142c2b98c0f118915ce28b8c1b0bee149223bc8e111f223dc2cd81f908ee20cc0fa80eb0ae6124c32f86550a161494291851511d20f6c67e479782f205ec011447788ee232c2318c1c88ef166c0fc820108ee20cc075826f1172145c28585250cf21984249857388b6117461744778b36118c249865f0caa09bc45c851719390fb60bf81ae83f32f441f681f90f2e11dc0f688cb0b4a33dc24b447791c223e41f6879708ee02f447483d911ae21ac050850b19f511de1f68bd111f2338423b857311c21e5c050850b01b216fc2e186330cf2148c66a88e907b233f646b84df10d5338647088f907da1e5c050850b19c202f447483d911ae21ac67dc4df00ce148c5f080dc99c31e5c47c88e10142142c1f68ce110d5177e09e85de99f3194431a4cf787da11d45e8470b82fa311a1f6c79711ee07bc5e888f90b3609cc47083e707d2142c245851f01a633dc1f6845b08ba23cc0bf88fb0aaa0fac1fc845711de022c057803d035a07cc3eb8435025a125432e865f0c92195421085790a490fb61b583c50a1602842cd81ef0e1632045e7865d0cb6197c3248631027a19541e083c301b214942918391005612c40df80b70af2144428983d706920d5447784250682187c31484a107da0e7267bc27301a6147c47088f917a233dc22d845d11e605fc0d781f704ed33de28587970142166c0f78bd119022f3c32e865b0cbe01843248631027a19541e080d90a4a0e440df857907ae0d241aa88ef084610d43eb8cf583e6048461f81a899e705e408e81ac82ab125463e81548c5b18b41a04cf18b02161c2b64cef880e06b2676c8c908ee310a675c39319d314641e54ce78a32097a672c1f7188517a627385ab0bd1338e30c86610929315e1fc84550b0e10aa617cc2f035d2f465e887971066238404f81e111f2168462b8caf8b4232ba62bc8cb0b3a0c0c62b4ce181b22ff42e185150cf223a429183d909be235a66fc5a10ced311605d851717f90bde0b982f703312f463cb883311c223dc5e888f8983b0c0c6224bd188c6027c0f08c810cb6197c2ea813d183a2f4418188ca97a3078404f84631902197c09e80d9037e195432e8609182a166c4358bd10a161f5c292852303fa15e4116823518960a6c16a88c499bb02ec06c4cdb8b1a09b266ccbdf0366313266bc4fb048533561e58391072623cc2aa8cb899a7047c08c802285c708e4171434b87be0f7446b834b11d13346090816a999f07c46224c95992a1492666c49518fa054a62bccc3037a315a665c5ef0c4d332661385be992715441c9844a98af32c430c85db0b8616740f18c9311c2027c6618199017a116c47483d911ae019462b87d6984b079404e8c81184a331e32f81bd027a0362652c5151949331601e80ac99870c7465580d89983326c2924cbf94fa095c5964c839906036265ec1c703aa059a65dc051044532e60bf8456996f14541e54cb589a60d9a612c1e5184914a60f981210355148e29485730a4532ce0f284929963078c6564caf840a19da656c59d063932ae2e18618995312241fc88fa994f167c18e4c25990230940cc4c458b3e3112652c0bd0795328e09e80da9943022c0594c9f833230942494c9d8a1614921a5c51506960f3264dc61b0cf532661018496992f080c33b4c95991a1252649c0dd013e2382648c5150a4d323e2498c8d8cc219e2645c6330b7d3226076807e990f14641304c8581b62f842934c83827a1762636c5af0c45319e324842098bb07540b64c45988a0c7218dc31b188b18643308492985f05fc4794bcf83de02845e78492983f013402781da983b307c0cc4c15979e32025fec0d90a4a2f862e2867a978b00dc0558bc3802a01da5d5c35508591a5605e80da8d27050429e8be90d230ab4347c107050908f6105823c8d1b00f45fe4689866a31720cac1e503291a0e21d8be0860f0c1c60a467d84162f1233bc48518d919d618a8c668cdf0ed45d5466b80563112333c329185d11fe23f8c1c8cc70cac33540fb841203ea18fc307063d097e186825e873b0cb41ce449388fa124a1a7c32b069d0d4e195835285370c2c14d4261861a0982329c30717850c6e183831a86330c1c18c433f86520cfa30ec03306790fd619783f486a30cac1a843f1865e0fc21f9c32f07e5111e23f8446889711fc22543cb89060f2a2d8c61d0b61186e30e861a8ba718742e945c58c3a17120e0c6630381176e33185da8c77198c31d46118cc6194a2e1c6630b85002630880088bdf18442f745bb8c2216ea32ac6770ce918e633b86388bf319dc2fc45f58cee17d2301c6830c05192634186488ca31a3432846318d1a18c2300c68d0c01)) (q (ReplayFast.packedGroup 6 0x101c4ff8445140a200421988049083226c4208a0b004a0764244858f09162814203840f13fe279420a89f118de245c07e82ad05b5245e245848918de266c093800b007a00e41b1896f12aa0dac1dc88f38452342a44dc9d7141612140e581d3090e260c0d681910f3b1e8c3d0845d0f3921064208a0b090a121c3e987d108ba1f2a420c9c5051e275a3fbc36b18bd190604189f68b7b121c2458c2b0c8236044b789a704a228322dbc0c319cd102e0f288d70925029661e810e8107121c2458c2b1b0225bc1dd8a0c804b121424583e70fee1214245802507c201d42438489123207640e581670106103450540838912121c242892f08c6048442140258fee076424284890396121c24580251256246c1c989f707c230ac6c0807512de28341de83bb0816282a012c7f703b212140e5848b07c201d40b387f711e6166c24484870916009461589f7014a0e4c041845f024220e2041c48b090e30ac4fb80a50726026408584891416069c0418838814b026408584890916245c22e8a0b034e2104041c175032900963fb848509160f8403a895506d623cc06a848912de009444d820d11c500962cd84890396074c28a85270cf21984012849308b6117422f81af107100962cd85150a4e19e431d8025036e079461183cb00920e4c0418069014a16f42db48f383b2121424481cb090e122c499892d123a24c41c9845d13ee282c1f083e71856360403a896f141a0eec205c9e50816059a46bcc8d0a4d1fde24584890fee121c3fd87f111e6235c1c9896f141a27dc1288641134d235e24584890fee121c3fd8d8111ad23ce24584890fee121c3fd8c2b11af1fc41c989f68a8310dc21e88a489cf1224245850712de12c46bf896b1b1a364427385430a82257401a83410c3e189c5e985bb0bde084446b89410cda258c637895911e6011c14b806d02860b6a336c6270b7619b246bc03902c2235c4ad828b12bd235e0e581d301fa049c20681ae8cdb235c69a44e79b1a36444b78d7f0962139c3368625067636046be840d12d936464b7823112ba08ac11989591282014401c81611b1f03b403b4d8d92ae25bc0198d7f09620d0431385cd1b12257c1498115032215ac4b64d8b887623aa6c4c489090e03c407a83fd12cd361e19b8c309b0b0a5c13f48d78c4216ac31385bb0c3e16a425e83510092139446b806a9b07258c63789589b03121c24584f9074135fe244848b06d60dec1b7894112c6346e029836289cf12c4244848b1a36258c6378959097e139c1b5837b06c6014c4a04d7d87560ee44b24d7b8b4230326bcc07504ed35de2ae818905e132d602e8cb49aeb1f5c2724d7380960862264c4c91ac135c6115821a9a93020c1d98d489adf092c51b4d6d898e0d926b5c55508a535a627d850c9acf098c6b2c2450946088a6b1c505074d0d4625e837500920d426b0c29d044923ce25f88f29abf12f41ba84e69abb0a74141442f8a7a10ba6adc02f0052285a18ec1e30639356607580b09aaf03dc29783f69aab052403646878d0e186c18f4d538b320c7a6a8c00f003602ba6a7c015015d35361a08c6d07e9352e007801b01d602b26a4c4450735351e1ba8d348caf01ac32b84e49a8b0844665833e9a8700ac1a085b500d535060a18c5e9a7f16a469ec61f068134ee18a830f04e134e6251850c9a6f04b466a85d18ba2054269ac04900d91a2e0188147045e1a2a699c0350407080c1084d31923e246c65387f0923f104c48f843308761fca2f4c4b30bd2302a697c80508ba20220e0c483018607025f2c0f3051a2f92696c52f0941306627c8c189a5700540564d2980760e2c1a34d2780760d1a691c311062a348a692c3790681348e044824097cb044c5f28c0a9a430dd425e804906a5347e0188d1d82262f941084d1b86de12f45d24d19806a33ea68bc52f01ee0fd268ac14b0225344e028821e884310ec2104cc38b3a07b46614d118a6610dc2a24ce9818633a2687c13702cd34361bb8ba48d1701b434582109a17011c015806d0b6a0cf2684c12d0b2e341e0f58d0582a2173c32e84949a0706242ae8454818b03140638022995732ac18f4d018a760ab21a5c1ef069533fe0f7849499fb14dc097829a884304b4299842099f712e41a04cf78a2a149249aca4102922b7a48ac43d088210cc21387e8887310e440487ed086e1ff221cc439122a24d2670cce119ed324626e8c9099c310fc670442f828210ba67bcced122611043f44ced886610d43f74ce1887a10c43ff4cd58a661522666c17903512ee6555866f173a0eec5dc4ca78882247a080c1050202076a64ec4330f3d325e5db8ac3075e2e9a5d1c3f9084d2afe55f8ba2985f0e342774c298b2e07ac2208ccc82fb0c440be81da919704bc4654c1d8112306a419c833067d306e27d8244981f07c46534bfd82fa31325e8c5c101b107e62cd81ef03f12eae09785370382183414c45df8236048c011447d8bbe03620a2c1ef08fa036c2df813d0b5a197c0a2849491f300dc05548f787f210aa479c0470435054e032815291df00e403c46398c72197a474c1410859238609b842c91af079c0fc48cb8a6e0a62464c6590925231604e8bfc8b6316c431e48b9826e2eaa435c3f917d120ce27387d78b56188233dcc1f00ed17de2d08c968ae7192432e446b8ca2196a18ec31d0332176c30c434b817a) (ReplayFast.packedGroup 6 0x3f404480230662276c01a82110bda18941a1891713d20eac4f781a7006e0202154c077093a23cc4f58363131600c411884b3042217b42e5863f01ea345203bc3ff132201440ec858f04f201dc154822480ef0ffc4c88cbb00ee264402882631342092c6298203806e039403d40778406264403b8c5304c6092c4d0407786d60a3425980f31322014401b838b01ce276c6a080768407264426a83f113ee27fc629403b89aa12ec25f84bd0936342c1ff899104060fc44fb8c530076127426b89ff131500ee25d84bf097a126c68583ff00760d8c4c585af851e272a1b1c3ff06c5080e25f84bd0936342c01d84bb13220a34148849d0406262a24dc4bf097a16bc4c8849b093a00ec1458ca68b5f12fc25e849b093a00ec244848b18de0a2c4e544d7851200ea24dc9a906fa018425e84bf0976076424284890396121c24584d50936262c0b6814d0a861fbc26b8c6f071e1fd42048d2f0b5d135e0ec858f13220aac2fe80170505126e24d803b052612fc25e84bb0912122c4dd8991053a0a0c00b8d60893712f425f84d513ee26d424d8bcb053a264412a8ca6893b1224245891e807712f425f803b0c7d1266119821086c72644101c0511ac100ee25e84bf0932127425d8489090e00ec4f583371862101c201895512620ff4019837701e2005c1a08c5f0bfa187c0a48991129626c40b784d6807712f425f84d504060d8c01d8a0486c7080c1b184bf097a342c1be849909aa00a411982110bda172c2dc806d000a26221b1c7ff097a12fc24e84bb09aa0d8c4c88c5100a2358414b89b101ee09fc2ff85cb13132814089c0310225135e6c28c508077050c0a48d0b06c600ec4c889cb00a2094c03b80e518a5080e49884990406135c0dc47ff897e12f44c584d50ffe08c44fb863f0932080c2078930840700d41bb82028fff12fc25e898b0c7e150c0ec84890396121c245810b029605a436087ff01ea03cc4f58c31123f26c463789888fff07640e5810b02d212f425f863f1316052c2a18485101212243ff8431090e201424c8c5f1262247c22e84090b5d27ae244848b132a31bc4f54d0b8912122c4a58c6f1285339e4e58ca78912122c4ddcc6f1319262e244848b137631bc4c54c61934209244e54c538912122c6c14c1597a616ca273c9ed09cd2836244848b1a3518ae2dd862a94171f3c6c587d28f9f10cc22087ce89cf139c4b04a05881e27da4dac9f707e227b44da49ff82c2039463049f787e227b44ab49f1853a0a024f6c4850916275a1d4c4870916022c1d449e58112300a4ebc0eb07cd1a0e242848b0d0527361b9836f13c127160f78c14936b139c2078960935312fc25e863e8937122424584bf097a126a1f8c3f1136a245c12b824b135126d66c083f08faf1f5c1a049a781da0f9a4cdc37b0ccd086625f8047045a086224dc9f318de26721f8c49b081a0fc24c1c253139125be27d824687df0c241f784a089370fc424d856b13092556244848b097e12f44b98c6f12f920fe41f845f124d16c62d883ca9263122424584bf097a24ae4c78c6f13b5236e028829d04c6087a420c95104661906024836f0962121424583e301aa350a31fc4890916265c63789ec8c4708cc69a407d80720584028807c8b7b263463789ca8b5f122424584bf097a266463789ee8b17323429243f187e2094c4bc4585888a355a24dc25912f1119607e828487e3001c207840707e10fde14e8bca87e300bc25984890916094c4e489d513a6273c4e684450b16187c5e986290bce35246ab849b093e26b41fb83f11796001420a8297139631bc6b8898c800f001c495896e8107003c6294007800e2812012c487091630aa003c0071416236c4f28025028612142b58a0d0106247c2d74007804a050c243848b0c82161430f85e7000e11944988407007a27fc20a89f11082049a232c025000e10d432085850c4618fc0c68464800f19042c2861f0bce18a42438931080e27fc2de8c1913ee11141f983f1000e127c1cd45bd8b7a28322c2c8db13ca1614499c0350679190646d89e507561902498c48708b6236c208848907fa005c01289830292255401b8143125b039c03b48db940a00942078983029234a44aa468381d60f8a2d7c143090a122434145a78b5e169a44dcc650a991a0e653891a8c3b0b4c3414025804a16f612a89d687ff014c2fe43638912122c1b1402587fe00940ec81cb125625bc2de89e517c6100c20789ff140a059c20a892c8b7b16f42c28a048b7b281419c8a0d0b7a27dc24484871136260c01988db066e30c420089b5141603cc1d5861d0c4e1734146811291b715ac208489b8b7a27dc1ff802503b212242c7848b081a101c50589ff0756111420a803513e20cf4637861f1336179c6ab89b517960aac0b0889a8b0b16141b689f087032374413845f11b50d8e029838106c524b61c089f09257094c4eb401b8912121c24583a300360ff248bc4870916025428283a88b0b1224245836b06f20d8c029895487ff161401284850916245c506892b010627941ff8a0513fe10544f8837f07c124ae0128485123e2812041c083075a27da48ec0bf01820c2248bc56b0b0923ce24484871b0d226e47989549083006c00b80fd0bfa26d42518d57075211144fb458b87720d0a2c2ca0b004a162c2c284850396074c243856d113621040d78c1913ee))) (q (q (ReplayFast.packedGroup 6 0x7c4278463f87a601741b24639821a3412315c0f9024d18a623c80b089e3167c67184f08c4b226c24a46238056188a1c3c38700a635b2311c06b0b6a199a2ffcc65092917b634086728bc72a5c1d68a928bc30224057433f9aea0cfa10bc297042d173600a82448b9710ec69b45bd89022eaa0aac1eb02a916e60188be48b5f0a4434543f783ca0fda0ccc45f03311266259849883830c340e0458f818633aa2c2c1771925156e1818cb08a5b00d46ad452b8ab619d2279c3290cd513c62cf865289c7121c47d447d8962266a23dc53d11d1113e26184c50b25111629a8298879b124c31c83cc80af015c0ed43c9817a0f2220dc29305162b5220cc0f30b5d02d6103833309a602d21fbc45f09210ea635b86b9095d01a6219806887370e6c1db83ad16f90e6e5b683b116cd0d8e13d8294860f167c183434f817a14541e6434d840a169424b432b8126113c1d342f78112091a128c45d1901078e0fb8324833305d403e409b83ca065a03ec1e5033101de0f1809d017a320c17b40698b2e3352016c1cb03a6121c26a807d080627b4016896b13f60fc408584090356280c0c7806913ea245c6c089a504a22822034c445076620ea016c07d0806026c016840913f900b603b841509aa00ec03b807d13da0dcc04d81d90912072c0e98409081e27dc0d58069005a34a40b3895302921e7a034c9f703b212240e58d2902ce254c0a487f0805b25b4016809f00d234a44a94069809205241a9862b00d104560a487fc813701dc4f6807d090a12240e581d3090e116c04d8415081e06ac07d80fd1236118449740fd8912121c08a40fb890a1224243883910861174422409b88b627b403e84030396074c26a896707e2042c0d5810b031e076424281cb090e34a40b380fb129d01f603b832b0076121c24584d5139a0d8c258809b07e227dc4da8407069e01f44b58a0913f626cc01a852f01fa128430f833f075a30ac4fa40fd89e213cc1d489f480fb0d3c26a809b13ee101c1f88363096201dc4e6807d12b6259c29780f7082a00d46a6407d869e135404d89f7080e01dc4e689b506c612c407e832b069200ec03e838f004a00d41a0861f0c42179c2d589ff069a08c44df89bd1356271c2798d2c869b101c01d8d0d0a8610344df89bd135616144e1407d89aa0fc44fb839b00ee273407e834d00fa12c401a83410c3e189c2f385bb0c46253c4a283e3882a345a1cdc683028601dc07e834909aa12741c7434f89aa026c4fb8077139a26d41f8836301fa2f2c14e834f073612c401d895d006a08c42a183e2873701dc4e6836309aa026c1f889b513ee03f45e5829d080e0d3c258803b004a0fdc4df89c7137a00d420a84f3075a0d0430f85a90c520d4c001839b088a10344e143f780ee13541b1809b07e227dc4e689b501fa2f2c14e834f0a8612c401d803504620f8e3eb8d0c869f12c44b58a091382009401a823113ea0eb419f86270bde084414789d2869b27341a6896b138208c4242848b0c820f8c0738950869b0d342a1868312b90d362448913082a1a0c4b3419181e60a3462f411588c6117c48c410f85aa05a2078c96b04a6274a04dc3f706c601dc4e684b100660d0431385ef0b9a042c04d810f08b610442448487066e30c4078895113660a3424c40f1890e12241fe80f1066e30c40a48945051a04540c88946821f026c0878401140605244a9410f8136042c0e581d902ce01dc1a484d5071e0d8c4e684b100660d0431085ab0c3e179c2d4848509120d340a4894f082a03d40878910869b210403b410f83d60d2401d847b0b1e24540a4843509c6253c49d834f07ea14542cd852b0a5a178c464409b8216072c0ec816700ee0d2426a838f06c6273425880330682189c2dd85cd0c3e1214244848709161fa43f587e70fda16e42de809b01ea33b44fd409b869a0cac23d810f123a0c240f281750732106449f895113f601a420d809b08f9106623d8419082a24f42f084468b7b042c0e581d902ce12143f684890fd210046768a028b73042c244848708b6117c208810f01e20ff21b1c077139a0d240ec84850912072c26a89e10b72042c1b18949071e059c0a487e919da1fb21b1c98306c625822dcc9e100ee273407e834909aa0fc44fb8961080e277c20a840d13c616f42dc838e8b7b1224243890f088a00944ee45b9893a278424481611372150c11888a88b5f00c45f3821089af050c24ec037093912ee146829313591276028892c89370224131824081fb265c07e83ff890a122c1f040fd80ee03f426a8349071e0fde242848b134d0d8e07382a9890a122c1f340fd81fa10244cc40fd81fa264c1c5840f128601dc0ec84890396121c26a89f702ce05242018995082a11143fd40fd922e261c0128959049e263207dc1490f3901de26a80fb13ee01dc20389ea80ef0cbc07d84d513ee01dc20780fc80ef03ec26a89f700ee342c01484b30cd626d431385ef09320d8c1548ce686c7267412a8ce681fb1224245892a81f718fc03b8d0b005208cc2598489091605245f2849d11e627ac07a8d1d052616f203bc0fd139603f403b84a304a603ec62942a985160a3c24e83f7131503ee4c880fb0492268207ec38514190206149898c80ef01dc24e836313160ffc2d783ff18c201dc24e8363131608c425983ff1322014410384d505520fc44fb8c530072) (ReplayFast.packedGroup 6 0x9245414a43894a13a2508c2091421290623d805d055528d63cb81a8939b2734593824b155d27560448bfa92db275412989ed12d9061e3df8821021a21a20c1c187030515760f981668a7306242ae82ee8307060c011439f87f22e8c21485870a72073409d84af073e116208fc11f095d28c6131805c945f022c5fd4a2b811615ce01e80ae867731b419d452f84ba09ca13fc52f04fd108e3eb85730845045e06181168c3b079c031861c945302546b149318022007405748c583c223122e7c0c3190d0c7e2cf81f11261054e18f81bf0c2a173c0a941ed83da32ac06d415383ce054a343c59b19fd01a62cb82c70d0e01a203dc38500f5289e2ca8cff0cba197c34086550a8a28962bc852694370b44608411f803a0e9a08cc4cf0b25033e08f8119062a033c0ed817b19a5284e26d88689423081c1364a0d976609b2502ccdb05590ff61fe84109407136c28b85ed1a21098611c89ee822f1464674811704c1059609a816493fb30ec13b45ed8bda149a03dc05300f518fe2ca863e8d23050423d8be900ba1a424fdc13505bd27be2db8ce9022f18ec2fd402d805a001a088c59d19820c62000c1170002044241dc4a309d1102e2cd840a8fcf009c69244578aaa115a33bc2c10fcd07fe0ff8676893300a424c44d38aaa20ea155c53d05550176269805c8cdb0dd433643ef865e0fba2d8c4830b6127ae2198d088e77247c39d494f929e1f5a479c54111e527a62cb8490829f07ac0a7483f907e248a4a3c9c7128d278e01b8ca0939b095c1268a74938f095412b824d14e5270e584822b1721148645988a508761ef2261c4c30a4127061aa847a937f2a7c1258b22936312e401a8d44932309241298a74931b26344c8495b92b626c24dec987121d162e2cd858b091d133626682209377166c647852492571fac3e084330f711fae22087ea922724ac4894987930e26224dcc253150526ce4d9822f044e28c24d9ca4104522c124c3c257130d262612b8988930f08a44c349b1965a092c561490f921e2c3c1148a5a921f08cc1158a309087243c42149ad8606220a4d5c303104126a643f8303103d269e656892b993624aa4d2ca9b04962c7a4d0c249142526761148a6c932f266c1258996933728441158a1c9333266c4cc8231044e28ba4ccc999147d266e117823304522c0a4ccc22b145117a611585e8932f28d41158a26932b2654523822b145526561148233160d08461148210932728f41148b0091e722344458433110d15062a088f28fcb1f944864991911a222c22087b2931b263421e843f0f8126363de8443116524a627084df1251262e119822915f526261268a12930f0934534495d9ade287a4adc24d197d084602384b70052301c1084959979a05b24aac2491715254e0188a2492a3093458a45838b12160c2b6494f8b36235a095c2c1025525162cd8944929707a416889129293095c54f49479542092c592490385fa240a059c011003a02ca4a2c50b1929250e11c85b6927f142c561463f8fae136c46b42bb8c7e0aea04dc17508be026a2bec7110e9a1b3c3a1871d0eb614d4230857c9227167418f463f92260b4431f493d891e24ee64685229263338c608492f83e2167c24a8c13181d24b60a48ad891d331a44748c4c9257167429247e588821f9248fc33306620e3a15dc2bb0d8124762cb84330bfe01a204bc1cd03aa025c5e6491983de2462337caab177219bc1de83b9173d246604f8463193d086e025821a88cf119c1a6460b96c6103456f45f98bf2182a48bc42d0871245656c828d16610c062cf83008c4b165c29984330c4901e601b807886bb0d7402f49138c7e0af435542bb8e6a0aec3894911875e2bba063c0c700bd16be25b85ae908f118c22e884691ff14cc29a88fe921f243c1bb837d1485243e5b78379148d210e5c48b6b06f629123f9c4cb06c11ce642187f28873338421c442d8a9610b2218c4310e6f1ce448784330e6d10c62188764921f10f439c473b972a132c1c744318eb210c439d47398eaa10dc39c48fb810e02140ed44ff89fe0912479c8b3086222a2386c09103b50fee19b83fa8d5f0dec50d46678a6a199a31fc6af05821c322e8c21519f91616265863e8afb120c2c285510af904ae09585350ba10b1616281b891d3061412248c9839a2f7a0cbc03d024d05460ef84910cba196c2e785d5032e05422bec6510af918e626184e88ae313d4286414f98fa053a2a7c12b03d60ad431c454b866e0ccc213442d827610b218dc54f0ae2152a180c1f106020c6a44dc13711ed21161de8aa88333028c0cc48439212110c49348418b0a33e42c7419b8146066a41dc471197117462e885489073165c24a47ff82820ab22eec5dd09251ff60f581e70f011fc62cb88b48fd710d445447e9821a05423f3c12b088913c617f84f08637118c18d47d78b361252247c59b091d115e23484568ceb2ae433a419b821a066a1a1c03506851e765a98a9115120eb454542ab82820aaa35cc03504211ade3408544836b13046b9419d97762b241d78bac8337066c0da819c8d1710045f4468398ca151a0cbc1bb032d016602c82248be31ecc086881487f70fec011405d80ba088a272c4bf043217c4272467594b22944526466b83d6110429a8597092a1974333c6810a91194e2cb81eb08821252320c00b1a550f2e1da83ca89e3)) (q (ReplayFast.packedGroup 6 0x2ed420a8bb0818711cc061844b0b7a0c34051858e861b0f1c20b83af061916f621987428897030c15d84a9094a11cc39b87550882165c1d4873f0eaa102e0f2845b08da1d4c0ba844b0d3a0f6c03a8749123e29d426a857708161d5a225c46d0ea605d422d8919013e06541498706818711cc15d80c3089611b43a9444b8896105c2c7c01f09520cdc2c784150606092406d824514f5163e00f84a906660924181870314ed112e129844a8adf2e6420a8b9288970f1c18683af0e8d0c361988333066e2da420a8b6481871d9406181750576116c1868303199d105e1998337152a105454c430d83ca036c3598759086a10c436086fb0ea20f6c0fe830d0d4202ec62582af05aa16f438940c38576116c0618764878f0ccc19a833716e610545bd40c38e8e07940ba83c7082e030c3ac43c7872607940ba859f0926196432787590c660f1a20bc0db0df50f1e22584470aee10541e340c387260c342c78519018618d42d88651082e111a15dc45b06660cd419b842f0a9610a45ed85310b02161c2c68129039a07140ea845907ae0aec30882990c1a18143af875108f21b4c23987470eca0e4c2b7460586660cdc2178bdb0a96160421481c5057607343ad84410c0a2814351460597b6110419983370852075419a854b0b1a0f5c35a81cd0b0e116435d85310252184414c86050c2618340f2817503821cd4353475b88e6152c2988333066e10bc5ed85810852071415d81290c220a6430286130c1a075419a858d07ae07342c384590d7e1d6c3a68a050d9e077c0ba873503821be2502c40d03511cd66a980da8c230ccc19b8bdb085e1aac389844108e61c4215dc2af057515be33086110add13de2cf84f68e6708bc56a472f84a6092453e472b83a6164a394c0ed04ed1ae625c86b88e4f2dd41b78b8885770c9415d46e3992e1b8c5cd83b515511c5e0108013024e103462c46e3875a1b8a381c0db04891b8e1dd8ab68ceb1c5c19884a506661b8c27586748dc71c5c381820d0dc50c5e13b8273062e036a10dc4c104351c5e199833117711bde18b82768d93007c0098c028d67281439787170d920794359873501b61bdc39987270e47145c4a24717940a1cbc359873501b61bdc19a84d30e561ccc393851708ba142c2c546df88ba2102359c6df0042006400f80130e460f6c35987170e5611b45f24717940a1ca439780db0dee11741c9858f108218d431987170ca219642b786c90e1608dc4f7456f88fe15bc55c4a058bee1b7e06d827488d307bc06c437183de2f4424940db81b609bc38286df0d922e8c39480db14861c9c234872b07261184239833106660cd45028b9d175e039c1ef8a5306e21c8a234c46917c9290e36f86c917461ca439781e50e4e118c39985150a1626ea36fc0db04de0cd4269872b17461ca439986df0e0a290c39382630a160e4c59480eb04962aea521c33509a61cac07687270a160e4c585822914a9281619883350cde1c9a4cec595017a145426e8c8492b70a94112491783de26ea373c2d5189512b6220875089030ccc19b848109061ad45d5874881b712b406d469984662672256c4730d31036e06d86e706620cdc256867d82421042256c01f002602bc62a8a4317ce168c0fb8315003e12a45e381b1179206bc62181d30cfa0b6c1238a0504d60a942c984ad12b51d9e48b87650b361d9a48bc5950b2e1d8a256c4ad003e004c199834d123e245a4adc55f12b52f9e0fb8c4a8dcf007c00980ab0dcd26864d08a148c3b165426e861c97cb0cd419b8d6a8dcf1b9c382c4a90a191b9e19883350cde1b9c10687048e6b10f439a463f887a18fa5edc333066e2eae09b842881b7036c36f469997460f9a06dcba3066a0cdc06d872b0aaa114c23483e681b72eac34c83310666036c03387231773290c1c741ff8b4207fa06dc73317461ca428a80bd01b52eae399869917461ca428a80bd00c22eac39580db97721cbc6bd86c90e4e07841c980db191632da5dcc1ef0b36036c2e186790a4e137439a4bab866a0cdc26985550d92114c22d84690e4e1cbc04f89c49747147c199833501a60f5a5cfc1cd038a06b2597c24904aa2cba5cac0d317b515a60f9817c8ac715a42b1859296c72d8c221843d0fa52d8e46984410f912a9616a82a689ef079422f85dc805f00bc01a8aa489eb13d427b859296a70b3442d4b1596061efa587c10717d12c161488ad4960722d41668868819f07cc067816881970c54065809303b524ae40f882308821e62290c92b0a412c0644a87b50882226257dc53d05b52bbe22087be95ab12e46994001987a0002235c17508d52ae60f2845f0925281e2858463137522fe15f88be907307bc41c49d198f200023ffc53d0ffd05960fe8164889b140422683a6812b025428282449347078404f8c4488d7079422f8c3308d611224b4c40903590c7618e8a07062a2ae44b48c1d134609244e84ab984a6274218ec24d1346348c12b8968836f028c18e40dd83ea06b206bc0d7036e0372555c1c903ae059a545c0bd198529d622e839314e7124c235844a94db02f46114a698aae30da2e6c221043e128c2e64a2b92763202386c17f09a611c40d68a2b035d0236120808d0e19125621f849491af166c46b868694a329440dc82d310bd294616482cd11311ace393872500451ac635986b1004509fe07b827e949b) (q (ReplayFast.packedGroup 6 0x8f6004823c8273002409c42b980122f3209dc0090275008e0048022854f00242574215841a082e50581b8840b074439541c183d612520b2c2d502c9044615b866681670b34335401d840a0ae405980110416081c104801d04722be410a8b10803b0ae400882390222007410582070ffe02cc10481c10de21a94374843b163d044636c820d0df902ce0888011095602cc11c850d01d608244e382a6816702cc088820b041231a4255850d0e32142c0758249054d02ce08880eb0e8a02cc08881f509560a6423c82eb836206bc5ac840f0cdd0b261c989ee82ef166c0bb40b38166082c1048c6905d612ac104850d128d0aee1458aca8573082c1048c690db6083437f4215842a09ec36b42a7841226e2102c01104ba09c20e0c207094e082457c822b09d22c8a093c1f707d904462978010803b082c1038aa48023004400e81110e5a070415d826f07cd0446093801103820aec00e874b0416081c3b085150dee03b407586eb040a07a435e82c902220abc15c82a70e1d0b2600e80110ec2142c3a042058022070415d801d0e96145409382070412261c4d34127803a00440e082050e36049c17a872c824f070413782c8803b0704164826f003a0814093871505f21c02093c2f505fe1bfa00ec2ef05920704103826f01da12ac253801d0e621c94286850b09d2243a00ec1c10592032450880eb01da00742b88126803b07041648c0f0c2e1954667859f05de0324508850f057608cc293801d09560e943a2845d08c61d7426986d085df070416480c91422143c13786ef0dba08140f886db05ea269c28586e485d70bac17c83050d8d0bae37f82fd0d890b260e082bb00220f9a093c209024d0816105820905d60bb40e78589142100460e08011059101de34c899a8023004425582bb1262143403b8d7b05de028410242ef8d2e028c102c50b04120bbc54140778b4212ac00e83a50416082434f874f181a337c36881c3040a115c17587310eba1c7c230807685df09244a3401189560aec00e83a501d612ac28684a7041200441ef80ed068e13ac37182ef0dc21bbc4e6850b06f22572177c207041226f2164c4ab040e129c10482c90a1a1b9407583df01da13ac4de42c98d3635ec3a282ef0b3a0b22177c6cb03820aec39e8515017a0274462825519860b2665787248577034c28f8a10856729ac1158a9e853312ac28641d58b4a30320e0c6f5041a1b520dbc51b04d9066e1318270814b00cc05283408013002418b417783de3112094c2010649049e4c4895c81ef07f462540db82ea118418181b681872a4c1d58a9681830e6c5c08b7107562e3a034c1f100d102fe2cb83f6801303b4004409b8b2a280a017c3050335008617f8b4a803f0b2416981b88013002433a401983ca1892009c39906110026010833100260cdc004801f17b610440858127003e2f6c1998337085e00841418bfd00320abc5f387d8803300bc1998337003e10a40e280090a96160424b8bdb0b1a0cd40ea83d70032161c22981290a6210bc04d86c10e261d7c0dc872103d605dc13d82990c1a181c0e086010df60d8c17980da813700bc1998337003e10a40e280090a96160424b8bdb0b1a0cd40ea83d70032120c2c38453025214c421784410b2e1aac35d86a90d5a0c2c2a8827b088a181c30486010bca0d8c28c82f301b61a9a017c333066e007c21481c50012152c2c0849702522f6c21780210662004c35f87650e220b04208810b1796049c3848bfd0e3a09ec22286070c020be41b1401f8136007c01780c10e1100be06180bf0a66026c00f80c10dda0b2c3b18767005e13742f68546817f026c00f80c10ec9026e06180bf003e0024198833708661b4c208810b03722f943af830502ea026c27b85d70c121acc0fe80db0df61bcc07b86e70e2503de15985d0818702fc366801f01821d540f2833700120cc4208870702161d642cb8be50ea605d422f83050bb903060048c58817f007c0048331066e19f200fc01f017e1d546bd800900420cc40098337024e104205fc0c100120cc419b80bf0e2e1042060cd7b017d007e00f84a9094a0ea42208758817f1afc21d8764803f10cc21a86c080331d3425686b480131b2400f80090e0a0062017c5150a2e1d345d186f8803f11cc004874308661d1a00cc33106660cdc00f8019005e0ed405f8aa6803f0ccc19b801f061a0ebc55e8415156502fe20a8aa2805f0cc41998335066e15ba00cc3bb075a006200fc33106660cdc5d08415172d00661998335066e2ac420a8ab480130aec004847317b6008400c801f00261ac43a184410e8d002619982bb0a96163419a8337085207541eb81cd0b0e1164308830b02522f6c21780c308b60c9c19884730ece0f1c20581df017e1d943af875115720e4c32c802f0c9e002205fc18d066a0cdc22c827908821d343b1851505de15f2004c17508fe111c2bb80f71a2e16c432180bf01820022205c32706620cd435f86c10d761ad4240859703ca05d41c98ab9005e196432785ad088e02fc06080f70b4e345a1e3cbdb078e11e435143c786660cdc21481cd0a96161c3088279078e1104384827b05de1c721e3c4790da50aee3ac84730576165c3aa42bb8eb211e436684a9094a11cc3aa84310e7e110420583a881870aec06183c708f21b321e3c0c308e611e436784330da50c361998335066e) (ReplayFast.packedGroup 6 0x14c64ca8255121d13d627a82408a5f131429f451d8f0a0194446451b822613a228cc03d02d514062ca854c89ef022c1eb44f5801a0d1a279c3ab176d139e5878bf4864f029c19344e3900e043442544cb81fe0a0a003c00706cd13262548026832f352c0cb4225808a089225dc1e503c21e02257c2a5004d01b660a806c895b244457844ab94c2299c1d68a6286cb033c1b244a98a760a9a253c501004d053e0a781c0834b13ec153414d829a0692252c1f303510dce2528b6f06e62d92252c36d06ee2dda24bcac10d5e2aa224ac0870155122e29f82a8891319b4279448789a2256a0d2c14715cd068651d892d169504665a18b4707562d32052c1a503420092002c1490fce029431380050b760462242c2911a3d120e01f85e089030f5c1f340af807e02ba19fc4b1067d11fe0b1815b039511de0b1815b004911c602384bf0cad11660e580ae883f0c5c01240e981d2037c012441d8cba1964324864f083a107c2ba81bb08910ffe15c8bfe82fb2d8c0dc408f8126023c0be401b87fe006a22bc255086f094c56143ff887a10dc4754185851a0a4459940f1830a060401140ad807a055c0ae81cb07fe02b40cf80f0889f0c4c09a8024874b0e94329443183f6032401243ff803a072c01e82f301590fce131809487e3041c6ae43bd809e01bc0268080832312e40c84387833e00921bac595057e1374465867f0a8d0d460fb8c74857b009418b832e80af0ac442b81b9057a216a003c00700ad0d0e0038430819f001c067432f800e18aa065c00701950aa600384f483b7001c2b441d9800e158a004c00700110236003808c8397001c47d417d800e2faa089c007089d0406003817c81f3001c08040f1800e307a040c0070d1901160038c4e8077001c5f64031800e2f72016c00701f1009e0038592804b001c0ed4013800e067c315400786ea03c41ff838d000e00b4009808104562b5200dc8d30866233a009c013004e006c4b681d9039610340b44013804e050c00d896d08020d0c4ef80f1010205844bd80f50062044c2e485eb05520d0c07889e1004e05844bd80810286006c4b6840113be03d408985c70bce00c41a88961004a2774197848909160e1c4ed841507e6238c0228012804f0d0c07884850912278421c838d091212141a189e108720dac00d896d081a25ec0408007005a00ec505802686a30d0c4c142a9800e00b41158c0a808b01141de801b12da10041a189df01e2122c1c389db07c6012c1a840f187e20aa407580f087e3020400d896d03b2121424481cb0372282c2068166874734e42744375890a122c1b583e086a326bc264898e861300a467d85b50729020600d896d01020c24149835086130c2422b89d904ae09344af89d5133d0d0e00d840912d90c2600d856b12d902061f88081003625b41a184090916115c1c3837500620a4c4e789cb13920db40d584b91a7d02061848457068612ec1d180808687006c4b68409081a122c22b838706120dd41a1898112fa25fc4ba897b06da00d425c83410c3e16a40d583a312e5115e00d896d03b2121424481cb07e2115c20681670429115e00d896d081a0fc40ec84850912072c0b3852087e3006c4b6840d13a60a4c4c043bd803625b420489e08747014426443958052011c114806c86eb006c200896c86870a2c1a14351881a27da1a1c27909760d0c4bc430986120d0e00d840d12d90cb6638822486130c244bb828f12f10c261488293136d03f625c829101f9074e01989d08357105460440fd8686332c35c40fb89b6137c4114027806217a200dc01b01f6063401381ab01fa117c1828487124610cc4e941ab890a083444a40fb81f6116c0e581d313da06ba07dc01b004e083440b406b83d60b3448e4027803612142438380803701ac00d83a3004e0e241ff406b890a122c1f083ab076601ac4f6896080d70e24013c01b03560ecc07d84e7003606ac1d98027090a122c1f0837f13da258a013c01b03560ecc242848b004e0f841c589ed1281009e07d801b03560ecc003802d136a009c116837500920cb4242848b07ce035403585b30b520d441ca830913da362207dc0fb0037121c2458d8100360e820d5c1ab074727741dc89ed12c906ae242848b07c2116c0ec84850396074c243838b129a27d44f6896507e2063c085814902ce06ac3d1845d0f4103ee242848b13ae03ea08ac00b1a9d03ee07d8971076627e207dc3bd0762259200dc4a3090e122c00d8c2b074600542fe845708b6072c0e9840f035604545048985140225c44f98415031e03ea08ac45b03a6072c0d581d9090a12241de896312d6255c4b38d29082a059c4a080fd0229115e22b89e7077a258222bc3b7077225c207ec0fd01f5112e14282ac888f11746194431806e19ea20bc05d08f50cf601983ab06790b8e06680d105dd097e12f857705c5016e4fd82ac80af016c02b440b8b3632ca1fbcb7f07622e321f6c18919b10f1e60c83a70a0215b21d4c5150a16269a1d2c6650c36286a1cfc1f702fe138c2388cee873711241ccc3ef1a790d8e0688022866f0fe447b846d11910cd60f28a068233009c6aa40cf89960462004c009019d047e004811e866700241cf41838012060a198c00914690c9e0048476862f00243cb430d8012256204bc009012d0c2e004851c818b002406242f38012334a177c0090bbd))))) (q (q (q (ReplayFast.packedGroup 6 0x22420c2c59b1152208c096810d1a0d042e08588b5016621d2085c20f06d6166c085841317ce06240c28bcb17f106160f58b33030a2b6c095840d080e103c4078b5d16b62d54231833b1a2d042e2cd81eb17ce06240f4810b052606820f4c5cb025621c20c4c59b10ee153c411411990ce2f9c40f80db860a2d2a017c0690a42139c01782c3056a13b44e08a4108f621ac256834904de06243e087b70ed6150c536402f89ce1484034802f1382290423d886b069204640f484ad01b61ec43db82ff03e20ea458041e98f7a22c443f889d05fe07a41d48894823314845fa827904de0464256859b03121edc3dd876b0a2a07bc05e83cd08be2f9c3cc41898b3607ac22088a1115e1e1428a80bd079a117c5f38822823322cc3de88b1113a16543c087fd069e02f431b863d0c66180c2e286710d2a036467b814904b20a52017c4e70a42046401784ad01b61f043d882ff063207c430c866116020c04223879919521eea06dc52103d611044418c110c3219845808301088e208c65488ae805f139c29088b30f7a22c443f88730b2a0bfc18c86150c3218242ed867704f209ec43c855717fa207c58080db005e22ac22d83f90312115208cc4e700d216142568be702321e641828b01066a118c28a8c250f6e0f6c3b54119895a139c2208823060a0434580850b08c60464305458589ce1ef44588be7103e0c140868b010a16028c08c8adf032e2a4208cc50d034213e408c44ed91660b343de42b5856a1f0415b87ac856b0b3415a44e78372219c22087aa89a3142c58044ad95de22d2213c23910f10466206840f02310b2e044826709fd08be49d8c328383101c5f4414f8492177a088c38308f5026e1178a5880d3109c4c6806901362172034c427131a053c034809b813613bc33d4069931a116c165888d0f66222c2cb81eb00d227a4443865d02220702213c427041a05f42764427829e19b421c840100b213bc4cc42c5816210da0e0c68b10dd053e21384ad0ca213b404dc09b0372219c3d584e110d2165c0f581c10c7e19742bc86b681370b0c04d814f0f821ef43df82b709b6289c3d686750ed5053e161830f059a0ad429e82ab08f6139c5fa8585058a0a1204dc2c3029e1f043de87bf0f72136c513809b0ed609bc3d4414f85860b3430088b31152166c09685a317ce208c086814f025219aa256c42709de194433d4427884e0b2e256801f0fde0b2c3e444278ca22d74336842680d31ecc0f5888d0b2e217403485cb10f62f9c2f8442790ba223421388871116217444684d110de0aac23d886b09ce2fd45188889050a117c385881489a31ecc059888a884f1ecc035888a80b32fa43ed84270852134402c467b947a2d7c1bd8b5517c6300454644ed8bc608bc11884ed14b119d61378a408cdb179427689928cd70b3428e44ad895a2232275c4c709d5199e07f82848caf2a1c12b8b508ca32634106817c8c570f7c13b451981e603d459e446f967e0a34579445792922e4221bc43704ae115a225c22b14d50d5e4e38518823f129c08f83570c69096e051825a8583073422542bd837218ac0dc885705821eaa019c03318f503fe07f846e8547081c15182bc8c87155c089462b85a618aa256c85d059a1eca255c4ab095a0ed41dd8aec8c6b129c1d042b18506040c07f82b1050113860dc84e110ba137446a44e189c2284a312c6251252225c26d88988bd3129c1d342b5803e0ad443b44fd8b4617a2253c4fd094d0b1e27485a30abe044a162c5570b46009a161c2c3058e18d416882c48c6b2d4c441462b857e1f12264c31309910a1e1728286885b17b421640fb81f6213427088208c4b221448684dd1215185e2b2861385521432308c7cf03711836306829305162b5a306cb39051a2ba2225c1c5035100161bc8004877b00541de43758a6e0dd2218c13508950cc600e8330862b0c5421846078b2a3242302c59b0a49180600f8b028bfb14f434844e5845a13922f6c00d178510ae6bb8d8687f71484216842b06b60fea237c1030049106e20d8ae7051a2cd2208c1f508de06ba1fec3fd14320eb450f43fd87760ebc52a40f9882203e41fe45eb818e0bba054c0a70152008a193c13f064d17a62aa80268bbf177c118822f148d177e5a782331475089e2ef8231044e2c1a18cc599063117965af82331479178e11782271459011669d8044885f1ffc02e842e882f105c3ff45df95fe08ac5a745dd803a06bc0d88039062d175e50a824b14651746129824914fd1726549824b16390c0e22e846310390bd617a83031069171e4ca824f932e262c12786988b7b0b9c081828685e32a1c1258b1283030bc40c0828305d916d6590824b153916ce39789a48b6322ac230881e8623217c42c886110ce213c36f8864859f2c641258a8e8587007c16782c305961f8a167c1b905a60b3c3e342b18622009202bc2b100ad16b612a824d1645164e2c98a368b4f2c4c1268b50867f00d425f822b067d16761268255146511c611684708a33251c1298a4c88af115c54d430d8a320c322c9c2491491163e4aa8b2c8b132c6c1248b508afb140c12145758a06009a21bc437171515be1298a908ad3095412b8a868ac706e43e5844111b9154612b85e28a972d4454383bb16850ba618981410a7a00941748026858f1eac3d882c70f81015e02b81b9059e22fa29dcbef16c1) (ReplayFast.packedGroup 6 0xc340cc820d11310c3610688b48333066410688228333102c32d85d5041a22bc18281988423123410842e78a5200740544211874a20fa05fc40f0812100c03a8c3f17be165c65e81fb089e059c09882831a1e2aac157808101ba0844186838105ce1a1433080bf108e11bc24881e5106102fe41e80bf12410e0621988ed041a229a108c075187e03745ef848d06d6050c06a84e708360e045798a57177e146410884b7161a347c63184dd1779139e03a8c3f01ba165c24681fb1a1e0abc0a1843309ce14dc1c0882b0a86102a29bc075187e03740fd8cbd089e343c157820d0a6d150e32e865f0d02195451285468a6f10cc2cb848d10e2228c1be85350d062ae2273c4dd1122228c22e850b15ea16e45a041e983be07a21d4c08d06ad0cb61d481b8859315f41ab4109949e292c1da8a1681570074011810901550b1e13b82c70ad60d3419682d504e634e4164432d8ad60d34139830f05b60f9c6b48617054a053a164c32d09ce0b22163c30f058d13f618282f9102108ce11981b889f70e0441744f78f4632743d342338f2610cc3c741d1944608cc574418f83a2063c1468a8483a30a3459b4109862e0422009c1d1002510460bf841089e30c3c27e44ed88b619ba273c20903490fee1fd898c8027070c00943c781160f1a272c317035d1336092811d0045132e12982f08993094c4c88249075629e2256c4fb11d2335a254ccaf04ed125e1f38b9504e5122e40682fd10b1040e14182810206311a240c0a10ef5111e251853e887f17442da441380e610160388022879b0f9c1d7c38307ad0e96231845d10910e061d283808753237421988d8874b1174231882c86e70dcc1f4437d903e208c219881a80ab1f6c5ca8054863b00741bf831d07cd0dce1bf848080b7016c16c436386e61c9c5b54105820a008a1aec739087a10fc3fa4359886623b21a7cb6d075e2df219dc5950a490b9e2cb85488543208c04f878480b712a402d421f853e0a8417382050049015602e821f099a01541eb431d87ae0336066836286330c0c2d84097812e059a02dc05b05b10c3647f89010a6e24da180c5170a2a214a173c02505ce199a156c13905590bfe1d983b916cd0bd65f482d8859f137429142c9829e0f9a161cc71043d0af65e584cb02cd0ad604f80d683030604140429585ea240c41b428984ba139213cc5970bfe165c2a2418b83963312003c367000e00540c5423f892e08fc50e8377142d08fe1bc837d155906160c28817013a1dfa09fc59d0b25034609f80d0841f021427b40d181a20d720f8cd230aea0bda0f4c1e10ee507264a88b5680d3162412a85a680af30ec034402180ae17dc01041c781fe0a0a02bc9fd004300840f88c49026a04dc02b81c90103159428684a30915015e0108cd100ae35641ab40578042007404081e904ee312409a80568103071c0b58081011207ec18641d790aa225444e82c9115507260e481d702d90206104803d0112348c15c808080af015c077420b8a3e0f9a0e3c1c718b9017e1ad805e83e309dc0f4c0f70041071628f8b9501a628320e0c37f08f5044e08982a6834335a42d94189983616ca0c3cd690ae209b20c2c0a301421de20a7c51f029d05462c78255049a2c7a0a7c0d304d905363f289088257098c2e64119804e033c29f41119342094c2eb410b95122d0c12c8b5681df15a406dc56f0cad026e13b809b04e102d603181e71339026e071826c80d303ac13b402f99ee30841a74005841a0012010c02f0372008405a87d509ba1f4c03480db05860af4077810b0c22026a085ca41138211ec13787cd069229b43b640ef81de318c2f140ef857a044410540db805e06e401080b50faa13743e980db16be2664105805907f21f4408587cb08ba0c1c0778c4b0f8d042e4cc827304c6053c58c40db8042036c41d802f016a1f5401080690416042c1d187cb0a1626cc02c838907b603ac1fc83a10f39042e2748359038a312c13b40b5805e06e4010801f016a23d422080db0bc902d601781b90042137400f8069016a2d7c4cc8a3f0416110402c806302921e4c56e8405071e28c407582ce816b008400f80b501b7318c4c940b58042007c01781b9041611041d180b511ba142c49a40b58746008401788dd0a1626cc203805880d72f9c13b402f841a0086034802f00420b0c58a806b0dae0af42d18be7101a02d417e832510b2070c1008557188e09cc133823f099102d63d5836b15aa29145b5840f029901ae01084ed058600bc0358be70f320c141488ae70f32101c20680db051202d206dc4651a0630e45c340b5967e118c3da406b804213b416682c317ce208c18285a302521e14612846314a1008603580210372219c3d583a510b50086017806b004202d445a87bf1102165c17f831901b61854301868117ee335414a88a704f22fd205ac02f00d6008405a84f10f6102d6017806b004202d42cd80db17ee2b6c0e081eb0b36172c1d2887c81b707ac5fb812b074a21b205ac4f111050086010887e80d700bc034811900d61eac43481eb17ce203442f87230146213c546826f016101ae0358be701b61e62035c10b00d622d42cb8be71042061c182815108be22b443589eb114d01ae085831d0b4601ac29e8a41055611ec13580b5004d01ae5f3859b030a0624086806b103506260f58adb0b96103440d8b5d08c6)) (q (ReplayFast.packedGroup 6 0x15c46bd831c820b071c5fd40ab80a2080a012c051040e00dc24e80e513fe056c0b181c70156041401241d782920de40e941c788fe17b20ccc3cf071d044e2b38561022506262ab856c80eb01d4597824904aa0eac5944153835e05ec0cc413b803a0c9c5e4411d8b1a164430b8582817b145405e4041861e001c020832e821303b40104101869a0fa2067c21f0561031632f81bf194501960f3806508861664168815303d902f605e81e705a2252c48986190b8618ec1e580d8811b0184010406f869a0104100830f000e038c1978023808200741008023002a11e4272402384de0624067801d0082047401180c5064609bc0168201061e1034046806f004e157c1ab406f800e161c28d82db08720a940378222819f09bc27f858d06460c3c3098356818b080406280a702f611e40d740c58082007408e80c504de080409d8101000e17f416d402d880e001c16d800700820c3c10080e3065e00b408480eb019e12341378ce5050a06bc0bd842f0a420622067c0e3019e04241a6888b07b6001c020830f04020cbc084834d04de2154075812719ca109c0eb4125824a166c3f8412591621654459410988f20104100830f000e0422067c40f019d046607584368213038c19740cf86d613bc07680eb038d0106657800d007a09bc0c48041019e001c4c64041848a003401e804100720e0c137800b07be038c1ed810906d2046425182428213033c191803d04de08041878007021216cc1ab857115f607642788b01087e049418c4109801a090427f82e905b5033e01c803d04de0034005821100ba033c1c18222819f09bc02e80cf030613ac2e340cf84de0174191830f019e0d941e984ef004e265429e81088313062421b4211848a13bc01c803d04de0034108822380ee26542e382591836243a108c03d04de00340058d650422088a122c03900820e3c01e826f001a0e8c41d8243848a0d5a110cabf044221145d3423f8b82035a110c3b9076e2b0a104c2a70c860bda102cd7b07d107ee1528220838f210c129823e834b08dc1ab419b90f2227442a88411155066600e84cc8307140c122408d9792310c046418187622e6a0b3c0a3021a297a099c29d0561047e160808d05820402040c29f0101046e3ff81410103020401240dd8dc603740a484aa82330f6c1c78d3906d104260958c1b049d03862d08c98819f033c1b340dd87fa0422068cc650a01031e1eb80938126081422883a6812309ac257408185ca199a003c0ed01d633d4003407584920954593405b86b206e200cc3b709e5001e07580ed004203b40fd8cdf000e09bc16a830f0032046c091815903f60074062803100b613bc5eb883b07061434063809080b7001c1878019024607ec08d801d018a00c416a815900b60344070840d00ea09bc2568c6905860e3c1ed801d01020d6c0c180dd0b8e13f418840dd932a037418c843e81bb225440b889308be10fa068c019081a001c16a801901ba2f2c02d830f024607ec08d8075003a0314018826f07c234e411084ad01a231a40c181191086265421f8319110904662e380ff89fa122a06ec05b000e0b54040c30f01010246177809106ad025e04a835680b7001c00c832302b21034137830f03f60662003c0ff0032001c20382f4800f016c003801902b20e0c04b80cb87460d5a04bc27104ba004404b831480b7032c104805b1a72069202dc0cb000e0f6c03a8019071e31bc0ac8271062a0b6408d804300b610c2065c00707b601d41c78c6f06ae0a64138830b0135010e2068cf0800f001c00c8159003a09c418a8043012f066c04885ea808700640ac800703f6007413883e1172a053c06582ef043a0b62003c4ef003205640fd8271062a038c04b825d002202441778d3b196a046c03a814305b203741e7835f030e32d4021805b000e0a54236866e80b7097400882e50a56016a06ec18105ca119204bccb504da053c3f94043932a210c4428551038d00660fd8c3f00ea091c13783230086025c00c80dd1076313412140dd82ce04d40998c3f1556343c39d838f023231342be409782ce04d415e4019848e07ec0b384ef008609bc09a8d0f055e337c06e84ad0031010e0fd8167048e0c8c03a8043003a04d40998aab1a1e0af404b828704f60f6c08f883b0a5e0e8431c84f0823f1cec344838f099e04642aa811e84f70abc277827a850f07ec0b381351556343c23383dd0c6a111c1d0427b81020062123c1fb02ce04d416c42119a720d5a0e3cb7114920c245844019803204ac4794019883600620ccc56d0aae0ea200cc4e1037204ac433880d0032218a0c0c21d1a020d8406340e183f60b5407041319a062ecc123855908a5038607085bd030104ae1ab812b0a6103fe0fd8cde81c3009405fc0ff050d01d6207807501da05aa03ac075081e02fa06ec2d503f60af418781fb01c2071a05fc1fb17c6349c1a38aab197a343c61f800f089e0a0c16c8c4d04de020427a835680eb02fc207807503f630fc0b38131026610242018bdf19be0b9c03a8cbd03f630fc227816702620a0c6878aab0102313410880dd033223d441788c70a160bf45c741998332142c10688b0842323744928895124e23f448d890504f60dd206ec319041a03720cccaf5051a2d0206ec4fb08c223c205fc40f00ea30fc20480dd017e06e4204840f00ea30fc2018bdf0422) (ReplayFast.packedGroup 6 0x5120c4c1b9105e10cc415413b838a09ca09cc47904ee07dc5348cf3050903a62e0868681bf159400b81390a1902be0038272802f35a400b81890b65005e00e856b015e068c0cf803d049e037c0748017027634e429f40af81d615ac5cf856504ee07dc192812f015e0b1c1004189982e35a42c6856b03a209dc04d800703ea0b7c010818904fd07462b28d391ad215ac6bd81f7064a074429e82d51a6209640d8840f00dd074629f82db0242343c02081b083130394010415782b2055c01040e7831207c2029c0e7003a014c1c28037057223e410f81d107c106060fe8d0e80a70e140298078807700ec05688f9030223ba109c00701590606027804d0529006600c8181174d0826039807105e60ffa100c0eb04f5079e0908178834b07cc003855d00e201cc0d2809483b312940bd824283a300741ea8053022d072e30386730d02151a02fc21d00bd0706441831f1165005e69d8016836b34ec23b408f9a76023a089cd3b0225009669d8024827734ec09d40819a760202067cd3b019d046e69d811a817f34ec05f40919a7602420d4cd3b0a35029669d80a4834b34ec22c41a19a7617a20cdcd3b094d03e669d80f882cf34ec11240e99a7603a20a6cd3b068504e669d82a8825f34ec0e540319a7600c2013cd3b004d04ae0768c7e8253014c101411f86ee2c1208cc09d0695045e69d81f3083d002609a8008820b0d740a640dd862e25a204ac1f3066100b608b8aeb012a00b45708119022e2bac126848315a100b60168a230232045c575825714be00dc2f08128809708ac260804b006a12d41948933067e03744d8861f0a1209342d48bd30942198c1a981b5043616dc15b827d025e17e4222409584ae297a016c02b00c2045c57584b5023e2ba40e8837b04ae0934568809508fa187c31386210b522f4c2dd85ab15ce04145718a31159a0cfc0168219072a02ec61a81e71992036204ac11715d60934568811f15d20dec25a83ad0a162b941f9809505122b3208fc11715d6023408f8129849a2b4208fc119022e2bac13b832304ae297c00e8d3b1076082208cc0eb14be045c12b8aea808334ec0204117822e096452f4117849635a456841059a42351c21d8d5e818709c4011827280df10fc264806f0185038e14c8bac81bb12c441940cb84aa09245694097800e1efa037c2ff069d01765148539176501060728104805b011c116802b06f611c42858622804703b40108119061e09bc07680eb07be008c2d1802d074635a4003838f0252143402e82a90b8e2bec290402d8232008c2d1826f1ad20f7c07580ed000e0c3c1c4850d00420aa40fd8afb00de171c290402382320f7c07580ed000e01041bf8021004610dc12082da8047008c07580ed023201041c483df000e10dc09581c10429008e07580e301da046402080210646008c01683db04de0804003830f01ba01bc21a8357023e025c0e082da812f206c065886280df03ac0944041800e080413780eb02320f6c016810901c60c8c011804100de0374076809681bb1efc3d487b70b360c0428583350a4a1e643388c75184e04e204bc09701b901be0168041000e04643da81eb112e09bc42883db111e0f7c075889900de06942db40418212010408c80eb01c60c8c1ed826f04020c3c41d84c3019e146c47482c880830464076826f071e0174298402d81da008408c83df01c603ac00383230046010443387bd112a00b440f80cb860a059a016c11907be010444a80eb01c60c8c01183db04de080401681b10352116c0bf819a808303ac0718323004604641ef826f0402001c18780410f8622f445b811702ce20940d8811f01960d5c0fd857103b1032e07580e30646008c076826f04020c3c08f80ca822f0c1417c882518ea22ea020c11907b60f7c020820d11cd010607580e30646008c08c83df01da045c1098201124a0684020826118ea241a109c2130b6e309c33882a28427084c11b80cb8196171a08bc5cf022e309c33880eb01c604641ef81a10547181c10681b8834324941c989390822010647a8201000e212c02084e3060a028c52f406f8a2a17ec61386610ce21f5c30384d10675008e1008041004601ba094c1a1086d01be0378128853f094c5644119995e046209cc9430f5d04661f083dd000e04e414f843902310a7e1008c4b0b46038c1378007061e0b6c23d841707a6033a09cc4ef0402312c2d1801d01d603b4137830f1a720a9c15481fb1ad20f7400381a10b8e2632016c1e3005a0d42011c4750045005e053819f027203a2007c017001e0e145f9429985320eb41da829f0546102455642a385320eb4151825516dd0a9607380b08547093412a80eb09062c8a14fc29907620ed456280eb075a2ea401f85070bc22cbc1fb429984aa2dfa056cd3b015907a669d83bc8027073c009403b9a7600ea0b1c0eb02c507960f281e8852b068c69d8386850f0c4c151418b9a76062a13fc0510bb903160628c2884f708146ac425981d63564127c1631af60fa4163806a848f30ec1f4424581da01aa121c1f3003a12946668413187d05e60f9801d035a06c461f808702f200dc202424188f634c2111c22304ae095453542239612094c537421f800e30342d2827683f7161c2c0804503f508461c98ca51842181a103c2c7004107b61578020838f0a3413f41639ab200fc5f18c171aa2))) (q (q (ReplayFast.packedGroup 6 0x90c12083e9046e01ba04bc0e5006e2384216407583661a3c155842a802f029c3df809b0032208404b812510d20c1403a8783116207bc44b800b013e005a00cc1210031026e04b809a814f025c03a83e9012e01d402f88b110d202cc43a8783088220e432c8633112e029c453886b08f627044568349113e0e4c1e440a78c0201d43c180971162017c0f7891c813701d41f44097995e09dc03ac0750046220203ac5f7116201d404b89ab125d025e6bd815311620c7c03ac0970882017a037c2c700b30904084401988f205e200bc493198e2462008c235045a0a6a005c45b0032002c5f385a303ee005c02c8011010a33940d7817b0342103c037896f09d9004622d801900162f9c02c8017003a07dc2d18d7b173e06c409783c700ea160c00880e7007e054405383fa80eb037c00c4011802e160c06080e700e9002e00c827104ee03240fa800704ba004422d801701520474005801501760b5c10e809b01020ab205dc27701d600640a980df01dd023e166805e80b307dc0bf8059024d01960a6802080b302140d64019811e016400c806508b60c6405d8276811f016400c806510ce0c1422d801900b2019418c80e10176023c3de88670162101c087802d07da0a040c740e18176219c6398d6b1a0621e417d80e0811f219c0a1808f1a0621e417d8143011e35ac63980e1816204c460b8946811f023c43340bb800e1ef405d8867021a0c14070808f8f7a0fe4452812d00be023c290864d0ba6087a070c8b10a16028c00387bd03be1554681845510f205c40c985d90bea096c11c826f10a902ee00387bd03be22c443f89a91962028c30c85db017605c40c9810d10cd02f61c88339077d02ee4588cb10c2a192400387bd17be017c047c3eb07f21084452406588b6038422d834d04ed016600c881f0bee32bc02f8059102a1de40ff879900ca204a02cc1ff0f3232bc1ef83d91042204c3bc80bd10310066246846300321e6449581eb10421f5c32e868100be20341668bd50af2251200cc30308c6116c003877903de017c00c85071042023c40a80590fae197c32a8168811f123402f80070ef202ec1fc818506fa07c40308237040d006622d848d0606118c003877900be07bc07d8815011e0fe41be881b0a66100c13c82210032135404588f903320f9a07dc4631042001c3bc805f00b203ec5134169902a03ec2918820811f1b0c6b5855508aa070c0e6808f055e02ec02f80070ef207bc48e881b19e23102047c16d02d201c404740bb982e35aa02cc1ff000e116c21e85410f02056418c881f07f2226c12684bb013e31cc68180590b1a073c43c813105fa09b442a80bb02e633720acc45b014d0406003815f02b2062a053c121000e06c45cf8179022a080c2ae408581d615cc08080a7034602240428015024200f41f382db050e053c06141018202069c1274101834e029c090810105bd066e12a894882ab168c0aa414589ba051208fc231023d024e0cd8092837703945e2414181be04e2076c035037501ee076807a817f073c05f4013807a004a063c1cf018d02fe0e180be81ab028c12f405f80be22cc657889900be22cc6bd8823135a220c02f88b31af6050445a80d50f0a0a8454583d9114105060a0805f116635ec4d688228283226444188b500be22cc6bd8823196218642e181ff0f8203543c2851d0569035602f85f71165017e02f882301aa118c44c40d5916a017c41180d50f0a309418281b881ab22d402f882301aa199420540d58c36156c011888280d705d448c405f81aa09dc00380d511061234035815304e21ca416e81c1060e03244c6852108b602a40a0805e81ab008c44c88b50a1607dc3c2870d03de028406a88af137630cc4e28a2b0aee144c28886590cb6197c3278631027a0f0c1e0846906f62e94258802b072e06f405c866907de1122035cbe702121e1403588af1106167c010806105622f3c44c42b188ba2262035cbe7091a01ac00381530f82070465487ea81ab0354231845d104622bc1cf827684a71004678424b8f9608343da417382e616fa082c105047e090e23981ff069a0b7a082c23717c6090c1f48d69000e04143128b2b04962b020e2c1c504ae094c5244087810a021c0da4173984e183c0b942a9849235a40774249899629c41248a86854f26fc12482531501061e694822701da0b1c1398c1707ca061c1ea8b94854700b41488914848f001c123429f88ae0a5612a829e851300b412a8af6850b052c242427f86f21cca0e8cc3b04fe09cc28684f903a22e5213fc02307cd09f613180c284f70db41f18c6d1a31023e04782ee81e301c403980f084c3148c5f082b484bf120409a408d811a28f412f8bf117f614ea12fcd6904b22c5a127c34d0c5507ce0f981211a1d093609b8c5684870e24277414d81ca053211bc37f182e08dc24b823f0483001c01182de847f34a4010423787be12a2115c0eb09290896115822515bd08ae12a8ad8844b35a412c8acf049629720a9c2af17ce042413b4017802e33c2054c1f519e600740548153036105ce0b9823904bd087e0ef82cd0fd1086e2198686826b205c1068826821f07f409a810e842b0d245ca42018f96142c3ea41f1847e20e20e8c3850041071650f8255142906ee014895282ab155c1768267004d05160f7859700c61104169894f185205542bd81bf0376) (ReplayFast.packedGroup 6 0x23d400681b909ba0c84191801d020e052c069851f11ba033c050850b009a0a7c1ab805d0061013600687d3037223d416a88c1020e0b3c33986790b86035c304804d01360604475822919f9015e01e800d06420c8c06188f5020e219c026801d0296018c02b813f11ce09f41338265019e237402e850b0062243a026c04d0fa60034433801d11ea041c02b88e703720b6c30e89c111d5015e08388f5016a06e2026c00d10ce007403088f5020e052c06181b909ba0134473809f133a19e40f085c3105e035c04c8094809b01c4039815b01a606d408b822b071a0a7a00ec00d00ae234c47a886709be052c2778005003a13bc46988f510ce137c0028107029632240ad829503720264101812900f202ac06b804d03b6170c09a8679013e239a02bc8d300ae041a006c021001a00ea02bc06710cd011e10c804700d90146010800d801a014409c80da80a3014412a838d00090146056805104aa0ce409c800d0a9501460568255070a014457f804b16890146028800d0491005601e8015009f037c6788583073e168c0fb83c7012606ba022c48d007500562398015006a0f3c022846d1452311c09a4015806a0f44022832b002a030a022c5670ac201142b58473081211e462d803b006a318c0cc89e306ad00de048826c803b095452d400d80420a9401080ad067200dc03d8057006a00ec006813102be083a006c037001a020c0a0849d13ca3014066804f029e03bc052811303ee078c0a6858102fe007407c405180a2098c6b280af001902b611f8021015a042c4ea81c881a3235c3eb857901a1060e45c813706aa094c214417b886614cc21181bf01d105e62bb846a80970dbc02540318a3e00c2080c121020105ce06f8c3682e304840d2416f81020a7413640e981d211a20b6c14b02d332bc01e416789b624f20afc12f0185052e01d813980de04e401e4141806e363a048c09102cd016602c8628807f016401f40b380b20b1204bc0590165007600e809680f3016403c413b80b2081206ac05901a904e602c81d081e30074078413580b204ea098c01d0411045e00e811680130074004412f80b2082a096c05903c9049e02c8232824b01641b940cd803a0332091c0590309047e02c818a822b016408a408380b2020a08ec01d0665044e02c8274822301643ba410d80b21e22084c0590f1d041e02c8792820b01643b640fd80b21df207dc0590edd03ce02c878681cb01643c640c980b21e52063c0590f01031602c876a816301643c5408980b21dea03fc0590ee501d602c8776807301643b4403580b20f9a019c0590f21003e02c87708007014c001802d001e00146948033006a09646b485c8806b00b40028377023e00d46b480c300722cc40c884d705e100e60838d6900a20164178855f04ee00dc24e810f047900d60c38ad501d635a403a403396e2047c5a8400f800a34a402c806f09662dc401a83770682187c5e9800f1612270c25f8ad5051a09cc59d825d042e06ca007c06f1a522dc402c83f100a22cec14680f3032200cc0a1818d037617b46b38356800700b400280531a52022407a80b100de12cc5b8803506ee0d0430f85f30b5205bc2f3800f00722de425e827b082a2cec1a983f50192236c001849f13e209740638b24801f0014694806f16e20ddc02c8b09138606ac56a8b79051a0e140078729167603ec03f403980de30b43ed8039167502c601680531a52001404480f5016212cc118828481632d44056c259055102265c28b6900de047c5a4405380a607146b4811080a70164058818d04b2022400284b302a604e451d8a39010a00b414680530831022600381ed1475014e2ef899500de292403781c5004e1672024c063018a194a01fc14117f900f602c8276807701641f44039852e071a002c005013200e45a7806f08ad001654f8039169e01bc5c88059000a2dbc01f85e10b59001601d808900b217840588bfb007a0634523802d000a2e2201dc039169e01bc2d68b90807300e40168053009200ec5b782af00b202b2029c039005a00ec5b7804907762a7c14c808b05220edc5c684b51712052c13f8401148e2e0c029836318ed01265c88d6904b20a9a01dc03b172201245f1819a807700ec2048b8c8093012411b8b90809334a4523837f16ee01241b580390b5e00b201cc1ed01ca03f401c829e81fb0164058810881cb0abc12240ad81fa16b201dc03b04b22a7a01dc1050766305c5bf40398072039401d81e9015a363a084cd69054d009e13181fb004d001625c800503ad03f65a780fd17b2089a07dc2d5050503be10981a3033e0532075c2a3051e0a4c11240e78a1608ba070c38f07c10376125810d0269032e14c819c804f0224165827103060c8c01340c9853a344a063c2e1047502ce1e683e8802b14140db400d802a00346c7403181a60eba011cc2f0042001e003801d1076044a003c4ef0046001c0378031186e09da018c023000e18e427484c503fe30bc635857f07120f9c059815f0046006461784e918d6131c26286391076007406383890166048c17180308167001c65e827703fa02ca05dc5970a8e319424940b389e203e2011c2df0b4613bc6578c630706008c0d483e70aae04ea054c01d007e0372053c0cb0059027e28a85950a4d025609081d8810f048404a40798c8201e404388f881370214080819680df)) (q (ReplayFast.packedGroup 6 0x8c04e8009004a008403b80c3064209940098520804b02740a5800b086e008c14f8009031a0e14012847b0a42003c22540258106000414182db025603aa00fc1ff007500761b5800a803705b400481c5141e006602382228027002408d82da802334a40b68a9304ae2dc2006c291005900260b4800902960d5c5188019002600d2004c009018609a401e83210266009400d8023003200343ed805502d20382006c009013600f419080c304d204cc013806f004a04fc05382d5000a05240a84009807a003424d803d187600646ac81150022127406180090039004661d814b0022029c034813f028e05ac002401b807a006c00f849d0041007e00d840f02d60e2c123401b8812006401e834d00360b5400ec0550069006e0b1802702a2103c053849d027e05240024019818609a4135803d02da0fcc1ab808b145e356408a8011004207dc2438323006e024c22681ac802b000400f808e80272e54061401181360044009819703ee0192008c12103fa055c08f400d82d2052c2ab8059186d0016125800502d2201c006846308ba1e9402e8802801b00140b48807029600340a98479060e00fc3f087df03ee2f9c0b9804f0002154c17c82eb0182045404280a8801b00140068169100e02843d28d59001e2a74405846d0b2e01ac401400f860a0002002c00f0022142c2ca800d000a02846ac800f02d2052c3d1803513461f0c28f80d30f7a13745648261012e08a41ab83f30445001601e81d5007e003c3ee80c3001e0e7c4008be702960064285800d014206343de84dd059e084433c87f90b86147c06980d700ce1fb400a8031024a032c00280e3010a0be425c81d305110066007801182d22022007c00d0142030c2468035001e00440228355002a2e52008c00f002204ec285800d03f2003c0f7859b06d601743fd845d04a2039c5e78371122e196432d81bd016e02e401485770a261444327863114e611241e184b100ad0046285800f001a011400886470c961914318813d0caa196406b852304a2018426a8019017a0662008c00d001e0dac008845d002a006600681ef172a0d240bd84d31009004628581f903de166c64080e7179e0dc448b865b037e02dc05c80290af2144c288863107860f04258805707220854212400f8a16003c0068d59014200340088463184a0c140264011891a00ec01a814b0f42004422d87a700320fac5ef81cd003635ac55783cf068a047427b8ac2803712340068035007600440a5833909da0f3c559801b0cbe086c214879e8037166c09e865501ae148c167802909b2122200cc7a7091a052c0068abd07f21e7c27b821b0a6603a432e81bf18cd004600681770f360dac1e281ef0b3632040738bcf122e0dc432e865b0af2144c28881bf016e02e401486490c620f0c1e084b10722015c5ca834906aa10943cf400f891a0034050803b06d607bc2cd845d04a2196432d865f0c9e18c409e86550a16039c5e7860501b20f0c258802b0aee144c28881bd016e02e41cd400d8222003401c8011001e05d400c824b02d201fc096859b1866196c2ea86310146142c03680e7032a01f41e184b101ea0c143fb803a80330044007800d0072117c0b4807e802305a4236807f0296003401c811104963564051850b08c62b1a006c0750222003426e80c4801b008c01f80fb00020be4002400b82d200ea000c169007a06e400080c911be028400b800d03de165c00587d5003220c4231849306e22f3c07b865d037e0abc16a8609118614d400880ba8033165c06481ef0242006432e865f0c121a0409e80d701b201840df8165118607cc29a82bf0022016c2a640198b2e07bc0ac84928017005c0f7860100910006000850b0162002c0dc80010a160034100814510bd002e00c800b0002142c0a588cd006a02cc0c1832c80330004285800b00322332005c0010a1602c400681b9087a136c0f780d1055e03dc01e40018066116c006814b19e206e400585230cf21984329801b0002282c19b87d108ba158a00dc00b0296008c5e040018016148c33c85c30cc200cc22d814b037233c4000800d0866079c00d818908c6236200dc59b11c222e419b801b069200740178088801706e426e800a8037166c45c8337003a20a2005c0330016217a000c03308b600340a58cf10046018c270810d037200340a58a2707c2006c0be84411882238420183f9080e0f3c5d688d115ee2eec19e845f0001018e0dc84db087a148c33986790d02198418d87d7055e0774625803c806706e400680631902197c32a8033059e217a031c0b10067003402681b900c60434019809901aa01e42208095020900ce006804d0372018c086803307d601ec2208127020a2eac1aa803480f7003402681b900f324f426e80fc80c710f40b34033801a01340dc8063006601b4044801500f2162c2208127020a04dc0b84079801a143c28a851701ca03cc06983d706920d540848127083a123a036c1790669018e0a5805d1ab211b4563405d802a134a026c59b1902245c51580a1179e196432d85770a2a144c28883710c9e18c40de80b7017200a41e083c306f612c402b8449073a01343174057873218b41ce404d8bde126200ecab900660464472400d807a219c00682af01ee007c3e9400d91ea219c006803d0186015c3e982d5037223042ca84dd0a6a00740e588e6803b) (q (ReplayFast.packedGroup 4 0x4c0a180c3007a002c12e82d5071e1f6c00b400f881e000600380190002000c076800502860044061803d04ba059400a860d003a002c023800f0fb60e3a00cc0010006001461f81430022030c01e825d064218344b4801d1ab2006a00bc1c500320a7a007c011001e0a4c15d400f8022003a00ac0110006014c149828b1441004e1b5801e8023000c000820d000a00f401081fd05aa0af2004c16d0012000c298400d8042000e006804100220034002800b002601c40398087000603fc0788c4c800700040068011000a0584009841b004601840168003051a005a009c00502c2030c394810f0026040a006c00b00020144006801502ba312c6bc401784ae2a1200ac0110009004e13280bf0369003e007802c80230834000400d851e0032007c28d15f9001601e800102d2052c00b80111ab2048c0078005127e0372002c00f000a005404682db02d200446ac8123006a052c53283210186010c09780d302de2a6c0aa80fe801f05a4008805f12560014220800f018d00465f382db02d2052c008852100121a4c23c8a688023052c06181f70002054421b82650102021420d400f831a3564011800b013a052c009800f02860024111829f06d62a8415980c304ba00440e28029008d00461c28011002e2a54285804a802700f40a58357086e) (ReplayFast.packedGroup 0 0x2da00340008007001100060038003000a0004080800f0a5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18853 : (runProg 6 (evenMask 217) (s18853,get4 s18853 0) p18853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h82 h84 h86 h88 h94 h102 h104 h106 h108 h120 h122 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u121 := (R u126 (R u122 (R u106 Z2997 106) 122) 126)
  have u124 := (R u126 (R u122 (R u106 Z3003 106) 122) 126)
  have u114 := (R u126 (R u122 (R u106 Z3008 106) 122) 126)
  have u90 := (R u126 (R u122 (R u106 Z3010 106) 122) 126)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s18853 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5047,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),Z6668,(R u79 Z792 79),(R u79 Z792 79)⟩,(R u122 (R u106 Z2168 106) 122),Z3564⟩,⟨⟨(R Z193 u84 84),(R (R Z5265 u84 84) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z1283 u90 90) u121 121),Z6943,(R (R Z1283 u90 90) u121 121),(R (R Z1283 u90 90) u121 121)⟩,(R u63 (R u15 Z2420 15) 63),Z3860⟩,⟨⟨(R u65 Z447 65),(R (R Z5650 u120 120) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1512,(R Z7338 u108 108),Z1512,Z1512⟩,(R u113 Z2743 113),(R Z4378 u90 90)⟩,⟨⟨(R u79 Z656 79),(R Z6152 u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1848,(R Z7710 u94 94),Z1848,Z1848⟩,(R u127 Z3249 127),(R Z4780 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5070 u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z965 u84 84),Z6735,(R Z965 u84 84),(R Z965 u84 84)⟩,Z2212,Z3633⟩,⟨⟨(R u22 Z263 22),(R (R Z5290 u84 84) u124 124),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1371,(R Z6990 u94 94),Z1371,Z1371⟩,(R u49 (R Z2524 u17 17) 49),(R Z4044 u124 124)⟩,⟨⟨(R u106 Z498 106),(R (R Z5808 u102 102) u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u88 Z1649 88),(R Z7440 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R Z2855 u120 120),(R Z4508 u124 124)⟩,⟨⟨Z706,Z6316,Z706,Z706⟩,⟨(R Z1918 u102 102),Z7757,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 (R u126 Z3293 126) 127),Z4916⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5166,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u86 86),Z6827,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2261,Z3703⟩,⟨⟨(R u15 Z318 15),(R Z5517 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1404,(R Z7028 u108 108),Z1404,Z1404⟩,(R u49 Z2610 49),(R Z4116 u124 124)⟩,⟨⟨(R u79 Z557 79),Z5956,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u42 42),Z7628,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z3088,(R Z4606 u102 102)⟩,⟨⟨(R u15 Z741 15),(R Z6476 u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1948 u40 40),(R Z7846 u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3395,(R (R Z4935 u84 84) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5227 u84 84) u90 90),Z141,Z141⟩,⟨(R Z1154 u24 24),Z6891,(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2357,Z3762⟩,⟨⟨(R u88 Z385 88),(R (R (R Z5557 u90 90) u102 102) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1447,(R Z7118 u94 94),Z1447,Z1447⟩,Z2667,(R Z4214 u84 84)⟩,⟨⟨Z605,Z6064,Z605,Z605⟩,⟨Z1812,(R Z7680 u108 108),Z1812,Z1812⟩,(R u126 (R u122 Z3209 122) 126),(R Z4710 u120 120)⟩,⟨⟨(R u15 Z760 15),(R Z6552 u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R u104 (R Z2077 u102 102) 104) u120 120),Z3462,(R Z5009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z5052 u124 124),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z6684 u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u122 (R u106 Z2179 106) 122),Z3575⟩,⟨⟨(R u65 Z226 65),(R Z5272 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1290 18),Z6972,(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R u127 (R u79 Z2446 79) 127),Z3866⟩,⟨⟨Z455,(R Z5757 u102 102),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7351 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u22 Z2757 22),(R Z4408 u90 90)⟩,⟨⟨(R u79 Z660 79),Z6244,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z1856 104),(R (R Z7724 u94 94) u108 108),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u127 Z3254 127),(R Z4816 u90 90)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5107 u90 90),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z973 18),Z6767,(R u18 Z973 18),(R u18 Z973 18)⟩,(R Z2237 u108 108),Z3642⟩,⟨⟨Z284,(R (R Z5301 u84 84) u124 124),Z284,Z284⟩,⟨Z1390,(R Z6996 u108 108),Z1390,Z1390⟩,(R u113 Z2535 113),(R Z4068 u90 90)⟩,⟨⟨Z512,(R (R (R Z5814 u102 102) u120 120) u124 124),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7466,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2885 u24 24) u40 40),Z4524⟩,⟨⟨(R Z718 u94 94),Z6344,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1923,Z7763,Z1923,Z1923⟩,Z3318,(R Z4922 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5185 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z6837 u94 94),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,Z2318,Z3719⟩,⟨⟨(R u79 Z334 79),(R (R Z5530 u90 90) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1408,Z7034,Z1408,Z1408⟩,(R u113 Z2624 113),Z4148⟩,⟨⟨Z580,Z5992,Z580,Z580⟩,⟨Z1765,(R Z7637 u94 94),Z1765,Z1765⟩,(R Z3094 u58 58),Z4628⟩,⟨⟨(R u79 Z745 79),(R Z6496 u94 94),(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z1999 u40 40),Z3417,(R Z4969 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5232 u84 84) u90 90) u120 120),Z163,Z163⟩,⟨(R u88 Z1161 88),Z6917,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u126 Z2377 126),Z3793⟩,⟨⟨(R u88 Z393 88),(R (R Z5564 u90 90) u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1493,(R Z7125 u94 94),Z1493,Z1493⟩,(R (R (R (R Z2695 u84 84) u114 114) u120 120) u124 124),(R Z4230 u84 84)⟩,⟨⟨(R Z614 u108 108),(R Z6082 u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1817,(R Z7691 u94 94),Z1817,Z1817⟩,(R u126 Z3217 126),Z4733⟩,⟨⟨(R u15 Z764 15),Z6572,(R u15 Z764 15),(R u15 Z764 15)⟩,(R (R u104 (R Z2082 u102 102) 104) u120 120),Z3489,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5061 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 (R Z888 u17 17) 18),Z6715,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,(R (R u106 Z2184 106) u108 108),Z3613⟩,⟨⟨(R u65 Z237 65),(R (R Z5279 u84 84) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1302 18),Z6980,(R u18 Z1302 18),(R u18 Z1302 18)⟩,Z2477,Z3881⟩,⟨⟨(R Z482 u42 42),Z5775,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7412 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2808 63),Z4456⟩,⟨⟨Z690,Z6260,Z690,Z690⟩,⟨Z1871,(R Z7730 u94 94),Z1871,Z1871⟩,(R u127 Z3261 127),(R Z4821 u90 90)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z5112 u90 90) u120 120),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z985 18),Z6777,(R u18 Z985 18),(R u18 Z985 18)⟩,Z2247,Z3672⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5307 u84 84) u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1395,Z7001,Z1395,Z1395⟩,(R u49 Z2544 49),(R Z4086 u102 102)⟩,⟨⟨(R u79 Z539 79),(R Z5854 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7567 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3018,(R Z4542 u120 120)⟩,⟨⟨(R Z722 u94 94),Z6416,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1932,Z7774,Z1932,Z1932⟩,Z3327,(R Z4926 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5213 u84 84) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1086 22),(R Z6851 u108 108),(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2341,Z3735⟩,⟨⟨(R u79 Z344 79),(R Z5546 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1413,(R Z7071 u94 94),Z1413,Z1413⟩,(R u113 Z2635 113),(R Z4178 u120 120)⟩,⟨⟨Z588,(R Z6012 u108 108),Z588,Z588⟩,⟨Z1788,(R Z7641 u94 94),Z1788,Z1788⟩,(R u63 Z3140 63),(R Z4644 u124 124)⟩,⟨⟨(R u79 Z749 79),(R (R Z6514 u94 94) u108 108),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u104 Z2007 104),Z3437,(R Z4974 u90 90)⟩⟩,⟨⟨⟨Z176,(R Z5241 u84 84),Z176,Z176⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z6934,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,(R u126 Z2384 126),Z3826⟩,⟨⟨Z406,(R Z5577 u90 90),Z406,Z406⟩,⟨(R Z1497 u94 94),Z7150,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2700,(R (R Z4246 u84 84) u124 124)⟩,⟨⟨Z618,Z6096,Z618,Z618⟩,⟨Z1822,(R Z7695 u94 94),Z1822,Z1822⟩,(R u63 Z3233 63),Z4746⟩,⟨⟨(R u15 Z768 15),Z6592,(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2104 u42 42),Z3498,(R Z5023 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5065 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u17 17),Z6723,(R Z940 u17 17),(R Z940 u17 17)⟩,Z2198,Z3618⟩,⟨⟨Z247,(R (R (R Z5283 u84 84) u102 102) u124 124),Z247,Z247⟩,⟨Z1364,(R Z6986 u94 94),Z1364,Z1364⟩,(R u49 Z2509 49),Z4008⟩,⟨⟨Z486,(R Z5802 u102 102),Z486,Z486⟩,⟨(R Z1628 u24 24),Z7431,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z2826 63),(R Z4478 u102 102)⟩,⟨⟨Z695,Z6280,Z695,Z695⟩,⟨Z1886,Z7742,Z1886,Z1886⟩,(R u63 Z3271 63),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5159 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1025 22),(R Z6807 u94 94),(R u22 Z1025 22),(R u22 Z1025 22)⟩,Z2251,Z3684⟩,⟨⟨(R u15 Z305 15),(R (R Z5429 u90 90) u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1399,Z7012,Z1399,Z1399⟩,(R u49 (R u18 Z2551 18) 49),Z4100⟩,⟨⟨(R u79 Z550 79),(R Z5863 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,(R Z7585 u94 94),Z1712,Z1712⟩,(R u127 Z3061 127),Z4576⟩,⟨⟨(R u15 Z729 15),Z6456,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1942,Z7813,Z1942,Z1942⟩,Z3357,(R Z4931 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5223 u84 84) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1096 22),(R Z6875 u108 108),(R u22 Z1096 22),(R u22 Z1096 22)⟩,Z2347,Z3758⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5553 u90 90) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z7107 u94 94),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,Z2658,(R Z4202 u84 84)⟩,⟨⟨Z594,Z6040,Z594,Z594⟩,⟨Z1799,Z7665,Z1799,Z1799⟩,(R u127 Z3164 127),(R Z4688 u124 124)⟩,⟨⟨(R u79 Z753 79),(R Z6528 u94 94),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u104 Z2061 104),Z3455,Z4980⟩⟩,⟨⟨⟨Z189,(R Z5254 u84 84),Z189,Z189⟩,⟨Z1235,Z6938,Z1235,Z1235⟩,(R u126 (R u106 Z2393 106) 126),Z3831⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5584 u90 90) u120 120) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1505 22),(R Z7296 u94 94),(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u113 Z2732 113),Z4356⟩,⟨⟨(R u79 Z645 79),(R Z6128 u94 94),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1833,(R Z7703 u94 94),Z1833,Z1833⟩,(R u63 Z3241 63),(R Z4751 u84 84)⟩,⟨⟨(R u79 Z788 79),Z6624,(R u79 Z788 79),(R u79 Z788 79)⟩,(R u106 Z2110 106),Z3540,Z5032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5048 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R Z6676 u108 108),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u122 (R u106 Z2170 106) 122),Z3566⟩,⟨⟨(R u1 Z201 1),(R (R Z5266 u84 84) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1285 u90 90) u121 121),Z6944,(R (R Z1285 u90 90) u121 121),(R (R Z1285 u90 90) u121 121)⟩,(R u63 (R u15 Z2421 15) 63),Z3861⟩,⟨⟨(R u65 Z449 65),(R Z5654 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1514 22),Z7340,(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u113 Z2744 113),(R Z4384 u90 90)⟩,⟨⟨(R u79 Z657 79),Z6160,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z1850 104),(R Z7720 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u127 Z3250 127),(R (R Z4781 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5071 u84 84) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z6737 u94 94),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2214,Z3637⟩,⟨⟨(R u22 Z267 22),(R Z5298 u84 84),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1375,Z6992,Z1375,Z1375⟩,(R u113 Z2530 113),Z4052⟩,⟨⟨(R u106 Z500 106),(R (R Z5809 u102 102) u124 124),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u88 Z1650 88),(R Z7441 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R (R Z2882 u24 24) u40 40),Z4516⟩,⟨⟨Z708,(R Z6330 u108 108),Z708,Z708⟩,⟨(R Z1919 u102 102),(R Z7759 u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 (R u126 Z3294 126) 127),Z4917⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5178,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1071 u86 86),(R Z6829 u94 94),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2262,Z3706⟩,⟨⟨(R u15 Z320 15),(R (R Z5518 u90 90) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1405,(R Z7029 u108 108),Z1405,Z1405⟩,(R u113 Z2621 113),(R Z4122 u84 84)⟩,⟨⟨Z565,Z5968,Z565,Z565⟩,⟨(R Z1737 u42 42),(R Z7633 u94 94),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z3091,(R Z4608 u102 102)⟩,⟨⟨(R u79 Z742 79),Z6480,(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z1950 u40 40),Z3397,Z4962⟩⟩,⟨⟨⟨Z158,(R (R Z5229 u84 84) u90 90),Z158,Z158⟩,⟨(R u88 Z1156 88),Z6893,(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2363,Z3763⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5560 u90 90),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1471,(R Z7119 u94 94),Z1471,Z1471⟩,Z2668,(R Z4216 u84 84)⟩,⟨⟨Z608,Z6068,Z608,Z608⟩,⟨Z1813,Z7683,Z1813,Z1813⟩,(R u126 Z3211 126),(R Z4712 u120 120)⟩,⟨⟨(R u15 Z761 15),Z6556,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u104 (R Z2078 u102 102) 104),Z3464,(R Z5010 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5054 u120 120) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z6692,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u106 Z2180 106),Z3577⟩,⟨⟨(R u65 Z227 65),(R Z5273 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1293 18),Z6974,(R u18 Z1293 18),(R u18 Z1293 18)⟩,(R u127 (R u79 Z2447 79) 127),Z3868⟩,⟨⟨Z459,(R (R Z5758 u102 102) u120 120),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7375,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u22 Z2769 22),(R (R Z4415 u90 90) u124 124)⟩,⟨⟨Z669,Z6248,Z669,Z669⟩,⟨(R u104 Z1857 104),(R (R Z7725 u94 94) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u127 Z3255 127),(R (R Z4817 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5109 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z974 18),(R Z6768 u94 94),(R u18 Z974 18),(R u18 Z974 18)⟩,(R Z2238 u108 108),Z3651⟩,⟨⟨(R Z294 u86 86),(R Z5303 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1392,Z6997,Z1392,Z1392⟩,(R u113 Z2536 113),Z4072⟩,⟨⟨(R u15 Z518 15),Z5824,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7480 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2926 49),Z4536⟩,⟨⟨Z719,Z6404,Z719,Z719⟩,⟨Z1929,Z7764,Z1929,Z1929⟩,Z3320,(R (R Z4923 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5187 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z6840,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,Z2319,Z3721⟩,⟨⟨(R u79 Z340 79),(R (R Z5540 u90 90) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1409,Z7055,Z1409,Z1409⟩,(R u113 Z2632 113),(R Z4154 u102 102)⟩,⟨⟨Z581,Z5996,Z581,Z581⟩,⟨Z1770,(R (R Z7638 u94 94) u108 108),Z1770,Z1770⟩,(R Z3095 u58 58),Z4634⟩,⟨⟨(R u79 Z746 79),(R Z6500 u94 94),(R u79 Z746 79),(R u79 Z746 79)⟩,(R Z2001 u40 40),Z3418,(R (R Z4970 u90 90) u102 102)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5233 u84 84) u90 90) u124 124),Z164,Z164⟩,⟨(R u88 Z1162 88),(R Z6921 u94 94),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2378,Z3794⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5573 u90 90),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1494 u94 94),(R Z7126 u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R (R (R Z2696 u84 84) u114 114) u120 120),(R Z4238 u84 84)⟩,⟨⟨(R Z615 u108 108),(R Z6084 u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1818,(R (R Z7692 u94 94) u108 108),Z1818,Z1818⟩,(R u126 (R u122 Z3220 122) 126),(R Z4734 u84 84)⟩,⟨⟨(R u15 Z765 15),Z6580,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2083,Z3493,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5062 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z6716,Z917,Z917⟩,Z2189,Z3614⟩,⟨⟨(R u65 Z238 65),(R (R Z5280 u84 84) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1305 18),(R Z6982 u94 94),(R u18 Z1305 18),(R u18 Z1305 18)⟩,(R Z2478 u40 40),Z3882⟩,⟨⟨(R Z483 u42 42),(R Z5777 u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7423 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z2811 63),(R Z4464 u124 124)⟩,⟨⟨Z692,Z6264,Z692,Z692⟩,⟨Z1873,Z7733,Z1873,Z1873⟩,(R u127 Z3263 127),(R Z4822 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5113 u90 90) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z986 18),(R Z6782 u94 94),(R u18 Z986 18),(R u18 Z986 18)⟩,Z2248,Z3680⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5308 u84 84) u124 124),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1396,Z7007,Z1396,Z1396⟩,(R u49 (R u18 Z2545 18) 49),(R Z4088 u102 102)⟩,⟨⟨(R u79 Z543 79),(R Z5857 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7573 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3024 63),(R Z4544 u120 120)⟩,⟨⟨(R Z723 u94 94),(R Z6432 u108 108),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1933,(R Z7788 u108 108),Z1933,Z1933⟩,Z3351,(R Z4927 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5214 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z6859,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,Z2342,Z3739⟩,⟨⟨(R u79 Z346 79),(R Z5547 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1414,Z7080,Z1414,Z1414⟩,(R u113 Z2636 113),(R Z4184 u124 124)⟩,⟨⟨Z590,Z6016,Z590,Z590⟩,⟨Z1789,Z7644,Z1789,Z1789⟩,(R u127 (R u126 Z3152 126) 127),Z4676⟩,⟨⟨(R u79 Z750 79),(R (R Z6516 u94 94) u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u104 Z2009 104),Z3439,(R Z4975 u90 90)⟩⟩,⟨⟨⟨Z182,(R Z5243 u84 84),Z182,Z182⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R Z6935 u94 94),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,(R u126 (R u106 Z2386 106) 126),Z3828⟩,⟨⟨(R u1 Z414 1),(R (R Z5579 u90 90) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1501,(R Z7163 u108 108),Z1501,Z1501⟩,(R u49 Z2706 49),(R (R Z4248 u84 84) u124 124)⟩,⟨⟨(R u15 Z621 15),Z6108,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1826,(R Z7697 u94 94),Z1826,Z1826⟩,(R u63 Z3234 63),Z4747⟩,⟨⟨(R u79 Z785 79),Z6596,(R u79 Z785 79),(R u79 Z785 79)⟩,(R Z2105 u42 42),Z3517,(R Z5025 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5067 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u17 17),(R Z6726 u108 108),(R Z941 u17 17),(R Z941 u17 17)⟩,Z2204,Z3619⟩,⟨⟨Z249,(R Z5286 u84 84),Z249,Z249⟩,⟨Z1366,(R (R Z6987 u94 94) u108 108),Z1366,Z1366⟩,(R u49 Z2514 49),(R Z4014 u102 102)⟩,⟨⟨(R u106 Z489 106),(R Z5803 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1629,Z7432,Z1629,Z1629⟩,(R u127 Z2847 127),Z4498⟩,⟨⟨Z696,Z6284,Z696,Z696⟩,⟨Z1896,(R Z7743 u108 108),Z1896,Z1896⟩,(R u63 Z3272 63),Z4906⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5160 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u17 17),(R Z6818 u94 94),(R Z1049 u17 17),(R Z1049 u17 17)⟩,Z2252,Z3686⟩,⟨⟨(R u15 Z308 15),Z5450,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1400,Z7014,Z1400,Z1400⟩,Z2594,Z4104⟩,⟨⟨(R u79 Z551 79),Z5874,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1733 u42 42),(R Z7586 u94 94),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u127 Z3062 127),(R Z4584 u124 124)⟩,⟨⟨(R u15 Z731 15),Z6460,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1943,Z7815,Z1943,Z1943⟩,Z3359,(R Z4932 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5224 u84 84) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z6881,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,Z2348,Z3759⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5554 u90 90) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z7113 u108 108),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,Z2664,(R Z4206 u84 84)⟩,⟨⟨Z599,Z6052,Z599,Z599⟩,⟨Z1800,(R Z7673 u108 108),Z1800,Z1800⟩,(R u127 Z3165 127),Z4696⟩,⟨⟨(R u79 Z757 79),Z6536,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u104 Z2063 104),Z3456,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5258 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1236,Z6940,Z1236,Z1236⟩,Z2401,Z3832⟩,⟨⟨(R u65 Z437 65),(R Z5606 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,Z7304,Z1506,Z1506⟩,(R u113 Z2733 113),(R Z4364 u124 124)⟩,⟨⟨(R u79 Z646 79),Z6132,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,(R Z7706 u94 94),Z1834,Z1834⟩,(R u63 Z3245 63),(R Z4754 u90 90)⟩,⟨⟨(R u79 Z789 79),(R Z6656 u108 108),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u106 Z2113 106),Z3542,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5049 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z794 79),(R Z6680 u108 108),(R u79 Z794 79),(R u79 Z794 79)⟩,(R u106 Z2171 106),Z3572⟩,⟨⟨(R u65 Z221 65),(R (R Z5268 u84 84) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1286 u90 90) u121 121),(R Z6960 u94 94),(R (R Z1286 u90 90) u121 121),(R (R Z1286 u90 90) u121 121)⟩,(R u127 (R u79 Z2437 79) 127),Z3863⟩,⟨⟨(R u65 Z450 65),(R Z5676 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1517 22),Z7341,(R u22 Z1517 22),(R u22 Z1517 22)⟩,(R u113 Z2745 113),(R (R Z4388 u90 90) u102 102)⟩,⟨⟨(R u79 Z658 79),Z6164,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1851 104),(R Z7721 u94 94),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u127 Z3251 127),(R (R Z4782 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5098,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z6738,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2215,Z3639⟩,⟨⟨Z269,(R Z5299 u84 84),Z269,Z269⟩,⟨Z1376,Z6993,Z1376,Z1376⟩,(R u113 Z2532 113),(R Z4054 u84 84)⟩,⟨⟨(R u106 Z503 106),(R (R Z5811 u102 102) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1655 u94 94),(R Z7442 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z2883 u24 24) u40 40),(R Z4518 u102 102)⟩,⟨⟨Z712,(R Z6332 u108 108),Z712,Z712⟩,⟨(R Z1920 u102 102),(R Z7760 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3300 127),(R Z4918 u120 120)⟩⟩,⟨⟨⟨Z88,Z5179,Z88,Z88⟩,⟨(R Z1072 u86 86),(R (R Z6834 u94 94) u108 108),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2300,Z3716⟩,⟨⟨(R u79 Z328 79),(R (R Z5519 u90 90) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1406,Z7031,Z1406,Z1406⟩,(R u113 Z2622 113),(R Z4134 u90 90)⟩,⟨⟨Z569,Z5980,Z569,Z569⟩,⟨(R u106 Z1753 106),(R Z7634 u94 94),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z3092 u58 58),(R (R Z4610 u102 102) u120 120)⟩,⟨⟨(R u79 Z743 79),Z6484,(R u79 Z743 79),(R u79 Z743 79)⟩,Z1977,Z3399,(R Z4966 u90 90)⟩⟩,⟨⟨⟨Z159,(R (R Z5230 u84 84) u90 90),Z159,Z159⟩,⟨(R u88 Z1158 88),(R Z6896 u108 108),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R (R Z2374 u42 42) u62 62),Z3764⟩,⟨⟨(R u88 Z391 88),(R Z5561 u90 90),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1490,(R Z7120 u94 94),Z1490,Z1490⟩,Z2670,(R (R Z4218 u84 84) u102 102)⟩,⟨⟨Z612,Z6072,Z612,Z612⟩,⟨Z1814,(R Z7688 u94 94),Z1814,Z1814⟩,(R u126 (R u122 Z3214 122) 126),(R Z4716 u124 124)⟩,⟨⟨(R u15 Z762 15),Z6560,(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R u104 (R Z2079 u102 102) 104) u120 120),Z3465,(R Z5012 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5059 u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 (R u18 Z875 18) 22),Z6704,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,(R u122 (R u106 Z2181 106) 122),Z3578⟩,⟨⟨(R u65 Z232 65),(R (R Z5275 u84 84) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1296 18),(R Z6977 u108 108),(R u18 Z1296 18),(R u18 Z1296 18)⟩,Z2454,Z3875⟩,⟨⟨Z471,(R (R Z5759 u102 102) u124 124),Z471,Z471⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7388 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R (R (R Z2802 u86 86) u102 102) u114 114) u120 120),Z4428⟩,⟨⟨Z671,(R Z6252 u94 94),Z671,Z671⟩,⟨(R u104 Z1863 104),(R Z7727 u94 94),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u127 Z3257 127),(R Z4818 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5110 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z6774 u108 108),Z980,Z980⟩,(R Z2240 u108 108),Z3661⟩,⟨⟨(R Z295 u102 102),(R (R Z5304 u84 84) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1393,Z6998,Z1393,Z1393⟩,(R u113 Z2539 113),Z4076⟩,⟨⟨(R u15 Z519 15),(R Z5825 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7481 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2929 49),Z4538⟩,⟨⟨(R Z720 u94 94),(R Z6408 u94 94),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1930,Z7766,Z1930,Z1930⟩,Z3323,(R Z4924 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5190 u120 120) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z6843 u108 108),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,Z2329,Z3724⟩,⟨⟨(R u79 Z341 79),(R (R Z5542 u90 90) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1410,(R Z7057 u94 94),Z1410,Z1410⟩,(R u113 Z2633 113),Z4168⟩,⟨⟨Z585,Z6000,Z585,Z585⟩,⟨Z1783,(R Z7639 u94 94),Z1783,Z1783⟩,Z3096,Z4636⟩,⟨⟨(R u79 Z747 79),(R Z6504 u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2002 u40 40),Z3420,(R Z4971 u90 90)⟩⟩,⟨⟨⟨Z165,(R Z5236 u84 84),Z165,Z165⟩,⟨Z1181,Z6929,Z1181,Z1181⟩,(R u126 (R u106 Z2380 106) 126),Z3799⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5574 u90 90) u120 120),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1495 u94 94),Z7129,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R (R Z2697 u84 84) u114 114) u124 124),(R Z4240 u84 84)⟩,⟨⟨(R Z616 u108 108),Z6088,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1820,(R Z7693 u94 94),Z1820,Z1820⟩,(R u126 (R Z3227 u94 94) 126),(R Z4737 u90 90)⟩,⟨⟨(R u15 Z766 15),(R Z6584 u108 108),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2095,Z3495,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5063 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R Z6720 u94 94),Z922,Z922⟩,Z2191,Z3616⟩,⟨⟨(R u65 Z239 65),(R (R Z5281 u84 84) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1311 u58 58),(R Z6983 u94 94),(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R Z2479 u40 40),Z3883⟩,⟨⟨(R Z484 u42 42),(R Z5784 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7424,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z2814 63),Z4470⟩,⟨⟨Z693,Z6272,Z693,Z693⟩,⟨Z1875,(R Z7736 u108 108),Z1875,Z1875⟩,(R u63 Z3269 63),(R (R Z4823 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5129 u102 102),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z990,Z6790,Z990,Z990⟩,Z2249,Z3682⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z5310 u84 84) u120 120) u124 124),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1397,Z7010,Z1397,Z1397⟩,(R u49 Z2547 49),Z4092⟩,⟨⟨(R u79 Z544 79),(R Z5858 u124 124),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7583 u94 94) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3025 63),(R Z4548 u124 124)⟩,⟨⟨(R u15 Z726 15),Z6440,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1934,Z7806,Z1934,Z1934⟩,Z3352,(R (R Z4928 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5218 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z6861,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,Z2344,Z3746⟩,⟨⟨Z353,(R (R Z5548 u90 90) u120 120),Z353,Z353⟩,⟨Z1426,(R Z7102 u108 108),Z1426,Z1426⟩,Z2647,(R Z4194 u84 84)⟩,⟨⟨Z591,Z6020,Z591,Z591⟩,⟨Z1796,(R Z7647 u108 108),Z1796,Z1796⟩,(R u127 (R u126 Z3153 126) 127),Z4680⟩,⟨⟨(R u79 Z751 79),(R Z6520 u94 94),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u104 Z2010 104),Z3452,(R (R Z4976 u90 90) u120 120)⟩⟩,⟨⟨⟨Z185,(R (R Z5244 u84 84) u120 120),Z185,Z185⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z6936,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,(R u106 Z2387 106),Z3829⟩,⟨⟨(R u1 Z415 1),(R (R Z5581 u90 90) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u22 Z1502 22),Z7168,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u113 Z2727 113),(R Z4314 u90 90)⟩,⟨⟨(R u15 Z622 15),Z6120,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1828,(R (R Z7700 u94 94) u108 108),Z1828,Z1828⟩,(R u63 Z3237 63),(R Z4748 u120 120)⟩,⟨⟨(R u79 Z786 79),(R Z6612 u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2107 u42 42),Z3531,(R (R Z5027 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5068 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,Z6728,Z960,Z960⟩,Z2210,Z3620⟩,⟨⟨(R u22 Z261 22),(R Z5288 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1369,(R Z6988 u94 94),Z1369,Z1369⟩,(R u49 Z2515 49),Z4028⟩,⟨⟨(R u106 Z492 106),(R (R Z5804 u102 102) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1630 u24 24),(R Z7434 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z2850 127),Z4500⟩,⟨⟨Z697,Z6288,Z697,Z697⟩,⟨Z1897,Z7744,Z1897,Z1897⟩,(R u63 Z3273 63),(R Z4912 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5162 u102 102) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1063,(R Z6824 u108 108),Z1063,Z1063⟩,Z2259,Z3688⟩,⟨⟨(R u15 Z309 15),(R Z5477 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1401,Z7025,Z1401,Z1401⟩,(R u49 Z2597 49),Z4106⟩,⟨⟨(R u79 Z555 79),Z5930,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1734 u42 42),(R Z7618 u108 108),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u127 Z3063 127),(R Z4590 u102 102)⟩,⟨⟨(R u15 Z732 15),Z6464,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1944,(R Z7843 u108 108),Z1944,Z1944⟩,Z3375,(R Z4933 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5225 u84 84) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z6889,Z1129,Z1129⟩,Z2350,Z3760⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5555 u90 90) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1445 u84 84) u124 124),Z7115,(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,Z2665,(R Z4210 u84 84)⟩,⟨⟨Z602,Z6056,Z602,Z602⟩,⟨Z1809,(R Z7678 u108 108),Z1809,Z1809⟩,(R u127 Z3166 127),(R Z4698 u120 120)⟩,⟨⟨Z758,Z6540,Z758,Z758⟩,(R u104 Z2065 104),Z3458,Z4998⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5262 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1239,(R Z6941 u108 108),Z1239,Z1239⟩,(R u63 (R u15 Z2411 15) 63),Z3854⟩,⟨⟨(R u65 Z440 65),(R Z5621 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1508 22),(R Z7321 u94 94),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2738 113),(R Z4370 u90 90)⟩,⟨⟨(R u79 Z647 79),Z6136,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1838,(R Z7708 u94 94),Z1838,Z1838⟩,(R u63 Z3247 63),(R (R Z4770 u84 84) u90 90)⟩,⟨⟨(R u79 Z790 79),Z6660,(R u79 Z790 79),(R u79 Z790 79)⟩,(R Z2135 u121 121),Z3553,Z5043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5051 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z6682 u108 108),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u122 (R u106 Z2172 106) 122),Z3574⟩,⟨⟨(R u65 Z225 65),(R Z5271 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1287 u121 121),(R Z6971 u94 94),(R Z1287 u121 121),(R Z1287 u121 121)⟩,(R u127 (R u79 Z2443 79) 127),Z3864⟩,⟨⟨(R u65 Z452 65),(R Z5702 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7350 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2753,(R Z4400 u90 90)⟩,⟨⟨(R u79 Z659 79),Z6236,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1854,(R (R Z7723 u94 94) u108 108),Z1854,Z1854⟩,(R u127 Z3253 127),(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5106 u90 90) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z972 18),Z6764,(R u18 Z972 18),(R u18 Z972 18)⟩,(R Z2236 u108 108),Z3641⟩,⟨⟨Z275,(R (R Z5300 u84 84) u120 120),Z275,Z275⟩,⟨Z1388,Z6995,Z1388,Z1388⟩,(R u113 Z2533 113),Z4064⟩,⟨⟨(R Z506 u90 90),(R (R Z5812 u102 102) u124 124),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1659,Z7451,Z1659,Z1659⟩,(R (R Z2884 u24 24) u40 40),(R Z4520 u102 102)⟩,⟨⟨Z715,Z6340,Z715,Z715⟩,⟨(R Z1922 u102 102),(R Z7761 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3317,(R Z4919 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5184 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R Z6836 u94 94),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2317,Z3718⟩,⟨⟨(R u79 Z331 79),(R Z5528 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1407,Z7032,Z1407,Z1407⟩,(R u113 Z2623 113),Z4142⟩,⟨⟨Z579,(R Z5988 u94 94),Z579,Z579⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z7635 u94 94),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R Z3093 u58 58),(R (R Z4616 u102 102) u124 124)⟩,⟨⟨(R u79 Z744 79),Z6488,(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z1998 u40 40),Z3412,(R Z4968 u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z5231 u84 84) u90 90),Z160,Z160⟩,⟨(R u88 Z1159 88),Z6899,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u106 Z2375 106),Z3765⟩,⟨⟨(R u104 Z392 104),(R Z5562 u90 90),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1492,(R (R Z7123 u94 94) u108 108),Z1492,Z1492⟩,Z2671,(R (R Z4220 u84 84) u102 102)⟩,⟨⟨(R Z613 u108 108),Z6080,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1815,(R Z7689 u94 94),Z1815,Z1815⟩,(R u126 (R u122 Z3215 122) 126),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R u15 Z763 15),Z6564,(R u15 Z763 15),(R u15 Z763 15)⟩,(R (R u104 (R Z2080 u102 102) 104) u120 120),Z3467,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5060 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 (R u18 Z882 18) 22),Z6713,(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,(R u122 (R u106 Z2182 106) 122),Z3589⟩,⟨⟨(R u65 Z233 65),(R (R Z5277 u84 84) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1299 18),Z6979,(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R Z2475 u40 40),Z3880⟩,⟨⟨(R Z481 u42 42),Z5774,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7395,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2806,Z4454⟩,⟨⟨Z689,Z6256,Z689,Z689⟩,⟨(R Z1868 u108 108),(R Z7728 u94 94),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u127 Z3258 127),(R Z4820 u90 90)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5111 u90 90),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z984 18),Z6776,(R u18 Z984 18),(R u18 Z984 18)⟩,Z2241,Z3670⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5305 u84 84) u124 124),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1394,Z6999,Z1394,Z1394⟩,(R (R (R u113 Z2540 113) u114 114) u121 121),Z4080⟩,⟨⟨(R u15 Z531 15),Z5853,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7484,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2932 49),Z4540⟩,⟨⟨(R Z721 u94 94),Z6412,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1931,Z7772,Z1931,Z1931⟩,Z3324,(R Z4925 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5208 u84 84) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1084 22),Z6846,(R u22 Z1084 22),(R u22 Z1084 22)⟩,Z2330,Z3733⟩,⟨⟨(R u79 Z343 79),(R Z5545 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1412,Z7070,Z1412,Z1412⟩,(R u113 Z2634 113),Z4176⟩,⟨⟨Z587,Z6008,Z587,Z587⟩,⟨Z1786,(R Z7640 u94 94),Z1786,Z1786⟩,(R Z3097 u58 58),(R Z4638 u120 120)⟩,⟨⟨(R u79 Z748 79),(R Z6512 u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u104 Z2004 104),Z3434,(R Z4973 u90 90)⟩⟩,⟨⟨⟨Z174,(R Z5237 u84 84),Z174,Z174⟩,⟨(R u88 Z1216 88),Z6930,(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u106 Z2381 106),Z3823⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5575 u90 90) u124 124),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1496 u94 94),Z7135,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R (R (R Z2699 u84 84) u114 114) u120 120) u124 124),(R (R Z4242 u84 84) u120 120)⟩,⟨⟨(R Z617 u108 108),Z6092,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1821,(R Z7694 u94 94),Z1821,Z1821⟩,(R u63 Z3232 63),Z4739⟩,⟨⟨(R u15 Z767 15),Z6588,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2102,Z3496,(R Z5019 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5064 u84 84) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z939 u17 17),Z6721,(R Z939 u17 17),(R Z939 u17 17)⟩,Z2193,Z3617⟩,⟨⟨Z244,(R (R (R Z5282 u84 84) u102 102) u120 120),Z244,Z244⟩,⟨Z1341,(R Z6984 u94 94),Z1341,Z1341⟩,(R Z2503 u108 108),Z3978⟩,⟨⟨(R Z485 u42 42),(R Z5790 u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1606,(R Z7429 u108 108),Z1606,Z1606⟩,(R u63 Z2815 63),Z4472⟩,⟨⟨Z694,(R Z6276 u108 108),Z694,Z694⟩,⟨Z1880,Z7739,Z1880,Z1880⟩,(R u63 Z3270 63),(R (R Z4824 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5139 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z6791,Z1023,Z1023⟩,Z2250,Z3683⟩,⟨⟨(R u15 Z302 15),(R Z5427 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1398,(R Z7011 u108 108),Z1398,Z1398⟩,(R u49 (R u18 Z2548 18) 49),Z4098⟩,⟨⟨(R u79 Z545 79),(R (R Z5860 u120 120) u124 124),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7584 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3037 63),Z4568⟩,⟨⟨(R u15 Z728 15),(R Z6452 u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1941,(R Z7810 u108 108),Z1941,Z1941⟩,Z3353,(R Z4929 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5222 u84 84) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z6874 u108 108),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,Z2345,Z3756⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5549 u90 90) u124 124),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1441 u84 84) u90 90),Z7104,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,Z2656,(R (R Z4198 u84 84) u90 90)⟩,⟨⟨Z593,Z6032,Z593,Z593⟩,⟨Z1797,Z7650,Z1797,Z1797⟩,(R u127 (R u126 Z3154 126) 127),(R Z4684 u120 120)⟩,⟨⟨(R u79 Z752 79),(R Z6524 u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2029,Z3454,(R (R Z4977 u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5245 u84 84) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),Z6937,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,(R u126 Z2390 126),Z3830⟩,⟨⟨(R u1 Z426 1),(R (R Z5582 u90 90) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,Z7170,Z1503,Z1503⟩,(R u113 Z2731 113),Z4328⟩,⟨⟨(R u15 Z634 15),Z6124,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1832,(R Z7702 u94 94),Z1832,Z1832⟩,(R u63 Z3238 63),(R Z4749 u124 124)⟩,⟨⟨(R u79 Z787 79),Z6620,(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2108 u42 42),Z3536,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5069 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z6729,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2211,Z3632⟩,⟨⟨Z262,(R (R Z5289 u84 84) u120 120),Z262,Z262⟩,⟨Z1370,(R Z6989 u94 94),Z1370,Z1370⟩,(R u49 Z2518 49),(R Z4038 u120 120)⟩,⟨⟨Z496,(R (R Z5805 u102 102) u124 124),Z496,Z496⟩,⟨(R Z1631 u24 24),(R (R Z7439 u94 94) u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z2852 127),(R Z4502 u120 120)⟩,⟨⟨Z702,(R Z6308 u94 94),Z702,Z702⟩,⟨Z1917,Z7746,Z1917,Z1917⟩,(R u63 Z3274 63),Z4915⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5163 u102 102) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1064,Z6826,Z1064,Z1064⟩,Z2260,Z3697⟩,⟨⟨(R u15 Z315 15),(R Z5510 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1403,(R Z7027 u108 108),Z1403,Z1403⟩,(R u49 Z2598 49),Z4108⟩,⟨⟨(R u79 Z556 79),(R Z5934 u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1735,(R Z7623 u108 108),Z1735,Z1735⟩,(R (R Z3068 u121 121) u124 124),(R Z4600 u102 102)⟩,⟨⟨(R u15 Z735 15),Z6472,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1947 u40 40),(R Z7844 u108 108),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3392,(R (R Z4934 u84 84) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5226 u84 84) u90 90) u102 102),Z139,Z139⟩,⟨(R Z1153 u24 24),(R Z6890 u94 94),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2352,Z3761⟩,⟨⟨(R u88 Z382 88),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),Z7116,(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,Z2666,(R Z4212 u84 84)⟩,⟨⟨Z603,(R Z6060 u94 94),Z603,Z603⟩,⟨Z1810,(R Z7679 u108 108),Z1810,Z1810⟩,(R u126 (R u122 Z3208 122) 126),(R Z4704 u124 124)⟩,⟨⟨(R u15 Z759 15),Z6548,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u104 Z2074 104),Z3460,(R Z4999 u120 120)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5264 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1259 u17 17),Z6942,(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R u63 (R u15 Z2417 15) 63),Z3858⟩,⟨⟨(R u65 Z446 65),(R Z5640 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1511 22),(R Z7332 u94 94),(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R u113 Z2739 113),(R Z4374 u90 90)⟩,⟨⟨(R u79 Z648 79),Z6148,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1845 104),(R Z7709 u94 94),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u127 Z3248 127),(R (R Z4775 u84 84) u102 102)⟩,⟨⟨(R u79 Z791 79),Z6664,(R u79 Z791 79),(R u79 Z791 79)⟩,(R u106 Z2167 106),Z3560,(R Z5045 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18853 ok18853)
