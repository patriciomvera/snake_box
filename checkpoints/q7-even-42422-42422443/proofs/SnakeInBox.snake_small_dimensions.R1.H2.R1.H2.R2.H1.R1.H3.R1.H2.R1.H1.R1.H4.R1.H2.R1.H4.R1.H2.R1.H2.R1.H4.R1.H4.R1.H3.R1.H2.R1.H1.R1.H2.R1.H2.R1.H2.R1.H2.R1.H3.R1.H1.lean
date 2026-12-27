import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s34505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 1099005860212703280) (lf 57349)) (node (lf 127005338443943) (lf 981901280086278228) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197967) (lf 8264979110216524578862) (lf 13893197967) (lf 13893197967)) (node (lf 16040714415) (lf 13154115652) (lf 16040714415) (lf 16040714415))) (node (node (lf 11342585993) (lf 3473761) (lf 134154512400466) (lf 11342585993)) (node (lf 1369129474381430800) (lf 9150404794865009737744) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1108007568553853078) (lf 9150666024534118629430) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 7231925392399170682888) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 927848735286345744) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 7600842268271616311320) (lf 16711622825) (lf 16711622825)) (node (lf 876647) (lf 1135026961187029068) (lf 876647) (lf 876647)) (node (lf 114852675792889672658288700) (lf 107756703318036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 878307492130979886) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 981886984623177786) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 12818186260) (lf 136905372803303) (lf 136905372803303)) (node (lf 3252619) (lf 1062970465587003428) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3522881) (lf 8707773031077955321912) (lf 1597587)) (node (lf 128105521160329) (lf 1135039060579942512) (lf 128105521160329) (lf 128105521160329)) (node (lf 63227757764691) (lf 1008901980485681198) (lf 63227757764691) (lf 63227757764691)) (node (lf 141303419347177) (lf 13557555274) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 1507506) (lf 9298023783451228373008) (lf 1507506) (lf 1507506)) (node (lf 9224371956933029675210) (lf 8855392020763685584954) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440393833) (lf 129751499767816) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1243039678253408260) (lf 89620398833688) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 94905178124557991190806554) (lf 864774696439644184) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925315) (lf 8855419056655101018196) (lf 1925315) (lf 1925315)) (node (lf 1153060609204256988) (lf 1044950569250865172) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 86441664369572614215221262) (lf 107214598144054) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430036103) (lf 119858042454092) (lf 14430036103) (lf 14430036103)) (node (lf 9150666052579048063144) (lf 108864469516324) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375377) (lf 115459861659686) (lf 3375377) (lf 3375377)))) (node (node (node (lf 107761535877253) (lf 3293515) (lf 15838576700) (lf 107761535877253)) (node (lf 15771984011) (lf 9297843639466133225488) (lf 15771984011) (lf 15771984011)) (node (lf 8929206032956583854226) (lf 9150548926545760272430) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 15570821224) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973575) (lf 3449251) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957927) (lf 8043744265628499492880) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861204) (lf 9298086860234290741312) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315284712) (lf 882782497342357516) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642887) (lf 102265857007674) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 9298086838244058185752) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 9298240000213807661152) (lf 15906709733) (lf 15906709733)) (node (lf 2023663) (lf 111055640854564) (lf 2023663) (lf 2023663))) (node (node (lf 4362346521) (lf 105558217089088) (lf 4362346521) (lf 4362346521)) (node (lf 43435877294091) (lf 1117009267095699540) (lf 43435877294091) (lf 43435877294091)) (node (lf 9224444023324234301610) (lf 11409285162) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440927) (lf 12348489776) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271623) (lf 3391829) (lf 111063962566726) (lf 13745036271623)) (node (lf 91277957943850287122169870) (lf 7084333429808762830864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470319301) (lf 8265006136212335362102) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549875) (lf 909801896485748744) (lf 16980549875) (lf 16980549875))) (node (node (lf 26939175837705) (lf 3441023) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279136281) (lf 819747501359153176) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 9298239982621621616704) (lf 1843423) (lf 1843423)) (node (lf 16846315739) (lf 8707745985290935238668) (lf 16846315739) (lf 16846315739))) (node (node (lf 101165338640520) (lf 131952670957680) (lf 101165338640520) (lf 101165338640520)) (node (lf 140750441922720) (lf 1116988376374771758) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257831) (lf 12818907144) (lf 15638257831) (lf 15638257831)) (node (lf 17249050873) (lf 13153894436) (lf 17249050873) (lf 17249050873))) (node (node (lf 352291) (lf 116559171977292) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 1135043456814514296) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416036) (lf 1062954527366152242) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162411) (lf 909835981346619440) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3178809) (lf 115460666966066) (lf 155655)) (node (lf 100617059360903) (lf 1135024766928781398) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 864786791067549742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946225) (lf 1044942872669577284) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1812045835) (lf 3162467) (lf 134155183489116) (lf 1812045835)) (node (lf 11289920815357227327522) (lf 7822257235954015617040) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626206978131) (lf 7600923351756606799930) (lf 67626206978131) (lf 67626206978131)) (node (lf 7986667575) (lf 882780298319200264) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 1080953530431176720) (lf 5570453523) (lf 5570453523)) (node (lf 136901614182553) (lf 8855220865286147522584) (lf 136901614182553) (lf 136901614182553)) (node (lf 942115) (lf 1135039055815114828) (lf 942115) (lf 942115)) (node (lf 139105067245805) (lf 120952453464084) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120957017735308) (lf 963877534318641198) (lf 120957017735308) (lf 120957017735308)) (node (lf 1026937276495052932) (lf 105564391178304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835915945) (lf 115461539381268) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 765703199339659302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 127555697705016) (lf 1409359877)) (node (lf 1044936279962468488) (lf 6420151563962208682000) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020455122562727954) (lf 7822347324439237607470) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 14094426194) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 1999032) (lf 981863889644388368) (lf 1999032) (lf 1999032)) (node (lf 9224371956382669815962) (lf 9150593969139103825978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950943288) (lf 945832893064839180) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691192343) (lf 963877532842246168) (lf 3691192343) (lf 3691192343)) (node (lf 855786745484361882) (lf 8043645190834743672856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8929278100447367282850) (lf 9150666041026793046100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007735) (lf 16375513108) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 1080963977066709046) (lf 1564833) (lf 1564833)) (node (lf 15637995717) (lf 138549740404812) (lf 15637995717) (lf 15637995717)) (node (lf 7449960491) (lf 778276) (lf 7449960491) (lf 7449960491)) (node (lf 3490065) (lf 93462515286058) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 8560199085085080240196) (lf 4765048839)) (node (lf 1933482) (lf 864783497096069136) (lf 1933482) (lf 1933482)) (node (lf 64327672045651) (lf 9298140893534214635566) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 15839256684) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 9298122862643030704144) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 9150539929242110165056) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315186360) (lf 1062926485121531916) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13745439023113) (lf 107215269986368) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 9150666008041444212760) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 860264503768612872) (lf 15906676933) (lf 15906676933)) (node (lf 9445859000902036996286) (lf 129749620228132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6510092321) (lf 954870336271843392) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 1080981569588297814) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792478797) (lf 107764957872176) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178789) (lf 107756703416368) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432583) (lf 3473751) (lf 129755660517446) (lf 84122371432583)) (node (lf 131403384971431) (lf 8043564121643404345360) (lf 131403384971431) (lf 131403384971431)) (node (lf 134155184283858) (lf 954863182198439990) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980582645) (lf 1098953083653881864) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035244958226898321416) (lf 107215269134371) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953526455) (lf 927833892416241688) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 981897974504865868) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 8117477196528920117260) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644179) (lf 138549740404771) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 100066833039414) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 990866691188293640) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 1098986069003108388) (lf 17249018097) (lf 17249018097))) (node (node (lf 1466531) (lf 123158389325900) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 7600878309163263246382) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 12819300408) (lf 7584211023) (lf 7584211023)) (node (lf 3359023) (lf 990902974870536240) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 12348522552) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1080987066810892384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16175079631) (lf 8043645202929371578414) (lf 16175079631) (lf 16175079631)) (node (lf 13577380161132323242088) (lf 945864786217418822) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885902347) (lf 3342691) (lf 2885902347) (lf 2885902347)) (node (lf 12282388627) (lf 9150422809263519252496) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 9298023806540972556346) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130743) (lf 107761266884616) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 1134996725959720976) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487963) (lf 7600878297068635340824) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990885) (lf 9150539936938691559502) (lf 1990885) (lf 1990885)) (node (lf 141304224719069) (lf 12348489748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14765260940) (lf 1080959579020197934) (lf 14765260940) (lf 14765260940)) (node (lf 12027664488512300269574) (lf 981890283158061120) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 127556167467028) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211529) (lf 882796790993518630) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 13153894460) (lf 2483134469)) (node (lf 10994736881380318601250) (lf 684626313297985552) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361361107) (lf 9298086850338686091310) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332435) (lf 1044950575089516626) (lf 8255332435) (lf 8255332435))) (node (node (lf 1207006482449645572) (lf 3539313) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 65424767508503) (lf 1134986279256686608) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057755) (lf 954868679756578880) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710125199416) (lf 76969840771084) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838921751) (lf 1080971123154092056) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 9298023787849274884120) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 9298167937122211463254) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 91263491948580) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 878307492936286266) (lf 1564827) (lf 1564827)) (node (lf 1908933) (lf 1008919577503727694) (lf 1908933) (lf 1908933)) (node (lf 16846266603) (lf 129755190755364) (lf 16846266603) (lf 16846266603)) (node (lf 3277077) (lf 101166478721066) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 127556503011396) (lf 13355786375)) (node (lf 1933452) (lf 963862688898400272) (lf 1933452) (lf 1933452)) (node (lf 64327135158293) (lf 9150666020136072118318) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 16375513183) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 3416479) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 9298140877041540218896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 9298122889031309770816) (lf 15101305045) (lf 15101305045)) (node (lf 8389615723) (lf 8707691942095406694412) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330320810210796666888) (lf 13087604812) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 96716463925156082222497824) (lf 837765199477293102) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7986815079) (lf 74773166325768) (lf 7986815079) (lf 7986815079)) (node (lf 8658067553) (lf 101159096746020) (lf 8658067553) (lf 8658067553))) (node (node (lf 1843361) (lf 1008913531800387648) (lf 1843361) (lf 1843361)) (node (lf 1053962173398212802) (lf 1080983768611553370) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314408036) (lf 778288) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309861) (lf 891820483057057840) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342520455) (lf 3440987) (lf 120959835799626) (lf 11342520455)) (node (lf 1071961176664260774) (lf 9297942718657935556624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 1135007169977614390) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 9127100424) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731956877) (lf 107213659176976) (lf 9731956877) (lf 9731956877)) (node (lf 106115288719513) (lf 1008898685709058072) (lf 106115288719513) (lf 106115288719513)) (node (lf 12987084341976450695200) (lf 981901273039798348) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084797) (lf 120955675049996) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269907) (lf 819750793317302307) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 1080963977402253366) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 1098983321566609416) (lf 66528037642343) (lf 66528037642343)) (node (lf 17248952513) (lf 990902974870536228) (lf 17248952513) (lf 17248952513))) (node (node (lf 1315106069256880132) (lf 138549404860492) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249124504285601103884) (lf 8855256906177794457646) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194347) (lf 1564732) (lf 16175194347) (lf 16175194347)) (node (lf 3522863) (lf 1044950569250865200) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 8707746009480191049784) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974417) (lf 9298023799943902789678) (lf 1974417) (lf 1974417)) (node (lf 13577380161132188991536) (lf 990900782491205702) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 16308920467) (lf 7896071233846752313360) (lf 16308920467) (lf 16308920467)) (node (lf 121510733439179) (lf 1080966172667117626) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 115457848393736) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243006692703223812) (lf 837759151089598488) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 67623924949035) (lf 9297978751853001097240) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 9150593980134220103758) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975724) (lf 1044942872669356052) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 221207) (lf 1135002774548742190) (lf 221207) (lf 221207)) (node (lf 14430101703) (lf 1135012670488936512) (lf 14430101703) (lf 14430101703)) (node (lf 16712081641) (lf 12818186276) (lf 16712081641) (lf 16712081641)) (node (lf 3178765) (lf 11140562982) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 990902974870536252) (lf 4630814725)) (node (lf 11745452171) (lf 8043465042451602014224) (lf 11745452171) (lf 11745452171)) (node (lf 133605092909203) (lf 9150539919346505515054) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 14765514844) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187981) (lf 3252619) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855654) (lf 9298086833846011674640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555767885) (lf 1080969471202000960) (lf 53332555767885) (lf 53332555767885)) (node (lf 141303956283625) (lf 9395535884) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429659287) (lf 107214062026798) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 1080947480969445400) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 9150666044325327929434) (lf 7315693605) (lf 7315693605)) (node (lf 2105535) (lf 97859890708516) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 1116994973108994106) (lf 1564815) (lf 1564815)) (node (lf 127556637982856) (lf 963886879764824148) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943787) (lf 105014769352746) (lf 16040943787) (lf 16040943787)) (node (lf 3424537) (lf 882803388063301680) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 8707854102468317904964) (lf 13355901063)) (node (lf 61026184060967) (lf 1116985076229275664) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 864791189114060854) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 1099008064269221996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 9150666003643397701648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 8855446067257749012544) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 7748515293456293724172) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349897) (lf 117659019165763) (lf 101715631349897) (lf 101715631349897)) (node (lf 96718788228421268019740704) (lf 954858789789138990) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6912794663) (lf 891817738707189768) (lf 6912794663) (lf 6912794663)) (node (lf 8658034753) (lf 491556) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329809) (lf 1116999922857476160) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688581) (lf 1117015864165466208) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980484331) (lf 945860937054306354) (lf 16980484331) (lf 16980484331)) (node (lf 3227943) (lf 990899676335603760) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268778629) (lf 3318163) (lf 8707854105766852788298) (lf 10268778629)) (node (lf 35737416622097) (lf 7822239221555506102288) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211661586583) (lf 9150539923744552026166) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513108) (lf 909801896485978120) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 720655664502898824) (lf 878301992559493136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953526441) (lf 6715398552731947221016) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564941984) (lf 1135023662652096588) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727329235005) (lf 3221520404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 837765192699297838) (lf 12550627475) (lf 12550627475)) (node (lf 55531042086981) (lf 102265856294970) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621357445551800420) (lf 9396019212) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3187075) (lf 14764703780) (lf 3187075) (lf 3187075))) (node (node (lf 10847144907794593103878) (lf 1008919577168183374) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339945998) (lf 837765193303277614) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943823) (lf 909834883244310596) (lf 16040943823) (lf 16040943823)) (node (lf 3227955) (lf 15838576688) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 7748515314347014651954) (lf 90117)) (node (lf 100616656707719) (lf 1080980471888609364) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040714439) (lf 8855274920576303972398) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 14966882372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11342651529) (lf 3490145) (lf 9003056058540317540434) (lf 11342651529)) (node (lf 1369155863667154990) (lf 9297978747454954586128) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9076798001593970114710) (lf 9298239977124063477814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 8117369107938839773192) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570207763) (lf 963877532305375248) (lf 5570207763) (lf 5570207763)) (node (lf 16711622809) (lf 7822203197156533583896) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 1117015860944044108) (lf 942183) (lf 942183)) (node (lf 114852675792889672121417788) (lf 111055640854548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832328845) (lf 95668450983982) (lf 14832328845) (lf 14832328845)) (node (lf 97926681115943859833552900) (lf 1008908582387449914) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145191) (lf 105015306240020) (lf 16175145191) (lf 16175145191)) (node (lf 3285391) (lf 1062977062656868388) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 115461069619256) (lf 7158066364012550996100)) (node (lf 101166412513416) (lf 1135043456478969976) (lf 101166412513416) (lf 101166412513416)) (node (lf 63227757748243) (lf 1080959575597350958) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175177961) (lf 13556768842) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 16376070322) (lf 927820693310636048) (lf 16376070322) (lf 16376070322)) (node (lf 8191345281055680184474) (lf 8043744288718243676218) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440295481) (lf 8560280116893024223240) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237015) (lf 83567984533528) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 7600923333064909127704) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 9298140914424935563348) (lf 1925283) (lf 1925283)) (node (lf 1056891) (lf 14764703764) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 927848737836482614) (lf 1319067) (lf 1319067)) (node (lf 15503777927) (lf 123156577386572) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 111063492804644) (lf 1925227) (lf 1925227)) (node (lf 3408145) (lf 127554489745446) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3375437) (lf 108864805060676) (lf 1105927)) (node (lf 8633913991695749628042) (lf 783718703803252752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 8265123225404600696878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 15570108511) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 3473785) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 8265105194513416765456) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890978005) (lf 8043735284817523802176) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445854497302812360888) (lf 909804095509233676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429905047) (lf 105564391079971) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 8855392002071987912728) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 9298276029010826690656) (lf 16443580645) (lf 16443580645)) (node (lf 2023615) (lf 393252) (lf 2023615) (lf 2023615))) (node (node (lf 6509830169) (lf 107215269232704) (lf 6509830169) (lf 6509830169)) (node (lf 50032947060747) (lf 1135023665605214292) (lf 50032947060747) (lf 50032947060747)) (node (lf 1941613) (lf 105015306240048) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 990893079265738800) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 115462009143366) (lf 13745036271621)) (node (lf 91277957943850287122137102) (lf 783705505100316688) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 8855301946572114755638) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662549) (lf 945830694041583624) (lf 16443662549) (lf 16443662549))) (node (node (lf 26940249612297) (lf 3473791) (lf 26940249612297) (lf 26940249612297)) (node (lf 66524816023577) (lf 837761899868667928) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 9298276011418640646208) (lf 1827035) (lf 1827035)) (node (lf 16846315707) (lf 9002893890470824935436) (lf 16846315707) (lf 16846315707))) (node (node (lf 828750302635278472) (lf 131954482937968) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1153027620231119008) (lf 1135002774884286510) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 9127583752) (lf 16040911047) (lf 16040911047)) (node (lf 17249050865) (lf 990899676335603748) (lf 17249050865) (lf 17249050865))) (node (node (lf 417827) (lf 116561319460940) (lf 417827) (lf 417827)) (node (lf 59928551710733) (lf 6863008546213539004462) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 882810542673657912) (lf 1957999) (lf 1957999)) (node (lf 3244331) (lf 945864778902454320) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 127555295051826) (lf 155659)) (node (lf 127005875364007) (lf 1080983770423492698) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843407) (lf 7600923345159537033262) (lf 1843407) (lf 1843407)) (node (lf 62129856913457) (lf 1062957277017636932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2885787659) (lf 3195235) (lf 129757942218856) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 7896044212248988041232) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626206978123) (lf 8043645209526441345082) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130803) (lf 9127297032) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 12013723795) (lf 12013723795)) (node (lf 9150449853405433495704) (lf 9150368770466037219352) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 106994141370981130044981282) (lf 1135043453861691468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245789) (lf 127550328537108) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14765260954) (lf 981880387217866798) (lf 14765260954) (lf 14765260954)) (node (lf 1630279) (lf 927847087629516864) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 1564692) (lf 15638257833) (lf 15638257833)) (node (lf 3482023) (lf 801731996492890150) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 129754720993336) (lf 2483101701)) (node (lf 127555698237576) (lf 6715299469142098378768) (lf 127555698237576) (lf 127555698237576)) (node (lf 120410953392339) (lf 8043708253324154880046) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 14093639762) (lf 1990771) (lf 1990771))) (node (node (lf 42332338626571) (lf 3457393) (lf 42332338626571) (lf 42332338626571)) (node (lf 1499191) (lf 1008885487811264528) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 9298167921729048674362) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515448) (lf 1098955282677137420) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 981891931351760920) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078634) (lf 8265006119719660945432) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 9298239993616737894484) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 1062970465587003412) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 1080971125167358006) (lf 1826977) (lf 1826977)) (node (lf 1908935) (lf 954876381975183438) (lf 1908935) (lf 1908935)) (node (lf 8255266859) (lf 1826852) (lf 8255266859) (lf 8255266859)) (node (lf 3522833) (lf 882798990016774186) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 115461874925636) (lf 9597689991)) (node (lf 15839084684) (lf 92368641032208) (lf 15839084684) (lf 15839084684)) (node (lf 51132995624981) (lf 8855446057362144362542) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867123) (lf 15838576735) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 8265123208911926280208) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 9298113881832055013440) (lf 14832853205) (lf 14832853205)) (node (lf 1153058410180968632) (lf 7231952416195958210572) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 31337759301641) (lf 11274911779) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 9298239960631389061144) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 105012487421960) (lf 16443547845) (lf 16443547845)) (node (lf 2105473) (lf 134148203610148) (lf 2105473) (lf 2105473))) (node (node (lf 1319065) (lf 963877535526600768) (lf 1319065) (lf 1319065)) (node (lf 99740291233317385788735498) (lf 1117010366607327318) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 111063492804656) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195173) (lf 108856349261872) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9731907719) (lf 3490135) (lf 115462277578826) (lf 9731907719)) (node (lf 131403384971407) (lf 8264925050528321617936) (lf 131403384971407) (lf 131403384971407)) (node (lf 134154714497220) (lf 1008906378532192310) (lf 134154714497220) (lf 134154714497220)) (node (lf 136905641205973) (lf 74770012209160) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10035244966473436872716) (lf 734170311808974864) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639145) (lf 954855490180513816) (lf 12416639145) (lf 12416639145)) (node (lf 1585337444088922204) (lf 1008919572671742028) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9298289549712696230074) (lf 8707773006888699510796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107127827) (lf 138549740724348) (lf 6107127827) (lf 6107127827)) (node (lf 614467) (lf 954863187835650102) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1044940126038065160) (lf 15503777959) (lf 15503777959)) (node (lf 17249018081) (lf 13288128548) (lf 17249018081) (lf 17249018081))) (node (node (lf 160531180961796) (lf 131954482479180) (lf 160531180961796) (lf 160531180961796)) (node (lf 59929625468941) (lf 7822239238048180518958) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 12348809272) (lf 7584210991) (lf 7584210991)) (node (lf 3440943) (lf 1062960569982206000) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 7453367412465659838520) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1080987068958376032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16174932113) (lf 8265006131814288850990) (lf 16174932113) (lf 16174932113)) (node (lf 13577312605488510992432) (lf 13289119814) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033385995) (lf 3178857) (lf 5033385995) (lf 5033385995)) (node (lf 16308953267) (lf 9297996761853464100880) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 954865381221695546) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 9002893888271801679880) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 1135014318145765392) (lf 14161436819) (lf 14161436819)) (node (lf 33539064422427) (lf 7822239225953552613400) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876163) (lf 9298113889528636407886) (lf 1876163) (lf 1876163)) (node (lf 141304224653533) (lf 1062950674377408532) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270363) (lf 1080971124630487086) (lf 270363) (lf 270363)) (node (lf 12027736546106338197510) (lf 1008911880922333248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 129755190755348) (lf 16712016101) (lf 16712016101)) (node (lf 3227913) (lf 11140464678) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 990899676335603772) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 7600743184681767469072) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410819158163) (lf 8043735274921919152174) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 1044950569250971730) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940491) (lf 3277173) (lf 9731940491) (lf 9731940491)) (node (lf 30239992635415) (lf 7896134284241535614992) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294605) (lf 963875879145537600) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905775554793) (lf 882782497342259212) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893331) (lf 1134996726496591896) (lf 10268893331) (lf 10268893331)) (node (lf 173727132655674) (lf 927825091357147160) (lf 173727132655674) (lf 173727132655674)) (node (lf 7047258149) (lf 9150666042126304673878) (lf 7047258149) (lf 7047258149)) (node (lf 2105591) (lf 11140382756) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 102265520750650) (lf 1826971) (lf 1826971)) (node (lf 1613961) (lf 1080977171541786702) (lf 1613961) (lf 1613961)) (node (lf 15906726091) (lf 134153237332004) (lf 15906726091) (lf 15906726091)) (node (lf 3293461) (lf 107763548586026) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 129755526299716) (lf 11208351879)) (node (lf 1433647) (lf 981877087407915024) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 9298239972726016966702) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 16376389748) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 3441021) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 8855446040869469945872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 8265123235300205346880) (lf 16980386013) (lf 16980386013)) (node (lf 8389615707) (lf 882782497342455820) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428900450345598996) (lf 113262785265742) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 96718788228421268288241712) (lf 864786797241565230) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274567) (lf 860280996443275272) (lf 7047274567) (lf 7047274567)) (node (lf 8658067521) (lf 12348489764) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805780625) (lf 1080969474624847936) (lf 10805780625) (lf 10805780625)) (node (lf 981897982089117834) (lf 1117012565630582874) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429734148749317144652) (lf 120959097602096) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326245) (lf 909834881834975280) (lf 3326245) (lf 3326245)))) (node (node (node (lf 84122371432581) (lf 3473755) (lf 127556905664586) (lf 84122371432581)) (node (lf 1071961176664260750) (lf 6863008529720864587792) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12617996332616565440534) (lf 9150512902146787754038) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549861) (lf 828737101985349640) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956873) (lf 783715955024183312) (lf 9731956873) (lf 9731956873)) (node (lf 101717107875993) (lf 1080956279747117080) (lf 101717107875993) (lf 101717107875993)) (node (lf 1585337444088922144) (lf 1008922871206674508) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70926889558077) (lf 127552744914956) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1269899) (lf 819750794189783086) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 1116992774421282870) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 105012755988492) (lf 66528037642341) (lf 66528037642341)) (node (lf 17248821441) (lf 1044946171204288548) (lf 17248821441) (lf 17248821441))) (node (node (lf 1315106069256880132) (lf 138546787221571) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 9150404811357684154414) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 778300) (lf 16175194343) (lf 16175194343)) (node (lf 3211569) (lf 1098993765584617520) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 108863999754296) (lf 1597575)) (node (lf 101716168335497) (lf 1135030264486920288) (lf 101716168335497) (lf 101716168335497)) (node (lf 131956429406352) (lf 954858784151928878) (lf 131956429406352) (lf 131956429406352)) (node (lf 132507192107241) (lf 1044943972181205062) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 133602945163411) (lf 8265006115321614434320) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139091) (lf 1116994970222952506) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 9002956938666584981512) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243039678253408274) (lf 864780748853870616) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 94905178124558541550665770) (lf 7084387477402337886232) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892547) (lf 9298167932724164952142) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975708) (lf 13288128532) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 221199) (lf 837769597188259894) (lf 221199) (lf 221199)) (node (lf 15503843527) (lf 113260972589132) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803241) (lf 105015306240036) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 14093533244) (lf 9463472261)) (node (lf 15772016811) (lf 8264825971336519286800) (lf 15772016811) (lf 15772016811)) (node (lf 8929206034056162730178) (lf 9298113871936450363438) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 14764728412) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155205) (lf 3375481) (lf 1155205) (lf 1155205)) (node (lf 93696104730989123407855638) (lf 8265096187314162008080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057749) (lf 1116998268757835840) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283577) (lf 990868890009763852) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 100066832859171) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 1116976278525280280) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 9298239996915272777818) (lf 7852564549) (lf 7852564549)) (node (lf 2056439) (lf 101158828245028) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 1116999922454822970) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 981901278274338900) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 93464864096298) (lf 16846250187) (lf 16846250187)) (node (lf 3490073) (lf 11945787440) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3195219) (lf 8707908145663846449220) (lf 13356032135)) (node (lf 25841409253391) (lf 1134999474738790416) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262509879316) (lf 7600923349557583544374) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641320661) (lf 7231754255613330292744) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 9298239956233342550032) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 9150593972437638709312) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 107761535320076) (lf 16980599019) (lf 16980599019))) (node (node (lf 828750302635278472) (lf 117660831776854) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115624272032) (lf 963865989043896366) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040927463) (lf 891787499385962504) (lf 16040927463) (lf 16040927463)) (node (lf 8657969249) (lf 120952453562404) (lf 8657969249) (lf 8657969249))) (node (node (lf 15101075617) (lf 1135012670153392192) (lf 15101075617) (lf 15101075617)) (node (lf 59928551710789) (lf 1135030262674980960) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177957) (lf 12819251250) (lf 16175177957) (lf 16175177957)) (node (lf 3260711) (lf 1044942872669356080) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11342520453) (lf 3375457) (lf 120960372670546) (lf 11342520453)) (node (lf 62126769446959) (lf 7896026197850478526480) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951430) (lf 8855401025763917086774) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 9127198728) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 864780748316999696) (lf 1204243) (lf 1204243)) (node (lf 12953526425) (lf 6862972505321892069400) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 1008923970718318668) (lf 843877) (lf 843877)) (node (lf 68726792364093) (lf 107756703219732) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 864786790262095907) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565911115702338) (lf 927843789094633530) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1621361843598311524) (lf 14966423564) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195139) (lf 15570108452) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912192639614982) (lf 1080977173353726030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339913230) (lf 7600896323561772761134) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 945863680263340100) (lf 16040943791) (lf 16040943791)) (node (lf 3277107) (lf 16375513136) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 107764085456946) (lf 155653)) (node (lf 127005875314855) (lf 1135023667417153620) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165199) (lf 9150422825756193669166) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 990899676537126980) (lf 1974385) (lf 1974385))) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 127558113624156) (lf 6198790635083801870468)) (node (lf 1369155862660497424) (lf 7084387473004291375120) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1794139) (lf 9298276005921082507318) (lf 1794139) (lf 1794139)) (node (lf 7986896951) (lf 8707664918298619166728) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422773267) (lf 1008895936393117712) (lf 3422773267) (lf 3422773267)) (node (lf 106115288604825) (lf 8043564126041450856472) (lf 106115288604825) (lf 106115288604825)) (node (lf 942187) (lf 1135030259721961548) (lf 942187) (lf 942187)) (node (lf 114852565098911132447113276) (lf 115454224236564) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832377997) (lf 107214061273134) (lf 14832377997) (lf 14832377997)) (node (lf 15369674949) (lf 1080966176425508922) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404841) (lf 108864469516308) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293443) (lf 1099005860212703268) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3178821) (lf 8707809059874974351416) (lf 1089541)) (node (lf 127555698237606) (lf 1135043458626453624) (lf 127555698237606) (lf 127555698237606)) (node (lf 102157552558725185994768402) (lf 1116988373153185838) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952557) (lf 14966931530) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 16376070322) (lf 954842291477512208) (lf 16376070322) (lf 16376070322)) (node (lf 9224371956933029675162) (lf 8265123232001670463546) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528306077753) (lf 76969035333644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910035) (lf 107212584878104) (lf 1677910035) (lf 1677910035)) (node (lf 138001260109995) (lf 7822284261949826400280) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 8855446078252865290324) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 15570108436) (lf 1056887) (lf 1056887))) (node (node (lf 1319063) (lf 963877534855512118) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 131952670539852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 115461539381284) (lf 7315742795) (lf 7315742795)) (node (lf 3440913) (lf 129753513033766) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 9002902928456405270596) (lf 2617319431)) (node (lf 15906201741) (lf 819747500822282256) (lf 15906201741) (lf 15906201741)) (node (lf 1744981) (lf 8855419035764380090414) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 15571083368) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 3506553) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 8855401004873196158992) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 8265096213702441074752) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284664) (lf 9395634188) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7896026202252887867526) (lf 105564391891008) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564859) (lf 9150539907251877609496) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 9298276037806919712880) (lf 15638241477) (lf 15638241477)) (node (lf 1958111) (lf 120952453464100) (lf 1958111) (lf 1958111))) (node (node (lf 4362346513) (lf 927847087293972544) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385855918146) (lf 981902377785966678) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930667) (lf 97862910623792) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 1044936275599491120) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188959098322862084) (lf 3408215) (lf 120959567364166) (lf 1188959098322862084)) (node (lf 91277957943849737030778894) (lf 7822203192758487072784) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269653364932) (lf 9298023804341949300790) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028069) (lf 9126969352) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82208726765350394861289480) (lf 3506559) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1405189058732695606) (lf 864783497632940056) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827031) (lf 954876376337989708) (lf 1827031) (lf 1827031)) (node (lf 16846250203) (lf 108861046964236) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165808427144) (lf 136350717468792) (lf 101165808427144) (lf 101165808427144)) (node (lf 1597507) (lf 837769597523804214) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 14966390792) (lf 16040911015) (lf 16040911015)) (node (lf 17249050849) (lf 1044942872669356068) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368227) (lf 117660831105100) (lf 1368227) (lf 1368227)) (node (lf 59929625468997) (lf 7084369475098456277038) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 882806688410271800) (lf 7584211051) (lf 7584211051)) (node (lf 3260715) (lf 13288128560) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 129754318340146) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 1117012567442522202) (lf 127005338427527) (lf 127005338427527)) (node (lf 1974479) (lf 7822284274044454305838) (lf 1974479) (lf 1974479)) (node (lf 62129722695729) (lf 1062957271447494724) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5033271307) (lf 3228003) (lf 134155988795496) (lf 5033271307)) (node (lf 11289920815357025861650) (lf 8264979093723850162192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398212635) (lf 8265006138411358617658) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130791) (lf 7453367386077380771848) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1116982327450206224) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 9297942723055982067736) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 8265096221399022469198) (lf 1892581) (lf 1892581)) (node (lf 139105067180253) (lf 129749620228116) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120957017735308) (lf 1008901984982138926) (lf 120957017735308) (lf 120957017735308)) (node (lf 56630687883271) (lf 954868685393788992) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803301) (lf 778260) (lf 136905372803301) (lf 136905372803301)) (node (lf 3383707) (lf 828753594659766310) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 134152767569976) (lf 4630585349)) (node (lf 1400875) (lf 6862873421732043227152) (lf 1400875) (lf 1400875)) (node (lf 133605092925651) (lf 8265069182209072152622) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 14966997074) (lf 7852679251) (lf 7852679251))) (node (node (lf 42332338626565) (lf 3482023) (lf 42332338626565) (lf 42332338626565)) (node (lf 31339772698647) (lf 1080943082922934288) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555817045) (lf 9298239979323086733370) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872496543863466164280) (lf 76969035464716) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691175955) (lf 1008895936929988632) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998078618) (lf 8855301930079440338968) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 8855446079352376918102) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 1099005860212703252) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 1135007172595253302) (lf 1269911) (lf 1269911)) (node (lf 1630345) (lf 963883581229940814) (lf 1630345) (lf 1630345)) (node (lf 7181262891) (lf 120959097602084) (lf 7181262891) (lf 7181262891)) (node (lf 3178773) (lf 891806189405732906) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3539277) (lf 8560235113882099269700) (lf 10134560903)) (node (lf 15839084684) (lf 927833891879370768) (lf 15839084684) (lf 15839084684)) (node (lf 64327135158341) (lf 9150593962542034059310) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159701) (lf 15839518828) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745239183) (lf 3375485) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418983) (lf 8855419019271705673744) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 8855401031261475225664) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 7453313345080875483148) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 11275624524) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222010417) (lf 9298275989428408090648) (lf 35738222010417) (lf 35738222010417)) (node (lf 1099008067021611204) (lf 74773166194696) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067577) (lf 909824986230177828) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319057) (lf 981891934036115520) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 1135024765116842070) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722662989) (lf 115461539381296) (lf 62129722662989) (lf 62129722662989)) (node (lf 3227941) (lf 491568) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92919001325703) (lf 3359067) (lf 8560235117180634153034) (lf 92919001325703)) (node (lf 131403384938639) (lf 8855220860888101011472) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 1080963973643862070) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114405) (lf 74770817515528) (lf 16712114405) (lf 16712114405))) (node (node (lf 10035244966473436872712) (lf 878285499884830736) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416639129) (lf 963862689435271192) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457348640) (lf 1135020364117164108) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2072701) (lf 115458116829196) (lf 2072701) (lf 2072701))) (node (node (lf 6107127819) (lf 138549740404803) (lf 6107127819) (lf 6107127819)) (node (lf 680003) (lf 963870387090407478) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 1044909887320743944) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018049) (lf 945866977925742628) (lf 17249018049) (lf 17249018049))) (node (node (lf 160535408844834) (lf 136352529055820) (lf 160535408844834) (lf 160535408844834)) (node (lf 12249124504285601153092) (lf 8043600166933097791534) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449960527) (lf 1062954527768805432) (lf 7449960527) (lf 7449960527)) (node (lf 3457327) (lf 14093533232) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 107764488110136) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1117015863829921888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1974497) (lf 8855301942174068244526) (lf 1974497) (lf 1974497)) (node (lf 13577380161132323242032) (lf 13288333382) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5033517067) (lf 3211625) (lf 5033517067) (lf 5033517067)) (node (lf 12550824083) (lf 864770298393133072) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 981886979388571706) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 8117459179931387346952) (lf 16577880247) (lf 16577880247))) (node (node (lf 945853788618670227) (lf 107213659242520) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 67624059232299) (lf 8264961083723387158552) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876131) (lf 8265105228598277226574) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 491540) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270359) (lf 1116988376039227438) (lf 270359) (lf 270359)) (node (lf 12027736550504384708614) (lf 1080969474960392256) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 129749620613140) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293449) (lf 101166210285606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 1044942872669356092) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 7822104113566684741648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361377491) (lf 8265096203806836424750) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 1062964973599031378) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155211) (lf 3309941) (lf 1155211) (lf 1155211)) (node (lf 65424633258023) (lf 8265069165716397735952) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 981890277923455040) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775554745) (lf 909804095509135372) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10268893319) (lf 1135014318682636312) (lf 10268893319) (lf 10268893319)) (node (lf 173731159187514) (lf 954846689524023320) (lf 173731159187514) (lf 173731159187514)) (node (lf 7852630117) (lf 9150593986731289870426) (lf 7852630117) (lf 7852630117)) (node (lf 2105583) (lf 93461709930532) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 1008908582051905594) (lf 1237135) (lf 1237135)) (node (lf 15637979273) (lf 1117005968560816206) (lf 15637979273) (lf 15637979273)) (node (lf 15906726059) (lf 12819152934) (lf 15906726059) (lf 15906726059)) (node (lf 3326229) (lf 127554758180906) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 134153572876356) (lf 13355835527)) (node (lf 26941189349415) (lf 1008898685172187152) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995510293) (lf 9298276001523035996206) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 1062970471157170268) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706439) (lf 3473789) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 9150593946049359642640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 8855419045659984740416) (lf 16980353237) (lf 16980353237)) (node (lf 8389615675) (lf 9395732492) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345598984) (lf 117659019165731) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 96718788228421268288241696) (lf 95668786528302) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 860285394489851912) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 990893079265738788) (lf 8658034801) (lf 8658034801))) (node (node (lf 12953329817) (lf 1080971125838446656) (lf 12953329817) (lf 12953329817)) (node (lf 1053955576127045770) (lf 1135026964140097626) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788191944845590604) (lf 882810542271004722) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162407) (lf 945863679390810160) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9731907717) (lf 3490139) (lf 129755928952906) (lf 9731907717)) (node (lf 1071961176664227982) (lf 7084369458605781860368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 7896161326730020814902) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549845) (lf 74770817613832) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731940489) (lf 878297594512916496) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297257) (lf 1116985076766146584) (lf 136901614297257) (lf 136901614297257)) (node (lf 17248821469) (lf 1080980466318344268) (lf 17248821469) (lf 17248821469)) (node (lf 68727329366109) (lf 129751768203276) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1532059) (lf 837765192095219747) (lf 1532059) (lf 1532059)) (node (lf 1728707) (lf 1135007172930797622) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 105012756086796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 9482761497348356702400) (lf 1062960569982205988) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1368103) (lf 138551552344140) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 9297978763947629002798) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 891820491177246788) (lf 16175194319) (lf 16175194319)) (node (lf 3244337) (lf 14764703792) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 111063023042616) (lf 1204363)) (node (lf 128105521160359) (lf 1117024659922944112) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 963865983540887598) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 1062958376529264710) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624254603) (lf 3195245) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 8855301925681393827856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 8043708259921224646714) (lf 138003542139083) (lf 138003542139083)) (node (lf 9150697582724241866934) (lf 120955406614536) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981044251920580612) (lf 878307490654584856) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 837753098675372056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 9298276019115222040654) (lf 1892515) (lf 1892515)) (node (lf 1153060609606910172) (lf 13556596756) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 516123) (lf 864791194952532022) (lf 516123) (lf 516123)) (node (lf 13893165191) (lf 116559507521612) (lf 13893165191) (lf 13893165191)) (node (lf 16175145129) (lf 107764957872164) (lf 16175145129) (lf 16175145129)) (node (lf 3293453) (lf 107763280150566) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 14764703804) (lf 13221568645)) (node (lf 12550758539) (lf 8855121781696298680336) (lf 12550758539) (lf 12550758539)) (node (lf 8043744303020015894674) (lf 8265105211006091182126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 14967079004) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 8855391997673941401616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057741) (lf 1135012667535753280) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641238713) (lf 1044912086343516172) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 100066832965686) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 1134990677303197720) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 9298276025712291807322) (lf 7852564517) (lf 7852564517)) (node (lf 2056431) (lf 4026925092) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 105558217064483) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 1008922876038611028) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 882810541734133802) (lf 16846250155) (lf 16846250155)) (node (lf 3522841) (lf 101159096746032) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 9003056050843736145988) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 6715398548333900709904) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785989) (lf 7822284278442500816950) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114419) (lf 74769206771720) (lf 16712114419) (lf 16712114419))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558553) (lf 9298275985030361579536) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 9298167925027583557696) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 8117450174931155845132) (lf 16980599003) (lf 16980599003))) (node (node (lf 87971199107208) (lf 123156577935456) (lf 87971199107208) (lf 87971199107208)) (node (lf 140750441922744) (lf 1008901985317683246) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577798375) (lf 945860934235734024) (lf 16577798375) (lf 16577798375)) (node (lf 8657969217) (lf 127550328635428) (lf 8657969217) (lf 8657969217))) (node (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 1117024660258488432) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 14966734898) (lf 16980517101) (lf 16980517101)) (node (lf 3309863) (lf 1062957271447273520) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92919001391241) (lf 3408225) (lf 127557442535506) (lf 92919001391241)) (node (lf 62125695688721) (lf 8264961079325340647440) (lf 62125695688721) (lf 62125695688721)) (node (lf 999917328870719638) (lf 9150593966940080570422) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147507) (lf 990866690986606600) (lf 8121147507) (lf 8121147507))) (node (node (lf 1543675923) (lf 878307490117713936) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 7084333434206809341976) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 1135024762163740748) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419804) (lf 294932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 864786796906020910) (lf 12550627467) (lf 12550627467)) (node (lf 11953868503918561476612) (lf 954865386858905658) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621361844068098150) (lf 12818087956) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3219847) (lf 15838576676) (lf 3219847) (lf 3219847))) (node (node (lf 100617059377319) (lf 1117005970372755534) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893198023) (lf 7822257252446690033710) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 13153894463) (lf 16040911055) (lf 16040911055)) (node (lf 3359031) (lf 1062970465587003440) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 111062620389426) (lf 90119)) (node (lf 127004935774343) (lf 1080981571400237142) (lf 127004935774343) (lf 127004935774343)) (node (lf 16040714383) (lf 9297996778346138517550) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946281) (lf 1044942878508122180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 3539297) (lf 129757136912476) (lf 1138699)) (node (lf 1466419) (lf 837748700628860944) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 864793388137316410) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798679) (lf 101164197019656) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 1008913528579162128) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184553) (lf 8264925054926368129048) (lf 136902151184553) (lf 136902151184553)) (node (lf 876611) (lf 1117024657037197388) (lf 876611) (lf 876611)) (node (lf 114852675792886373586534460) (lf 393236) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10738679948) (lf 927848737299611694) (lf 10738679948) (lf 10738679948)) (node (lf 14295801989) (lf 1116994973444538426) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 111063492804628) (lf 16712016103) (lf 16712016103)) (node (lf 3318163) (lf 1099008059235991588) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3195205) (lf 120958627840056) (lf 872488965)) (node (lf 127554691580040) (lf 756688309945827344) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438002440724053245970) (lf 1135002771931103278) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952553) (lf 1062960575552520266) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624500363) (lf 3408241) (lf 13624500363) (lf 13624500363)) (node (lf 1999026) (lf 963849490866470928) (lf 1999026) (lf 1999026)) (node (lf 9224371956933029609626) (lf 9150566947541339553850) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515496) (lf 882782497342128140) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910023) (lf 963859940656201752) (lf 1677910023) (lf 1677910023)) (node (lf 138001260109979) (lf 7896071238244798824472) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 9298167936022699835476) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 15838576660) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 1008906383028650038) (lf 1319055) (lf 1319055)) (node (lf 1630405) (lf 136350717116492) (lf 1630405) (lf 1630405)) (node (lf 7315742763) (lf 1564708) (lf 7315742763) (lf 7315742763)) (node (lf 3457297) (lf 801734195516145706) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 111063828348996) (lf 4764803079)) (node (lf 1392780) (lf 837761899331797008) (lf 1392780) (lf 1392780)) (node (lf 51132995625029) (lf 9150566940944269787182) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 15838576703) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 3539321) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 9150548910053085855760) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 8855392024062220468288) (lf 15101305051) (lf 15101305051)) (node (lf 1121531563521933496) (lf 990868890009862156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1253401) (lf 105564391104576) (lf 1253401) (lf 1253401)) (node (lf 1564855) (lf 9150593950447406153752) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 1564767) (lf 16443613413) (lf 16443613413)) (node (lf 1958079) (lf 127550328537124) (lf 1958079) (lf 1958079))) (node (node (lf 6509830161) (lf 927848738507571264) (lf 6509830161) (lf 6509830161)) (node (lf 99739700883462732043010058) (lf 1008923975550238806) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722712141) (lf 105015708942384) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522847) (lf 1098979471933243440) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188963496369373188) (lf 3424599) (lf 127556637229126) (lf 1188963496369373188)) (node (lf 96218744414351) (lf 7895990169053459496976) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960574963908) (lf 927841584031563830) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104933028053) (lf 990866690986377224) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1405189058262908952) (lf 92369177903128) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827023) (lf 963883575726948428) (lf 1827023) (lf 1827023)) (node (lf 16846250171) (lf 111060070252556) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 136352529449080) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 864791195288076342) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 990896930509520904) (lf 16577781959) (lf 16577781959)) (node (lf 17249050817) (lf 1062957271447273508) (lf 17249050817) (lf 17249050817))) (node (node (lf 1400995) (lf 119859854393420) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 819750794793762862) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 12348547128) (lf 7584211047) (lf 7584211047)) (node (lf 3309867) (lf 13556596784) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 882806686598266936) (lf 1106053)) (node (lf 127005875298439) (lf 1135026965952036954) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695889) (lf 7896071250339426730030) (lf 1695889) (lf 1695889)) (node (lf 70926084186161) (lf 1098986074036666436) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5033287691) (lf 3309923) (lf 134156257230956) (lf 5033287691)) (node (lf 12550856883) (lf 8855274904083629555728) (lf 12550856883) (lf 12550856883)) (node (lf 67626072694859) (lf 8855301948771138011194) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130775) (lf 7748515291257270468616) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1116999919636250640) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 819738700165857304) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 8855392031758801862734) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 134148203610132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14765211788) (lf 1008913530592428078) (lf 14765211788) (lf 14765211788)) (node (lf 12027736550504854511682) (lf 963875884648546368) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145189) (lf 1826836) (lf 16175145189) (lf 16175145189)) (node (lf 3178761) (lf 91263492030502) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 8707854095871248138296) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 7084234350616960499728) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 118211795902611) (lf 9150512897748741242926) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 990907379560972370) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206973497100812292) (lf 3506545) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 65424767508519) (lf 1116971880478769168) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555817037) (lf 927847081589702720) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872528070710259417144) (lf 801717702841630732) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838659603) (lf 1080953530968047640) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998013082) (lf 9150449835259330035736) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852597349) (lf 9150593984532266614870) (lf 7852597349) (lf 7852597349)) (node (lf 115457138689183988937637950) (lf 91262686642212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 864793393975787578) (lf 1269903) (lf 1269903)) (node (lf 15637995657) (lf 981897979739455566) (lf 15637995657) (lf 15637995657)) (node (lf 16040960235) (lf 127556167467044) (lf 16040960235) (lf 16040960235)) (node (lf 3195157) (lf 11408900138) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 120959433146436) (lf 11208302727)) (node (lf 15839084684) (lf 954855489643642896) (lf 15839084684) (lf 15839084684)) (node (lf 46734814781461) (lf 9298167915131978907694) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 16376127604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222795) (lf 3391869) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 9150566924451595370512) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103322218709) (lf 9150548936441364922432) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615731) (lf 101164465455116) (lf 8389615731) (lf 8389615731))) (node (node (lf 31337759285257) (lf 11274911811) (lf 31337759285257) (lf 31337759285257)) (node (lf 70922862567473) (lf 819750800967778350) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892455) (lf 105012487553032) (lf 1892455) (lf 1892455)) (node (lf 8658067569) (lf 11945787428) (lf 8658067569) (lf 8658067569))) (node (node (lf 1581217) (lf 1008911880586788928) (lf 1581217) (lf 1581217)) (node (lf 120410416439435) (lf 1008926174573494362) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 1564720) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260709) (lf 127550328635440) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10268778631) (lf 3391835) (lf 8707809069770579001418) (lf 10268778631)) (node (lf 855780147877691534) (lf 9150368766067990708240) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134155184283844) (lf 1116992771199696950) (lf 134155184283844) (lf 134155184283844)) (node (lf 16712114389) (lf 882780298319003656) (lf 16712114389) (lf 16712114389))) (node (node (lf 10035244966473436856328) (lf 92369916657680) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16711622839) (lf 981877087944785944) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 963886874261880908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084845) (lf 9002956940865608237068) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 138551552704636) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 1008906383364194358) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1062954524547579912) (lf 1908841) (lf 1908841)) (node (lf 17248952545) (lf 13556596772) (lf 17248952545) (lf 17248952545))) (node (node (lf 1315106069256880132) (lf 138546787221539) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249124504285601153036) (lf 8264961095818015064110) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449731119) (lf 107758515421244) (lf 7449731119) (lf 7449731119)) (node (lf 3506479) (lf 990907372917112880) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 8117450199120411656248) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1117015865977405536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1843345) (lf 9150449847353957941294) (lf 1843345) (lf 1843345)) (node (lf 13577380161132323209264) (lf 14966898758) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9597722763) (lf 3228009) (lf 9597722763) (lf 9597722763)) (node (lf 16308986035) (lf 7822284257551779889168) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825607806998102042) (lf 1008908577555447866) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781975) (lf 111059801817096) (lf 16577781975) (lf 16577781975))) (node (node (lf 46730922074131) (lf 783715955561054232) (lf 46730922074131) (lf 46730922074131)) (node (lf 32439015923739) (lf 8855256894083166552088) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 8265123242996786741326) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131228) (lf 13153894420) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270351) (lf 1116999921649516590) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 1116998271979421760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241449) (lf 105014769303588) (lf 15638241449) (lf 15638241449)) (node (lf 3326217) (lf 882796790993616934) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 13556596796) (lf 4630683653)) (node (lf 12550791339) (lf 7895891089861657165840) (lf 12550791339) (lf 12550791339)) (node (lf 120410953375891) (lf 8855392014166615818286) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 1062964968028889170) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940485) (lf 3342709) (lf 9731940485) (lf 9731940485)) (node (lf 93694038668630720082395158) (lf 9150512881256066826256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605901) (lf 1008911876090331200) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775456441) (lf 945832893064970252) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282175639) (lf 95668787241006) (lf 12282175639) (lf 12282175639)) (node (lf 173731159212093) (lf 1008889885857775640) (lf 173731159212093) (lf 173731159212093)) (node (lf 7315693637) (lf 9298167939321234718810) (lf 7315693637) (lf 7315693637)) (node (lf 2105567) (lf 11408850980) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 1080971125435793466) (lf 1564823) (lf 1564823)) (node (lf 1908873) (lf 1135020367070330958) (lf 1908873) (lf 1908873)) (node (lf 16040943819) (lf 14966636582) (lf 16040943819) (lf 16040943819)) (node (lf 3375385) (lf 129753781469226) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 8560280149878373056580) (lf 11208417415)) (node (lf 61026184060971) (lf 1080956279210246160) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327672045589) (lf 837769591349788726) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 1062970465587028060) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892968591) (lf 3506557) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 9298167898639304491024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520916) (lf 9298140903429819285568) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8255135803) (lf 7453367388276404027404) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462601) (lf 117659019796566) (lf 101715094462601) (lf 101715094462601)) (node (lf 96718788228421268288176160) (lf 927837192024866862) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449927751) (lf 882810539452432392) (lf 7449927751) (lf 7449927751)) (node (lf 8658034785) (lf 107756703416356) (lf 8658034785) (lf 8658034785))) (node (node (lf 15100813465) (lf 1116998271643877440) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173196812426) (lf 1080987067146436704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177963) (lf 891817741525762098) (lf 16175177963) (lf 16175177963)) (node (lf 3211559) (lf 13153894448) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325701) (lf 3342685) (lf 134153975529546) (lf 92919001325701)) (node (lf 8781505959233624260750) (lf 819734302119346192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248573974) (lf 8855392018564662329398) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547861) (lf 882780298319101960) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805715081) (lf 819744752043212816) (lf 10805715081) (lf 10805715081)) (node (lf 136901614297241) (lf 1134999475275661336) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304993) (lf 1117009263874179148) (lf 15101304993) (lf 15101304993)) (node (lf 68727329366077) (lf 8707854071681992327180) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1794203) (lf 837765199141748782) (lf 1794203) (lf 1794203)) (node (lf 1613893) (lf 864793394311331898) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 12818939916) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162371) (lf 14093533220) (lf 3162371) (lf 3162371))) (node (node (lf 30239724199943) (lf 954876383787122766) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322848423038629232654) (lf 7084387489496965791790) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194287) (lf 909834889686761540) (lf 16175194287) (lf 16175194287)) (node (lf 3162419) (lf 15570108464) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 8117477220718175928376) (lf 1597579)) (node (lf 128104447402121) (lf 1117024662070427760) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 981880382318805038) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 1098987173548294214) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 16443187379) (lf 9150449830861283524624) (lf 16443187379) (lf 16443187379)) (node (lf 121510733373595) (lf 8265096210403906191418) (lf 121510733373595) (lf 121510733373595)) (node (lf 2039929) (lf 127552476479496) (lf 2039929) (lf 2039929))) (node (node (lf 1243039678052057092) (lf 83567984271384) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 94905178124558541550600218) (lf 8043618169236979400728) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 8265123246295321624660) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703836) (lf 14093533204) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 188431) (lf 878307492667850806) (lf 188431) (lf 188431)) (node (lf 15503909063) (lf 117659019165772) (lf 15503909063) (lf 15503909063)) (node (lf 16712016041) (lf 107758515421220) (lf 16712016041) (lf 16712016041)) (node (lf 3326221) (lf 108862791794726) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 15570108476) (lf 13221601413)) (node (lf 15772115115) (lf 9150269686876188377104) (lf 15772115115) (lf 15772115115)) (node (lf 8929188018558074372242) (lf 8855401021365870575662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 15570108479) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973579) (lf 3424633) (lf 1140973579) (lf 1140973579)) (node (lf 93696104730988573316399126) (lf 9298113855443775946768) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718556749) (lf 9150512907644345892928) (lf 68725718556749) (lf 68725718556749)) (node (lf 141303956185273) (lf 91268860657676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159239) (lf 107214598897718) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 9150512885654113337368) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 9150666047623862812768) (lf 6778560549) (lf 6778560549)) (node (lf 2056383) (lf 107756703318052) (lf 2056383) (lf 2056383))) (node (node (lf 2214797329) (lf 105564055633984) (lf 2214797329) (lf 2214797329)) (node (lf 58829174317131) (lf 1080980470076670036) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772246187) (lf 12819185706) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 882806686598234160) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3342675) (lf 9003074065242245660740) (lf 1122313)) (node (lf 91276186993368266130636814) (lf 6862972500923845558288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134705007206611) (lf 8043645207327418089526) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 882780298318872584) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175854089) (lf 3408255) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524816023607) (lf 783718704340123672) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 9150666030031676768320) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 8560172032700990390284) (lf 16980598971) (lf 16980598971))) (node (node (lf 101165808427158) (lf 123158389915744) (lf 101165808427158) (lf 101165808427158)) (node (lf 1153027620231119008) (lf 1080959579355742254) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 945830694914506760) (lf 15638257863) (lf 15638257863)) (node (lf 8657838145) (lf 909834881834975268) (lf 8657838145) (lf 8657838145))) (node (node (lf 319523) (lf 113262784528460) (lf 319523) (lf 319523)) (node (lf 59929625469003) (lf 1135039058768003184) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980484325) (lf 1044940128856637490) (lf 16980484325) (lf 16980484325)) (node (lf 3326247) (lf 1098986069003108400) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268844169) (lf 3440993) (lf 129756465823826) (lf 10268844169)) (node (lf 62126769446929) (lf 8855256889685120040976) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553951382) (lf 9298167919530025418806) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 1062924286098276360) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 107212048007184) (lf 1812111379) (lf 1812111379)) (node (lf 12416524441) (lf 783709903146827800) (lf 12416524441) (lf 12416524441)) (node (lf 942181) (lf 1008926169741606988) (lf 942181) (lf 942181)) (node (lf 114852675792889672658419772) (lf 101158828245012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 864786790463569966) (lf 14698111115) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 963872586113663034) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361844068098148) (lf 105014769303572) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3227907) (lf 16375513124) (lf 3227907) (lf 3227907))) (node (node (lf 96218610196615) (lf 963886881576763476) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040714443) (lf 7896044228741662457902) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 13154902084) (lf 16040911023) (lf 16040911023)) (node (lf 3408183) (lf 1062977062656868400) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p34505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42d6081803508a243f4879811c8f6721e43d9488d905e1ed640a87b48fc715ac85a47a78a82158436d468586861dcc0ed835e861b1d9c38e412d838e1d6c26c85eb0682030c186887b1102237445687bf0fd2236c3d388ab22c6098c07580ed0c2a185c1168555008a022c01385a70a5a08d43f387e310f222e43c2888d0fb2003428581fb025a1a140d0872f02ce1b3419751678ee645960ed8360a2c717ac1a0827d018609828b0c76706c1457e3a9835489e313643ad84f0a2bb07641b0515b86fe173c2bc51598a6a455e01581eea2ab1f843e451538d6e1afc3a45151812a08ca3fbc8c90fed417e8a8853d0a72417a8a8cf670a6a3da20b2c5290cb217820b0c161034a05928a7c11308850aee19f82baa29b1bd44135129867644a28a5c02d06fd45261b8805501ae0e928a3c09d07a545160bb817307a5450e2728141004605c40dd5141902e44fe46e87e8a27b436442746db8db61b64294421583ca085289dc09d07a942d60f290b486c70d0c1b151398a861af42d051378dba133438e5135813a0f5a899c4cd0e3d44be40f8883910a220a894c1c906b10bc609b81d505e2058a88fc6d702de0c7288cc3450dce445e2f88748a22b138426884f8a227138c1a286e90e91441e333871aa20b03340c8c1d901f1063e0c781a30321404622c8101023d227e2ac804907291e460e981628f0f028c28e851b0a2e090c0bc80228f0707bc3c0c0650ef31f2c37ac8cb0f2107c629581f1205215147a9901503ba00e40f990110fa21e1c41687cf0f0622cc0f890290a8a40541b38f530072150c816852b0dea44141c146f583e240a42a1902d0a8a40542a0902b0a56144c28783db22320f9480e9027220a0f5c88e84990c5a408a0f8d11f1d0e3d4c3bc86f5203a14ac0f88549205616940f787cd0f02227c88991070ba1444e0f885492056444c81686f7202107c688f8e871ea607743bc852b03e2447c743901522261de437a901d06d640b429587d10f0e20b4894510f83ba1f240f848318ade0ee2365c6df0e911b1e36587330d8d1de60158f528deb1bd4289850f0ef20da480d83fd07a91de637a911f1d0e14ac289850f1ea60f540f787c90ef220c488a510da2421f32882c4591e211bd688f8e87222640b4295801d013a3b3c01386f5202a0d9c88691050702445c8879026a21b447c743809d1d9e009c295882d0f0e1f4489746f5a23e3a1c04e8ecf004e029c7d881e1003a444c816852b0a923d4c81585a703de1f243e687790f02222444f86f5204e4434811836d0c5a142c2a983a720354436289851108ba443237ac6f507d61752898d0d5104944be0f78f52a22f0f9c1ec9116a21f144c2888445089a443a88fd11f225b0ecc80a41ed83ba07b2884c1dd221144ae2d285d2a23f447c3e88787105a3d4c01c8367222640b429591299e2211641c051279d9e0f7480e511fa23e3d4a892c5a70ba5448e0e5815e8f6320ac3c187b1023d20a641491219172227a88ec6f70ca9444e2a3902b223a444c7a9854b202a447e01c852b03dd44767a9854b202a00e41b38547205614ac88c837f1ea6152c80a80390a56446e41687870fa207ba88cc3db07d2445e80e809d1d9d444e8898f10a22b0fcc1fe901b0aa6011c1c951138fa21e1c4168f530a96405401c83670a56444c80e83db06fd444e2a590150a26143c88a911307ad44567a9854b202a00e41b3852b0701444e2278455204e126481151118d36050c16a510fa046443624c8440907b20f44648824a2173a1c0708fc0a21300c40f951078c1a3f02882c3671e22440e29d803708b20e0a880c5250a220e2287fc4510206047a87ec53d03e543ee34d814308fd43e61b6862d020610a287bc8cf11a21e8a87ac11f21e71f3c878c8a30f611ace35986b90e9143be095867f02aa1abc876c7bb110a2312875c5f704e943a619f81290d020af435790e78ffa237445d50e186e64382872c561043a0b1c02b8216a1c716941ef85d4a1c316fc05383d4a1bf14a430186370e91434628085788fbf15ec3ead0d10fa909ce1a482728e43139c30084088e3f1c7c39887208f131e243ef50dd8fba20e643c8838a1b71cbc30b88db21b3237445250d7919220f286ac7791061434e41890d19192224a424c8ad1091433e1ef8f6e8fc323243f050cd87be3f6242ec78310b922562a983928efb1df444a47fb8f061fea419c77d1065432e3a786168faf232c3eb426f869209ba420c787108143263aa86aaa18f23243ea48098faa232440447f98ff2431645c87e2a18703bc860c881217f22b43d34141827a050401150bd827e04ec01150bb826a04cc011436186860d8285cc6dd02ee129285bc0c304f203b285ac05b042d1e360e7836086af0cec1ab478b8bd61d6c26d80c3038e13c443d88810f1a1e2c43687a71156125407583e30c2942ce39c8735047209ca858c1a5035a0632857c1cb215b04dc0b150ab82e605dc1eb50a9a15240841f49012a1530f8c1ee9018a14f079400d851b043142960d381af031907be0ee81eea1471ce439881750659428684e89d511fa09f44c0509da13a264c13c890aa137426c4e1509f84f609fc52f509d84f609fc47a509b930a09ec4f547378e721cdc84cc05300ae06ea84bc27b04fe29ba84ac03f0711424e8498ef507ce421a849c3e907ca3bc2848c1c906a9) (ReplayFast.packedGroup 6 0x1e9a46ec33b22bd23460ee90b4919f0d9c8b548cb86ce452a464c5ad22a122561b48894918300d487e48b98a7a07ba456c037202122163b0910690f314cc0f741eb83ba07aa1acc33b06b109861a0826084630784118423583c208d2119c1e104650f2e1b583ca90eb071485b438f86d20e3a1cac36907290af619f82bc83f7077c0fd41f983be07e2131c34104c5097e1a0825e857f0cfc15f42b9867e0ae215bc33f056d0c6e19e831a84cb0d04132422f83c208ba146c1e305190a260f1828890470cec848435586760d521a9c33b06a50d4619d835086ff0d9c1bf437b86ce0dea1c1c3670705109e1b6842687230da41c8439386d20e4a1cbc369072d10961b68424892b136c24a43f989be0fe2248c4db09211f0641187c09043208c41048079046201a3f8c8230fe11ef641187bc8f57208c3d541a1910a0682425c885109521564428854902b221443a47a9910a1ea23ddc8850f751f4e40a87d28f3f20543cf4797902a1e5a006c87900191e7643c879c915722b44554853915a214a3f6c8ad0fd9219e460886691672344467486f91a221ba430c8d110c121164688844901f2344407488b91ba222a3c2c8dd0f0921b646e886c90c72374431484f91ba213a406c8dd10191ff646e87fc9147228c45948139146204a405c8a3101520fe45c883e8feb22e43fa479b91721e6a3f9c8cb0fe5222646488888eef23243bb485991922162397c8e30e5d237e473872e91b7237c397489191ca1cba447c8e10e5d222e46d872e8a17222c28548899112142a3e3c8910a151f16447850a83431f140d047c38f8606823e0c7c703411efe3e081a08f0b1efc0d0400d8f0a00323bfc77f00191dee3bd800c8eef1ddc00641f383ba14d40f94321867a0c8218ec33d06390c7e19e831e892f136c24b449389b6124a23ac4dd08e911ce26e847288ef137423b43f789be0fda1fdc4df07f50f1e1b583c687930dac1e443c586d60f12214c36d085147fe26c84ee89d7136427544ed89b213b28ecc36f23b1473e0e491cea3830d148e0435f86860d7a8d0c4e12341464e0f29192a12b0dbc84a51a783ce469a8c2c345230947f60e384f0a3f71d7c894516d8b5a45b28a2c3732289451e1b99146a29f19148a7513586e644d2881c367220547e629c9108a22b074488a511f867a447a89dc3732275227e1b4889ea20300fc88050eb869243aa85cc4cd217109c61a4827084ef0d2413b440989ce10228fbc3732129128627184a087130dbc1c443d386e60f4a1e8c37307a10b4e1a382d285af0d1c16b42d9868e0b6221dc37508750cae1a2832a86530d14194421783ca085a109c1e5042508660f2821888870dd4221443d86ea10f2108c1e50421120e272848289031394240447f89ca11fa168c34705a10b561a382d4a167033c859478d868a1e3214ec1e90539090e0f38242874b0dc41d243d586e60f521ebc37307ad11061ba844088f7139423d447d89ca11f21aec34306b90d6e1a1835a89f3138427c44a989c612a2252c4e30949128e27184a2894f138c25350ab86e642aa8eac37123a946461ba9190a3eb073c8b050fb89ca43ea888c347222143960f290e4a3e7054c8f8c87f0f7323043dc51ef806e0e02446c11f111a0e02435c88510d520064608800a3db014c0dd51eb8bee18a28f4c2370651479e0ba8186916b0e0441688b4a3cb073c1b051e383aa0d828f0c18723bf05dc26b51dd8f6622d28edc05323a608528ecc5490711475e027805b077109b63a4826d0375475602d856b0749474e06980cf00450e061b38380a3a3146c00d8214a39f13643af84eea39b4734228844d1e2d473678f84592095472e36e84cd0e3510fe1ba843ea39304e48d551c788b2114482651c5839246a28e1c16f0dae107c24951c18dbe0caa279c4d909e546fe8288f2508aa42128dec5f30be214a28ddc4d90eae13bc3538b6790fe22fe46088be95c32d9c57282df15c12d9e17182e116cd46e648a82e3129146de05c818e99ab331c666841f19a946d62b085a0a3670d9c01b811d111a0e0221fc645087d2dce5b98af4a3630dd41b7846aa35f05cc05a8186a35b1d8c2ee8718a357139434b839f09013fce27287e323261a5c2404f0f9fbe3c3c2278ff2887f044c21f51178ec6445c8c78528a35313643af84ef225e0d5a8d3c3730b7e14a28d2c4e103ae1d9427c432d868a0cb28d1c441087604f424051a183ae13e25b9cb9705ba2dca8cfd189039646760d6818aa337005400d8084a333463c8c95197803202128cacf77088e3d820bec17d065d464e0278216a323138c272843aa31f15a42b28748a31b08dc195428b83c60a2a8c5c44f1d2146260e5815aa30f09f460b51858dbe0cb288bc763222d0d7e3b3835ea3070dd421f489991321e5643c8794a30307942b08212a1b30d0c0ea835e8fd343643f4517f8186098a197c345065d45f61a286df065d45ee0ba818c84eb0d2413a51798686073c1ad51778a6215ea8bac1e1011608ba77bc2711dd317fc2fd852886fb0d9c1be4ee183c2022c11a4edd8772100c1d24ed79dae3b8476e83db1ded3b8676b8ee907b23b82775c53107013ba61ef8ed79dd63ba41f28ed6a2e71f843cc51718e761cc4364505987c20f7482c516f834606b40ae516d83c2025411a516b8a6e0e0a416c879105945a60d181ad02c5)) (q (ReplayFast.packedGroup 6 0x61c0b3934f10f621f443688b3092a1bf41de85cf1912104c647406989aa32442658c8b0c924d8c02f86d30ea212ac4d789b126be4d3c43e8881116642fc37e8069150a4d94054818326c2039c05e80c5018632245fb84e7069206ea9b2c5c304a101a68d780b9264601a2964d2c90df94d8e4d789b122de05740c39361a35e02ec85d535f935e26c40de81c3038e46bc58d8a8501724c8c0c3806922dd064e441881523fe064c24a52f7838e031497b84f283ab07541ad477980ce1de40f7535d83864d6e0a987b910fe13ca9acc1810dd21292977c75125dd4d5e3b586c4819703240658022a6ab1344039c76b243d01a6039806900454d4e9188358863b1b5418e53518d320b629a7c751096247fa39bc7350e6e09d29a6c1c725854d2e344813105794d26095867f08e94d1e3e987c6a68b173c5735343850e4d0632482a6a67f07641ad533d85fa4cee3b68362a67321fc44088bf11561abc3968610a20b02e4882533789e6424c4038886a66b0ba41ad5333a17a008c14882d4a6630a54196532f82821202882c1d9220a0be41ad531785c24c5a849c2e102523b5e34082bc96e73b5c5b99093208d4cb632891ba993b1b543698c9ca6570cf436a85e911154ca60a18482a64f070c0aa53258cfe1aaa98bc12926314416882915d0ee2033439a827503b24c5c957823b06b60ba48c9850d0bc20942991c171030d0446088810d03754c860959318a63f41d477a83dd20a54c76215847aa637424c82753198eae47c60e191f0a62f09cc13787350bfe0d8c17c82e923254c561a2817503754c4e0ba832ea62312ec8e2530f839e0be41af52e182624b82407c80f10314b5e96b837ea61b4504130522b839248aa924c6d7249145ee26981d122f54c2e0e291630eba44fc40b8358a613430407552b582ea4ad2960c75b038e4b02983c0d3041209d2982c42b08fd4c0e02281faa5cb18049725301836a0b6297fc77309f14bf63b99114a5f71b4c38152f984fa185297bc3f925eb214c44052f38976070c97752f182861202977d1ff240e1c02976c80711bd4bae06280c3185d48263a89208a5d3474c13a52e786ea0dcc25152e581ae09d2971c17503154b8634482baa5bf1f0442b521ba43603b2653c6d50da6329a96cc7330e6a4b6296ec0450aaa470a96dc23904e5210619e880d0f0a0c74091828705a9142e3be850a87930fec1fc855310820f2296cc1fd04ea06d416b521781ae485a96bc57b25ab1df441352d380be07d42b78228a5a300fc8ec52cf8dce4b3611f832ea5330d1494c52cba3b60212964d20723fd4b1e0bb84c7031949ee93d83f8a58b21bc43e52c3818a03aa933d26707014b062f480c523314afe2e7927ea57b49d411b836124e3068c0d39270a5771cf492552b990c621ec27952b78ee24572916c76524594ad611b917ca56705c40b98022a56304e424052af83b24582956d0bf0f854aae4378850a55305d48be52a780be0ee2952c17103154a8e399873b0e3922863cf88a09d8f3b1c76083d91d854a861ee8fdca53f1a4c3a4529d877a4a6e2f783f8a5331b8c19692978c7e1d2294ac1cf25271dc41b052918bde0982947c57b251b1df43e5528ba1561022944c81f250f220c279527382ea49ca420c8410f894a1694283e707c23f4a942cfd907ba3fa2941c5bd04854a06373832ea21f1ddc887527f818617ac8cc527d846e492c0d7917ca4f7486c0755279818609e40755277850e0aea93ac2370e621cd419781af249504b613e812ca4e708dc938d24b0e7a0cba937c75306ae49b6381926b9166206230cc0bd03361862911d2230c2947c627991f102a922763be889ca4d3017c0fa8226a4cf1f4c4175265a18213ca931c6d7077a1252930c3552442055292fd0bd05ad497606383faa4b71ba4254525983aa0c141b140b78bb614a2059c0b70166008a92bc68924ab04c423b51a984fe46a2929c13705a9489e2f49226a4a309e4061924f86ae48c4075524d819a492e11b8272863f05bc36b831ea49305bc24a5247845a092a922c1a7036a0572921c13705ad49060278214a41348248ff523f8ac2085291ec12b02a948ee0bb84a6a4731b4c24a5237902a235a91ad13f04c1186618f822d04e5184e30c87270c2548ce3ae8356a4631ea440f522f819a09ca916c4d3243d48ae3af8356a453220c3f75227818a0fe2912c8ab0c2d22c641088b0a447487427952218f76207a90fc1d109f1487644188aea437213c3d052198bee09ca90bc60104e548562f78262a42702a42e1824a9e1f4734787518d81da463430b521190ba20aa907c6d3092548364338474a41706d40b152098e06481e459887ca40b47f4901d0c101d9480641687c4a3d3222c43d51db809601340dd51c3801a1f128dcc5410b41430e86191fca3470684448519981d618548c6c7ab116145fe00b8084a2d715048da515f873212028adc0c501d9454679f853b1e95452e067826ea23b17dc138412d868a04b288bc52d22b5441e0f29116a1fb14ec887426d869209b2874c375234505962a381648f1712bc3c54ef786923bda85bc1e523311e0e0158782a16b07948ed4ff383ca3fca277c75709dd424629e911ca0b30b848745011868a47a2775c4db23852dce1f1905895c300b477548e7a372259a472c34122fd238e1a4918c91c32b845b947a783ca) (q (ReplayFast.packedGroup 6 0x4e8239fce411a92369a2e4c4210b9236bc6ef8039271e357471845c986ce4e9c39f8da11bae38740ee8039271e3844316844d03de1f243e887cf105a228c57088cf0caa44ac2e488888e7f366c9c7873f1b6238d46bac0391abb11349cd473fa71e154c1b38345068e0d246a48da50c5a113439f82190a2e146414e801d048635f46cb803703c2169c6a7d20107011cfe1b38345068e0d2402180170032013c14e8d4f0a3e2b8412188251b2e078439f4d4b868a0d1c1a48211042600646a54d49807207742a9836703de43f43e887cb105a1df41c0837f26f215e4326862b8b8e2222210d3a7068a0d1c3158d751b36108400c804f053a18ec7078e1f1ae236cc72c802d1b7110866cd8347069208642a784211b3a382c0f688798f961df42bc860d1b9110869c793a71a9210846d08e1110f236126a4cdb11c6a364c43cc03910f2113c9334421868a0d1c1a482190a320a7400e854f0a2e4e3c2108da51afa113c01b8381104e1df42bc860d1b3110861b381dd007221e43e487d10f9649ec86a882d0efa368c1c0837f0af235742e383d51a9222241f98421071d366e9d38dd51bae366c6f0803910f2154c3e5877d0af218346e14db9a4f607ba6d6c243049135d67038daf1bbe00e49c78e311b22113c9cd462b8c56390244bc09b048518ae6d688971bfe392401c912b1b463574709862b0b4e36e43068d6ba77607ba315cda31aba4ec431586331a91357601c912b1ad5352601c8347069235d46ae81ef0fa220b41bf838107ca0fa42228d67278635226bac03922560d1c1a4804f0432145c0f787d10f9620b43be85790c1a37341bf83e507d2374c9cb8d74a76300e41b3912b03c64ec43e3512ba74e0d1c1a4854f0aa608640278d589b470f6c6b9c03903de1f44416837e912f36b49d38347069236746a78da11b6636c402785531b32086430685190af2224c44b91211ae6368c1ed912a9ae70d9c0f18e131b2e169c44485d30c6635cc6d24dada75a4efc6d34d73868e0d241f283e91b5a35cc22f93c38932027422083d700324f0628b8218a4f700b43e8882d11960fa41ed927aa77f37fc6a993bf1195354e0158d52a77f00ac72483e907b621e493dc553008e1f243e887cb21aa1e543be889500ce01942bc81bf018a1834303927aa77b00ac3e488789c270d141a48dcb8b7e029c1214d6b83de1f2c6e5877d1aab18342bc4d53a76220ba39fc55306d235aa2a2cdb5274e1cfc29585450a9615241a483470a1a086402783450a1e005c121851100320a746a980431c82384c1a28349048636fc6d3802b1c9e07842a983691aaa21e43e48d6ba1aa222444a85ad0b4e0fcc1ea8e269aab18bc6ed4d539ae235bc6ac8d6b1a9e354c6aa85a706d2154c0ee862f11121f240f6450b8a1615ea9ddd28d0af14ee62bd889b276f1f4c9d553b584fe09f46044b3b967636266c48c6ea7631f4c43c53af952a298c13d8aac9b130b741708cba9a97146414e473f9b6a1ce41a387430686352c1d983b1036e1cfc6c486c911c237a239fcdb507664ebc6b08d4b07660ec439f8d8b0052011c39c8e411c9e154c9d8852f1076226c2bc88950c0a0fcc6d388790fa21e5403280db2767445420d473f8762011c222846108c61cfc6c58e411c7238a408193b11076217c44a83f32742388424384290c66376c14f822aa76300a43e988791b4d4a3e299928f10f14ebe6da93ada74e384a3c5c16f0dae1e2a9d5c02b10f106de0db81a902b9362639c83470e860d0c6c4510f89be031c0d04dd994560b7c5174d89861619bc3604d838f92435444a4d4ba74e0d141a383490712003c0088013004a00f401f82110432145c28c854f0b16090c6bb8743036e12048c18345068e0a7470983691bb236446a58d7d1afe360c6c48533008e07740458109221d37666df8369011635846d38047068a0d1c14e81dd275643543bb83950206040423891831bb14eae3e49360a75300343e8473f8e7e06c4230846309494e9e1a38349274b15ac02d8218a747166436053a1868e0d241e883d30a2e005c10c510d8b6644d2871c53903de4434871539f8fa21e74058539d87fa43829cdd26703dd4e662a9838ea72f126489a53918a964e429cacbe505c22bf29c9c6390cf14e462319094a71f0d141a3938d8226191414e538b8b661782923c0a9248d4e2689085d0a70f337c1708c62a70b18342e95383811602c29c0c5a71dc14dfe3cd87cca6ef15249bb537d8aa6011c1ca41638106058a9bdc035023a43cc0f753798aa645da9bbc03d07114dd639c87430d814dce1a3834926e3013c10852f98bd64be29b7c33d0daa222a9b6c7fd102d493e3ae81c504fe493a9b5c1e703ca09c29b4c43909054d963b4859b0c514a5e3219296a6c71b5438152db8046474c96d5361806a07aa3c5c27d0f154d7e139827504760804294529b818e4a6a646d0e1227616cc1244c8b82720572644c7570d552c6e39987410c5101a6255864909a213542658c8d1922322c3a886d300d206f40c2934f10fa22cc9b286fc80d3135464884cb19161b4c2688c8d0ea2321c23184ab0c9201a458d81c326be2a149a7887b10fa220442788b3217e1bf42e78c8f26c24d8c64453678cfe04ac23b5363877a03141fb838b077216745bb5361950a017c9b280a901ce0314644c40d19114d7e36987510172) (ReplayFast.packedGroup 6 0x1d5c0e192b9269138968a38e24a79718e42214831871620c29e4c0351c0d455643188ba91830774460915511914f1e3e581eea78b20e43e853c3888a4efe2a59094823b00d408e53bd8436464a9dcc1e104aa23223cbc7971075121e22383d9090d4ec60228778a187071c8614e5988be39629d6c5550aa636da9cfc0450f054e168fc83e3011a4e7a994c7d32709209e9948826a743155402281f8a5bf07243af8359225e473a246d2df07f1122e246848b234536de27284e71b6e475470b539ba43a18529c2c53322114ca63be8574a61b0c3c8b652d5a42235823d8c7b106f94a4645f888ea50b01242ac8392a29b18b48a690fea4cf2d9c35748ad8f6a22b2912c50f0711480639391fea3bb22fc35750e384fe438a8e1d26b0dfd453e27284e31ca945368ee8654a2570b5416b8293040a14a2894c0c72521446e76391fea21f1d7c89480c70bde4c3287ec1030c5a470a871c75d0bd20714752cea506b13b1e90e86168eff1e6c3bf4ea5a44a207272dd26b0e01396631c91909cab0dd48a74e418b660f4271ac6e903020cba718d2851d8d38be7528f0307ba3c02713c4bd0d562d9c8ff4e1f83ca089270ec4d9097619442778b670d5538663b486c88d971d8c3654e13a5aa15e2708c04903f1383e08f842910b21eb2705c6dd0941121e2438cf09c0f43d40f74df78b660f526fac1dd118137b62df83d69bd34a340f74de389ae37860bb84a89bbf154c02383929baf0b0410b4dd58aaa4c0a3ebc5530af51dee3eb877a90bf077442f87d31181374e33987189b9f1a6c9944dcd806200ac72d4d9182120a346c881ee9b4300d41878101046a1f943f087fb0f920a3427f81ee845f369c6ff8da1045d37263ac83551b7a1aaa6d0c53f007211149cd4d938a7a18bc0f7828b1b231fdc3e44d87803a090a1c1d11b0705361629f8da29ac304246b04d818a7e35fe01c81ee9ac318cc214422f845e37c2118d10f112108be6bb8da71b6237fc15082a71bb600e429f81ef0f9a44843e487f70fc236141178d7f1c2635846d08d871b26168c287851f1b020f6c2ea93850dda364435e8678845f0c3c6e48231045e1414005828c9b9337240974d85807214fc0f787c90fee1f8409781011b0a0c3c1468505046209546e74d85807214fc0f787cd224236fc7098d611b42168c287851f1c92373437686790d7a373c7108d851c8137362ea83db1c41372612a8d809b871d6435583591b7b20844634db98eb20d626dac5c3049136ce287851f0cf11e263c4882e9b63369c6d8853f1bfd36c66c58dff271e368c2278e289b5f07bc3e887b321fd369616f82e315f136861a28349112d36762e791988ca71a943294d8587b64e126b0c345069216d444b4d5990021e926abc5530af11f9e3f3879d270521e613e827f15f91fa631c91828a8b1bec8714421868a0d242bb412f9b6a1514210812e8f8b147c1214421884237fc1a383492302087c2b082190086369c6c587c5029e35823e2c0390a7e07bc3e8879500ce358239cc02d07024534032457784a2091c2da824288430d1c1a49181043a37a21dfc8390f8904be2a2812f077e14cc2988d9c877f381c29f8dae825f04bc72041e390021efa097cdb50a8a369c0f187390e8604bc34f84210d86151c33487e9068e0d2401c81ef0e7e1f2c3be857700be0efc2a7822b042515de9d38347069244ac6ac8577009e181410c88698a2e1782210cdb50a8a108434f834706920c04109854f077e0d246da83470602084c28685451c1e19a43f444218d3e1ce41a387430692192436184210602084c2a783bf2772355a1dfc03903de1f2c3be9176825f36d46d381dd025e21e41b3803903de1f243e887cb21aa1e54416877d1b42232c5708459089a36948bb85790c9a22242f28d85008e17241c9839500ca0efc062934907f2214c4344d859b6a4e9c6c24da5a74e154c6c24da18c92358421082a8825f36d42a28da703c604bc2228da11b4700e49cd4da18a8a383c2a386750fd336d49d385451bea154c0ee85c3068e0d240f687c90fa21f2c3f087950efa15ec2bc86050eaa178428b85b30b6a08646fb8dbd0086013c4648d570bd600ac3f48064825f369c0978d719136359e3e981ec825f04bc43c4d498a8e19e428f85e090f315146ff412f9b6a15146d381e3274e00e40f787d1105a0e040978e1f1b0a151c22784551c22386431c8878825f36d42a28da70072078c0f787d1105a0dfc1c087c921aa0d9c0ee83470692154c39f85790c0a362c22784551a920b6c210812f0086011c10c8d711ace143428b87150bc104be3aa8393072a17a433f9325118a21ac42a8475033e04bc1fc83c1001935263028db50a8a078c1a383491a92143428b85e105520a8438a938f1c5d366e09593251b2f43b40a947e984fa4be43f488e49afb09fc13e8c0c9adf18142bc4d5d8df219526a9c5b3227535261098219009e08aa467c54710f31c5433c473f8072233c0f745c9808e019a210c21b26e5078e21093a703c637d47038d9d1c16154c2e48d57005621e40f745c9a74e37d42a99373043637246f1860d0d4a07b4946857683c710842e493ad1c821cfc6d8803903c635bc9b9821b1bda07bc35288cf8f961df49bc41e38072154c31781e306ce011c9de8d5321aa22241c0837f0726114c22683f3077e395471a8e270932)))) (q (q (ReplayFast.packedGroup 6 0x549e17d8684aa4b0bb4a715523838e13caa90c5190a3e180aa8fc4df24c61b5c46d551d82521a046cb549b8cea526aa8dc2d505a604fc10a5457a8ae1efa969c1c3297e2d9c3ab92d2aa33068c1b0551785fe0582a8ac67f26dd544e33486c4aa2311ec23083b8aa1f070c70e550d82ea542e147832caa1307940f482d2aa0f2d9c35648618e7a1cd438c445ba692116c430886491b721bc46d45fd8ab616822fcc5fd0bf15416324846aaa070a5c19655018e9a194435554ff9e4e1834792443188624f92a7ec60d20a553ee0ba9184a9f340ac80a83e91d9d53de1de9074a9eb07f417a94688ff707f417a82288fb71f6c3fd828ca9e71cd43a083010cba1b0aa78c37506e211eaa77c14305b243eca76c1e906ea191429454eb8b3e1b22969d337262e4b4ca0b54e985f20d72a73c2ed24a5539614982d4a9c70a4c92954e185de1b0a9adc12b25724c94228935aa9bf1b5c0b78492a85750ac412472590c622ec35746b18a7207ba356c6b10e4a1ab2a6ec67f0d5d10b6216847aa9b714a421690faa997532c60c54d9801e0862a67c751299d535e17f822aa9ab0cc436a86510e01534e06c81baa9a304e49f154cf897a13aaa66c3eb1db5524e240949308f54bd697a929ca557498c955929ca3e7070c09491f2a997305c3288c0c86371b5418d543185c650c2a64c1032791531e36992eca5e7070c70e86510e524bcaa1bc301286d531617594b8a987133491d477f8efe02c245ec8bd0d55365e6cb86aaa1ef43dc07354c185b608aaa5fc75709e552f620e8482a977007400c80d8a3e747cc27654b9851e4442a5bc14305b152d62aa93bb1b0152ce0988474a96349a498b4b6d82562db2a57c1fd044952b60e181bf14a91e5e023937d0f2e0192a55c7b902a152a641c8e10a5db0cfc34492ed2695529e3a884bb23fd529614782a6a94742fc07354a183461292a4fc41f08e9527617182dd1901526e26a871aa9330bac154549783865022a4ac2df282d50363aa940ca92704f4220549187164bc2a47c1fd291b0bac112548b851e4612a44c28f230a06b416c548782524fb2a42c28727d9520e3ab9336917b22cc45e533783864cdaa40c75b09e551fe2598cd2a8fb1d6c275547b877a40daa3cc801057951de0238064a8eb011c44cc8991aad51ce34082e10d5d50263ad940909e551c61c286770a9942a674f860d1d413b463af91f09d9b043c0dd4ecba1523b4476583db1d990e5e2ac8396a8df410c7088f9ca8db4e7c7d2478180564eac02387809bd337a46ab50ed82aa43b4355546b9126431c708546982860b5aa33c2f90d09519645f86a6a8c719cc2a6546185f208aa9c4d3890f994f1e86080e69c23156470847f38fe64f1aa2fd08b1de60fa4828545d90de2062a2dc86d24c5374e39e87351ba5516625581daa8af20049f65455a3aa4524137400180020dfa930c75924c1514e02b8216a8272bcc5ca82dd16e13e0626181da9eeb504c7ba8f6707b23e02a28c05b04290b1e02b82c6a85f033ca17544f8aaa4e843eac7d50af14db63ac81c126d951363408e1ca3bb0d548ee881aa8971cd43a086c8a8931a0409491a2a88f013c02682d8a88b103c30154438eae51060e184f2a87f0f6c465543d825247c241cc7dd1072227a163c2c7042d50ee1f183f8a87320049a5536da1264db41aa54378e6a1d0433685950d8539be0148e6ea4c3070493054359ef618347be543380be0552a18c1c1284d50be04d826ea2970ffc870914aa85b0724a13542b8fc22322a14c1b501f1208e8e7912f1045509e3af9425a512208a44cc89900c9508e0ec8362a843180420d51e9a3fe1b5c8f4541f89a2106aa0ec7350e821b02a0dc3ff21c150663cd87d8a82f1a0435754159ec20f6c7b75413a8263d8c1ef8f5ea8270f6c1f28f70a8232d9c279540f82ea0cb2a06c6110d5e22fc454540b819a09baa04c88111561842a03c1a3035e03e28a5c60322960f52a02c1cd030d500e09591f09c27384c1bf53f391761aaa9afc171022936463198d90a5b74dac96d527f9dd24d7a8c8c27d24fd43a68c890e8a6e71a4c9f946538a5e194a8a0c1c52281381e0188e069c3b1d3470e4d558a5a355293dc53724f51cfe298873ea5e71d449795251838a494285bd373216d4f862ad93e0a7af071c9eb43838a7e0e0aa00c03503dd47be29891ee8d970d14365530b84fe4c2a39bc0d30e6d4a76063929ca4c705bc9315279838a49e28d4c1c7235113be26c84eea7f714fc9fd53ff8ee20d8a9efc13f27bd373601c8dcca6d31a4c9b452c783a24b1a570c36715c123260f088c890471d7c41153fd8ece478a85cc4e321714fee01c837ea7f314c446553f78a7e11541c1514d88a245329fac49907ad4fce29385250282008c1d08480a7e312b48e74d7f8a6235fa978c69b25e14fbe2ad855d0e914f9e26593e6a7db1a0415d53eb846e38d29f4d1ff25ea0fea9f3c42b27cb05dc25253e3839605729f0c5af0a8214a202ac05503754f7e10182d687ef03141fb514184f20d448a088e4a7bb0bbc1808212a7b704049e449298382054a493c927125214a29ecc5bf014e13341eb45f98bf214a29ebc27d01864c248fe52ff818a17a41fd41db83b64bfa9eac63b0cf10e0e01c8382a7a71d8436053d18cde1b1a9e7c2df05ba2d1a9e6c7572649453601a914ca573) (ReplayFast.packedGroup 6 0x4bae04194d6a3db1d1c3a2956523da0862933ccbb21bf09e46124b2fa93a1cd4a7490df165e28fa86fd49d0e6a53a456c85f302a61d0486f95972b32499c86f82db05d61cd4a74949d15b25664acb8de728661d442fa92eb038617c40a980a909e621fc43d8881100244fc85f80e700be089c0fa955b112e1874124555b8e7a178c0ba9313065a08b414382652aea2fcaaa3d3c723fd50ce62a827919c5437ea4e873529d22b642f981530e82243c537890d21be499e11582250076013c10c80b527bd437e487890d1bce2b742fa8ab7018e1cd4a748a9f0ebe0d040e185f109b21cf42f1874105b60bac5408129017602d41ea8aaf097a47fcacd887b110e0e2c427878510424a740b38355159e0cc425484a71522132c196932f087d379e39e95590bba374c8de4c638eae499a54cc39925e1156e08984408753567463141538e6a53a454c81530106088c0f2949d0b3a42842cb855b0e82379ca7183a89bcf55948c446ef917e222c37786a6958b1cf43a08647851e551c1964153a93a1674850859702a6156c323946c953b338413e8c188c8f16742ad85af0816180a318c68105be47721cbc7bb2865054e54c855b0ade52743a085970b3a428456c88790e4a054c1cb950907521d04a728293028618c433f875703861cf43a094bf257221fc20e88bf0c8e192435343a98a524f84aad439782a652742ce887915b22a641cb82e305c256749c343978b3a21e4392856f091218c42ce8f53075240546c087c921aa0e5c20d43a98e820ed41d482232aca12021cbc74107e6457c1cc956520363e54024839682a752742ce88790e4a070c56c90a10b2e2a642ad856f0bc6567c0a982e3153a2a54a0485cf0b86437c5504153a93a167443c8ad90e4a178c2b78de702a62b141d592f0ab3f167443c87250b2e156c2b7959f048a16bc30195a10bc61d046f38153158a3ec48af83992aca406c7ca82552951567e850855b28db1cf4aad90ee94ff29d4a368a7e9bb3567c6ec95a185c60b8453a559f953e28fc16e8a80ab3b09f45f24b1f8da61b5458f559b8ea24fa2accc9d904f2265aacbc9d704f22652acac7590eaa2a72ac9c90904f623ea86fc7470e7a1d1439a874104921c640f386610bf216e486f559184f22fc2a36c27b14b92a662ce8a98a1df54c41244a998ab643bc54c949d0e6a479456c80b501760b6c2b787250eae071ca3692670c61559e6118279197151b63a0946d2ace274c13e897ca8db1d0413f82791322559a54cd49d0e6a479454c959499bf29c413d8ada9533527439a91e515b202d405d821d0442156c66f8a9d14c22a541a0859715321c94916911515420e2420585cf0c0616bca364a9991f60b6c2b785e30e82054c54c956787564cba66fd49d05b6337aa98c1e7112e54d42944cdf8e6a479456c80b50176156c2b783ab19be1c94877c40b0c0616e42d7824899bf07043ac833b0bc61d040a994bf10fe22fc66f92f11589337ea0b959711ee4cba666cc090b9e3062569c631158b2b14533472599be2b4a318d59104fa09e466644898eae070c93341538eae070c26c90ef0cfe04ac39286af118a22ec441886b0f76222c8ff847702a61224318844b008e040ca98956699bf337c13f9598ab23303c13f8c3e95a7564c5694ac5953209ec562518784f22c1a84bcc4d04f2336a597cb2f04f22c2a66fccd904f2312a56ccad9212e337c13c8c50a12f425c8c34ad9ab222b62acac2ff10f3565443c8a2f04f628a2accc27d1825565e35794170cfe29eaacacb2d147a09e4584559394d609ec54d5591a12e2a7aab9c24906c2026c0d19572ab1f0e7402e558d818e0992ac5c74d19b95276040949cab1307c42f055878a8e1782ac2c66105260a8a766c7470e8a042c766558381465582ac0c039006a3c5aabfca1d13ae09ec4ca557d8eb20d52a4ed49d0c3a5274abdc5af081e554c30155799daa40dcabbc3dd206155d609482b6aae3431c6ea52098b9e4822ab7c7570eb23362392c67f0e4a4d228eec75923b95276a4e956f2ae2016caae55738e7a0cb4ab05571844e55be1d5949ca8db3df4829853f28d955b6815860d205155ae2a98d54aacf019401580291df9527639a87470e8a1cf4ab38227231e1064207955107720dbca9081e52ab614a258bcb1705be2cb29c3d49d270d55a60f38248aa6f0a64a9b55678e6a1d1c3a2873d27de1064207955b0c05559602b954a9f3f011c0228f9ea8db3a84a368f7caac71cf412493312ac131ee33f868118f54f7e9ef9332aac316e4121555f839a02e407c5429834a50a2aa8c50d2aa15576113822b05d6552aaadc5b90491556633091aca65f53c499755578aaa3e7aaa2c63b2a8955560f3824a9dbb3b742b183b8aaa7156c2b28226aaa3143c3014d438ea6350aaa5c7470e7a1d1439a954aaa9f16dc1ea554d8132025c0dd554ba31e08628cfc1cb05fe467c0c5807700da05c40b980232a9307a41505547835a0b52aa2d4ed08d5550e3a69541897a47fa22dc41f08b554fe3698ca4aa7b21ac40f553ba9e2281aa8ec6512a3954e645d9500aa6f06940d18114aa6b0a5ca074431899610c2a99c6610c8d54c621488590f1d4b4e17092d2a4cf52fc33f9266aa5f0bf4342552d8e6a1d049d1552ba53a54a642a881ea50f020ca8b479183ea4d2c943880480fb01f409b82f30f21)) (q (ReplayFast.packedGroup 6 0x24b258ad3cf18fa0b8c58a55338e7a1d04a9954e3a822538aaaec75d06b1554e7628fd71fce3d0caa8c3dd1ae714fc6b94b0f85be0b8c58755378eba1852a71c5dd29c5526e39e8735293554c67fa8fd71fce121c7f6521da43a184aa71c0812af54a2694491faa98f3f047fb86a51ff5488e3ad9222a97f4e6c27654b183921d7c279912f245544ae17595092255528e1b8836f07715276089846aa46f12dc91b546d853a0a9aa19c237049149a62ff92690cc255d2a08c0cd0102557a9f0d1ff07de211443e52698e7a1cd438c8dd30cc23ba28f4c237262531f69e78c7c959b2d3416e8c84958b55445974153a3d2054c30d926882a7527439a8acd24b247a40a9874105e6542485094e327c24baa0a9cac5159a054c17f80830446552c00b9561048d2b16566941105e62b12a08d49d0e6a2b3492c90a123d2054c39e82ff2822429c9f08083052e45a4196541185fe50ca933d267155d4cde3ab94112799468626391a0a63316dc1ff83d0953b4c6413f8a9ca5df194425d92eea4d34bac5665261898e487a91bc7530662498c91b9362959b2b3430e91e982a609428bdc84b07e136f66de86aca14f079c12341fb809207ea566c153293a1cd48f28ad910f22b34853917b037e52fc43f88bf0eae1cd48f290a104a2091c0f391e907520b8499b91ed8ade505a8bdd22d0e492b36a4e873523ca21e48508ad902a6094412381e7214e47a41d48acd0e4a07448bd84d32b0606328f4c7470e7a1d1439a82eb2b0a55d49f0918f29192b360e184d90b865654850873d0e6a178c19f868123d247b4330953523961c6c5668a8ea3db4f8499b51e9838650242b79336a14f1cd4a4e91e515b221e40a990a70e4a074412391e72b06061a8c3c4ab031d429e39a91e504a2429c12381e7230e144459751878b5e42849f0948d040a14a42a39498a14f0ea45978541266d425e20e90fa9887069427c4a7f899e1c6a53ec68105c247742b7812905c247b2378c661054d0ea61d48a7e82a7528c930841502a50996263923a82a71cd48f286f1293a054c59591871475054ea4e8153017602d4378873523ca310c13282eb29610996a4e86f10e6a4794621909724c217c42fa913b016a02ec0a9873d0bc6099485382450bba176c989943305b629f40389269237a008c0b8829923d20a9c31c84a92a6e509e26b818aa4d3273c13c898ca3d346f40118ab58cc60a641534a7d97d22a6c55a8ad714fa2a340e084df0d020cc49b788172af9429e132949d0de21cd48f28c4324c217cc0a98071016a02ec8f4946d03461454ab180229887241c4c7827913a10996930861d04c91ed63da889a84cb054c11390a703ca49846f3949d24c217d40a986f10e6a479484b85f10be6178c9348c4326b609925f4c7592b15099689d873523ca02d439e85e30e82557411382490036014cab2805b2ac254c45f481752a6a0cb4a3882650ab6120a9adc0c5018630b2621cc6104f22fba132c22703ea08ac16d8265182630b46278c43187a1d6426f94c6a4d329ac55a8a7d018e0996113824903ea08b484982650fda200a84bd09715a90e5e0949059282e07d44628397044d4986378949d0e6a4794392922d293a1bc439a91e50e4a074485080b50176054c8f48b2f081655428f6d36d24d249828f4d4b105d61d1c3a2824903ce55840ba95630046476c113955323d935f66be91e9198d4c6654e827918a547a613c8c3698bf2a5c55e827b14c92cbe2d785e08de31cd4a7494a30de11e460e394be8de3054c8f485f50f221bc40e38b2f0eae02a42798881217e317c97bc05f0455317e0e380e7263203140618c0b05c62c02378c2ff165e47a43c88153015217d416d81c70eae13cc44090bf2632017c11381e510f6213c2f8913b09b2178c175955d214e55940298de70de22fa462f833f0d024cdc4458b310da62ca262fcc5917ca316c94e8c5e97d31d1c39e874502ee129c0c281ba8de302a40e3875709e6220485f931900be089cab2887f117e21ec26c85e3067609e4a138be90d024cdc44586ab0de22c325f4c73d0e8a178c5f38bf517d20cc497b8be3077a05d498a8bed030a129a98cc1c701ce4c6406280c316011e46a51879094f7072427947918f222cbc0a9949d017602d4a58822b28660dd41b888ed11fa017c6e782e314f543be1988ab08f230bfc3c84a7ba642240a3c8c0b501760b6c8f485f30be22cbc3ab8153293a0bac87781c909e621fc40088bf0f2201c49ad85db2b2229ec475933711ed564647c933711d929ee0118529053205c415386490c721aac99281150d0204f453d535b80e202d405d85f10e7a1d0412483ad03ce225c99781752b22558c1968023050e4b8447c47918c3a1e42877ca2f266e29d23c8c2272aba014c02b801b05d617c42fa80b507aa0b6c2f987570e7a1d143a090ef04921444a38889702ea4c5419681bd030a13cc253887f0ab622fc23f95910f2228ac9ad8a78ab2328dc99b8a7aa3d347a4a51c15325d5337e66f8aa0a3d31cd4a7491e8a6331d5c27993191102067ca5151e982a647a4a4e90a1017602d4a5855758b5e556e2ef8528a963387c3a093df286708ac112804f2a9547a6a4e8879165e054c8f482eb266e0ea28f4c2eb293a21e45978153266e29fa566c4ab23d22b321d4c3a904fe564299bc75729624cda597c153165e) (q (ReplayFast.packedGroup 6 0x79cae7563fa5e2445c9b4563d8d220b52b1dc29105a158e695981868ef7020c0b046f3a37a18a20fcc77b03f10cce19a80af06661bcc0e291a2ac6f3c9c829844f20fd58d60e081c5147558ceaad8718ac63169c2ea53bba7764eaa816d02d204611447884429820611443168428ac5f15249c5417b82f604523ebc53327564a343eb562d8ee218a2b15d523225e578ab14c17703a2131c0c55627896a3baa335c68f08f5196e335865b0a5158961a485ff0e91585e31c84610cf105fe0bf9616ac47584caf384a6a4d71c04935957cac4349ac1ab43cdac2614a41e684a6ac3f0ba4342561d8c6e18e49f24e3783021ba41964e0d9c6e113c706561b8d1e457a293c5150a4e19e2b0cc5430cf1579e1b985472bcd585e0bd8022a4db49b41aa56158dba12a292dc18124b5584e37086e50a51584605283d68d2715743498528ac1f194468d400389be136c001560da732356ab05c5b10b661282af3c5b30a5120fe26f84db012a16b41e548358ed2579a1e3d3991c29000e41a90d5107e20941e3800306fd58262298e3a878b137c26d85a507894e6626f84dd2731581e01b844f06fa4846908842589b613740818424ac0b43549be5603808e0e42a2bc7e1012208d40b48776851718cc14540ff8ece0d7207ec0ff01fa0404a2b5601868e1a443a455ff8cf61d0415e81f504e902de2eb80b69bdb029c6f65099a1320862afec697090157ee1ba842f23a557e606982168fe7438406783d48c7b190431e874889071a4c3a486410905033e067827285071fcc14155f78c6e18d43a455f58da612d437e55f3865a045437486e3087548560639214abe31a343458528abdf17749b2555b8bb2556aaf6c59f060208aaaf5c76d05fa0d72af4c5e90c2957960e295e485ef04dc0eb82f702bd46360e280c50eba17a48c655e78d1e1b02af2d35301d9578e13f955c8f6b1ed408f55e1825619fc3ac835910361ee443388bf12524d2422886aaa4434884aae55df8b0e577aa91c75b2a450f3e1e78408abbf164c36d55dd8ec21c5aaedc2e323f5576634784809afb575c5af8a5704f22e5262fcd7d18bd159e2b38748abaf575c13f827b1485575e5a9827d149157563b584f8aba74dac01191d3009e09d2ae8cb9714b209fc5ee55cf83ca09daae6c1c52b49572e3a78ce2a79711bc9e58466ab9307141ab50f3a6a603aa7f8c03503de43cc08c4fef8c7210ea45ac8b520b93f6615482a10c760a72785cff11fb6113c7854f099fb23fbc2278f08ab8f16ec1e84e7d89aa1c7a73cce7d07be39e2ae2c73d0e6218a2ae1c5830b1e1b6aae0c897049156fe398873b0d8156f6334871ea513072494455bb8b1a160436d41218b0a164436d411b8a7e113c081937a800b0484002811aab23150428b85b122a616829d4d3a903d52266023860d0a5a2262abdc74f26c555be1de85e90e9e173c25b86d30c2222bc40a8855092a55660cd83f8a007040c0809002aaa315242f05331814e372c9988022a10709a484155358eb61d44670552588b236128a6c53d229905f611e817c9d2714fc74954f58b8655ea5f4c75717d153963aa956e8db31b64aac54e38d2a5392a61c69129e9521e1709486885b1a4c216525d8bde4972a51c6952a4910c63708430a8d31b8ca9a54518dba530a9b4c69b28d1445e2b594509f8704f49b4448b89b6122a1b3c367222d123626f848c9c4f1d347134edda9463b72734c4551f851d1613d8b5486bf5594ad894e30e8a56442ef80752aa219d41c480f5081e39a438a807f06be1d0412390e1280a238485882d69de3413c77883dd20e156e605c90a6aaa31d141545405a03a3d4c7679551202939a6a7195b100d639a41349404aaeb3cec6b98fbe8e8b56c43a29574ab6f4e44128557581ea0942a99ca071416107c501549b8b6e0f42a02c0f5048d1e1e8188d731eb11d1695795b1076e538cad8807f0e82565418591b705b656dc97887412b2a56c403a806b082e01fc02f94e301e603d407b8247293613343a295330f0e259c4ad895f264224523c3d0a70bbe55d47748787280956de1d695b0aa670a4ca995083809e39a2796c1ad09493b662288ed8916b420c2278f2c8caf14ec01b8459116a195a5b5c2df16d54e6e3ad939b28f956d606680f88acb159410954bf8eb652fa458c8b12ab956ce066955eab6302e4ad7d407280956b65738b8905ba2da2ad5cba717120b7c5b455a997124b7c5d155a78ac6100c30141d383a650a40ae55a5916248caad1cb9316de0b7c5ec48b1916254da1afc1d906bd56868e68f7ea0b7416c185559f95ce2e9c1718b88ab3b23847e051b38206113c8d951518552416e16082a69d37259c49f82df12913a4e29b85311f053a3e29985390a7e416a734c5650429398e8a8853d0a7e3f7a72fce8f1cbe398c2268e689d1f3a3c22c844f1d353a3e74984511d1d3c167eb8ffb08b23c1a243cf031e123c042438f048cab18b432a559b92c624e413d8948ab3314cc3c1559785b20c2a6e9c73d0e6a1c646e986612379446e3ad911aab2b19a49e94b1185be2c42ac8c7350e82544aac5c5390f05561677e814f1ea5156e322855aab0700d472f557b8a6e417aa71d4e32acb02e4128551f867a547aab1c0951b414f3e39e87350e39316e1708c5a9b7b1d646de83588e8b1d1c3a2843d822210f263ec1c90382) (ReplayFast.packedGroup 6 0x21ec43e884f10da22cc1fb83f909221bf42ab85ed0c5a14ec6a7484390862124427888124020fe2a2dc8fd038e270cb70945b23d616744a456e7adaa271c4e1837325ce273425783bd20e1516e25796d5138e1d2c39891ff23d221eca2d89b0adcb1944afa56e1adaa5b8420d56e3adaa271c1ba90b9256a27344d884af032d5b8691689c313ba59044ea85cf138e0dccb6f94f713995b7e26392e6ad9f5b3c4e556dd89a64692b6dd22d13a15b5630096d4adb326c4369925b13995b5e97389ccadab0dc41b980d708115b4e0d681a503155b46292802105520a9c177829c927323c413c8938ad9f1a3ca7856cd86de0dd483d904f089e3c8a973c17725cd27de1b883730bc617a420489f68e43035c390511f8396062a407c80f223d5b2e28685190b021bca41ac59910695b2633f82e32692455435556c7839e062ab62c5cf297d5b0e1749660a5df0cc4977568dad1a2e92b60c27f17255afe389870d0e915af62a39684ad7719b436356b98c7a1102b4bd69714955ade3b7921ead675acc0c356b5ad3e2f5ab59c1750aed5ac614782d8ad5f192415456ad851e15da9b1c33126c55aae3b586c8ad53126c37556a7897a12e45e156a596a649745c556a38a1a1782b50ca51171e09fc5e4569f94aa09f45ae569d8b5e16c43a4569b82520b849935699835e069c0c35697971209e45aa569589762ea28f1c77123c55a4e4a288ef04f224daa69d54d29a55a4656f827d144d5a3e31c82a6a2eb45d41b048698a1a21a2b46cb8904fe292aa77c39f0d3653bab45cb97170e0cc45f0568997222ddc9318b8aad0f08dc12356859dd214a42da8272ad070bbc36356818ec21b22b34d6691df959fe2d785b5245d59f6336854caa9f4b94aa790e104e159ee11d8248acf33d847bb844f1df959de5138ae504fe2bcab3ac42f027a36427b3c63908813a4e7478e931ece14b47b256738cb2199429456719ea6361480a5567834e057aa6dd2e521c152de13f8b8ca7ef2d8413e8a58a7ab04f423f53858e7a09c2847cf2708b2423a9bed567155935ae2aa8d6a83ab0bec0ea4d678a3e359a918c371073e536a8bac1a704e93ec614891109dc34f5415042559f2a09547d8443986e20e7c09e847f087214a2727c293054139266b98f529c7317dc0a94e2994920b7c5224e218a8e4f526f8c25101360922592d65b1649376e2ee82489b7f1c54ac34daf8ed61a3c3644da78ec21c6439d93d29b43033413a4d918d1e11fa6c5c76323d535de34d94b68fcf1f9c9c04d6784763bda211c04706da43543bb842326f922e622f88b88b1b1634af84d5d9bda485c1e940a1814210041e9449d893a571a6a3c2172302014c13948b98c7222de24c84408f3b07f413a462f8c920a8a0b1c1d7026e0bcc0b145aba46203a20f1c12903c6521a2d4c2dd04f622c227eca5b04fe2e6219cd0850c1a421a19ac18b2722061a082c1051b150a266b388b6820b369c1448ddb271e38a40828e390896040c01a811f21e21f3c9b04105820a0a246ed938f1c520cd472741058512376c0828dff068a0d1c31d829d0026383a19acda71b1614f401a8dae8513369c6f88287020a37fc1448dbf066a362c1538035272235dc045833909fa368219ac1a90362062a199c81306690a2614480351b150a261a483451b96388419982891c910cce1a483451b96388414381051bfe09142da8d77048600440f587d10f3a0ccc71c8e0f054d0cce04683e101610a266f882870a8a38e415381051bfe4e449c28d76820b04146d396731bb600e429f8345069237c4199828903de1f4441683391b7e372c71083dd06fd0ce60f787c90fee1f84045830f046a36448b685051c523884146863908be126407d844086670ddc11742899c72369c1f393f71b1504166d38e4f1aba37c401c88b90fa21e74b388e49068a0d240828dbf1b9616d41218e21010e0f740584105807222e43e887cf10261e743e487f70fc259cc6ed862f1a8e04bc19c808b061e0a247709175051a0acc15a85a90b56096c0828332a53f150431185e09abb369c6bb8df12ce239241228dbf2ce6376c31780390a7e22e418787c90f9e36443f088a31c5245b471085b3221a4e5c94f8d5d1c7159ce1bb8db0ace336d41a483451b9638841ed8d731b4d4a7e22684531c52126471c44e589ca4a7ab37d297053936763a78d9c90e714442f0449584fe56920cbc3bd0dae05bc931849510e6065c42983f8acdb02a41284e0f88c6381e2a5838896934e1c5a444ff8206381c077c4ff1c1d03a6074819701dd59ae19f81290f8159a67bc84571efd599e0d6832caccb0314927521b818a486c97f52c58d2a0a4c16c4495a3fe4b1424a50cd87b64332183c76d060e0d72b31c5c307dd59863b8835caa071b8ca81565f83b24cf2b2ec5310e71487690e91fcacb7073c1ad82f915d544f689e929c851318bc1878288acb31a443644ec784fa17ac3ad8ec72a45595e24d843a9e273c4c2279018acab270c4df8022924b249449080228517042414556538a6607b2b28c5b307ad57860e095e0aaab16242ca8528a6ff1cec196474597121d145d240afac865552018c03103de4dfc057564f8a8259242f0564d8a6214ec846564ba02a408c2278f10ac93145c28785a0ac8f146c28985a0ac8b147428a85a0ac87148c28a85e0ac83148428985e0ab9f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4420d88812daa42fc4c980c311f20de447e81530812069c0da835b08fa0b6c6318a0691fb0dbc1b98fd71fce0f7407548f981b60dbc1b9909d24f23f5c1ee8fe691e319ec33f94f1120523b61b88375032e09fc48789070392520443f88bf292a23e46e782f3120623f447648e786e20dbc1dc88f105b6239cb2395eb06f2254449f82dd02c224524a8c37106de0ee4b23869112c60dc41b783b92c8e0b6c4a9964112a2414c7fc8ea11efa41a429f827f12b7011c3c149538ec2544a473c37106de0ee447882db0b32254cb6190af11cd254e16d96611d3523c62b7837106ea254c20a84190b32257c4788967038e1d5c3c88c6310fe256c45f8dcf282e24fa4a9c56f2c8e258caf5837912a623c44e181c52c56102c4af495392c60de4207841712a6257c2f481c92812170cab2495192a2173c4b749c392a6438c47841fb8ab207ea4d8c36f06ea267e8e690551e52113c84049818e761c6247ec2e318c50bce17984c583fa088a209c4af25550de626280210036007c00a840f2caa104c4ee837506f223f44e389d1098a065c4c084af253a213c43d841928fa275247ec417098b104c4ee96db082627744d88491139a267c0548197098a27544c088fd0042006c00f801527ae12bcb2a49b1933e02a426289d511fa065c4c084ab13624f5c4e8499f882627744cf89d109a6065c26290a106de0dcc71889c29363104c26989dc933f267c20989dd06ea0de40cb8981098a275447e84ab23fa21ec89f9163045a104c4ee89c30f164aa44d8499f91fa071c0cb8981098a27542f590a1133e170c91144c58042006c00f8015098a59524a4c37306ea5852262c41313ba23f42ee84c51392135448ec6750e3d13161b9841313ba51444e685dd098a12cc20989dd0ec6065c4c0871d0dbe26c420692ab138d131626289d906e6104c4ee9451139a12cc0cb898109a627443ab81c71a9e47fa262c41313ba177433488612bde2522209c413123a274425584b12dad104e26285c3123a27443a881971302272c20984c50b8624743768197003e14841b9837509ae496c6d64413898a065c4c08a170996270c4e685cf13aa382c47e8413138e4bd45b94e0b923a274450b84cb139a270c0cb89810ea2071c8ff887b109e4a744e384c50b9e10344ea4a17898a170c48e89d10ea2065c4c089cba5ce267c4e680a9017223f40e393d723fe275443d884f142e270a262c9c3139627540cb8981098a4b9c4e68b731a9f21ec4278a17a53a10344e344c58dda247450b848509ae270c2628b73923a533c4e844c5923a274425e8751098a0dbc1ba887d1166541437e4a17923a27444e184bd0ea213141b98375139a496c26589c9142e47fc43e88b30dfa192432896d113b1285e48e89d1139627540e3841911f9272e37686052c82094448e89d1142e12ac05c89ca942f181448e89d10dda4b9c4e684b11396590405c899e9397065c4c085eb0c0a23f485081c7297d247620a891d09a2270c37689d52c82173c4e4836f06ea58da48ec9c30dda5adc4ea96410b9e5b7c4e684b706e641e41de840b138d13161b983750daa5b621b2c4c509210b1e1af924c832f0d9406696d506e6073488289c7017256d493989b1032e51444e682c7133e270c25584d324c62744436887b083201fc4ea891d038613c2163c365220a065cb6d96d506ca44144e381970bba27542f489c30eb65b8a0cbc9cb2c820d9488282c7139a27744e589d50e9e5b544e385e9019a49cc4d880b9133e12ac4e18197082e2742163c365220a272c0e680b92b6a03341a4836f0a360dcc1ba84e31bc205dc0dd873d13865044b2083b700fe09d4163917111ce3b2a4e5c41906c9267e1b7837316e6270a474c2c9042d210e86091fc8aaf073c99a43658aae0d922f6c5ed142e1d6c50f45ed8eaa1d5c5094575839e4cea2abd167252a5b5420d449186e60dd470543f58ece54648c2436586ca274420a96e086cb23f4b6a89c713861494289836f06e20dcc1ba81c72dce12ac24889cd24b626c41b2855713ba1d4436a91ff10fa22cc2ba83f50bda276426589c90cf2194437e83db208917b6b7085992dc20d94b6a89c70aea0fd439696e7095623f40e3855713ba1d448ff887d116621fc433837506e612444e6925b136217b44cf92552d9d17b634888428aeb5b9c25588fd2daa271c0e3855713ba1d448ff887d116621ec1ba83730922273492d89b12dc2137c9b7867b0aea27642f689cb0d12267c2cc88438ed2210c2e191ea90871b5437e864929c117b633d94f08aeb0dc41ba86810cfe267c6e789ca8aaf0dd42488379a17227321b2d6e7095623f40e396d5138e03141b2872707f2213c43d84ec86cb23f4b6a89c713865b9c25580c5038e210c1b283ef0b8612444e696e106ea47fc43d884f07f21cb41bc90b913b90de61ba83730956132c6f089c90e6247ac2b78599265a27621b2d6d5138e23f406289c3038e5b9c255884309222734b7088e906de0dcc1ba9451099637844ee89c90d9a1cc43a891ff10f621f442788b307ee0fe42ab85ed06ca170c1f491eb1fa60edc0708e8c86cb18141b2837306ea0fb437e8379089a1944327888920de224c311857520d91246b7384ab11fa071c27496d5138e270cb7080c511d20d9424283bd28b6170c42183ef07da02b42ee89dd09ae1d449a786d3088a) (ReplayFast.packedGroup 6 0x431c3fb8e111f3a4ef46eb82ab05164012232c37912721064acd436586de3d841b89043002a0d9480a821b04420be47ce905106f2156429981ed0f921f2c863877d1c2209ec2bc436585b623e41b78363869a40c2182c44f1e290bce7b783dd1d710b461ec83e71dcd0b1e1f48ee6832f0a3c16982d10e76599a03ec3dd1d89019629b943e803f3a4474b83db1d4100561b8836f0772239c2f68015003e01f4163819706f2019413e9167131d0196163837906e20dbc1dc88e70b3a17b400a801f0b3e15bc03282f30816105c342890f11e2240416d85e928190bce1b78373120e4abcb2080b9263d01961b8836f0772239c2f6801500ca007a163c37106de0ee4473859d0bda005400f807d04fe0b1cb2082f30b9e286c20b8912858f17b41b8836f0772239c00a801f00fa09fc16382f300cb173403290431d22011c3c18f6080cb0dc41b983db1d2e4184023802d00ca1bd43e581ef1edd0bce2f6837106de0ee44738015003e01f413f8ea120d2414c023802d00ca1bd43e58f7d0a7e07ba163c5ed06e20dbc1dc88e7002a007c03e827b04fe0dcc1639043208e3a440238f61005601943c787e1218e23247088fb31f3a091410e8903069a4052163c37106de0ee447385ed002a007c03e827f05e60dc41b783b911ce17b400a801f06e63dbc7388f6b07b2011c7bc8715058e3dfc29d873885e717b41b8836f0772239c00a801f00fa09fc01c853f03de368c3e88795058e0bc474e947720c90bc61b9837507b2111c83542c78e2a26c203ec52106de0dcc1ba8fd71fda3f9c47e83d91ff23fd494f87151e863fec7318d74803f16742cf856f13d227b4178840b082e1d5416389df11fe137c00f964113ea01f419d827f0c2e3fe445486ef114901f61b78197130a09f4010cfd71ae63d0a00fc9df09be23fc178876506ca279c00f916506f1007e1b98375067609fc7f68fe7091e436a00ac5ed06e20dbc1dc88e70b3a167c2b780210036007c00a875b00fa27b416382f1060a0d8c43f8881117e22ac357861705b611941a5949505c6426c4d082f31249119607f837886c71d6c53d91f506f10c162f6807d06e20dbc1dc88e70b3e27b43ad856f0042006c00f801506c629eca218379124a0c140b0436393ea0b1c43f88bf0d4e192432891b113c50bc62f585e9130a5b544ef42c78cf619fca7889e480fb17b43ad837106de0ee4473859f0ade01f4178947d110222ac1b18611058e173c51242c786e20dbc1dc88e70b3e01f42f6856f06ea0b1c85c8a0c858f0bc4a3e887b109e0b1c4cb8ec7253a243c20789fc858f0bc4a3e888111561d6c1b1861710f621b427496d511da0b1c4fe926313750d8e2f585e913fa5b544cb42f1895612f42578a250922283203ec5ed0eb6239c1b9807d118a220ca678a7b28fa510c1bc84ab095e0bc492c893528a224aa178c37306ea1cc43b384a1141d01f62f6875b11ce0dc41b783b90ade149428985210a360d8c33d872d0d0219fca7889a505e227fc25c947d110222ac30b86110b9e282423282db01fe0de4171827f124e01f4478446586ea1ab432482eb20590bc61b1867b29e219fc2f6875b06e20dbc1dc856f06ea0bc4356864908ca12aca3e93390b9e135450442f18d0219eca78867f134a1cb42f688e706e20dbc1dc856f0a4a144c290851b05b613240cb837913120bc4763892711e2525ca1185cf0ece2822264c67b29e219fc29285130a42146c1719517124d0d8e2f6875b06e20dbc1dc856f06ea1abc35382db0c921324a678a7b290251f41bc81bd095612e41b184650ece2812264c37106de0ee42b785ed0eb61a9c1ba91cd0991240eabb8ed491fb0dbc1b988f59fae0f6c7f344c9910222ac43d85ed0eb60dc41b783b90ade1abc16d86a711fa23d426483db12063f5a264c5ed06e20dbc1dc88e70b3a15bc30885e90bce1324b208ea120d2414c023802d0a760e4c89883808993252424884c9035e27da481c5ed0eb613641b7837306ea0f6c3048dfd11161b346f048f586e20dbc1dc856f0bda1d6c35386af05b623f444088ab10f613641ba88f50b9e0f6c1ef8dfd20963f5c82786091116123c50084d5141d23d61b8836f077215bc2f6875b0d5e0b6c473859f0c2618442f185eb0bd2240c47a840f130e065c6d0949503fa268a47ac75b09d223b447a49038bda13a41b8836f0772239c2ce837301b609fc20d83790812069c1ad48fd8bda0dc41b783731d2e411c8308fe7008e14ec39c827f11f345e41bc45ed86e20dbc1dc88e70b3a167c2b7837306ea27ac50f890311f2242c207841713f617b45098931141612bc1de84eb1d2e411c835906110fe011c45f88fd0d4d24c61b8836f0772239c2ce856f0b3e23e44858417142617b450f890313d60dcca2892e71442132ca678a0310fe1944a3248fd8a76113439c48f993d60dcc47c8a13081627ec47e8fe7077a5b7c50548fd881627ec06280db143e23f44c98197038a254417182df1262058c4d54951832e1d6419d840b13f6137c48186af23ba231445d886b0ffa254450389631262058c4d5813125c21e14143831102ce40444db4963940e0cec4fd84df02564d243c2816703a25b7c0c5941f2a6525461b883751b9e53c423e89ab024606d4aff49038cf619fca9d48fd81b6094c8b390a091f3036c50f89eb06e20dcc1ba84e9038e)) (q (ReplayFast.packedGroup 6 0x78c324922d2c8a0af44b1856f11e6149c13c827b12110af60f482bc8a4f23cc2938dbd05c624b44758ec7125d1c0e47989cf11f63b1c4e9452791e628544868ec714390c463af87570eb6274caf58a1c846326140f1c1e30e0608c470f859d122d08c616d82eb05fe0c0411890a711de0c4419881e9126e245c4cd89b912fa1a0415386490a4e389c20889b491df23cc4d68933144607043ac80b9122209e4291c51506b108c611889ad1266288c0e087592afa14564a8881a88231dbc88a423183ce09242e190a70ea60c4446e881b1032104445982310dfd10460f481e70d9a1b541958919133625444dc4311838a070405c88ea846307a49a041e38e0623bc0f18231131d0af617f82a08463079c1248231060214542918e1f0b361782118c8ef03d2275c15088ef05fe246c47790a712ba23bc4ed8231122e25ac4df42318e9a1b540f382490b8607a446b93410dfd078e47790a713b61c0c479834103c624dc4d786d50172245c47d9549137e030c16d82ff06020bac48d89d7133a04a40df874d0d0225ac40282bd27da09641889449046213644e28411139d25ae0df88832a8610544e741e391de1c0c0f1896b131f24dc4d741e3a14e23bc4ae88ef11e60d040f480c3131e24dc4d7830f06263714aa482ff06020bac48d89d7133a06fc0f1498f926e23bc0f381e91f4e36ec85380a903ca26bc18889172a92263c02f859d044d263e47980c306820bfc175891b133a06fc15992ad01c925ae0f481e503ce3e241878f8a92c731f44e781c312351c0e3818415122d1c0e49b870312d6258a4bec9f1066226ca4b5c96b066225024b1c8ef12891c0e47787031289257605c88fa929b4c248ff47038e06286485380a90ebe23cc05c925112211c0e477897d12c620644598703129a25724bec8f304a656e4b494963a4562572381c753126e079c4b18db50e05258e36a894091df258caa482f9252a459c4ae88f303ce23bc4b0896b04fa071c2f5894d27ae484ca5f494d897a25324b3c75109e523ce47981e503ce502c479897d12ce263c20d431983ca0b6c17f83011236275c98b944300be21fc11388bf23d90ad618c82b3056a468a4c7c1e503ce44724c6c0c52bc9262e0e494be930f09942638731243d12460e2849093070cc4ae4497d81ae1804ae7496791e607940f3911d26d61cd490f84d3122f590cab448f3922e259c4c688f312ef12acb5b496791e612ac48b8983097a12bc4cc898b0ec6177436e871c91e724dc4bb891712ce25f40f395b911e6071420a898d0ebe47fc43e88b30492170c2ee93631331245e48b896f83d20a9a48bc96712fa245c4cc896f066224dc4bb496f9322245c4cc864912ce25f43ae81e7126e25dc4b786d50dfe2364410898711ba071447989898172091a4c3c1e905b60a8249bc1e903ce0bc248bc99103d219a44ca8987122e0a8417f8936930f259c4be81c105c656e4479962b245a26324c2c1e71bb525be2e7898292cf552417c893692c7079c95792b72c86092213bc5fb04ed07c622281f10712592a383c7592bc91c1638387230e09257e3ab941692a31a0440088bf290e4d0c3554949802a199c39d95df27a524fe17c9178927317a44854935a9ba45549b349318c3a1894afb492b8aaa14cc2bd49298a7e14c47a349278d1a15b21a9c7531cb60d4a492cec31fa60fa47f54915977e244ea5b8a4e921f053c73d490b8eba3a92483c5410bc1240e0e09221125124060e3919091ff1da48f548fd8ed24e8a47cc75f25111496344852491e317ac89e953691db1da42cd86c291cf1cf438d48db8ed653aa454c69105ad11d63a891fe8333107c23a8199241d1ce6340873890571b7c8d647f98d020b7c35547ad9ffa43347f4479fa0ae3b7c1f090488f1f4d8c90391ce8e730b84a8746f58daa0724977423189be08c2377c67f11b63baa2f6c2e30382578a292c41f2965148671c86288a37070caa14513838e480a264c28f0541128617f82a8892b215440a83bd2ab248e2152c28f054908c62f78230892317a424a43638c660d8a247c1cb030e06b40af446586121dea1bec7532bc90de63ae827b0c2d0dd63a986fc86e71b4c3a9870086e31a449ab436f83661d221b2c69105a50d8e084830f051a1fe48b642f182ea0ca2168c1dd0a7216949a381ee858f071c9e384ec823f4c7c163904707c63b6a00dcef105a2411c1f08eda802b00541b7837306ea006c1788f6f1eee0d8c75c83651e860f6c7be82451dfa59e479b80370206047c04a85ad0f5a43c43f0882b277208cc8f78f3304a63dec10f91d086cb0bc400d8365006e3bf21b2c2f106ea3ddc00d836f1dfa59e408187b086c70dcc1788f6f011a006c1ee803306c60d941be436386e60bc47b7808d00360f7401983751eee14841b79195089a3de47bf836306fe0d96417879f01610d8e29b85311efa3dec38a929e85e3006c6c28d810fa220b49fd82f11b021f2c3be84450a4a14841b7837106ea26c4b66836307b658dc38a88cf253e1a7c1b2844f20c64de483e43659e364de4792436386e60dd4835844f1e390b1e1ed82c685170f74779401b86de3f5c1b78f61002a017c1b2801b03aa459c8cd81d9267e4cf41748967127e245498b895e80370dbc1bc836306de40541ba836f20960dc482180150036146c2328253076e414429981ed0f92) (q (ReplayFast.packedGroup 6 0x139c7018a090762391420d93ab0a66181450fc7cb0efa355a4adcd651b56036c4ad8e0314120ec43c08e4492b7036c6b28dab0a7e4e7c4ad8db6943b00ac9d84a1ba36a0b623d8c1010f6128661f48d72806700cc1c04a178fc24e023d8c0370f6106ce01a928e835712ac0d581b30315285655884b11551284e65a84b1197928465d484b11741283e5068cff1a0a12d46794a0d941a12ec2568d00941b33e42588cf0941704ac9ae44e389c6139c7124a099c2e0e9c7014a07897a31223edc68d0d161d0405b93648c671a2497089fd08ee18cc3ed8e10940b12f496f4a03818a17bc13c82609403070453e49ff93e21b1240ac9831375066646b881511a6219c0cc49fd8d1252ca4fdc331104527de01d92ca93eb12f441149f18cda197429449ed84f22d724f5c4bd238927a63a785cf25f11e663cc938293cf071c07549e38b9e22c24eec42b08f9265e094812b0acd2566054818892ab25140ae482b8866119a02ac05900a9164e2c985870a5106060c086e92a151e2e0c086e926b210fc19644d3897a13c2118d50d051e25741184493a3ea2e3c25584d3099a2f1c5e28b9f039225645e484f110f621b43c58b5b256a124c4aa8b7e8f1747d45c784d3178e07245cf84ab12b22f242788881115621ec41582db0ebe13642668bc506761e2c2f5837914a215bc0e680b923ce2dfc36b888b0cf61a8cb408bca892747d45c784d3178e07242558959179213c443d886d10560b6c2668bc509aa2ee406b92b50c022dfc0b786d72492124c1dd841d08120e9c1d6899f02c219a457682e31795256625591f5171e134c5e3875f03922e7c8ff887b10da213c2668bc5081a2eb4931929d16fe4ad45ad4957839645a40c3482ba3ea2e3c2698bc703921d7c25589dd10561c4438a91ff10fe22fc8fa8b8f12ae25645e496a104f607345ad91af017256d4991806b00ea008a4acc64912ae25645e586ad0ade47ac20c89e316b5256633286590b321bca4aad263175920ae2698bc723ea2e3c4ee882b132e2dfa415c4cd178a13545dc91f5171e134c5e393f110f621b45cf84ab24c62eb4415840f2d4120ae2698bc7173e12ac415478b92aa25643c5812d16fd279606a8022833f067c0aa49e384f229424efc177099a447a415d1f5171e244443d886d0ec6472c5e2882b16fe498c2068bac93bb12ac96f49978696255c4ee8a512d4209e44cb927d16b527761af924d16b609ec20c8bc893b70b7cabe49d9899605dc88f49d7817602d40a04653838e4812144c53d0512194a1dfc3bf0725275628e85610abe017401149d38bde563224ac4b70bd212524e8c74f0b9e4bea4e7c7410e6a1b0a41cc1dd275115fe26184f9034a4c122bec4bd2d89159e41c81fa89f715fc27d857c8ac7158c2b349cda1ba38424e5c41f2d91005600a933093930054b4249c7802a5af24e2c0152ce5270e00a955a937f0054b6549bb802a4ba24dcc01524d1163600a858c936f00546b349b5802a555232dc0150cb526ce00a962293630054b1943cd802a0f324d7c0152c251a4e00a86928de70054379417f802a05fa4d6c0152c7126ae00a95d2935300549594121802a04824d3c0152bbd269600a95ba93470054af849a1802a497a4cec0152b8502de00a80b6933700546e94999802a44aa4cbc0151bcd265600a93de932700548cf45f9802a17e24c8c01525b5032e00a80ca931f005493f4985802a4cca4c1c0151dd102ce00a80b292fb005485a496f802a46f24b5c015220d258e00a8ef68f4f00543d34165802a05924b0c01522851b6e00a86da92bb005485e4945802a42ea0a0c0150281008e00a80228a5300542944941896e17a42e7874f0da6125446b86fc819f43846ae949b019d24de0958ed08937190424d8442926717bc8a0436583d207941778364925f35dc185436f83620dba3c7c7530f1d1c0e28887028a4f1d3c2934319838a0c62496c7531305246e3a9936286f317ac1bc4919839258aa48bc27f231924463af8a7a921b1904b2b479d8bee1e72484c1c92c6924160e295e2920304ecb1d48fb8ebe54d247bc01504a623cc8e9439785c20e5a477c33f289123ae0e395468e071464aa2452784fa4afa28ac4dd25d90af63a994d485670354ac7425d85ba4db212dd21728a908c639d82d883c708c4adc81e323ea096c479825d04f209f44e9425dab2623ca12dc1e70492170c12382b311e607947d48f8f04ba096c48488fb2b4a078c0e4922d1209096e0f1825b038e071415e425b83ca0acc7c781e71f5202a40f1825b0a2a1d6c3ae82bc8a2b078c4e9875f245a284212dc8f304b60974159919924a2274a159d5b903c62614159431984f20d62159c1e323ea0aca188c75b12010af691689ce8567149c0f188f304a6079491682b30e4a35f470f8227057a0c44175805f10f255fc98b83a88623078c0f4866906020a8a187d44305c2254443f42b38a2a078c91685270566273c18889451c3e0bac18c899c8567078c91681e903ce47040f287031c3e089c15e82db05d6017c4b1955d10361ee447581e903ca079c7d78fbb1f260c3c15989b5264e2462475c9a72c5623da381c1e303d2079c8e08faf1f760c3c4a0451583c648b44e98961142207a415082bd125e1d7c16d830105d647ec50e85151351149e0f481e30a4e19a4153452792de078c916856f0e06) (ReplayFast.packedGroup 6 0x26fe3b189bf0c5217c465453318146090a996c46702224f2a993c663016d476e8ed846ea62b1da498a531fa71a0a9a3a4c1050e914c568838628a5931d44964468b8ed2441c36086290d161a3405b5309897a12e466541218242138a724ce4920294c0607b80f30375139627284e2a5f71da44df52f58c720452977c9a3230a1c2427140a5814a0f4a273c4e705394bb62c7852887073f5c1c18f42a2d305dc8b452e99e0a4b9e7a192db9b0a3f5a969c1050d654b2e36e84e2a2d306c41b7817522d10d5e8e18356a20f17c42f9910696932d2415352bfa71207ba4e7c5f10be6273a95bc1f5042622b609788ac85a30dac16852b3854e4ab621f899ea4ff1ad493f4327864e043c14e529f868e257401181bb021e0b6294cc17f2c214a5e15391e705394a265be8bbd171a27ec5e1527f977227c293ecaf117260b745b74e2592d63892934ccb1296233ca92fc28f29cd49665f08af717322f0c5e6925585c65782926caa90cf1120e24195fd0a5110be09e842ea13b1a5c84e5249974e2b9c5b49317174536ae1488daa874b078c4e2871880b3016409c83a48fab15543ea8dd4a4830444235523980721554701522b92ba251418552218a1a146433c521380fe2382903c14112ba474a902c3470a524114510951aa21f2e245d18b9b221e2d52901c769137e2c6c31486c30be227c2900cea121163df43c09068a3df2b9c5d18ba71b1e2e228f6c1430d365ac28edc49b08d5474e2ae869ca3a3540c8d34d898d1e051269acb1b1c3132a64e2941c967734d468c8ca925563132587cb3b18de2c3c5904c6f98de36228e7c2e1148947368229252a39706d4ab351c1836a439413a51bda60243aa8cad04505b117062e085289f874654111442f885e11f221cd37308723f0a89cca23227146c65c186d517b5467e08284e28a7f1d5c3a68d408a7714ec29f94f51f0d466e235899f2cb5466604e8408a32b158453e518f829e046a8c6c3d920e9428637186e71369139e1a284e309ce42828c2c9a30d8111b69c6846ca2d32ee437551658ec618a28aac68d043123f64d188fca2a70414898465b8be2196ca96514fa3ae086207cc1a9037203e28a4cd6f0421450e0e68188a28322b453e513d844e08ac1758e9aa2634114271512f85de27c4361512ba83a448e1a4827104e6014c85c4e59802e396288cd2e50835444e2ff85fb220f27c4a0e50e38fc60ee286dc69105de5a0285ec25311e60d242718275208a15a410b50bb85ba2dd285cc8ad042d330e6618cb1095e331285bc115004542d621b84d6a15f2a5c51a82dd14f1429e2d890a18dc614a272cc00f1cb1139627286970a513b5676a8ce2a13b0e7c2b64f8f955e28c454a825d14ed31866308f8f19b5426e1dc840d23a942660e18a2ea0f3520c6324eef8692158c8a44eab889e11647774ea98222460a753cea71d561134754506f98b24b4c65b4c6f98de0b8462c506d998e2d0c16e8c76a0af116422b904ea08b1a6434a8528894f05fc253502d84a623cc2ff85fb0cb650727fec76104a623cc35a8b73138916ee2dd84e29fd3423c8294fe38d6a1aec2714fa98b6a14a27d3cf611dfa11547bc4f8f85c22caa7c5c1e30db63a327c4c09f01b13bde0e5818697e72fcc16e8b0a8f2f00a43cb4ef1820a06ea765cecb1d413bae746873b2d013ba6870811e9dab31941708b3091d315a44744ed183c6266e3b1899b0c513b2e0a78f269d8707d40978a21059a2ee42944ea5a3aa0ee274dd3a507713a363348e638ec21c6272dc217135225740dd4e59803226aa729c1af034e062a726c73b0e621b0a722c185030606ea365c6cb2226135a71ed217083538b65548a21054d389e5578aa50ca22ac2712c1450375387e33182a89c2f1c3c5544e138812106a6f4c0390a7e37a2705c21b2481380e2988e129bcf05640ab8aec9bbb05640ab81ba9bb70bac9d249cf93e2273a6ebc8ad0431374e70c86c70a8e268a6e7c295004537164d481ba9b7b0d1414a8aed004536ee4a291229693042c0a24b17a70e2c5c5a44c73997e0b746394db7828211f21b6c36906da3f8a5adc27916b536d64d784a698df0b741718c6e9b5704ec08a4da38b2214a26d0c7690b3647aa6c7d443225e576a6bdce350ab51a4e349932e9aeb1ccc27c4d6f80ae014c0dd4d678dbe1c6a6b2c663138d353e05181ba9a030c04363499585d62652678c3d507a616ec25247a78f4e241a63ec2692ac131261d684809797561473841ab8a7207b202ac1ab00a927de0d589f68ac706ac2b14931835624c25e2c1ab29a52ee60d5969c975b06acb5c4b9f83565afa5bfc1ab2cdd2dce0d59624887b06ac21e44838356120a576c1ab2a9918f60d5863c955306acafb4a7d8356426253dc1ab2b2128960d59600944706ac9f746cb83561b2a510c1ab252d28660d59314822306ac0884a0983564a624b5c1ab23b509b60d5826c92b706ac4b548ad8356463a417c1ab216d1d260d591528d6706ac35944e783564462271c1ab0e9106ee0d581ba89c3461433c41ab89c606ac7168d8f089e139c6d541ab89c20edc72284e3035638f472c914f1ca6363c6ee845923de22b441744e79b0a138e70183b309c335946d584e109ce256c5048a211c8a106c3118e4d143235cc6bd83db09c5288629f84e109ce4eb49d587cb0efa35bc20d4a0989c2)))) (q (q (ReplayFast.packedGroup 6 0x50f45b648e99a360e0c17e82ef05163f5403583b701e650743a282752cfe23a48c995952d453f5668d838305fa0a2cb464f738ec24bba7b8c1e702264e347b6c23d00453d8e3348cee9ebf091c2da89069dd31aec93f4eb7a1a64de2710ce2105410e0e1c182470b6a3adc07f828b2b0e0aa224dc49b05393b7e13e8b4e9d7b4fdc5ee482f8ece20bc8ba4ebb930609d275bc38305d20e0c8b3805f249120be3b3879f06864dc4841882f257a2dfc38482a69d6b1d14759d67f245e0d7c2f04eaf85c62f72756d3071321126e105849a87070ecc1c14e2f841614a21c1c3832b3e39221c1ce2f082e0e0a717c28b1ac35a3468dc3b3004133beac38b358b6a091a413c51f10e51e7e00991968d3311bc23584c308850e0e185834705b60a2c0f183830a8e091c2da90450b6a08b42a395870e1e1c2433084e306be26e42fc968d221d0e0e0f186990bb20c2c2ef9045068e0a2c3cf835f173e0ecc1c18745019a454413a43839ff63fd47eb845307051e7e376828b2d1a3fec7a18f070042453401e83891fda11740c7469986160b6c145805f048e16d42f085110a920eb497882a7052210849d886988937099c4e34483a22e15ac12d4421888a4ab21f0c1e326290a2e128824708320eb48bf8421076e16d42ed81e30c4a0f848c289311346508c02f84150766103402780850026009405b854f1ba60b6c34f90e105fa19bc24d91830f3e120cb3c928f20e60a2c828448380be106420a83b70766103412383e10d3e16d40f18dd305b60eb48bf84210bb618948c289311346508c05b854f009e021401282fd0cde126c00991830f3e438430284831e9a4a3c7b0479f8d3259e46b9928f20a11a666588cf319de24dc59a449b88320edc12385b50bb6078c31283e1230a45fc2108931075a268ca11849b1fe613fe0d6933e8937078c2da82ef1ba5120e6c288271c5d0f8620c917f0842176c2ee861d0c4a0ecc1f0966109064934222849b11c259c224dc247083245fc210861d0bb618942ee8483249a24c41f085b5076e0eb40f1904509c6508ca048ee889070aa41f0c247083245fc21085db0bba16d430e8625076e10541d681e300be3aec498829f249a111468d830b06964a4c0d181a5090649241f0917528464dfc12143e1848e10648bf84210bba16d4312840d21c20ecc1db8605009e42e49b8808504a608dc00980250dd612143cf83e11ac21a6478c8f651dbe126c27f904c9ac33ab47b043e19b0a0f8424d8d611c5f3ad41ee8ebc9ac314c4759838107ba20947578eb710b235823cfce2f1c62126c3cf8ec11e7e13fc7ea4d1b848e10648bf84210c3a176c31285dd1d76493422281e3126202dc14f85b5081a43841d983b7075a4bc417490451a36508c009820b048606042218f5f1e9a0bcc7b08f17200614cc9e442f39b0a0bca3cfcd850f3e3d027afd69707053aee75d830b0c4a47927a6cf7b1b0a414275dc247083245fc21085db0b6a187431283b7075a078c82291511c5a508a75ad0491b0a3dca413c531104d3ace7af8f6d1e9a14c496a83809d5b14cc1414827904e0e023cfcd8507ba3ab234cc3e11b0a1e7a1f0c6991d6a3d8c1f08eb29d6b0f641ee8eba8d333ad47af83e71ee11a560f189a10d2a1a64893c0b7163501f67f3807d1fad16b68939014877f01242d683bea67f06940c349cb8eb2272a0ccc4b503314ce63a693389393078c4e449c783c6271a2d4c1c10b5126b60f189ac8cb717cc32d47a78b621e9a4e8c4b713a11fe63ac87f89057132c41549bba6d626ea4dcc1e3137126de28789b68e07147c381498f83c6263a4b1c1e312c51b8e371933e8a7f1d5429f4d678ece359a193c643064d0f5e24c845d0a1e0f5c00e85110881519603d807128b7078c01148ad83ea22b20fcc1df03f123c613d88f0a6730b84a8e45098eaa4ce2211c509084516a62f585a8a8af0784a2b40fd867e03f2a2ac1792be5262e2f4898aa89309fcae6543fa9de4bc227fc03509fd29ee2d78a7a930b54244c24fc79dfe3efc79d95251f8d48e67fb8f431fae48e47c941b38aaa06ca4fbc185030627daa11c5db03c602dc4b7856c9a370c2c20c917f03c60214915804b009e43ac68d540d997632f43288cb0a8134544133820b1ac945fe008917ea7e316fc94c8014a7df072c8d78dbaa7bf02d401153d3a09e415422b8f16a78f4e3411f94ec8b83078c2e050d98ee243629dec2992d1e04529dcd2b327594ec6235846f0996110a9d6cb8d149e09e45ac52f58c764bd29d4ccdd196e12fc66253a397d21d446714bc185aa54244ae4aeb97822e341718aeaa73f2e4c5ec82e315e1346eb588576995734dc68d8c4f255632aa935c74d24d52686a8489a0a71312a422e8db498c30b8c16f8b18962b2c5463053878fb638625b5cbc116d62e3280fc3db203d4dce94c81baa6db043c0dd4ee9848e4db42bb4bbb96fa2eec5d58b5908262ef24ffcee9049516365d1942d171116062c086210bae16344ff536d864a0a829b1c5d71ba54d760088576a17742ec57b5341852a0ca299fc297065549b6198926ca67b1b54936c75324d940de81b904107b640c264fcd27193e0cc466251c38ea6470c46e533b845e38b2236c46d054d4cd628f85bd23a6138a8e8d1d11b953b6e82890551db63d8429780308b8325bc2e05333897632f2654c1c31641) (ReplayFast.packedGroup 6 0x16e42de86b29db73a3439d89529d931a5414e4ec1838255726b7cd6f247d3afe3f194532bb1396687d87e308f611f42b494529c6317ac9114df7a3c2063a6d3c1010206402213bcded04ed249e3348da68d771aec55489269a0b4144792844f20f90e0e2de83829933326465c83311a112a3656b83311519325e65b8c97066234126b5c5331ad51b866f0925b0dc20a7263acbb9120d27de0948c7484ef145c8c98276924f1bac7f148a98bb23dca378d0052096411c1b18fb28d1745a40c340f393062e7a042c2930de101aeac387751771014614796672d6101361db804c809f05fc254404d80d602e402695eb01e50136035803b01e61a2c042804d009e0144a25892711521e7c0f191710d8e19744f882a1053a08fc989468b80d600ec04283b300a203cc0f1804f015208bc4fb8d611bee0f84883868b0ed2249c93f4e258cde11ba6fbc1e300d600ec7ea91131af9371e989829c96db2e3447c8bbc809f01ac01d804f01ea0212079c3b301e5223601b888c9357008c34ac10b26d903ce07980b900d503ce079806b22ce0d0c01d808500960134028805f252a47948bc81cf23ea27dc3a587330e6a0b6c17481bb083631240bb8409265a42ac21e850f0a3e19e48cd899f16d910861a388e11b8d03ce21089ab00d602a411780f311c227dc7889671204e115480a40f380d600ec042804f009a45fc16b869501e526ae210959d068e26aa4d9c1c50a4d26ae6fb806a88433894035803b010a0134027830b258a01ac01d8085009e01449788347009a1e7c0f189f708424ec49e5829f0cee05dc4d5944726a226cc39986f2884301ac01d808500a24bc471889ab122a0a7c2104e31809e012c02892f1009a078c87593b9053e511c9a891269c4b01ac18583471bef27dc6b0cf071fae3fd47a184551b092d263b59658916f4fd428f88b6966b3c1c22a8ff48d3311bc26788270d3126e6116930a924b131c039487390e6249249ecf3d1b0a3f2249dd69115e5227e3b392ca8b77548455445b78b6e16ea417c4371b2116b601e8e0e893707348f343ff85b61b1a1c1c6df04850d7e2de85b91fc501ae1d9806a85872cd42f042a389a2063a145c72b24dd021e5dc85e080fb1d8438d406b84a201ac04380ff058501d61d68e1280d70944043828b076e20bc03e840f01ee01f420b83ff0516078c1d6806b00ea021c1c182470b6a126c9098eaf273e0d1c97890030eb613641518291051e008c11c80a32602006cabc82cf09560d341af84eb172e2d4c5bb8b99171e21ec2f5951489370a2c0438383093616b4154449b848e16d4ac443ffa21e01f207bd0e1048d01f6043828b22fe1e7c03e8d7d01ee37dc1ff954f0802485c92582a9054233bc330849a81ef0a2c1db808701ee20be7b186c68b5b1c5400d40f780fa021c1c180f70b5901f61db808707060a2c03e882f2d761b1c334938a905f0e0c043807d22fe37dc20083ff2ca216cc16185df0dba20bc2bb81812b3920be72c90bd0e1e0aa2161c28b19de0aa207bc2470b6a0a2c6be834903c623844dc82a881e71d047ea40afaa9e3ad2043c251075a03dc17482fd06860e0c14582c301b601d4035910503b24abc9b8964f015e091c8ae8cef0b6a1ccc39880f30bc24fc4295882f010e00740518e2508e23b6c49d83dd1d723afc77281ed278a227a49dcf6f00623b9a417c0230aee4cbc088829502f22d2408a42c3905e03dc17482fd0516017c8bf893d1bee091c8b3941b08020b0c49d493da2fe20bc1d680f705d20bf4145805f22ce106c390893b9d7a15dc6b0969f2d224c5ca218a45127a24ec0968b4e905f0e0c41790ba90e73b049508ec8905f0e0c86980f705160ba41c1917f048e459c20d807d2ca20ffc20082c30aee38dc14f92e8858716d413a882f2d46464a07bc25105160b0c7b18e3105de0edc439807500d603dc4d6487385161e7c4398d7ca1a7434c1234f738bbe3dca760c3db1d8138c61c190bb05160b0c7b192e890e70d24a0e82a7048e16d411b8b7f053a1d8443942c3870638c403a806b081e27fc145830b03c6091c2da900305850d7e1af8b9ea0070d1c2a38cef0e1e1c24822835f09c50b0e07980f7068e0a9c8a882c3058a4c04051929e9c630a2c71883ad06161e7c1288d7d25e244c420d92e504164544801866119dd44c66be81e3068e091c11d91751373151c677870f0e1226e48985175854e0a4c2108699122938c6718910f848e0e0c869c40f21c201f27f9cfd71e863fcc6c24e31870642ec8bf83830516434c2058df71c624ba438a8ceea1a70c2c12385b522fe078c1a3828b0836434c2a38cef0cc21c3c38485f92261434e8a882a725ca5ab2760c3e31d8142ee7eb8ec507d23fe285cd0bb17310c8e19187c58f8a0a72717c23b1c5d420e3488984a09b2de45c4833117513abe5798eaf172941268288f2508b242325b6cb6d17793ad66f68e371b9535865b88bd7262e2bca4d5c9ab1af90e0e1c1825093571e7c8bf808513561d04a234d1b86622e0a5e1cae306622bda5bec8e9171a50b45de45a996aa2e245d28ae70b522da2474cb7d171a0cc45e143839a360e0c474857505160edc36396bb0cd23584ac385b51d6935861c188e9051615d46b0500383c6579c390841a9fe73fec7eb84531fe923a61c1828b1ec623a27ead17f0f3e26ac6be4b6da3e2)) (q (ReplayFast.packedGroup 6 0x33cc88382f301f64f2478b401b8836197c4c4824503ce0b6c1dc910f273a0e6420189c324b64e9c70b801b0e2638b200dd2b30035496e11392e5249735f4aa949ab83ea04bc0f3826703fe08e44d5465f9312079c2da865f221e270c38182a6a493209c43485472bce2cbc2044ee9a21a1022759c8691dd235224c4c9891d65490e05a922f8176008a759c247015208bc91782271d66078c4348fcb1afa4ba47748d49088a4b9a91fcd851e8548c605a80bb1f9d01ae0fa812f059201ac8a8522f8772106c90b8dda9d67091c05c8eb3044e078c7e5922f1d113ace2ef8eb2a05b1c24387866124453ace1dc8ddb242e3acc20d4ddb9bb6445a7e7c1cb12a93f2e90b940b08353cf645a8e5f2b32568273acf3d1f9e39d47e58d83a756011c6c14f5d89aa063a7abd419270529f611382f514f93cc65a08a41166212445a54405880a0ee2758c2ef21c53a266be92e89cdb40b41384dcd91ee09ca5dccbb907711e26ada8e3c80673ac46e68f5d1e623d5c7368dd50f1200ca6e6cdcd20ba3a22752c40b1d49159688b82110aca014c20450dd8fc648c48ea503593ca10227cbc5eb11213b4e991929693cb03444f24bb99772569c2714e8983de36143e490351f2e55c4744465fa21e197a473c73511cd377e6ea90dd1bbd3ac67588d851da532063408dc298f731ec64086891a6548be330910f1385488e45689c28c831c3432096a886a70cc41a95213854e35ec4cf520b944646e28e3c1c5238d006e00d8cf28e37078c2ef86db0e3547868f084b9095a32d2902c95d05b14176b26853d0a664172819d53d26cd3d6e7ad8d852065286e8228a1aa3e333e465883311925139639984e49a372f6c68d8b92a3c351fc65b51c78bd622c28dec4b9266546660bb84a299e733cc67a8cb112322a92887d10f0771139639d874109c945268eb8210a21f0e6c20d43278426452419388aca21717a46ce4f4f9eee3cdc7b783631e9d441e1798f60806759340195025a1ba07ea790c303009929ee53d89069a6331fc4fe8d308e871cec3a0874309c93ae675c8f6107ba3dba771c2ed00993b661a4841b1db21c826bdcd7b27193b662d9840126e5029e053832504852f1658e8331167924ce65b8c21155624cc67545d3830a060c5e2437f86fe174a45ac8b5238e3c842268f189d5726bc254413f82c204fa753cba32d2a2e7271bcea71d563b647714a099412441c71b4f739ee6255a38cc6db0e3106ee02a81bb013e008a80fd04524853dce05d80b5128a46226a7c09f1a9d38de5048f729993442c767468b81865792321c4192d2d16de63c82dd199108a617082e318b904fe09f822903c64d8c09f901e8b0332f463882dd16790d5e3a9835685af296c5248331148d0b4e71b84d684ab16dc89a413f8452078c2c082290b3604fa114d02503c6095432182292cc223842eb85db208a0b4c149896f05ae06942ee91970c4a1a2a812d01f0c8709540f196610446238409f85830b1e186c31085d7016e481482291530c8646f204bc0972331404e3a88ed488430d0c2104a8d948a296c52c8a2714aa1d341874901951a2a6a12ac605204a404c12a8901081a4384a0250138c0a443a480d0250c0a240488782559d0e3e5480a902904aa404a887cfbf1f1a3f1479d8929296924061228900a05f29545248a5b13f6291a812c623120102be05380ae9203240480f5021949250b452a4901844624024e6c9cd2509407e114813ea03312f4964437f90520dfa809c531289d3c4e20690e09c6b4c4c71a95c69dbb3b7480983e5203d3b7680c902f07b240826e7c43327c92d5e5c692df17790cbe45d86a686573c4c812417d82fa373c19541ad82fa0cac14a832f004606b40d7805c827f04fc48083b92136475c88b87e30bee3ec44c886718176010209fc161082a240458d8e1908320ee4206838b0ce2443c9b482d7034a06d409f93ff21d63b747e4959f273e18a40e3874b09e621ec440884f217e5a948c28fd71ff20fa45ab510facc22382338c40d221d197e32f86710a5146ce14e938d27a92d5e4f3934d01862d5a8cbc0bb232d404e80b83df2025464e0f186db23592f0e5e18ae4a1a7434c5134b5b96b62e3a8c2d0d305c64572480c415120145d65549618a24f17dc756511383c638bc90c5107847e14a2480c1610b322402869cae504f22b7a480d113081a0ec430f86271202434c082966111c2160c2c790bd03c6138c88392050b7a0922869d66122ea567a47ac8f51ff1240688996612b3e23841d8840d08323f249cf8901230a449c869915d0f2221fc45f89ff2cc223849cf856f2325466e8708248a3271d5c8c99197816a26828c9c67b2d5e1a9a8c2d1132cc2567c1d8840d22eb02ec4ff515d972e09e45b051319b0a414a893cff921763f5c29b83db07ca3f9c7fa9147093241c478391b31fd9444e20683b1221f40548158f531c9240246c283db07ca407481391470932592a883c5f7260e261400e8990a1a717dc4dd50bd859a0a82807c5392b024afa7a8d00f1ae63d427f5c3d91fd53b960f38ee513e142ae0d3920a9c5338a452c4e778d22191a735ce6b1b0a39da838cfc1121f243c7835009a9f23922801ca230a513f561ed90709f93289c52c82e314913dce94085289a8f15846a3435ba71a0a820d1c1a306b53d8e27185630d393b9ea8d91809dcb) (q (ReplayFast.packedGroup 6 0x4a9499793ca84df0bac13784d108d909be12380b503a2459c9098c5f04de0a9c14e80190d2a102c06c42fd88be4e4a0ecd22d00f903260db830a80fb032405c800700fa0bf4003807d120e16c42a08b2f0e92001c03e80c90176593c175877503731504597938b03c60eac20d8409034e06d40dc89e503b24a9421790b508f90bf61a182f914f5076641391d318e903e692282748193001c03e8f5e813f1c9447d848880fb027c3b3836100fa4abc0d3800705f20bf41a18541237217f42af855d113e3ba420d407d813e1d9c1a18007019201f4384913880fb001c04f80c901f21d9c38d855f11ce01f46b392af03b2106a03ec541236a1e9c35e807c81f3032404f87670686001c3868a2305fa46e2064c2f9013f17640038541013e56cc05c955f03c603e4a0380c9214a15dc386871314465114504426d820a3aa2109c4450de1027e2ec800703c6027c36f931329f60914109826d052e164a136c3450a8246e42fe855d173d084e04f81e3000e162ca3489c2813f027c0f1800704261af435f86b7134e01f434980a9048a06140c1822f04da3f2c744426da1ca09b46b74693800e078c04f8213134e1af403e824727b2106c1d587212495084e0f1854122d646e42fe855f0836076405a80bb24563f3c159830b00460a449a841d9a5ca091c2bb821303b112263928ad910f20c3c1d4409f800e15042ec81e30b16270c2cf821d03c615bc20d83ab25ca027c05a80bb0d260b6c17f866125d21c9456c8ad3091221e204fc21d08364b941d5859f048e15dc109809f08121e260a9955284df37fc6c28d988427536c6e541d9813e102200dcc5f25d1001e0039167003506464348789042503c639594be819723dc137404384d22642020c2970aed006e003801b255e209c43481d92cbe078c1a180412b0e33bcaf38d49053e168c2da844501e2036c0f186f11e9e3d340888cf3008602ca020c00700360a9c05c910503c6091c02081910b6a027c06582950485100e98f846a8037001c17d801b0a8e078c00383430806209cac3938b165e168c2d885b52bd60a7c17c82e91d6611141a1841b151a485c1dc83991ec61d2c7a78327247d100e003801b03c60d0c20d83b9221e100c70b89c2991709c41228ed28c2b3cbc6c28f90880b3eac6c28f34864f3af40ae893b061e5ad20aecedf16e1006e1dc841b073a0ff41cc84050036209c003834323ca073c398815d039e078c1a18ea91bee378405d84d713525b1a0aed241276101663aa8614803747d4003c327000e006c0eb83b908161a64434805902b91a6638a91a4864f006c20b80070036359419382271afa075c2e182db02ba322c78281330d322d645278b8d238e2efa193cd650036001c0fa812f03ae0bfc1768a190eca0c9c1534b9f973e063a6b2c0071aca35dc122924504dd35de0f1801b000e075c12382391aed35966b2800705da438a6bbc04112a93596a6b800691d33f947fb87d71cf50ae65a18a3504fe2c92151cd4519c609fc56e403384fe32c2003c007057238dcb21801b006602a4ac385b10a8e2cbc9c58227053e08bc7f18eb3061635dc0e8826509a201ae95293ca80673594003c01b082e0ae40038227006635f41228e372c86006c11380b501763f340359313046256fc185406b9e0a23a4268846e80670ae400382451c6e590ca17826f04e206d40698741044e507418582d9052248ba003c01b082e3cdc0038d7d1c6e209c00d82db048e08b40e892c705464c8c03584411e1d001e71b88271e6e0ae4b21801b136e17842958247046e074496382a32646110476982ab000e3c3c4748032800f001c48a4f6f861648ac16c4f378572089a6b2ce3719dd33ce6c2965d1ce12866434882704320064029805703a22864a3649c7a22e0ee215cccf31aca151c15c81f5025e38dc00d83b91d4a21a43f1869b104e021c72989c69d631dac17795bf2255021e27a80869acb0ae475882b920b5324e7ac8d8520610ae6100825303ea04bc71b964300363a9441382b919263accac3829f1aca579c22285a30476119cafd80251e6e3d3e78490311ec23ecc823956320091ec61ec87b09e6f3d342988f3699270ae471b801b104e07f4153884b19260a740878e4183a2062a649d27524e213e2425c245031d0ae671b8827040207d4097964305723accac3829f08be579c222823b0de10ae600d84f709ea12ac7528e37104e102c20b81fd03fe094c0fa96430b860b6c88a84c71c823b4c0548245016a02ec4eb802324260a9c1438d7b052a11fc33d82b88fff20143ff884b11660fc467c91f1192655ec67a42b9a5d23c2401882b9100a212c79e903107e247c279ed64d006e3cda378cf3d1b0a1bc48184f3d9e9e3d62460cf091e6e3d8482a8fb31182411a79bcd8507023dbca158f369e133bf46c28f169cbb485c6f68720888f3c247f684471fad38de916801a931300b401b8e5c8037262412295af003533ce6ed83b881c323a449e401b9312006c9ce83b88063317453c827f18ed001ead08e371cbe038479e80070061197e5ed8b9917c2363c57b401b9312091432f801b249501ae5ac8b8d177e4c2c527401b8772197c00d91190fc60bbc035465f85d62624113801b0b6a09140f382db0772475c2b58ddb0472099c32f8d6500820a9c7b8846a8cbf1784ac3841b0a560e6402092b30046) (ReplayFast.packedGroup 6 0x41144cc452b8e66310a267caaf04fe341a1dfc7550c210e7e102822485b30e7c23d42c59a72107c69942c38f92154c3f08fad11923f8214dcab1197a09fc68442179ca609ca0c8ce5306c5021e043819083af1a7c0d6c8e91e8506460f1804126ea50744548869000e152418082ef036e4f742f085b5104e56fc0c882130606170c12392d1054e06b42349313271906b615393752b7e12ac01f80a903c60ddc1d385a9035a0fc414e884d0032042c0c286950f56174c05e83f31cea0b5c5e181bf01d506460208301032235f20dbc5e110d2209c4db95f9139106461a482ef0602078c00381b707625074adf819111524b44122962f10d211a41538e6d1d7e48ec72a41b783c6001c1d8819125a2091490b941e83230d2410982ef0602001c2a4941d1152178443488270b6a26dc4e48eb1034e0642079cf071ff6115c7fa4041800e0ecc0204085a2de3bda020c00707620104153808505da001c2a483a7036e49148b78ef7048a03ccb178b2f0bc2209c20485b1259a0a7420d81d70d2903ce8be938d01e504ee3f187210ac9032e1d983b1044d021604280878762001a042c0cb0616021402080070e8e0e1c2a48b2f2c5e0d1c1538291058a11b404384692c523952042c041019601341858007010a15240f185d9208a0aac8a8813a810b001c065830b03c601046be8549070e454404282a713060a444dd413b83c60e9c09d82c3099e239c2b6413b874e106c1f983be8197032c134800681e7135423440cb85d603cc065922d143103ce1758041000e032c0798245054e0e1c2a482172c5e2cbc434813a842f135423492a9271903ce2a480f3048d04ee10c801908d903ce2da8f5d0bc1032e02081e3000e15241a4821703fa089c4db80cb0bc2411409d82d902260a6c0798468842f001c10b82698766089a10bc201000e152402081e3042e09a4122921705862cbc13981af034e507c0c542c38eca1b6c53f426983c6001c2a48349048e16d413485e10a521d947164217842e091471e421783fe078c29540418f120bb4003854925a20b0c3868789028e001c2a483890026004496881e3054e085c6be8041138647248c187671e85085e2a48389054e004c00792b5053a146410b92e52dba106a3c4c70d000e4b442a4878905851e9e27e8bde8f130c2ca5285490712004496881e3010a45442bb898304e11c360038549071200f4113800f25a2078c175852b800e063c12385b52aa21c34389852a8ecf3c1c7fd88d11fd91d1e1d392f08c073c1c7a18ffb229a3fb22d7cf232112114483d452b83ea04bc6eb88ad136209a4716446d83c60e9c81a841a880f35f400d421184ce0842021c1ff008510160ff8990877f39ec7fb8f931bbe3f921b1c3a71c25006e7d78fcd1fce3eec1b18fec800f001c1db801a86c34174b268f690a5e3d920fcc1050221006e00d800703f209ae0ea804c83f30be400d40e1811a07e200dc01b0e8e001c0f1846d04d62b14070815702b201bc03c836081c311b4003826b0036038402685af2b0e50740a98ff284d7006c07080070d6e180439a921f08350386236801b0b5e561ca0e846d003616bc434800703c609ac0ab815900de01e41df80e10c050efe3a38361880e3712070c361000e09ac00d807900de05640ab87350d6e078c76c9115000e11b435b801b104e16bcac3826b02ae0564037808300f20d843a081e31db21cf439a91e9234243a44cf891501c109ae003804d0436006c13584450ece1adc972941e84d7006c2d7846d10d2001c026821b06c2452c1358245165e14acac382eb080a2b140a983f31ff63fdc7a18fe51fae0efc973864d0e7d1016129921311823c24ac08f3d1ec109ae003804d08da006c2d7958710d21adc123941b04d610123b3c15325cd09ae026821b081613dc30180cb04d63b341534405883618043c4401b800e084c00d427184e209d4122969884270c04790409f8b6a1d246c3829c8037001c00d807900de05640ab846d0f4e001c00d808300de11b443482ed042e07540ac88270d6e4ba46458d7c8037001c026807b00e2086c236882710d21adc0f182eb05f2006cac38d492bce0a7c2d185b5136e1114109845f013e24f420287671b0a3be479c8f410f623d1204fc1e3013e26a4720401b800e013417c82eb043611b403d8071104e0a9c00d81131ee2519405a824680370a9c35b846b133e2a74122827100352a761238749053a00742bb969904e929ee34089a7825243b244fc17f1d55032e03d94650472032a3d3c29f03c63524ac385b5048e02a41178aed004626a488f845f02291d9e79f8fd31e02558c7dc4749847a0a54a32471b9fb635cc7a346bfa7e21b7c6e545df820a158a236c46d060611b4003830100990efe7a18fe51fae3fdc7c98fe71f5e07741b485310aaa0efa236d22d08da4ba438a8d6088db0d8400386b703c617642ef846d009a055c0ac93fd00f201bc76c8d7c88db1adc20d805f05b6086c04192e5261e1c9456c887908da1d5ca1e943f07511ade040869380fe0132236cad910f21c949908ad286c30eb4003426f864a089cacb426589be4caa0eccb6317be09f452d407d953a337a003c07d082e001c0ec89070b6215045978749000e076448385b10b6a4c4c03e85412716099441381e303a2593c10e89b7048e02d405d826f1a92445426887330756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd22179c2f3192d096622f84ab088a19242e184d925920d2419d875f23fe21ec44582c704b24b7a1a4c06905b330646608cd7082632f20acc8c1037a091c116845f0956111432485c30c2a0d240ac872323fe21fc43d8801227e0b641b0847f04f20b1e1638c2688ff28dc5414361994e327436a933713a62ffa16cc0690daa0b621a4c2f312650566964815905b209e43af8b0d287a2fd216ccce320f22cc2149c5d7010a103407b862503c6151c331896f016e0324180829f0b3a086c2b4856b2a2245a484d829308c6212c178419384f24b7a0acca8315422ae45688ac915624d2c3af83bd03262012064c08503c603242c186210c3602dc5548349036206a4460833501524cea064c085053e151c0f180c90426013403c806f02b2055c4d491af223e008c137c2fd0229032620a8085053e175c2a381e3252a0324178946902ea428c122896f065a3bdc0c784ff0e761034365866f08c609bc86e83b881934a5404282db0bae151c0f186250c3a103407b80c905b2063c05492d1045e4cec92680b70d3e153c5be8fa71ae246fa16cc0850a8e4a540f185d7081a03dc06482db09ae477c19386b513e20bbc32e854f03c602142a385d7081a03dc26b91df064e1a7c31282d928462df41d381050ac61904b3c8d711a090b668ef84ab0c92170c0fa87e3115a0ee43668641066a0b640de836117062f6c9368b9286c313b4964887f179a50e45ba4327a4424e4c75540c98c3a189414f85d70a8e19bc33180b701925b4c9f191ab061641149a89169052503262a38d7709960ee437591530192158a163c6f1048a0bca149ca97213635dc23084a281ef44ec07b408591fa0214085c5dd064d02161548293010a086c03d80711a4616740f182a702161d2414b817d0e760eb4a11410b9a46105404282930436348c08585f704e1042e04283b31a460214149859d05f2341c153938d0c0a078c2358361133e042c0c780b528ca03ec14c80b70a9e324c7a68f0923e2327c2bc93c911263de47bf8f7710b212bc87c410b80e2135c16380a9016a08bca32810b081a174a163d38d048e15dc6e5801d0dc10a4e1548085009a01bc03c81e302b2055c153829318ea0a547b6824685270214683804d054e4e340ac806f00f2348c8f184150b860a4c1a485f713221a5405e89ad254a02a425583b3058d0d165458ac115922acc91b8aa6864b07149a980e4858f017c4cf846b1926327c1638a888527341c02682a7271a478c1d992e9133e11ac9d640859a461054154829308720214149c2931a46078c23f859d044e0c9412286e3016e081c2b583b9007e078c153829527bd0c96691847f0b3a089c14981e3048e189430e8345054e38b419288ad016d11fe1498d2311fa52941d1d29506150a4e14983a30873078c91843a3810a0a4e14982eb0746348c2ce82270bae176c0f182a7271a02d405d847f25a2426c3a18439236511fe23484cb152d0e8e14982eb054e4e341238d230b3a089c2eb85db03c613fc1d18dbd116a1d0c23f48b583ea04bc84d91d90022004c63e862516fd0e8e2ce8a97044d0a4e69185d70bb623f40f182a7116a4a54185904505260a448a880b70b06508c1d19242916b0a9c16d8d230bae176c30288fd03c62b1c185904505260a448a880b712de50fc2a785832846063c2558625074e454c8ed864111692b1e94a8d22950329145278a551492296c52c8e290d02072470e4a379502424c9a58a3695032b1c9a58a80956f5a245c44a15942a2b2c55b8aaa942b377c50a4a07895e281a55bc4b715ad2a5e0fa812f0bae189430e8e2d016e1bac4564a8995122aec54b878f157d22d61b092891cbe56849dd88b495232b3c54f8add15222abc91b8ab69bbf12f42578ad09a470c9c47ec1e31a46176c2eb88fc9a470aa4af58086941b348c5064dcf84ce3e226dec4cb031d36662a4838900f205826c3cee1055124ce64b89329aef118c4674d6f8f2a002403342f39e120bcc82581031add35c62998d710af535be7848eb9279214cc7a64d378b3e1b1a691c4af097a348a645c4b9096612fc69b4c7386ca322a542ca8518e5359e0f2902c8647438471a40a381460c8a6b2c2ef210534e60f18eba8423014c10842d98d2e0b62320c5b10c81029e2df80a69a67132c6e7449b8172126a417c13d105d147628e92fa936f078c4db4d0785d63b8a679c1e71f5118ce0988632856b0cf415a4cdf83ca396a4a8c2e112a110e62888438802b079c00a49af935e4e22661c5b92669322e348912e98eb07a46de4c5b83d23b0a1d2c761074931268f08cc2988700b4701448b8d02122a5f9c541173f162c2944ac5989208ac1d58480953b0eac02e4a8da14e4c4a542c2e318b529fe5f98c168467022c9c191730465110e0c5817102ee110a50ccbd916de0b8457849c9a2be106a4d8c4b927c10c9e0f182a9000e021c17d82f905d215244d8824525a20a9c8b391e523ea11143a58731104e593c0db9313053a03ec54683271ff63fdc7a18f070a5e4f224d8c2a9010e073c1748ed323ea209a139c8f7130609ca4ccd465044523a611283b70445239e98382090e822682468c27d150922a60e588a8919346bc05d8dba918346bcb5948a99ee646bc3d8c0791b751e2603c876780de008a3a1c7330e851c3656f8b6105c62d4a308c6512ba116a64d592e48acb) (ReplayFast.packedGroup 6 0xb1e8de93a88587071c84c42bfa42a23945514293941a349c25b8d1e850333c4251424594aa12ec52d41f19dde09d20dec1051c5906a665b8aab04f230820becb111645032e0be914e813f136426e84df1a2902160da94e2809f01bc4aa401b810a006c02787150a8e359c3308d3912c606bc0d382450319013e00d85d9010a151c0f1809f0352078c042801b009e027c0f880cb037907c638787090bb2151c8e6901f0c76488a0dec04f013e06f46cc804f003602149fe85dd1afa027c34c87151f824b9c0108ff50972568a0dec0850cea006a04fc04f0606006c02780850bba001c2a3829f0cea19849688389002200f42bb916f09c1013e042801b0bb2151c0f1809f009e06a64e289a30b0e5a02027c09f003602140f180cb009d05f6a6c8388823708ac1128071115a0862065c5d91ace19845f98224809f006c04f80ff010a1c3c38485d90bba1bb42a3864903c635f4210920b0196013c02688e1256e3cec7de8fc51ce63bfc7c68533275606cc3e487cf143a431c409814d1baa320419b40cb8e121c3c2ee8421241601342a380ff0bb256748228bb8813f021400d8669003602142ee800703c6027c2ec85470cea359c330838917e601ec113409f8036177400380850bb2151c0f1809f009f41142a386751ace5224027409f8bba001c2a3830b053e19d41fa804fa5a24d741c440318402089200dc085009e027c2a3882710d233cc00d92d1048d006e04f804f010a35242a385e10b62209c4348cf327162cbc00d86490b86078c12380a9045e1acc06595ed00e201ec0be803080eb02d46b24031844a07d4af6807b00e2017c23282a1050e091c05495eb0d3e078c1d680751af6086444f866b04a6263c90b8217017a106c25588db0cf600c49738f431e1614cc0f682c31ae100c601881f102360a6c0d481b796422ce413f8a30835306dc81881a919320d343a78cb3196a066437e411b837a0a041a68f310e0a235c8bd903b2cf2046c78a428196522c8c5968941166106f60db83f1108e213442488010f5623540d181b914ea2a0c48d8a72837304a415f41b7acf236040db834d060a40ea0dbc7cf0f9a202c3fa82e5050204a40d18d59057d00c615c803102520afc40287ff0f5236140d190af1ea5068e0df80e680eb078c5a482910836279403a40cb809e02142a38b2f0bc216c404f8d49104e21a46798247015208bc359801b0346091c05495eb03c622a406541a3904e21a467981e3036e485c5a4841a819701346be907115ce2bdc56f8ae5144e26cc579409f8036032c04f8191876206f204fc085009e006c06581b90cc6027c233911503a25b4c3998ac50885027e2a3866310d233cc9c58b2f11d219bc0f1841b0322485c04f821915324e2c59788690542119c62d8e550eea068c6da41b989a2021433780cb0a8e013c2f085b5048e145c00d82a103c6106c8bc9217013e1dd405a80bb00460a4410c81b90449032e04286630036013c2a385c310d22cbc2f08cf30196459c2058293058e11841d9960b042e05846be907115ce2b7c5778ae515e623c457442c78a8e198c4348cf3165e078c150846703a22a3422182172c7e4e32149c0cb0816013ca0f40cb810a151c027866310d233cc337938b165e006c0f1841b242e027c12380cb0322119c15082718226490a065c0850a8e013c4348cf3088a006c0f18d7722f235f449e88a9151a01348388bc2813f03541ce92488037013c003808500364b44677401b810a0a7c027800705b6151c324846108c619bc3318869165e33cc04f82eb05fe0be41c3821710d258bc0f18191074e032c0fa8219002e36dc88a874b003621e456c8ad30752096699290e72125027e0278007010a151c331886919e6118c5978217053e1184b17819122ce101a027c085013e013c2cc86210c36083e082917483531b543698c9481ef1d3437e404f810a027c02781e30bae374c710409f810a078c0d4804f013e03dc0dec3b3045503de0f1804f1152021404f846103c6198c05b804f0bae374c2318387088a59842a380f711c241140c79197016a064e107898481ef3d4c8118f11205214cca64409f8326167402781e3010a03dc03882250cc602dc102820100f60a8404f8247016a008c14a882b152d06a62c193268327013c0f1808501ee22a402640f7827e07d409780f7126202da07bc5830ad60ee2064c9a9216d013e0648301009e02140f185470cf218dc31a85d70c4a187420a840d12620dbc07b81a9064e509a0acccd3096e32da034ca13095e335a027c0c90b3a078c04285470cc625bc20a80b705f20bfc1758301053e111416d85d70c0a19242e1840d01ee0a4c11380cb213a017c1d6807100f6508c33d873b009e119c20e84a727964a940b88271031e06f419680a902b22854034935b01ce1e944338d311926325c25b8cd306623292034c19300d21d7c12c82790d1509665038c26832712f42589239142609e460f41599eb6064c0ac8c9719561b54a9f41598e460d24034815925bd064e0c98901192e2cec655935b17d243dc37e4193a59201a496f875f02b30d1413c88eb018a30c2034c2d91921013e22281e308be324c02789a904e20cb403482450de101a622f84ab088a19242e188c1037a0564179825900d20d241638193068b2a4499b83448693329c36a86d3266e328a034c0690daa)) (q (ReplayFast.packedGroup 6 0x1c94251c2c323750ebe11d82a10ab60ebc14882cd13310ebe2cf84a319860ebc23e45b582ca162c2a181e30cc214a22afc2510abb006c0c6c6b72b6105960b280b9003606321c1c0af049106360c68669068e0ec40b280b9017606341c18543016a078c91696490bfa16848da85c10aba157cb69932f076e106c3ba82b30316008c0d38409226a09d436e8d330f1636b21c1c0a9045d06360b280bb031a078c05a8945076e4f8a0d8c733130106361248165226602e41a3922d031a106c1d58e5c831b05948fa871f030644cc73e80b501720ec41a38d7d031a0e0c731418da3ea592444b94fb0ab63c3c5758fc729160c2a0b2c1650a8209420b2c251068e0594b2483b101b2006c0c68dbf0551063635b85b482cb094400d81e304a217644d183b101b21d841a381cd0d8a1d840f187150e1205940c681b1144517c6388870b0cd2288c2d045c18e221c2c5549002868f078c3b185dd133a1c748d695b70ec6078c4ce858f0b06167436c851f0be20edc1a382a1027e352c4ad82cd230208ec8914347876e16642ce81e3133a160c2c786d90be2147c94a8763068e17043cb84e28b83078c4ce87630b3216742c1858f0db217c494a834709c6177438e84d5235a0a7ca7d82db0a3e168c20684ab226e1064302922d0dda1a6c21d8251228e170411d878d0ef258dc5dd46d983c61b642944347868e1c3a3cbd1d329a20c2a072c1c501c91c3e387830a8f1b5a5cad44779a01e505234ec69d087636aa3bac1af02e22752387c1b1045e02a477b4413882656a2382c539257d1bc620b801a8dd7089402646e7a7062284b1846e38966547a0ddc41903751b86b5596bb13451b2e5128d888d6b173c7fc46b38f42213c9134699877a489a323c1f504bd08160cb86470dce081439890a118e51a2e00d86288c831d440e184f310fe219c9b388bf257219fca018c6314164f3470e80630a5e355c08187b48c6f070433f82e31b8518d634888da8beb1d3c2e795e88a3b17a44f1419d8cfe1b4c20f934910ca219c437888f033a483a245c8b1103e1ea442a943b01d50d0ea958318865b0d0c1a388e08637169c11a4257a02e35cc7aa4245848a32dc0e08b36848b0724654413985ba2f9a098d31b0c6a533482940c78832031c12b8a58818f105420c869f0272289c06386292c5a1d8c7e48a55288621fc400902105ae428c143828f290e2912063c419082a295409c8a27288621ec42794ad048a293c0988b1b0bc617d42fb8a4d148649741a080c725360e2c3ab8a5109024bc498e8123148a0c6c2458a52827310640988a5102722c6c95883ad27c5091634f8419082a295458d832d048a0b6c86c8a491c52494c1478a470dea3b4452d432d865a091620c8415088a1a7cae292951da20914540950d205d0cb620c869f05b659847e4431b8eae13ac43f88bf148a473c98b895f0f2e47ca12bc419026229440f187690a3a18a42f889f1106904c620a841903c604c44cd8a5a826310643208a5914aa1d5c33f84dd16365714376832d0c5258b452486371222289c43f887b100220343458a4d149612f409882db1c52494c92f8287148e0b5c18d936f296208b412b921714851a2e20c86410dda0cb4b1686290c6e289c58d95c508322954524891110f621fc40086ed149612f43458a4302620b6c7149253026e0a447568079231104c6098902e8d17295452c87570cfe13742f7936f0262291a320d5c50832078c3b4851d0c5247ac2fa85f1148629343208a5b082a29543a8865b14965a9c275887f10f6219c427929b253a0eec5298de1083a27f46398a448c83078c4df432d883217dc52183410e6a178c52d95c5065a1064441841514aa533c525432d94b219fc3a684dd100a224436a8a470f1a04c60ba8a592a1a2914714832d0262521231bc419149207040a386050e961dbc3b48a5514b23f244888a0b18c64cdc49b887f005214bc433947526cd18d61f383e51de918868548e7a8c3b044445c457f898610ac2bf84f90e76528230dc6512a0e529a30ac02b0ef103662ee80068097012c06c45778aee09e453b8a3114022aba29ac5352aae419a2edc757061d175e5ca92df17ad175643788a68827104c5c18bb116ba4aac5e7441391f22ddc5a98b8b08262e422dac1cd280e0632164c4e30592375a231c5a508c516c61ef90468aef30945f38a0115fd15ae2a480068ac711741c4453ba092119c306908e850b183414245358aa615647d141d38a6a14b4800407f80fe02e40e942d3a9f60b4a270c00704a104567f78114894f0a54a2a413b9bda04ea251cfc30455127e29d905e83cb079402d802288ff53cca1b85f888cf53f482844638a6a1754414910288870834294442187ca4632052c49f0149101e1fa8f830a6a3e121fac5330a5e14b47c342c392120b0a1b7c90906de06fc54d43cd97ae2e8c2e78bda873b292c52b85cf14b508fe11f824886df24241618b2a86c3056466e434988620f320ddc46b0036078c1a281bb05da072c12880b5054e02ec4aa806f1ee106ee1a2846b08de006c0f1929504a202d40c284cb03060a9c05d8e55293a4e3c4eb8835004606ec4b592f107721674185434580360922193c8330f5d0906120824c860b3a141f28e8285e724a479f85331fb50b967ef8d851e950b660fe92e4858f4ea498482c7196101a650984bd00d1) (q (ReplayFast.packedGroup 6 0x10b671c962c885339642414427818e295a1ebc3fd22750f0e0dd841a860b0c1474043c1825627da07cc0f906150e3682986f720a90e262d7845708964202168d3d320ae11548444273820a25aa131c6db000d06963498492829b51e43f5411d8bd6098a088c9150c221e9a009c3d708ba0e240088013116d025683983e31de6002e83983db00164142047c0351bea4dec6b787d080173c947bd81a527224234082803f03ba41cc1b580351bea1f243e887cf21aa1ecc3ca88a304e641f422e85630766440428683a71d3e419c023800b011e1ddc04a83c11f6a4a141c88fa308e2460c21f8019030a04448058d9304ce0aac10c408f9d3e419c01a81170b91002e7bd9067008e41f486a80351c7e390c0ee907306d6002c3bb80fb230611c41ca8503212240fa005c0470016023c1e08093023a0e441c9814d02921a1c90687be84e73dec839842908a20f0c3168103006a07741b58df505a21f2442c8777084e0e341d39066834b41cc1ef908481371354266855a813310b423d90fb1b6e11f421787330e76026404d81a504e64502214c85f08510c36334830c86cb0d9436443cf8a62355a1b7c4bb08e90b0e099935e81a303441e7417982f24d02087c36f09d20b0a029c0531b9d028e08780a28c6729f411543178c664d2a15ac317056922d61a5918486ff14dc1bf427383c609ca0f3c1e71c5d22a64eb90b09143409494248858dbe135444246678cce5772186c30106191b2634889948d1b1a34364489f8ed61b245a49154913b16442c28a0890d30bac2644865815223aa426c59b0602273a425c05f0ade08aa23ac1c308e9212619f874d0d021cba41ad2910d5120ae97282429053165c5cf45e18d6e56ba2b5c56b0bc1209e05c801a901703344c747ff838e49942da47e58fca1d743a98d088fcb32e43a78cbc8fbf4e5c24c851f014211040c281108f6b1adc00d47af87d2129a3cfc79b156107be023802b0c2a07bc3c187d70d7e06fc3e487551b365812389c3fd1aa518962d9849927ea4c6400e8441175a14443898625271514863b78520825f07d4097805300ae39123cdcc2704f232f23cbc3e51fd51e360ae8a44894f00b4253478ba75e4ed49be4789a782090a3bcc7df1ba91dd6181815e8ecf072c0f18ef726461e248b747618396078c0c5818f22de02640b8803b0ecd057e0b081cb02be078c03c91af12891c760e5830302be1c660e581e323ce46bc05d894486c301a41b044af895e2f6c25b8ba2895f12bc508471580be1c3e05480e884071a54764820305962bb2377c33d0ddd1c2695d88e28ddf1b5c26d86ee861b0c3477546db8832006a272c4e508f5002600480611fe11b1610d804c8d7f14cc50f93aa8ba714cc50f94008b5714cc02386148a0312646f644a78c1a14b4621850106fd124e6f3917e8163022c3cd80b088db14b42bc889d22490cce19987e4883f09fc2d58904865b0ff41dc42cf8172174a12acfd5210d03fe914916281030a8423684a705521c44324855d0362059474784cd09aa156c0408eeb01fe1afcacf88e115d643ecb1b86c507d20f6c26a84cd0ab6238487d8aeb065a124c12a841f15de2f4c1718b9084ab41ac776825501420b3c72246c5836256040f787cf1026133437690311e2e412c19b810309260d347f8841f0c6e2f4a35fd64b1e22405481195811b02040c87a44a7894e3d4a271c1e313ae13fa253c46d099a135404081650aba3bac07f81b115d6156cb3c44a39be25192040c55d03620594768846d099a0a84154870b0e221984a3181e3245a08ac0408db1083617e427188e9075a22b41668e5d229d11b6729855d0e3e19cc330846d131e063c05d91b7279e05940f1922d1da20924115841b075a01c435f840888db15740b28ed1031e02d405d80a90aba24748db92a302ca3bac07f922d08da3f24acf88e11d5e4e7c5759197130a12e49eb82090e1911b68db922d0836063c05a80bb0aba1c7c33986612da624740b280ff0362078c2368edd07fa128c011804d04920acc8d3820d1afa2db47df8e691dfd128e3cf83b888db46dc07f81b12d1a55d20d8c1b1003602e4b4c8f5d26ee557a0d8c1b104a2152c33a9094836309448998e7d212a143c89a80b5017602e40d8886102ca078c91683a7265e0d1c244846d06c606d412484a7048512260b283af90c245921a3c7211b16106a117c267049105960b2855d045e1c7c2af818522c202e48998e7d068e48b415482a7043a156c1d8841b25ca267c62f92e6861b078c3b085890b2a1c6214ec6b72abd08be2af8675053a05940f185430b16167c1d786db0aba08bc18680bb016a4a8c25192050cc214a44db96d3049202bca28871d0e9602e41a3922d212a272424445c1aa0e510a244cfef091254c22dac0eb13ce0dba251c29d02ca0a7c474429d8a86078c0b2858b0aba08bc95180b501760924251863b0a5208fc11d82030032265410c42038046080c14e44a382ca087415043af82ca264c117c165030a45849c881830e22133426a84ab016a02ec05c80a90a86078c2c586db0b3e19242ae83470ade48b4124822f045a4f642da851f0b7208ec271867b240e391405e83af05b60bfc2e084a30d891b6648483588d8b176496f88f51975176669f8cdb15aa4c2c62644a3a9ca1aa446288c70f522084251836f01d60d6454d45c195b2) (ReplayFast.packedGroup 6 0x3e412e948f0242055407c825d03fa1e740da89b703c6164212ec15501f2167409080f902aa09742bb832b0e72068c587841903c60d1415482a10dd608ec31d82010a52152c724425d820a04840aa85f7083203e40f18265136e09743458e2d0b0a368a12ec15504ca048407c82ff223a08dc16d832b0e961dbc14d822700be0ecc3c3825d178a50f464b429b8b3a03e2132c0f903ea087413282db024205542fb84190e720cac07c82ff0d163e3c3a5876f038a0d5440d880105360714a12429b9a062cdc8498c6a84cb0d3c07c821d024205542fb84190e720cac17f868b0ede49d464b825d178a0c3c64d83311a150976638833118ad055639c832b01f2048401982db031a1d140db81c1099e1d6413282eb0c36424c094825d12a2416440287fd10fe15bc3dd88bb02aa1fe402f8649044e010415382512866092405d89ab03a2061438f8c992902325a132c32b024203e439c8033031a0bac30d878b03ea26dc97284cf0eb21d140db81c105b6505c318839711760594483829b2866099413f8c988f1715bc0fa80f906561ce4019818d0e8a06dc26781c105b60bac113805f0c3604a40aa87b70f761ff4462877ba90e4d0c3fc474581f20bfc019473981f200c618080f9024200c4019426594ee2a1c5578aad15461a0413246ad85d603e22c8c5910ac919de1808031820a078c3ed859b1b421da42fb86c3155200c405b461b8b4629da308c6730a5100ce0c68033065724fc07c4033824200cc12bc23b068900ce082812101f2068c30880810536078c30d8225295e08045878345046e099c15482a12b0e4e3431d8ec904a214a40c286770a9600cc1958f510df6095a30dc6110102078c2cb88291c3e361a308c6110b3e0892308c1e304020d1411d89f10551168e62c827f18d915de07c81210aee56cc15482a1045618ec2a1898f04ce0d122c6c1d109a246bc952922f031d15de11180f8880b04140e58dc4806733d40198aa48787006ca1941a9880a26ea0d1c77b01f303e40d1807f03aa5a320d1c04d034603e40d491792d190dfe026955e834703e41bf807f03465a321bfc0f9024201340d195b32d19068e0d191670c222e8a07cd29501f2105409081a30d3e15dc1e195ab06fd15de34f959f06fd0f0e17683c302c10dfe3b18ba917121cc48f4837f16f10f0e09085f7260e013403c80f9224e1ccc00e898481f3106400d80f886ff0cc42c640f9820a04842fb81a30d3e078c314858f0b060edc1d8837f21d626dc09f81b50a5228848ca80f886ff048420685f70c520ec41db858f0c0a0f0c2bb902b1d0e4054016837f0b4616943f9901c8aef068c34f81212b3e56ac85594a322250f0e08281210bee18a42c1858f03c60f0c554967b0a510f0e09085f70c52470420683b107560edc2c1858f0ade106420a81a307862e8c5ce93e305b6106434f810f0616318c30d92f1232633f20d1c1a3174e15dc35685992d191ab6af58ba68aef1adc0d441a3974e068c03f804d035356cc09041a3834604843b485f70d15068eaf5968c8243048494a8121034624fc5d241a38352068c5aa41a9831a09f452581a3927e04863c5889d0aee3024321859d083210346578b21082a06a445b944310f6213c92e838b110242fc3a281530c0a078c46a81210f3e2a5406187390d5a068c02f879b19665304320479b8772120423d845d11511ab620c801b2cd915de20c879b0aee1ab400d84190c8622dc17181e30e8a054c58d8521024206a43cf942d0662094405d8df10bb6265462b46ad8832190c3cd8577116e1d1436d85212b8a09240d4822d2886176c43d950d081a44fc5f38a771406319a2bbc1e30c861b6c2c285910aee08fca3485288aef10640b2879f0aee0cc45fc8279150d15de20c879b116e190c2b781c105c61d643a28355103622fc3568649293215da46bc5dd1636048245bc74524cd1ce639c8643116e217c59048b788321ce43cd889d8c86217e2ce92ea8f372bfc13c8a308e7310643a28643113a06fc45b879b0b3a006c20a95c5035210344b3887b110244fc85f88d704f2217ca188c1b0e720cc45f3950d17f1235e0df8cbb181232c4657873901863164175948d045607d402f89d3248e039a46ac4190b3a006c58d48c19976051c58789a718b122de321874502a617743b1859d0c512276321874502a6230433d8733113a17740b28628913b10645578aa5152a0b8c0e081e31562389c70e8dc9155622dc0ba889d0d1523063a28419155e2a9454a82e30382078c3218153082a2aac0908ab125e60cc439c8e1d150e29dc33f82eb29722a9a090c1050bba1d8c0908628916f2a54543922d21dd1d16321830103c61d143c5c18d0f151d162cd9386840b0c0410246438c861d12456c3011b5d21ce5f394c51839217e86f8aae849b09346e5887290b3078c9f747eb8b7e0f52229c4531e510f3ea3583ce8f2b19bc154420583c61a44102415b80da056a1d7c5dd075d1de66588ccb0b9e331a384c3411f2d0ca611b8329035e1c223bbc5550ef1002e0058f828d930edc54e45b7a5e252e46ed91ec845316dc1148b1305be2c922dbc5b716891a4e29c85331ffd184617482fb16d2176c57345c98bee50822b1c08d0b4a4b72249c301153d05f6542817d167d120e20c868a88eb14c496b41198202046222bc70b0e2222b2217c5611dcd)))) (q (q (ReplayFast.packedGroup 6 0x25141cb80bd01521344255808300be10543ba922d0036044420f81c501ce1e8c459837d06ba57443d38d7d28660af45c2437d86fa1c1c6a24111882a48b404180a909a2017c5ca841500fe112400381110f4e35f406b8b9112822e2a224c0e90f421ea442788af08162e2c2248b890d32173c66b44498bd257a402c95ca885b0dfc03c81cb235e1d9c03f81e3128a1d841cb80832c52549c20a8775085a1344916801b000e04443d38d7d0492099c9728a5714a62504526442d839646bc1bf807900fe078c037802301f6020c20a922d00360edc03f8147073a3d2478686931fe10e7e0e290f28473078c47b8239073d05ce77b81730ecd0ffe3b7862880db078c03b806d08090e7e4a28ef086ff45bc0e58439030d0d760c6891486a310b41a8835d2bd64eb21aec42d11e60d440c6859118be1f6c1ae8e19060210b21aec351031a10b4af593ad0b36317a1a8c5af160610b41a882db06ba303416e8beb0d220dfc4a98c3a86ff0e7c2b7837f186e0634532835d181a16bc581835116b210b416e8beb040a2ff4496881d11561124309439f885a16bc581835106ba303416e8beb21b630ec1bf8c370eba2d640c68a65040a2ff4198892d0daa2064459839f0c92112437f439f885a0ffc1a8437f885a0d442d78b0306ba303416e8beb0d222d6416d88f30b3623b4426865d26ca0e7c05b435d885a1db41a882db06b90d461a8859118190d462dd818d14ca16bc58181bf06fe0d4440c88b3085a1dac9169261082a30ec60d8c3313a230da2ddc5af160606345328c35037e0dfc1a8881f110624422c3d49125fd0dfe1bf8c350b0e30dc2058c29031a17fc532437f8b0e30dc2dd881f1106063453285af160606fc21691fd0956006cade837e8b0f10b40c68a650b0e103461480c52bca017caf68b588b0f0d2c216875f0b0d16ee1a5818d14ca16bc58181bf085a3b041ac91fb186e161e3a98c351876161c36f85dd1d1916be216846516b110b62d785fb181a16ec0c68b590b3a0be47e0801b0859186e0cf95e48bf716bc2fd8415186917ee61c8759031a29942d788f30bf62c0c30d879110fe006c46a825112a237c405d899517d5186e2fd8b03187206341a593ad1b1d17ee0c6834b0b7617ec9d688f88bf7217c2d745bb85b616bc61c85bb16060b8cb308c0c8b7716bc42f8b588b5f06342c88c0d186e29942d78b030b7630d448c85fb01062d622ffc0f9183517ee47985f185b63dca2ddc5af160606345328591181a071462f8c37245a30ec60d840b185203142f4851d1b3a0b6c054848e8b5f306c61c8c370b223034171818d14ca246461a80f9081630a22d1c2db22f1164649f8b588b0f30345fe8331245a30ea1bfcc3b09a6306a066c0cd06fd16160f3830a8aef19cc330898e8893173c60d4389871216bc79484491e3d06961138ddb0455041608281a48ad704143ef4569820a377204cc105013114860828ec889cb04143124203820a080a167c105059d133e08285f0891704142724453820a1872164c105059110f60828632872f0414722435f820a1aea1a7c1050d290d16082835e865704142dd430f820a3f8a186c10519bd01560828054853b041421e429b820a2582132c27f29610976982842b1e59095e11585431b0e087e08285871dc906de02695ae83471a84964419388aa114a0aac1052a4218f2090c1051a9e090a07cc1c504fe17a4062848b120900ce36f8e8c806315a40c9400781f2001c39c80310b3a00ca018c2db024200c406981550656068c9728caf09be26dc07c800702ca32f42b781e319761d343568c59067e1a040db8cb90ad617a4a198c870daa0c3441a8cb70b1a50320dbc29b000d00c60aa832b0242068c9728caf09be03e40038031152a05942b79273190e43ac13a80330fca178c39a825d036e0bac2d141b799760b6c65e86d5067a1a041868835196e4454a0641a3800e03e410e821f0aed00c6066829c800f055419580f9000e00c465d4007800e00cc20c801b02aa0cac00381a3164200cc34f80f9024247ac29092d920dd001e07c8121000e143c28f880b04ad001e16d832b02aa001c65e874d0d3e06dc07c812103c60c3c0c6856b152a099462c86812866321c1868cb705fe094459080bb037e06a400c858d2c5232c4a068cb52a02230426d816f118e037cb35430f8d3e048407c832b02aa1b6c2908cb7061a523c62c430d85fe176c59041b782aa0cac18681b719750c3609085f704bb00cc18080f8836f0cac0aa812101f217dc019818d000e32f439e91e9190e1b5419e8601195e137c3f285e304ca3164340888f05fe25440db400782aa0cac07c8121245a4ad40d88cb7190e136419e825d006632e400382db28221d6c54a81c7061a1d042f187350e7a17fc30085fb10c24f3c89b83a5195e19242558cb51976031499b91fd27d205bc659887b110e0e2c3e0886d024652f4a6f430d8656048407c825d02aa00cc0d880071972099462c8011061e0c3465d4011802200740d4430f82aa0cac9168cb7024203e4a088a95038e078c18781f503fe0944a41824901762c84133894508090c3e3408155065648b465b875b02424ad4643833d09b24b94aa78275195e51442f48cb50dae222c43d91ff0956394a132c121291e03e212ec1e30bee235a0aac0f90242078c0aa85f704ba059446b425d8242) (ReplayFast.packedGroup 6 0x19840c54005808247d42ae80050102048412493d91bda4f3c36e961d061e19cc14f8e531d6a02bc0c5c5770b0905662ae81651da104862ae81b111ea0082002c55d04a21574124818d03c6072c8d780bb128a15740438165008248b409085170a1e147c2de85b90b7e4594a288005095613543888183072e467c0ac80230d3a1a6c0d8855d23ea48b40c593c705420b6c17f88f52b5107c67808f0307b63c320c5c1cb235e01040f182c3053e36ea0acc0d508350016a28855d02ca06c417981cb028e01040c5817102b23d9c4c98447090e001487887cf173a50047ba41598aba2472090c1e3039646bc05d89450aba010433086730a5204849e78e5303164a949718405266208344dd4121831a078c02086610ce614a42ae89df1bda05940e591af0176251491687110e16177c0ac829f29f60d1c090415983c6072c46440878cd20106043804109420202085d217019d026e8ea81f0808301041288263031a042a020c2390362026c153808704c606348fa922d02b213540c2804108364b9c62f80bb0b5209220acc263031a47d4020871e813706c40ac82a70136267a131c301010d0846133830c810f0844043848f0101021e10882510bba06348fa808704a2084605d8211047317742444211854e0b440c281830512098c0c691f5245a021c0d88165016a0924a31823906f6398c36f85212506084488c437ba3ea098c14482a705a20634043922d05b6135412481b1016a026c25581e324560e5c10891191afa3c3c5ab42398a32147ca8182991f16225c11c830a85a30a240c691f50e3e1774043428990b20202131c2a905b602ec13181a7035e06348fa922d054e062c148809b09aa23dc0d88165075e35f44cf8b6c84c7078c2ae80b501761c7c4ae839683270a54a7d4159a7a60b440c98f2280d301a40ac425582ee5b1a04fc42104a900b60bb923b0952132c3f440038d8639343488dc680030f2c1d580011c2a098c1e3837b000637ac6d48e2b231e3632001cda9013e18e41e3837b005a0a247218e3b08be0e440018e4b0a8e233c34f8d81251e1f242a790d719e620fc6e0428986f635cc14483d907ca388c3898e4a84c70dec1e38e431b52098c71583c51b19098e6c683771b0a111422a83910006098c72543cb800238521e3cd6300020eb470a43c5889e4844570437b80020f1c70a400380ca20f41e24001800600047219399107636a43e98d7e800300047258827051100061db83e90002380422283e70a6e10941f2837b104a43541e583dd08160f42212c44507ce027c2268381104a43542c88d5f08be35a2000c3e91c02358c00085370b22435441288cb07ca0f9c7158391851238ec2b58e2280070fa4700400189be137429b83db078a000c86b8391104a00021f4c09f0a960f9c144909508c238aa1f3c289013e10741f393911c7636341d9844b0982358a1f3ce0107ce113c6c643e787ce10946c643e790b620cc2c893991ac60edc7214289813e15241f3828909ee10b47158289082e006c21a8d791b1a392c1f49606885b1264050845287cf10b42a4828909be1374205841700360f9c67283d10a7a339a216c4351b1a115471d428989b210b414484350a0235e226cc43506ee35e426f84db09b2345c2bf8ceb07d2166c24c84cb099a34342828e0d1b291416282809e8b37137c26c8ceb09b6345c0bb83e722861b6c20d457f89b2137c21a8d790bfe33aa2a4c4351af217fc144453d89be136c29583fd19d209762bf873304b914ae23d852b08f914162d986db2b0d14061f48e4a87cf10d46bc83e907ce395a12ec73104b910d621a8e0089cb102c26383d28917122c3358db28983164441b859b1c5510d66bc84351b520e9c260883b0b223852260c3b1276e390a21ac3b1074e0ecc6b68d511ab64e64994883a878f0e9c700409f886a0ecc1d8809f21aa0e9c1e3960d1ad90f1e21a809f21aa0e9c1d88591078e386a04fc4350f920ecc04f8e511ac6392c8ac8da8886b10d4700444d805a00dc6a644359ca210d422c8d8c886b36146d443dd89b6137426c8cfb085633fa1e8c4df09b613746738ce9085633921e5d3990b2238cc1db8d5e8513001c6e8409f904e0a241e585b3074e15241d984df09b2006c2078417285227e404f874309010f2e1448e51104e15241d984df09b6136400d840f074e105ca14940713f2345c04f91ab1d5626bcaec843513863434b078d18851337442dd8289000e0f7471182631bd637cc2fd8dd1069a390c2d98e51089a0a242fd82630d4a16c470a83fd07a21b1c26f84d91a2234647c08cbe851339442dd82631bca17ec704844d104e137c26d8def098238146cf824709ca0a243e485050c5a435c6fd85011bf202341e544c189b6136437c853d10ee13022fdc827089a17ea2ffc3dd1c4517ee26f84db09b2006c35b840f0756105ca14809f1a1a277468b45bb904e35e22d8ceb7273111364138e511ba21134700453d8fa6367c272c53d22111136b048d79089a111400383dd1c46139471545af93da2e4a2cdc85d0849164626f84dd2c050f161ed83c4889318346f4442d881e006a210c4210b62414a12ac255209d05360a688e4883f107c665404f801e005c027441f9a5603e4689437d920a54a497f411183960dfc8d795270ec258a403c876710b20b6c21681cb235e0dfc03c807f03c6)) (q (ReplayFast.packedGroup 6 0x11d2220c1c504fe0dca0aac155088107e6a5d81f881e7111470380f288530dac21444e591064d3a1b9c7532c420dca26fc30111b5137601180f489b71cd4ab944a78e9a22f43804455a99e173c284444382c2078c3d84429804e14b42b14401a69217a422a43e988d609ce72a82a6830704b4a914145835e4ef447b40f59f82001c1f48e87076603d4a7c85e10db600ea07ac3e91d0e10a480a83e91d0e170c1ed901d01ea00ec78982488077110c1f48e87225a00ec0a2801b205505161bb85c307b60f94a7c901d204e0274272403b83c60fa474383b70766106c814901509ba14c4815844329f20f6c1f2803b203a409c200809d030606141cb87b11e2209cc0a0895d028a043407d964b111910a63da902a87d30fa4214855d094d0fa61f483b12051129e80a902b2ce2392422283db07ca13dc80e44298aba0fa481483b120110fa62b7850107d255b47e043e98ade136c280902b00be212c2138cc909be212c7e0850120560fa47ca856f00be40541dc84a707b60f9488b901d204e02749ce8d5d093210a2282c055077114062b784dc87d315547e083e9205614b46aa889b0fa6455c7a943e99ea6011429983e90f0513de813856b2c95139e33e86cf0c961d3402093f289bf40a47438f5327561f2c3be83a7203655ac7e044dd8036136e05c86b720523a1c76784db202a157481587af1f81136e76790290d6e3a1c01380db0aba0e9c815901b11323f0215cc18d057113668a281d12c52451c0c344d596422ce451896651665133601c8988806f00dc01a8e6e898313041d084c383c61632260c4c109a214aa260c45f233a11f4240845f1ae912be0f184d1222a5b4c39984810742163212ec4c304b9123e3ac87531a890f862578ba107c22f52244cea7090f5a9c5ed84bf177911ee01a854488ab21ac04043a597c22f645cb89f5174d082e2df824883cb1b6c8f54191874a48ea0becaf7268a2bca09fc3ab08f502de306809480d3073c971402d866227d2011c41903c600b400d88d5004600c61288df101762652011c02d081a106420a801b00620b6cb308023000a37645878b1502fa094403480c5015208ac0c8919b00be108447540698ebe404a018c6db00460b6c69a402d85b6008c0f1802d0db6480a016c6db08a60b6c016802316361152016c2db2cc2114c01186db2b8a543458d84191f9202dc38680c3222e00141288df1049202a405d9561178245446e580310c520ffc14892f112fa1d2c087939f005a10243ff84f322ba22d443d845700d221b455b40b785b6114c104820b03c6393c15080b70522490c12840238b3a0b6c1e88453009a0ec409f856103c600143388e4f0992454415080b70a8619e41488df10492094489381e500464a0c6e5812f25e200b49e544598ac2150462d445795ee0b8c5cc4455a32e0942229c2db22f22382226c12b293d112e53f8da52729111e20c801b0b3223fa221c0071f8110f60038ff8886b3f748668fd2885b16bc52a44259cca462c74c408f8a5e023a1f4c0db00350f9e57182dd16c90f8625e8bce87bb19ac31c949287b3451467843d18db616641f043cb8db60f82138c5531d2906ee3ac839e80ab0f441d383cb053e06ec20c801b082a10341d581e3000a5714010919b013e06140c18de300aa09c21e5c0bb016a0eb421c9295074e10641e8801b081a0eac1e581e31636466c1248021013e06140c1805507b2089c7b743d983c64754029829a8043001c01043d1881a0e9c1d6813f0756475c8ea81e324863ec411587e287971b6c1d583e0878f078c4b784e6878b3bf422c8f7e875f2fa4357426f84de0a9a015c02b2b050e9687092188723412c1ed906a86f750cc6be4347a09e35cc7bc4345a182548a186c0c30ffd0bce0f1896e85a3094c47989828003000438442c9800221220cec00103390ad600082b4851300048d14263800259aa07ec00101f9090e00088ee847300049b7421580022102108c001111d083600087be834300043e14193800206820c5c0010f09048600087c0822b000439740d98002237a040c00111210106000888a800b063400d825101760a2402080810e161c4426a84cd036203640028165031a078c8fa82511be202ec0c181210326062c28685170a321bcc6be8ffd16e62054915829f0d2e04520c5c193010206c406c8251030602ec1248df100821c2c0f191f5042248ac1cb820d0476062c47b420d836203648fa8193031a00140b28ed11af9064e0d880d904920104040870b0e2212ac16d800502ca19240c691f5245a08340c9821102a645948cf872515b219ec64494e5118a220c2754211868a0e920c9c20d036203646f881e304a202ec0408183030a0594090822704e6008c12485170326090a106c165036203646c5818d245a048488c418ba5ea1842090c081036203641288185030602ec1248df100821c2c388800502ca115c097812104ce15dc1084121842a382c164843d02a502060d880d902ca4f3c8b292a305b600140208649031a078c8fa922d0cc219a4339829f04a237c472980bb0102481469c83a91afa1c9456c868105fe089c3ab810f10f2017c4d340818362036412880bb00825b4c72982490ce619840b293cf22ca00140c681e323ea48b40408993080a35f411d8442810319a40408d7d0e4a2b6443c82eb0bb60ea2040c6730cd2) (q (ReplayFast.packedGroup 6 0x427c6018279151d06f62cc859d037a151c1d141bd8692166420a83b105da008420c82e9021e103430f86270db60b6c0f1859d0ade09240028317037a438421684f7084213b42de887f233e22fc33d83af036d0d261d88021081a1b6c18ed19b11e90c5e31386230bee078c124823b037a13da0a2c0bb028a0e5a152c6d506a5085e1708a7a83f30ef41fb41e785ba03d20c8d2e113fa042418b415583f205520a9c5c902a501ce00284ab031a064424381e700e612fc52d81d1022210545ef95d5173206dc22b821680e7079c0c88487022206342558b8d149e01cc5758415177e03e42058baa83cf0644a2c8486832312ac0c881db032212ac12a83e08323079c25e818d03c612ac22383e1054a06443b485990cb6120a0c8c4ab031a079c25e844707c20a945c9875314aa07140f18761273e0c742068bb1018a063c00d80a91ca60e7c21695c503210c763b0939f036e05dc2188b930ade13dc2c1858f0dca0d246da93e721c22f1c989867f1a364772152cbd7079a29544ec842b036e19bc18e8b9304fe0714a2488b11a360b6c152927c863b2f5c2f58b5d063a4fac68d431d97ae17ac5ae8a55079a276421581b70cde0c749f58b82863b29545c98bd704fe1d4cae48817101a063c15380a9050e493c0cd831c88571a7c5c9827f038a2bc49cf8ec11162206c395886708564d6468d91c30c9211a2223c1e7096e06344bb84470823104427ed62917a11046208962914a5104620880f92c52102c5d74411a6aa06dc2088447ac522e42208c11105c658a457741e7831a296c0f3811126aa06dc97e8b9908ae085c2088bde842f03e42058bb683cf063425583e102ee5b1c5cc84fd17be27645ed818f15ee296c0e3875f09e6220485f80a924f22d8c2fb887f117e200421881e3088e006c0db877b1ca6085c5ba90eb0476079c27b947089fb13f44ec8af689fb13f45ed8b990ebe296c0f181470cbe246416d90b90cde36f415380a905220c3492180b50a3a2d8a215c41d08564d245e3456385c603d22a7c2e301f1008e16d8f730045152617684c880ff04449438b92809701fc0f1894500de012c2024547876e0dfa2a2c0bd10ca5a622a0c8e1061603d229ed6491435107e67c841f157d14de54c841a8a634c945b384ee809f078c0274527877248941ea45218ebe4e8a28ec00f11cd056e17c82a8826b04d40ad448f8eba123a015c03900550d460c683508407001c8f741e983d2080a272c00724d1135600395a8833b12d40ce44918d96467a1d2c86b00010c463b185dd0e2d04ee90b813b25c906de0db8bd922ce0c440668ba709ca135452c8b97036e2f6418883a517ba2f842e7849108162ed2272c311074a2e5c0db8bd902222bd40e08bdd17c2173c3ae968b08162ed428e95e911c222bc0c0849517a513560db841717b10e960db922d17b10a2e14595a4862306dc20a8bd8848b139440841b7836e2e5c188800517c209145b083a513d62e9a122c1b7172e0724188824517ba00145f085eb0afa2e9a0dbc1b714b2071c188824517ba00145f081d500362bd412880a9174e12f42e7857d21863d2490e85e700c64a3a188c24517ba00145f080cd23ca45e439881b714b23af40e392bd170e0ba436a801b0abe0924054822d174e12f42e784d3259221ec43e8649101a211415383ef050e4e341dd83211bc205bc5e941b780fe02e40db427b897a4822066cbdd172e574413d807f019a2d82122c00517c21064122929514b22e5c5d3831122ba0e944fa815f0045126e8d78442874b2594b45832924e60a5406992432d310c4620c8a59038e00145f08ba7049e220485f9295172e09144b28a0513d6008cb4581cb1ee6017c38791e6849f1d44aa04245a52a106452c800517c22e9c27482db172e0e94502968b22ba0ca411b85f72d0e0a5405d8dcc825b1974336898e81cb001459e8531164214dc1278331163a08dc57f831101ca091459b85211672247c49184f1025a06345184311800a2cf418886fb0a6d0c4612785311642039459b8005167a148459c849b146214dc1989187163a02a411b831115fd126e00385311642039459b849b2961093e26a9187049e0394298824516422cdc2908b39000e262c59994bf0bd6149a127c5c309aa093a29bc0e50a622c8459b8007296113562988b210a422ce40028b3d0e9e02a429b80b91462135429e92510a4d14f60548537000a2cf42908b390172135451880e5166e1bec9eb852689ab28c429880e5166e001459e85211672001c59984d5269a1bec421453781520394298824516422cdc2908b39000e14dc59985e92582569424d8a308a6f02a40728b370a422ce490b8aff062202e45184531a2f20be457340e595ce036e06d893f1641036e06d84171461036e002852101b6006c1a58b3d167224840038251049202a4116853106622c74a199469047e2bfc41480c322c64c2c3f782db0f5208ac02f80e48a6302a4290840b09a914ae0ba828f2021126e0028b3d0662126c58e4527a42e2bfa290d2950a420b6c28f80208a432c8420a8b37000e23e215fc007057d14661d985188a3f0ecc1d8851982c2001c115907115cd145e3d087272469143e0e281bf165914362f580c30a4e03ac3d488af06f2185c3aa8ce28a13291c5bb827f17090f9e1f38b768a03349413f8cc489ef160c97644758aa6) (ReplayFast.packedGroup 6 0x14f41854037806e3bea11ac499117200741e941a18bd61d5430b419788be15aa069c1e3134a4b4a016c5952d75006e00d8b43046a006c5a181111a4a0d2c016401b8342331c0cb8d25031a006c12f8351031a48b46958753157a06fc069943304923284116833106aa205c406831f2c52348212fc18d032e3494916803b0342331c6958753157a06fc061827901a60e7c1ac80a9103e4b1c42a8d21253a102c68741a1832e459c6924197834200b601d818d0036331c0c680d3032e317c00294331a5600b465041a1abd634a43ab944310fe45e417481a0846b075466341f98ea212f44a641e1860203d20d0c95118ed065e50280051a55034e16d9179198e078c069818116860b8c0078d290d22157401840d385b6057c83640ad8e461cac30b4077839604d44ab8077135902463ae827f01a60b74056881d2b9204ac0e2833b018606841898090815b030c3ae827f217e1fb44558875023a4be41bc85cd0eed02460698197015a218c3d28090815b034c3ae827f10ce024485f87a9103a22bc0fc95c881230cec0e280c30256065c0c5809104fe44fc08e884f03c20b7493c8875015a018410a93030fba1f64862823522da141c913800d1142041c23942158d0e156423b41db8b9e076a0fcc33b038a030c0958197031602443ae92f913d2076e199831a832f1d7413f87a1102e229493c95c925f227a4199938081a7030c3ae85eb038a09fc48288b126160e7caf2890b1036205c2e68801227e04742aa87770af64b8444982b5142d00ee0cb8cb101a6071401d82db173a001c17f830105d6039467b8c690eb2148a0cbcb9d05f200ee8bc8b9d0076039404189e11ee503460689464807703d4658803b0aba2e7417182dd19ee31a476d820523e2139201dc197173a10542cf8417169200ec16e8c68832f158c67b41878c9234020c0c2db02bd034e0c68aa4819f06bc94540578f5a1e5c21a400f830e034c57980cf177e065c0078b7100ae06dc328868103b60b845e883530da6129a02bc0d3001e065caf58b952826061c0698af3019e2efc0c68a57037e237440f888306de2f5c2059629174a2ecc26c947b17a1003e0cb818701a6033c5df805717ae12ec2ab8b9510460b6c75780cf177e061c02b8bd70976065c0c695eb0d222e549888d7d0a56003c5c2878f0b8601d612880bb00e9015e0cb8187031a295c0698af3037e587c5ca875300ae2e1436a835303020b6c757869126ae192432e866d0e02233446c880d104257246be82d10c3208540b784fc8303061c36a961f172a1d4c0c68a5701a62bcc0df80cf177e237440c88b30e020af432481b705de0dc202bd61f172a065c0c3818d14ae034c57981bf019e2efc29581811afa2f4425a837300ae19447de82ef036d065e0c380d315e6033c5df818d14ae07e45ca875306622e14191852b03020a3c5af8d7d17a20bc406184b5045a0ca402b83191036205c433913f04c2097c39681f5089a47b45e44057aa1a1cec147852b05b63abc0cb82d500ae10bc44f4329831a295c061818701a62bcc0678bbf17ae0dbc96f887b05b644fc32381968647061c0fc8b9506622e1406980cf177e0634a09832317ae12ec96f83c31af90c8e0c381f9172a0cc45c28ba5065206dc3b586f10686102c93086f717660c8ca7b8bd08687061c0fc8b9506622e145d28329036e1dac069941302ea4b3ca348753031a295c0f1859308161b849308bb306462f441a183bd20ee2d7c14f90108653034c34f854083f3061c0c68a5701a62bcc0df80cf177e57ac0db855716e20b84a2683ae83b7061c0c68a5701a62bcc0df80cf177e0b84a26962917ad061e0028bde81a7033c5df811117ae034c5e884ad031a295c0e381d5172a00145ef8775036e13bc37a865110fe2e1445f87f90a922dc2069c0d303aa2e52069c18d14ae04445eb81c7039600145ef8177174a093c44090bf030e02a43a880cf177e12ec0f1927916be4fac8d780bb170a25141988ef11046151416d805f2311033e0ed8af30396001406791af13b22e941f080d305b6110a069c1f9172a00145ef80cf17ae06340f18823140a0cc46be8b85065249cc8f3829501a6490a0edc1f903b6051c2a081db036e07e45ca82e3019e2f5c0028bdf031a0e845c2852b030235f45e884b10bad0e86198943083f3076c0db80cf17ae00145ef81d515e62e9428d887f100222fc0fc855716e107e6340948705c24d0c64441db819e2f5c0028bdf174a57ac5ca81db03961c745c2833113ea0b6c24d41dbabd62e540c68a57019e2f5c0e3800517be2e941278881217e0e8c93c8b5f03c62bcc1f48bd103b607e44eb96752bb20e8492143e98cde0a9c26593eb1c4a11a41d8968327190e8e05483a31b7a2f421d1c0a903f312140c68a57019e2f5c0e3800517be2e94127887b109e1dd427f8af303b6586caec8bb3071607e20edc66f031a295c0678bd7038e00145ef8ba5049e21fc4008bc907d204ac1d183b127a1033e1a9818d14ae2e9408884d103b62e549169355222a2f7c757848f0e62102c2088bb3090a0ef41a180cf16bd0fdea2e892c819f47a40678b85066240e21d7d16717ad0e8e16d82ef0cde2dc4153868924ed0d4e0398ba4845307048198db8841308a45b580830452078c2f8400f801e005c10489a081b7044406d4349aca636049b08f18862f))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc22f81c70c86093c443882109b210340e582d5169e276c1988b510ec2479c38c804f059d0b462db8b5082b3056426c428ba2ce105426c427597322d8c13c8382843f2ddc5a88279086106d65ad847282f70f440bd95eb09b105ee0da817b2bd6116410f83d105de0a9c9c6828a836b57ac2ae83d106f505eeaf5855d07a20dec10f806b000a11642ae82ef04260944b3e865d0cde0a7c1dc80bb04920b443f1823b061e0d7c13a89bb036a394c417890d02f5026e36095bf283a1a3c04d44598762087c18195eb074e0f442ae89270afe1a7c007804d0aba42a4a1a80070b9e41a43eb908a843f15740af95eb07a2087c277804d01ea003c310814f29fd00f601e83b8843f116410f82a888b30a8415485430d7219741688963049211646a34599ad820f4a2cac005083d14063028342899b01cc5c441218682030c090427184e23a8a011c02301e906ce8458f7d1e4e06cc7d241cda7564a340e643c384ce263a01bc501078500ae266802b006d164e2278fa1250a418a2c8c227125d0bc678292da83c739e473f418d83c60bc2093c18d024d03260f180c881c30634070402383c6008a0aac18d02a914de0c685368a13063428442bf831a0afa23fc1e308fd0dee0c6837a8b1f078c921403183c600c2216c18d08590c360c6830c880b078c202458d831a4eca213c18d084d16160f188288133078c04c4583831a1e322bfc18d0f4d15de0c685b48ad7078c3704567831a1b62087c18d021d0e760c6839c8acb06348174555831a28522a4c1e30ac9014e0c6805286c706341b1407d831a01f22a3c18d127507660c681d88a7f0634b5a453d83c62792151c18d054514c60c690d285af063416b4529831a3f22291c1e31b6d14860c68ebc8a37078c94c450d83c648aa118c1e30461141e0f189f089ff078c2c944fd83c6252227bc18d122513be0c6967689cb078c4da417f83c605fa271c1e3135113760c695d689b306346be43a9831a0ea2267c18d18bd13060c68dd88963063456944a7831a21e2251c18d0e4912760f1932e8937078c4ca4493831a2b62248c1e30bf1122e0c694ac8537078c14d448783c625120a0c1e30281120e0c68a3488fb063451e4477831a297a239c18d14a1117e0c68a42888f06345254443831a292221ac18d152510c60c68a46885f0634516442b83c614a2214c18d14d110860c68a5c883f0634538441b831a298a20cc18d14c1105e0c68a6a88230634519440f831a29021f4c18d157d0f9e0c68a7887c3063453b43dd831a2aba1e9c18d14a90f160c68a268787063455d43b5831a299a1d7c18d14510eae0c68a6e8747063451d43a1831a28aa1c8c18d147d0e0e0c68a5a86f306345414373831a2b721b8c18d15b50d560c68a6c86a706345174343831a106a199c18d15290cae0c68ad6865306345504323831a2ac218dc18d15a10c660c68a38862f132c12a42fd999a3052149cc8b05250bc63b486f2825b1a3c2cf83011a022b140da812c814f029c75a40c78db6031a0fdc341227e218c90a856703f6265c9a487dd0316041c00642d585da0ab206ec14901b9077e0ef8428858b102c26c42ad82be13720c9cdcb023d040e36d82508093012444a40ef889e040c077888c83130bfc07a40dd815203740c481670325036606180d905121fc415688e48587154c2aa8f9a824f2a0c55082dd148100f61818161007a0ed436393d11c0d0496092812700190af617580f4845f15dc6b3822e856b08dc9c291e880ef0bfc03b428f878a3d82145c99f051503c607892c8851711ac1ae426f8aba50ca130c56713a5097e18093d0844342e419883e6841f0b745fa40a5a9fe3c1a050c68f07b9007624e80a507a64c640508ef1002e007424841eb8b9e0a2a0edc0952115073629690d10e09068611581b682a7022c0ed87e6828b157425141238b3a141208ec0c304fa194a070c31717ee234418b8c8e81ab0dac07040cf832e109205cc5eb139902ce0c987ef023902462e784bd243901ae035829f0166150c35e81bd05fe133c17e809081671d8403540918586072c0f18173009e490a035c55f0d7a150c324856f015201ac2ce821d05f200141d580b309560bf405c840f08164b9404884e308f9024608782db019e035409181451a7e340c5a38c4d19b617640488ad4828b0b6c29092df09260c3460b41239a5e4b7c66740d5821e033c29f80d502464b7c2e08b26824734b45618c3d0a1a33ea06ac5310cfe1aa446388c3104222ac1ac8cd90342304a067c72515b24cdc56940b980d600142a186bd01660bf425583ab07620be4175821d044216740f1855d05b619240c6841b283e58a427a84d90cf2083c24594690656178c12981450246008447a80b9003631ec21296792c6e3e7c01581eb072214e4ac587c919aa0b1430a850f218e123ca37844f1b2d02e605c841f0b9e414c6c28f7c81731094b3c96371f3e562c2e7860f04fe338c66b8c910dde3342059c3ab076201ac10e859d03c60a7c35e96d31ca61b2405c80cf039a4a9405940cf9ca65b4c36481e30836074495292428173394c2ae840f08160e0c20481531ac101ae0de83b10d7a150c2d080b903a248b4b14922109a2130403540b981721af4b2485430bfa16841d581e3053e106c067825f099e48842659135081206d406a826f2485097e0f196d32d8e) (ReplayFast.packedGroup 6 0x2c3c340814d03ee028412e8045196a1e8436980eb01da090c0448027017e1dfa050c007025217bc1998cbb0d0205340df8cbd01860cfc01d940d2672540410b811709ce231445d88c30f52215402088ab01d64a6c05681df2bd1022e3478b8909be0032017cc59001a022c3b58cbb0eca32f43a58b89082a00bc65c825308e20ccc2058caf018a028465a825d0076503462c8cbb0d020cfc00684e90666001c03f81d101b6131c58781bf2672085c86480eb01ba2312050c5e90d020cfc00683330da60b24108885310024bfca54909301b5022e0068b89082a00bc65c8c59137a270419980070116028465a840b195e0314913885701b606fc131915b01d605b40b5802700c21dfa050d2610019022e006840b06662e2400680db037e1054916911509d201fc0178007195e03148ad80eb00c60184046808b0b3e22b2045c333037e00ec65e8c59137a270465d8b0f267203f43bf402f8f422e2462c833f001a0ccc06d81bf025200bc0338caf018a062c0b7826f190d019e205800c805f003465c87a1109e0ccc65a89870776489c0174045801a097465a8cb918b20cfc9aa922d197632f43f286810da601042f4802f881632ba006cb89066600342068caf000e32dc0e3802f110242fc8ad805f10f6213c2ce8045197619dc604925d07160ee4180851e808b0ccc006840d195e001c65b81c7005e220485f915b008a0394030934d004e21ec427913f10fe22fc06286050aba26f44e0875700ce44a490a925d011615640fd947308da35ac7be4067808a0394199800d081a32bc0038cb7038e00bc44090bf22b61674302855d18123fe47fb852d289e520c7c981fd18b1011642f800c805f0ccc65b8791014100365c4800d052e545a006cb8900ce302465b8cb90eb60ccc0e3800709e6220444390bf008a32ec2cf802f033603b402f87fb0666039465b8cb90eb6071c2798881217e001c5c48887008a32ec017819b01da01842bb8089004e0304659887f1002219c03389bd1382316492b89fd0716041c00687dd1c224d2c16d851f01a1011607280c1196604ac65b833319721d6c0e384f3110242fc43d884f10fe200443387b900ce001c34f936701a6316463794832d364fb45058045042a27340318101269a035491340d39712019c60482d9068503065c480e500ce302465b834325ca0b640fa8c59290604b465d40bf82d205ac6438cb50dd24f9a050ccbb066632dc0e3855d2902259c2768cb9197a12ac069831105261b74624402f868602846598333196e071c65c948110fe219c0338c09005e0e2c92b82d918b100be0338c0907e60b6407280a1196604ac1998cb7038e32e4a40887f10ce1ef43d5880700ce26f44e0800718b227f492b868904c6273406080bf269606e416d81090a3e03440a880e9005e1dfa068c59f254d02860728067181232dc19981c7024a0314657860117120784b0d813d0b3e0e6416d851f27a234dc1dc80d1014104961318c5929862e22033ccb9066632dc4de89c1000e019c07280b18bd6030c1a081c7290205747188ec7036a21ec443806100c644fc8b188e50b4e022c05894570f3102c6131818b1baa04943ee4067997217ac19980c3196e071c0038147290205740da887b227e458c4728045004e019c0588792852f057c03c806f1972017c65b8333000e055c20280bd0ca612ac3b0429389fa199a0c6c0c5221504ce255858f017610e4099840500be1512069c6590cca0bcc069818c809701e4025418d8db60632114c2e3045109e617a863484eb0a4c507426b8a96585a12ac4c704a9005e00b851c819b05ec06642618db65712122c0510825087e274830c81e700fc07941d985d613120cec74d033902ce1a082af056202ca0dac34513cd0576289952282b310fc15340c78c02552a028c1d9061e15740ae8b1b2b8a181413582db02b23b441248df1045a0a5c1af81b505560bb406382750a6209e410f80512ac20ffc216944310f61904206913f109e2e2c13096a4843f0764187826b036a341c4e341b584d607648a481d902ba15740da85f304a22c6c02a856c836b0c3c0bd826b03b2057414b830b0aba571410f940f061e09ac0ec815d052e0d7c2ae8ed104ea1d340ac80c70186094405482491be20b6cab083ff085a071c15380070c9212f499b88eb036a017ca68421f82b207640ae80c704f20c3c2ae8ed104d60a5c13a8249045a37c4ae28287053e028c2a693c723a212a45c886d3078e558410f83ff02de10b419081c704890f1ea8192cf08550a5e2ae82511be2092458d87712c5a5b0c2f984db2ac20a7c14a82970a9a0f1a0aec15d0a8e13648b3853f02f6148418782e90bb6160a1afc17b036d076618781bd0ade00140ec800709b2459c0bd8521061e0b6c00784550a7d09ae1d8835f252a09ac2ae8159074e001400381d9001e09f42e7920084d709ac1afc3b107660c3c2ae825109b200140bd803f1be2143426e824905b657149f1830b2a1a55841ff842d0e8e06dc13a84270a6219040da430fa2f20ab426c42d58daa0452168c07f15f90a2e0028c1882bb075426c415985162d7422f817b036e056494a81d50a8e176c2ab815c82b3056413a8b5309ba117c1458b5d038e05ec0db864300e6093c43f8801117e0b5456f870d0c821dec4fd81b505a22d3a16ac15904ea2d4c1458b5d02f6)) (q (ReplayFast.packedGroup 6 0x5b601182a282d7008c757416980460d720b3c023162d033601180cc82bb008c2774159804659220a8c02311f5053601183a88287008c2674141804612c209ec023094d04ce01184a2825b008c2494125804611f2091c0231829045e0118b08821b008c61f410980463142083c02306e1041601183548207008c60140fd8046312a079c02317e103b60118c2281d3008c5a540dd8046338206ac0231a7503060118d08817f008c6a040ad8046320a055c02318a5025e0118d44804b008c6224013802615747fc4013804a025c05680ab07c63f9c7fd8013074e0db47f68fe50c5a030405f8f4281830ecc73d40bf83ba154c29693ab0d7e18ac3e440ab812e0ec405f8ec4804b025c1d880bf1d8a025c70780250b5a02b429683e3074e3d0c73d80d51fce3f940ee91f90b8e004c1b485530f021f244448fed0156108a05fd391006902b61d88ff6812f0ec47fb83a71fca3d0c2e18097006a00fc1d98e0708c202b40f180a91fea1e042d586bf1b060f7c0df86b3258502b604e83d907e6360c73d4097817e3b1201ac3b306fe025c06e80c10aba0ecc1d380d1006a075c153860300461574124822d1be2102c00283b3007e02a47fc82db087e044c29b81410a7a163c1858397056607fc07983510ef202b41f440978aba00fc06e83a701a200d48f287330e6a025c24e81590c050376011855d01a200d420580dd23ca0c5c39a82490c0637b422e8e5306c503761d9837f07660e9c0eb855d01a2037422e860281bb008c1c28035081603042ae83a7076600fc72996d308d20a9c089864509220d8c04b945b04920acc8d3820720b500d601183a7068658a401a858d09a21cccb698469090209ca01ac02301820d0c8b38c8d000a15741d383b31ff20b6c78380d101a63fdc7fc81d31ff63d0c7f381ad03ba00d40f9836b0b4a03542b8864d268d034e011803b0036344c3bc80f907d103467fc8ffb0dee3f32060c3b30d8e531c0d040bf87d63fd2050c4cb08660a0204dc023192210d413f8cac80bb0744971405580460d0a025c0231d5e173c22b8b4c8047157c156840d0046026c0828055082a0ecc026806f0ec2012c011809b252a079493a874b0956013416d80050db6181464684d5084e04cc68d903680ab0edc011c023037a0154282405ba54a163a02ac3d10136008c1bf80c1007e4a541859127016a016c118850d0b1e103420a82db00aa017472984ab0142091426585268143008c02d809b016a4a5401f850d06fe03042c7805500ba394c25581af034e0cd405e84150616080c893805104620aac08782db000a02a436d860503b6197c2b283f5017e07e468d405b80460dfc060858f016a103420a9295013600fc16d80050c0a016c09783d10616416c893826b07b2466405080e92109028604d8051000a1554050836081834a541e58171000a026c18582911b5609ac153409b855a040c02a8415081a037406880050b3a098404d860501a6323406080e881a7040c06e859d01a6141206ec10301a200142ce8261081a105464680dd1bc603b4086814481db040c206859d01ba01c402a86db07663a4c10d809b0c0a0b3c12985350af2224c44d90c70fa651bc1a48f33079e3daa06ec103081a323420a80d107661b6c002859d04c2030404f834681a3040c06882ad00e20ecc02a821b088a163c07d86db0b3a3a4c04d86050a6a3c242bc889b0fa60d244468f6081a30344069840d0206323402a80dd000e026c36d860501d203b407e86bf0ba6399207ed0cf1ef903b683483df20c103ae0218ab5131d03a68328e9d0d7e3de206ec10300aa026c30280d59cf63d0c35f8fe481a7040c2ce8227025e10340c293910db609242c78053069e0a9a068c1230205030691d8274817f3a2c3ea8f98814323e49ad80a0815b030c93c8517073d0286054800507a206ec6a1839e8137167436d908b0b3a026c0038095081a438436d8248813716747fb408b8e6a06a2033c451042d01165c4800d801a48b4017c0450116003406d8067005e32e465d8cbd1966026c01d80a12c5232d2050c74d0cfe11340ce81992bea218c303832e813700bc659812b066606fc65c8cbd0e9a19fc006840b195e03142f4800d09a20744199800725c6321c19e86d504720a243d0816712b203aa045c00d01b6074465c8067197632f43a6802f196619fc324940d09a24b8c643833d0daa102c2348caf083a1002033c00d0ed6019c180807e80cf00bc659800d04f23164344876b00ce302420a8cb908ca0394916935524c232f43f2803b196a113436983a481134b3c2834067801a105465c802f196609e462c8689067e167c3b5833301120e2c12d8237190e019c657809b0bd24bfc3348853197a1f9416a40898b3e02241808518811300340178cb304f23164344859f0ed60ccc00383b90816017c0418caf01ca03140df80ed0f4a219c9aa92610076113465a407f8b121a32017c02f0286003403f876b26aa3644930855b2c7a0bd45c4407f86660034274807f01ca06fc9168cbd005e0aac0038cbb0e9a2e240228cb908164bc4657838b018a17a490d83fb00be018c42b884f0fe21eac45280eb0c2e15c40ec8c09057e44a47ab9302808b1054006402f801a13a44de89c10666001c62c8b89005e3024061807f245a036c65e81bf0252102c20a8caf19721f942f7808b1976) (q (ReplayFast.packedGroup 6 0x2e64a189470886003c9f5818316a502ce3ba81b6814f305c57e85db16a60bac5f240a181fe548a01bc10f003600dc0d4948110fe221c4008821056e31741f385ed18f101d605c823880d31254457406380c600142074063824a039403a83a30eb6173c25e80632bd60e4403484830ca213ac43f887d117e22cc07b87290b461aaa034c0630b46018c03495eb0722039403a83a3014219240538557074101a636986d5063210bc2658068814f1a0419f84bd024a173c3ad901901ee065446988cd1002010476b85e90bd607d420892e5075d0286031815b078901d6916840f22ce018e09280e50b9e018c2ae904080c715741a98331085e049407286b504de04f2023c1c506b2206c45f88670f7204ac91e94dd0c6e08a49a48903008e018c2b88393064e43fa030c0c50bd21d7413f81c50676207c40b881d0f522154455915b07f657a403085530b961714285857b0d9e224c02090d50d060e52013c23d28b50006278887b227e220c44385eb297e446c3ad93d7023a458c472802702a60c4c18a8121000201d40a586a305ce20246ea4097860e05ea045c905103e215491385a5004e08ca042c55b22220a74042843a80eb17ac061827d068202cc06c40679daa31845664015814e005202bc499272e44341054031829a04b409e85db0265004e00282db002600c48bc8ce280630b6c01883b720e100c6002801305ba32140db82db0aba0302009c2db003a157400285750026337416e8bdb011631fa009c01300ae001416d857517321a442ae803080af001400982db0aea051c85c805701ba1574a918881217e019a009c2dd028e015c16d834b037e1d7c2798881217e01d4348801280eb157400290b900cf57b438a82508027019c02b875f06961574002803112d225b400b8b630306004a00bc01700e9004e0a382530162087c00980a90499019e2ae8005001e022c05640578aba051c00283732bd6019c02b80f480cf0074002832b020e1d6c0a395eb06520b6c2b3881f1106510202bc1270d2200c41c1402983820d6440d87b90c350076014801d00ce001406a80a10382015c1b980971a16102c68e915b0f42213c34c96291a79028606a80670aba3fe4014840b0141015e02b80d580ce00142ae8029003a459c08880e91662103c5a6875d08162d0448b898d15ee15bc16d82df16320306a4690bd006102868b38067000a03741948045198206fc009915b0f42213c34c922719ae131c86640578816019c002855d0052015c19180130639015e002801d035e019c0e082e306b2206c3dc819f0e0d00a600e916700ce04440028029002615747fc8d0b008a039419189f3018227bc20581c105c617b4031806119da206c40f88170bd203141be893910ce200442a913f07f206ec2b985710b4a0234373912900ae33f4a548747212631c202bc2e3025618dc9a490fd120500a602f801d22ce019c00280290222342c02280e5064603040e082e3081633b41be8831127100a6205855d00ce00a4268919b00ad00a62ae80671ff2017c00e9167000a00a4050907105b6034c78290bb11ea36cc89d40a1a2ce044400280e91662103c5a080f905b6028422b402980ce017c00e9167022200141b9809719c62d3468e890f01f100768b3806702220744002869f0ed6157427c92610816007406a8029021607c402f8045064603046768ba90b3e09e41dc858107160df2085c0130a3e0c045d4402980be00a41d383b1035900a601488f5008a039419180c119da07047eb814f06fa11d449c40d58ed6498408881d109f2102c00e855d22ce019c00280d5002623d206ac045064606740608ced122e26342b782db16921602050c249000a095c154408b8d2200c2033d1670142001403e81a10222022cb14809b00cd022e0e884d1031e445495280bb0115019e033810a81371dac180807f0552141c2ae967a80cf00140d0833b00fa05b40d7806704fe103c18d83e905c603d413782eb0abe026c1bc80a9000e1b5c4a886810966211c438821129be182422783f080cf00140d7816d03420cec03e810701d2006c06a81bd05c603d413782eb013602b4003816f025225442598871041a537c06f80668217001403e855d000e042c78e8efd1e4e0f6c2d281ab0a723c5c3e683b1224253fc2e840a18816001c002832901ba01f40d08cc1014212ac26884c71996335c0ee869918ca21440fe886f056a498c04d40a1800e001403e81a1243e1cc43b5816d23d2026c0508ccb03ba319417592d881430cf43a580050652330406280dd0bd2044459881bf03a2028466b8699077a1b5c0b7885110a60454121886f0cfe319424b909719a1028639890b302ee48ec050873721c2163c12341dd800a04445988129067e03741948007037e01f466085e9018a077425584c719ae1a641de8851091a21140b7809b046e49ccb4c80a92cc609220eec00501ba33042f4800700fa487c3a587310ed642cc8f4816d01361a043718cd70aba48ec3f5824883b313fc2b540b98bd202e2085cded0215008e01182fc81c3008c070401b8046006a007c023001d0556011815483af008c29b41d3804614220dec0230a1d00de01180368373008c27041af8046123a0bec02302f906a601182b8834f008c1bd41a1804615fa0cec0230fc9066e01183cc8333008c1ce407d804601f20b8c02318f5) (ReplayFast.packedGroup 6 0x57d42e7887301b902ae0e08041004a1d7406e83ab05c602ac1a886512c5210a436989cb096a49ac1da833108ee531420d84210b9e254446995f4815701041d582e3004a02ac7608819116600940e884d12c5210a420d92e3096e173c48d8096815701041d582e30382009400385cf03a21344b14842925c612dc369926d012d02260418c4c80db01b46274083800a01b2020c0dd0b3e097c012808304fe071404380dd0b3e1a7c1a880410026022405c84bb030e4b7c07882db0b9e45c473b80ab01c902e604480870082004c041802501ba2c3405c89188113119406e404181ba119404380dd0b3e00940208b0d160e061c3b580e524c2102c58289411601010606e83010082079c06e83010ed601fc2cf82791a02021c2ae802517ea022482085cf17cd0226198809702ea0222020c0dd010e313c2cf8d010c920c04012808304fe071434f875d067603d416e8bef040a025c36a8331125a0d5c81f8f59102e181c6b88551008102e6102820e8157009448c84bb04fe071416e897112e602ac2e78091273603c429785e50bce0382055c02502722462041c08700c2105c00980dd08ca018c06e8301040a03d416e842080c3037413c876b0b3e0c048b8811a807b018406c4025804a00140554025810600f426881d12c5203b401292e3096e025c198903c807b00f408b80b902120b8c07a80dd069600f408b80b906a2042432882e301061d4c08281c50aba0bac07981290d021fe410b8dc9118a22ec02f83312c5221ac3fe8103047e009429293ed1dae51a4086828703ea16142c840b981ba0c0404180dd017218d407940b9807a079c08b4083807a045c37680dd01fa004c03b82050602079c079403d8dda00f4036811101f900f606e803d01e61bb417b80fd10d2004a01ec0dd0556020c01e810905be062406e403d8b3e0c2401e93a50449004e036869f0242037405c841f015601f460c9287161a004c48c40b9812e1b540908127020a106405c833104f6106a093c06d0242054404b812702460cc409a835101da27d416d8794826b0cc436a84bb038e03b412789f510fa0b6c45996af0e01049e0e380970daa01b409080dd024e0d4425d81350602008cb5792c8826b0cc48d4412780da045606e810b86021e52036c06d0215025e04b8c05000a01b46009167012e3014002806d1802044457d810308ee2fdc5fc854f08162fea04bc097010e301a04bcbf9020604546008477038e1a7c4bc897501ba12f42e78301012e15f404880f10bca179c297879506a20386327850a812f025c070411581ba54bc9168c0706024d541a8811115f611dc5fb81c501c2040c5fc85cf097e04545f182dd02523b04458881b10321cb4395880111660aec1ba82870c5d045613c80dc821701dc62a40a785be03d2036c121014e01dc06e8c19015601f46c78b0d12320b6c16f8bf5239601b2053c59500ef029c05c8077083502e60e480f903aa106203bc0dd014e0eac08284d310fa22cc43f85cf097a1d4449f8419123611dc05c856300c6072c03b8719026a0a8405d8c7481730eac06e82ff05d6018c4a88420814f037449f80dd250e029c60b810901ba2464132844b066221a460240a78216048407f80a7022e363c09140a7824203fc08a810b038e029c37680dd055200bc01186490171045607f810b038e363c07284bd0b9e024450286a501e101b60e5813700da42b2085c0dd127e0374943810b027a048c17180dd0f2250c4320887f0662043440088bf01c21deca6280f28217157406e827f022a21fc45f810b0ade0484975813d04a2029c2ed80b5017608940a68125a17a126a090c93f01b904560e3824f000d042e13f875101ba1e4444088ab127e042c32484a1014e0aa2085c0dd127e1bb4353872d00460efa083c7510daa068c11c40ffa50e037207cc1c70386018a06ec0510aba3fe4007800516c6173c5aa40d98bd2432a06ac03324fa56b411089eb2171034e1a88c0f2996116c60b40b1801e252c22380b116a901362e780d28097060416d803302d614a413f855d000a01347fc90710096567a060c1991ff102e625e80f08167516c21b85228067003c0598b93245a2e64266803317222e242e784c70aba421a019c045001e02cc5c9922d1732173c266855d00662e342689086806702cc5c9922d173200cc00786511282102c5c540b3899a003c2748501000a2e240598ae5039646bc007844323fa22044558b9913d22d4c06b81730176121c0278404816700cc0028b990166003c22191fd10fe219c2ae8b890172173c9b38b8f073241a205cc38b171202cc007844323fa2204455887d108a2e642e789e916a61c841dd83ef07da02a41bb8e5d031e15746de84992c6e2e32059c4e900a900ce22180b315ca06fc0078b8900e603045c984f110f621b405c8b990b9e033490e80f10a5e19242b7803316ee15f42f385e5036e250c4a3850b0c9e18b45c694df27a22e4415395bf05de132c0bb938d0949030600780b9173200cc5bb8b8900e606dc066876b24c2102c5c88b8b24c617542fa40b9810e06da019c033036e02e44928b92817302e4019c0331732035406080d88067157401981b681b30114376800f17262e345c884ad0aba173c26b908681ab2e44066800f245a2e645c4840b171601a603485f4818306dc066800f1712157444286b51731)))) (q (q (ReplayFast.packedGroup 6 0x22ac10892f90bd200345d88317027500be340800f0e9e234c466880104723b5c2f585e903ea00349728bb0804706dc007874f088a194401191b122f20ba4244819b16de1bf44a888d28047157495e80510045005e002800100062f6c00995eb22f206dc17485db16e9000e8b380018026003c01981c10002000c0bd80170082011c0179233103a22ac0bd869f001e252c4a7840b007a2e6a023c0410002000c3b5817b00660014007833124c2102c023904d170201a45bd4047800600042ae8033002e003c0ba826f28d24b3c00681d904920b6c4dc4041803a0002017c00f00e607aa00bc0030aba00140bd80c0800700bc001855d002e00141c18013006606dc17181c12866111c0cc82d703a601cc99e402f802e000c0028383002600cc0db82e30382003caae88191166111c0cc8073123609bc21840178006001402880588007004c01981b7001e17b440f88170f5244fc0178001008e13440018013036e0014129801704de0102023c00f0002004c01981b70bda205c89f881f0f52001490f8731081600bc12991e900822ea42a78bb6808300cc00785ed103a22ac40c88b3103e21543d4881705c6070402080730a9e173c48d8b7a80832034007803304fe1d744a7894b173641345bc80c50bd2489c8ad80d92bd2599411c808d0b4a15cc045867d063e0f22017c55d006600348b1924724f1005e2058000800706dc0098033001e17b440f885504fe00040029259081615042c38bb6800300cc002800f00820004223802f2b5a000c82682648007001c009852b005900060098033038201040398005008e0b8c06691c5001e0184000800d036e0b7416d855d0006005c06a400380e6003ca3481750a5608dc8f4901116ea05e436687310b9e0244964856f0c92000a030c013006600140e08041008e0b8c06680598aba0302023c00f00e613c444388210aba00cc482955d10460144a1982d680831574002800f033616647fc402f8066003c2238919174500b65d1894f0161004e02081b7005a004c007802f15e203e42ae92bd22f200145718af70daa03940be807309e23fe480c887b0ca221b40d482e9062e04ec577926315d10106af5802d8082021c0ae855d005901060ae8033005e2bc4072807300964b7a017d1670aba0574916802d82fa3fe2012c013001a01440028181039615747fc8033001e0dfc027805f00f203d42718569017a06643ae930b248e0c92011c19b1ff1004e0ea80130aba003403180c3127e01440078af1036a491c05040138ee653a4a9387732a5e48b40068051001e05f457b81b70bd601643a788a71166095488a8aef2dca596a006c0dd0026519c012802306a200bc60b802d0082004c9168c19083206fc99c8be501ba003425f82eb03a258a40428c1121f6034a020c025002613a41684023804a03740068013245a008c0168c1909a258a460884b70aba3caa017c061002500b600980250082305c3b5802f245a0374011855d0b3e09e4180802d00fe032c0d94041804a048c06e800d002648b460c802f06a21944b14840b18222504605402f804a048c009922d18321d3c06e8115182e15740178041181e09742058c1118161b4c2f48023001a12544a086a11c8e0202020c025008203741758be5067e045460b8123005e15c42b982db0aba1114009922d18321d3c4bf897b00463df46c2936120a61f243e9840b0766431c6058ea1274217a427385150da21f1a017c02501fe2bf408a8c17008200bc60782db004a048c009922d18321d3ca6e88bb0ffa231443589350cfe03741758be520b201d40c8402f804a004c9168c190246037412e840b1822302cab7802e80830094009922d004603fc57e84450aba03d47658f7d076644c2009c04101ba011c03b83070abe02a402080470dda004c03b87510aba009406e8419038e0c040ba810b0e3a51a49678351058e2bf4011800d09ca0dbc4d8887d11020eec42290bf07e20ddcb3e842b25ee039c02a80bd08fe0e6c2044047804a04841454041804a0484609402581fe0094023804101062c1a012c047004a0d2c06e922d011201b40888063027a2c340e281d109a258a497180db160a025c58f85cf096e0cc49374089808e01040888b0a80db0d440368651008e0d2c06e811100c604f40e280891b861a0415e8af881130d2c023806300da1944020802501ba112cb148b05096a110419880f080db48b40238b0d01ba0bfc0b180a717e9011e023806d245a107c012804118aa17b440d88bf10020b8c06e877b057a2fd2036c0470082001403640478082020c0558c210082020c0558417004a02242f6881b06960b8c099875d0a9e30b40238c3d153225445f740ab81720094055827f0382010407084d1031e102c61280a9031a30ba070c0e101720094055827f0eba0b8c2f68819116613440c780a900ba12bc04b833113a259940238c1c81c302ac0709629004a102c60f854f185502e61a88025015609fc0e080dd0172038417186511b861a0415e962917d903860209629188d02e601280ab04fe051c020834b017203842258905103a22ac2058c2f0bea3092070c041004a09fc06e80e1188203b4078c869012d03b61fb962681c30374175802504fe53148888097050e0cc4407892c817312d401280ab04fe07043ae82e30bda194492a82a51032370c04b88b30d02) (ReplayFast.packedGroup 6 0x11141ed8031002236cc04e83d507e60f5c3e5877d0f9e204c3d990d50aba0c147518e9504e20464224873f071e0d9c31b8336806300540018e671cc2065c2128d8480530bac17f830105f20b6c00380e5033a011401481c107c2085c1ee402f802a000c74880098046000c00a802b0d621f444168301001200b4035802f000a4fec04a809d1b0a11146d9832d07a900be001802d00d6089c0048023002a00ac35887cb0efa1f4441687c90fee14e417583010aba00446c293f924f6019422283e5000a36cc910802f006204bc10c825307720f5c81b88f5016e401c6aa81cd050604042818331051900c604f83d720c900be0048d85088a00b418080230006005401586b10fa220b40028db300ca01ac1dc83d71e3900b600882a6804b1f4441683e527f50026008800900d60a9a004c01520a2000c113801500220094011802b0d621f2c3be87cd0fea1f443d9853905d60c042ae82db206237f48028fd702023a6c30683b9049237c412981ff04ce4e74142802d0ce2411c00480e301be413c08c93db030a0dac2d2883902920a6c3828093031601040b89538805b183437d81cc804b005478b402383720056011855d002a157c01183b10006089c2ae8011005a3a2c018802e80470ec42ae8023211614cc2ae80230abe00448068f27054e4f0c9ed40238abe008c012403180620922012c3b100220a9c016903f0a960092011c0110abe0a9c324853906020b6c0118005277e09ac2228da7279100c6153854b007e47dc75a8e5301d500be0018e651d3a11ec74b40258a720ec4008900b1e4a421423d802520e500b69c882a6804f40347db930d20e900969ed844523ed008e29981ef074e3c6a00ac0031d41004600a801103aa000200bc2fb0001004600a80110762000ca304015802e008c00b80150022157c00b83b1006a05ec001802106fe0c2a011c29f0029005e00883b1000608ac14f855f006a00fc2ae82ff0602089c16082db1be2004c01183a7212a394c28880252866005a012c1f5050e4e340f483890a4607440d483c1006d008e00883b10006089c115855d0582157c0098249053e00d401f82ff060211a4089938d0086005e02e8030802709246f8803f025e061400989ab0f11004e14a80268023000c008837f00010046011829f0aba127c0f687cf1146004400b82eb286659ec9c6899f0b0a361431f829f133e11ac09f80128047005c008800304460804154863b0a861574b3d842a802f008c000800f004a157417682fb053e005c0d3853b271a11ac27b4025802a008e0088003044e08ac14f855d0a9a07fc0dc824907860a642c74013853e157421f90552062412c1c686548023004414f801300a20bc200bcf05002d00861768000802f000c6c28e6b05ca3c047ed808f028e0002009c0110aba0a7c17582f9002e0bc46f882490b16165c00993c7293a267c0a14017800644f2008c011002b000c00a4011800608ac154855d0a86088c2b08671002e00440518248802f0b34165849b0a9202d4120401582c20002009c0a3078e1f12008c219078e00647ec40038006004417f81471a0e01e40378025075a004c08880548027035c390856902fe09dc28d40118766000c00082f9043615741db83490f921f2c863877d00e20eb4008840b0042004cb1481d1058a130c02d88f509ea0054129853503b635547d28e1120d100560aa81432c6e14d46aa81da802715744ff4011875a000403d807100060edc1a487c921aa0be410d82131a0e157402f805507e64b9400884e30492005447a8133027a053498b812c8023086c0038d730e363f440248f9080070ecc0088111002248b41db800100e21bac15480f506921f44009868500420eb400b8039105a15747498381088a36cc910840b005e000c0118167229e53fc3069433089e0d6c83f4023899252bcae08022802f157401640138136227a001c0032276076a008c15f076645e41db86eb075a0154009800100f601c402f80f5002e00f40eb8b0f09822c541048167018e12e408e800d002202cc72e403d876e1bac1d6805500260d243e8882d0aba3a4c000805f01ea0aa40109581005a0e04017803d03fa485c72e8721045e2c540b380670476121412884b9014a0ce42e7939701de41fa01ec10f027a04cc0a0812d288604ac95c887f089e52aa017cf07089e011a016c03d1fad005e1d6855d076e11146c292e71e1200bc8284013876e000403d855d05521a7cb3e865d075a005c01680710aba092412882a1016a1d2400940478aba23d485d8b3500ae3fb2020cfd720a2119c27d402d8aba37c41b2401780aa0fcc00b83490f961df43e8882d0f9243547499581005a14d40d9838122ee02540018f25237e065c2c940179ae6005a01ed0511e2e00be82184670ba5005e00b9050805b41444958f9c8047064c1254017858635c2009c3c30f11000ea2f8d72800300042ab80032bd60002001c023002606dc01680170006122c2ae800f08a6176c4b38b6516d221ec03985cf08aa3fe43058106805b008c00b80130006122c000800f257a003402885eb0afa00b2011c0012bd600042ab800300260014000801700462ef40db8a19039e0f4c007874f0916066c01792bd23ce00340549190805f2e8c039819b16de1a04094833f07a6003c3a78b83236200bc07b8649054e0a1ca4388031002)) (q (ReplayFast.packedGroup 5 0x148bc8017000b002400880070aba092400780051be20aa4150967d00021974af6814500e21d24006829100cd004600f8004801f001400f93d100121b1c00095ed00f6381a005c047001900260af8303000b0014004800b05b6001c025855d045601ec01c8047008a0b8402b8251016a0492004c0050aba0024005c039000a4bac019834d0021002601c800100b6010c0b34005800a03d2003c22500010016005855d004e00e40078013053e157c12493bf1be2001c0028db300121b14057809f05a620ac02a4009800e015400a8008801715740138039001e004c2af8249277e00046f8800701760744b148ded0016027c27a840b00321b141d6801b009a01a4030401b806e010c01f83cf005500660e882271d4a475c029829a8027009c007802105d6157401c801b0aba00e41348251054e004c02180188037000c021801a8033017c00d400f8aba003c14f855f004e51c4331824900020bac00c8e93088a008c0a280fb006e223401d40198aba37c412486750cc61924a388039004e0e1c70784611ca65b4c064801928ca089c00e804103ea0264023804500c6015c024874d04b1003e007855d28e2009c1248df1054e1c0ca4e802128ca008e00e83b880430084185401d844e01b4006400f8362157400880090aba019401c8027008600b437b806302da007407480bf0766008c017800f05d6513ca4180ac804f03d417f80f50222072c027837f00f2055c202803900a2009c02a406d84a60692028c25300a100361e1800c8007000c147406984a60552005c0030015019e129878880cb000c203406384a601f2030c0032cf1017e001966880bb000c5e5405ba91e003202cd2e50019015e129814c809b094c0a1404984a60502023c25302790116129812c8087000ca1a4041931e003201fc0031e6500f60018f3e8077000c77e403980063d0a01bc0031ec100d60018ef88063000c7a5402f800639c2016c0031efd00ae0018f6a8053000c7a0402781ae0032012c003003600ec0268f7c8047000c7bd401f86020c0c000401785f2005a00ac003065a5052008c0031eb100267be800380120004001837e8013002400882a0801300242ae8023003e36043e487e1002a0bac180801100060094035822707723a6c6c284452c6e18e401480051b660f5c04f9041004e099c0c2839708f209b2014c55d023e04c41fe8234804b007c00480150aba3fa46c240238aba002421e401f8012157400a9052801300542ae8003001200b432480050052007c001801500460024017802d1b0a033c001801500561ac43e487d1105a008c004802f005a001403583011d16009432480291b0a) (q (ReplayFast.packedGroup 2 0x2a001c017000a01ac1d880030aba09240b282db054e001c10e858b0b2e0bac9e3846b25d2013402c8024800f001403583b10aba001c34f817b006a00f401880d10cad001e000800500d60ec400181590aba0bb42af800702d200e2003c46f08d6100c9cb81a7005200d47fc803d006203441ed8462800b) (ReplayFast.packedGroup 1 0x322f200141db800306fe001400485430002088c2ae8249000e00e2004c0030551001e150805d0c76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34505 : (runProg 6 (evenMask 217) (s34505,get4 s34505 0) p34505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h74 h78 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z7565 u88 88),(R u1 Z3 1)⟩,⟨Z950,Z4656,Z950,Z950⟩,⟨(R u104 Z2007 104),Z5450,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2852 127),(R (R Z6551 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3761,(R (R Z7836 u44 44) u108 108),(R u100 Z186 100)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4836,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2240 u108 108),Z5650,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3025 63),Z6808,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4020,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1435 90),Z4958,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2514 49),(R Z5810 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3200,(R (R Z7085 u74 74) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4328,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1736 u36 36),(R Z5253 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2678,(R (R Z6114 u74 74) u88 88),Z2678,Z2678⟩,⟨Z3322,(R Z7288 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7665,(R u65 Z32 65)⟩,⟨Z1016,Z4728,Z1016,Z1016⟩,⟨Z2086,(R Z5477 u102 102),Z2086,Z2086⟩,⟨Z2896,(R (R Z6610 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u94 94),Z4858,(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u94 94),(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u94 94)⟩,⟨Z2342,Z5690,Z2342,Z2342⟩,⟨Z3073,(R (R Z6876 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4086 u102 102),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1473,(R Z5003 u102 102),Z1473,Z1473⟩,⟨(R u113 Z2535 113),Z5844,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3229 u94 94),(R Z7160 u74 74),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4436 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1800 100),(R (R Z5280 u20 20) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2695,(R Z6198 u82 82),Z2695,Z2695⟩,⟨Z3392,(R (R Z7383 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3668,(R (R (R Z7725 u44 44) u94 94) u108 108),(R (R Z87 u74 74) u82 82)⟩,⟨(R u86 Z1059 86),Z4750,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2134,Z5497,Z2134,Z2134⟩,⟨(R u113 Z2955 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3861,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1369,Z4889,Z1369,Z1369⟩,⟨(R Z2371 u14 14),Z5731,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨(R Z3118 u108 108),(R Z6949 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4206 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5035,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),Z5870,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3257 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4519 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1875,(R Z5296 u20 20),Z1875,Z1875⟩,⟨Z2750,(R (R Z6331 u44 44) u108 108),Z2750,Z2750⟩,⟨Z3463,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z146,Z3708,(R (R Z7771 u44 44) u108 108),Z146⟩,⟨Z1153,Z4802,Z1153,Z1153⟩,⟨Z2170,Z5604,Z2170,Z2170⟩,⟨(R u90 Z2998 90),(R Z6740 u74 74),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z365,Z3883,Z365,Z365⟩,⟨Z1404,(R Z4924 u20 20),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5751,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3162 127),Z6999,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4242 u20 20),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5220 u20 20),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2624 113),(R (R Z6010 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4594 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,(R Z5312 u20 20),Z1933,Z1933⟩,⟨(R Z2800 u102 102),Z6442,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3517,(R Z7531 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R (R Z7618 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z960,Z4692,Z960,Z960⟩,⟨Z2029,(R Z5455 u102 102),Z2029,Z2029⟩,⟨Z2863,Z6559,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z199 1),Z3765,(R (R Z7845 u44 44) u108 108),(R u1 Z199 1)⟩,⟨(R Z1257 u26 26),Z4842,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2301,Z5655,Z2301,Z2301⟩,⟨(R u63 Z3037 63),(R Z6829 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4038,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1440,Z4963,Z1440,Z1440⟩,⟨(R u49 Z2522 49),(R Z5815 u102 102),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3208,(R (R Z7091 u74 74) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u78 (R Z719 u74 74) 78),Z4348,(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨(R Z1763 u102 102),(R (R Z5259 u20 20) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2682,(R Z6146 u74 74),Z2682,Z2682⟩,⟨Z3328,(R Z7293 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R (R Z7679 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z1021 u88 88),Z4736,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2108,Z5481,Z2108,Z2108⟩,⟨(R Z2907 u88 88),(R (R Z6654 u44 44) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z247,Z3828,Z247,Z247⟩,⟨(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u94 94),(R Z4871 u102 102),(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u94 94),(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u94 94)⟩,⟨Z2347,Z5703,Z2347,Z2347⟩,⟨Z3093,(R Z6895 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z518 15),Z4100,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1494 u94 94),Z5007,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2540 113),Z5850,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z7166 u44 44) u74 74) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4458,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1847 100),(R (R Z5284 u20 20) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2713 49),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3397,(R (R Z7400 u88 88) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,Z7745,(R u1 Z104 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z4773 u20 20),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2142,Z5502,Z2142,Z2142⟩,⟨Z2965,(R (R Z6682 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,Z4893,Z1376,Z1376⟩,⟨Z2380,Z5736,Z2380,Z2380⟩,⟨(R Z3122 u108 108),(R Z6957 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z567,(R Z4212 u20 20),Z567,Z567⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5054,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z5954,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3263 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4528,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1896,(R Z5300 u20 20),Z1896,Z1896⟩,⟨Z2761,(R Z6362 u88 88),Z2761,Z2761⟩,⟨Z3488,(R (R Z7512 u88 88) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z172,Z3721,(R (R Z7789 u44 44) u108 108),Z172⟩,⟨Z1168,Z4808,Z1168,Z1168⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5618 u102 102),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u90 Z3004 90),(R Z6747 u74 74),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z376 u40 40),Z3930,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u90 Z1421 90),(R Z4929 u20 20),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2454,(R Z5791 u102 102),Z2454,Z2454⟩,⟨(R u127 Z3166 127),Z7012,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4249 u20 20),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5238 u20 20) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6015,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),(R Z7256 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4608 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,Z5435,Z1943,Z1943⟩,⟨(R u63 Z2814 63),(R (R Z6474 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3536,(R Z7542 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R (R (R Z7638 u44 44) u94 94) u108 108),(R u65 Z20 65)⟩,⟨Z964,Z4710,Z964,Z964⟩,⟨(R u104 Z2064 104),Z5459,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2880 u40 40),Z6578,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3774,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1264 90),Z4847,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2316,Z5662,Z2316,Z2316⟩,⟨(R u127 Z3051 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4046,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1453,Z4983,Z1453,Z1453⟩,⟨(R u113 Z2527 113),Z5821,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3215,(R (R (R Z7113 u44 44) u74 74) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u94 94),Z4358,(R (R u78 (R Z723 u74 74) 78) u94 94),(R (R u78 (R Z723 u74 74) 78) u94 94)⟩,⟨(R Z1787 u36 36),(R Z5263 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,(R Z6158 u74 74),Z2686,Z2686⟩,⟨Z3352,(R Z7310 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R (R (R Z7692 u44 44) u94 94) u108 108),(R u1 Z41 1)⟩,⟨(R Z1045 u22 22),(R Z4742 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2115,Z5487,Z2115,Z2115⟩,⟨(R u49 Z2929 49),Z6662,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3832,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1351,(R Z4875 u102 102),Z1351,Z1351⟩,⟨Z2351,(R Z5718 u102 102),Z2351,Z2351⟩,⟨(R Z3097 u44 44),(R (R Z6906 u82 82) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4112,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z5011,Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z5859,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4472,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5288 u20 20),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2731 113),(R Z6226 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3417,(R (R Z7429 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R (R Z7760 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z4778 u20 20),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2146,Z5506,Z2146,Z2146⟩,⟨Z2977,(R (R Z6687 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,Z4897,Z1388,Z1388⟩,⟨(R u78 Z2387 78),Z5742,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u63 Z3126 63),Z6980,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4220 u20 20) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1627,(R Z5210 u20 20),Z1627,Z1627⟩,⟨(R u49 Z2596 49),(R Z5963 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3267 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4540,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1918 u102 102),(R Z5304 u20 20),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2775 u22 22),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3495,(R Z7522 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3737,(R (R Z7808 u44 44) u108 108),(R u100 Z177 100)⟩,⟨(R Z1177 u88 88),Z4812,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,(R Z5624 u102 102),Z2189,Z2189⟩,⟨Z3008,(R (R (R Z6759 u44 44) u82 82) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u104 Z383 104),(R Z3984 u20 20),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1426,(R Z4933 u20 20),Z1426,Z1426⟩,⟨(R Z2478 u40 40),(R Z5797 u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3184,(R (R Z7027 u44 44) u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4317,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5244 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,Z6026,Z2652,Z2652⟩,⟨(R u127 Z3299 127),(R Z7268 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4618 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1950 u40 40),Z5440,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2834 127),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3543,(R Z7554 u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,Z7650,(R u65 Z25 65)⟩,⟨Z969,Z4718,Z969,Z969⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5463,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2885 u40 40),Z6586,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1271 90),Z4853,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2326,(R Z5677 u102 102),Z2326,Z2326⟩,⟨(R u127 Z3062 127),(R (R Z6869 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4074,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1465,Z4990,Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z5833,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3225 u94 94),(R Z7134 u74 74),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4366,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1796 100),(R Z5267 u20 20),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2690 100),(R (R Z6178 u82 82) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3372,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R Z7708 u94 94),(R u1 Z45 1)⟩,⟨(R u86 Z1052 86),Z4746,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2125,Z5492,Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z3854,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨Z1363,Z4882,Z1363,Z1363⟩,⟨Z2359,(R Z5722 u102 102),Z2359,Z2359⟩,⟨Z3108,(R (R (R Z6912 u44 44) u82 82) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z545 79),(R Z4196 u20 20),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1553,(R Z5026 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2548 49),Z5866,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3252 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4506,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5292 u20 20),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2739 113),(R Z6294 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3434,(R Z7491 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,Z7764,(R u65 Z129 65)⟩,⟨Z1136,(R Z4782 u20 20),Z1136,Z1136⟩,⟨Z2156,(R Z5599 u102 102),Z2156,Z2156⟩,⟨Z2992,Z6710,Z2992,Z2992⟩⟩,⟨⟨Z349,Z3879,Z349,Z349⟩,⟨Z1393,Z4901,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5747,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),Z6995,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z608,(R Z4231 u20 20),Z608,Z608⟩,⟨Z1631,(R Z5215 u20 20),Z1631,Z1631⟩,⟨(R u49 Z2610 49),Z5994,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4548,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1929,(R Z5308 u20 20),Z1929,Z1929⟩,⟨(R u86 Z2788 86),Z6426,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3501,(R Z7527 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3756,Z7813,(R u100 Z182 100)⟩,⟨Z1190,Z4831,Z1190,Z1190⟩,⟨Z2230,Z5636,Z2230,Z2230⟩,⟨Z3012,(R Z6798 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R Z400 u88 88),Z4000,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1431 90),Z4953,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2503 u108 108),(R Z5801 u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3196,(R (R (R Z7039 u74 74) u82 82) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),Z4323,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1729,(R (R Z5249 u20 20) u102 102),Z1729,Z1729⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6083 u44 44) u108 108),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3318,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z940 u20 20),Z4634,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2001 u40 40),(R Z5445 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2846 127),Z6539,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3557,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,Z7591,(R u1 Z4 1)⟩,⟨Z951,Z4664,Z951,Z951⟩,⟨(R u104 Z2009 104),Z5451,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2855,(R (R Z6552 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u100 Z187 100),Z3762,Z7841,(R u100 Z187 100)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4837,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2241,Z5651,Z2241,Z2241⟩,⟨(R u63 Z3030 63),Z6814,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4028,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1436 90),Z4959,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2515 49),(R Z5812 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3201,(R (R Z7087 u74 74) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u78 Z706 78),(R Z4334 u102 102),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1737,(R Z5254 u20 20),Z1737,Z1737⟩,⟨(R u100 Z2679 100),(R Z6118 u74 74),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3324,(R Z7290 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7673 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4730,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2099,(R Z5478 u102 102),Z2099,Z2099⟩,⟨(R u104 Z2897 104),(R (R Z6611 u44 44) u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z4868 u102 102),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2343,Z5693,Z2343,Z2343⟩,⟨Z3080,Z6878,Z3080,Z3080⟩⟩,⟨⟨Z512,(R Z4087 u102 102),Z512,Z512⟩,⟨Z1490,Z5004,Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z5846,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3232 63),(R (R (R Z7163 u44 44) u74 74) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4440,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1801 100),(R (R Z5281 u20 20) u102 102),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2700,(R Z6202 u82 82),Z2700,Z2700⟩,⟨Z3393,(R (R Z7389 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3671,(R (R Z7736 u44 44) u108 108),Z88⟩,⟨Z1075,(R Z4769 u20 20),Z1075,Z1075⟩,⟨Z2135,Z5499,Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3862,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,Z4890,Z1370,Z1370⟩,⟨Z2375,Z5733,Z2375,Z2375⟩,⟨Z3119,(R Z6951 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z557 79),(R Z4209 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5039,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z5871,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3259 127),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4520 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1880,(R Z5297 u20 20),Z1880,Z1880⟩,⟨Z2753,(R Z6350 u88 88),Z2753,Z2753⟩,⟨Z3464,(R Z7508 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z152,Z3716,(R (R Z7782 u44 44) u108 108),Z152⟩,⟨Z1154,(R Z4804 u102 102),Z1154,Z1154⟩,⟨Z2179,Z5605,Z2179,Z2179⟩,⟨(R u90 Z3001 90),(R Z6742 u74 74),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z370,Z3884,Z370,Z370⟩,⟨Z1413,(R Z4925 u20 20),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5752,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3163 127),Z7000,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4244 u20 20),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1657 u88 88),(R Z5221 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),(R (R Z6011 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3292 127),(R Z7253 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4596 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,Z5431,Z1934,Z1934⟩,⟨Z2806,Z6454,Z2806,Z2806⟩,⟨Z3521,(R Z7533 u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R (R Z7624 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z961,Z4700,Z961,Z961⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5456,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2866,Z6562,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R (R Z7846 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R Z1259 u26 26),Z4843,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2303,Z5658,Z2303,Z2303⟩,⟨(R u127 Z3045 127),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4040,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1445,Z4964,Z1445,Z1445⟩,⟨(R u49 Z2524 49),(R Z5816 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,(R (R Z7092 u74 74) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u94 94),Z4350,(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R u78 (R Z720 u74 74) 78) u94 94)⟩,⟨Z1765,(R Z5260 u20 20),Z1765,Z1765⟩,⟨(R u100 Z2683 100),(R (R (R Z6150 u44 44) u74 74) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3335,(R Z7307 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R (R Z7680 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4738,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2110,Z5483,Z2110,Z2110⟩,⟨Z2912,(R (R Z6655 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z251,Z3829,Z251,Z251⟩,⟨Z1341,(R Z4872 u102 102),Z1341,Z1341⟩,⟨Z2348,Z5704,Z2348,Z2348⟩,⟨(R Z3094 u44 44),(R Z6900 u74 74),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4104,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1495 u94 94),Z5008,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2541,Z5851,Z2541,Z2541⟩,⟨(R u63 Z3238 63),(R Z7168 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4460,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5285 u20 20),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2718 49),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3399,(R Z7401 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R (R Z7754 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z4775 u20 20) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2143,Z5503,Z2143,Z2143⟩,⟨Z2966,(R (R Z6683 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,Z4894,Z1381,Z1381⟩,⟨(R u78 Z2381 78),Z5737,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R Z3123 u108 108),Z6972,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z573,(R (R Z4217 u20 20) u102 102),Z573,Z573⟩,⟨Z1606,Z5055,Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R Z5958 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3264,(R (R Z7214 u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4532,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1897,(R Z5301 u20 20),Z1897,Z1897⟩,⟨Z2764,(R Z6370 u88 88),Z2764,Z2764⟩,⟨Z3489,(R (R Z7513 u88 88) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3722,(R (R Z7803 u44 44) u108 108),(R u100 Z174 100)⟩,⟨Z1171,Z4809,Z1171,Z1171⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5621 u102 102),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3005,(R (R Z6750 u82 82) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R Z377 u40 40),Z3974,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1422 90),(R Z4930 u20 20),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5792 u102 102),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3175,Z7014,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z631 15),(R Z4250 u20 20),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5240 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6018,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4612 u102 102),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1944,Z5436,Z1944,Z1944⟩,⟨(R u63 Z2815 63),(R (R Z6475 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3539,(R Z7544 u88 88),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,Z7644,(R u65 Z21 65)⟩,⟨Z965,Z4712,Z965,Z965⟩,⟨(R u104 Z2066 104),Z5460,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2882 u40 40),(R (R Z6582 u44 44) u108 108),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u1 Z212 1),Z3793,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 Z1265 90),Z4848,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,(R Z5673 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3056 127),Z6847,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4048,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1455,Z4984,Z1455,Z1455⟩,⟨(R u113 Z2528 113),Z5822,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3217,(R Z7116 u74 74),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z726 15),Z4360,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),(R Z5264 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2687 100),(R Z6162 u74 74),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3353,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R Z7693 u94 94),(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),Z4743,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2116,Z5489,Z2116,Z2116⟩,⟨(R u49 Z2932 49),Z6663,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3847,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1355,Z4877,Z1355,Z1355⟩,⟨Z2353,(R Z5719 u102 102),Z2353,Z2353⟩,⟨Z3099,(R Z6907 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z539 79),Z4118,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u26 26),(R Z5021 u102 102),(R (R (R Z1521 u14 14) u22 22) u26 26),(R (R (R Z1521 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2545 49),Z5860,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3249 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4478 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5289 u20 20),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2732 113),(R Z6230 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3418,(R (R Z7448 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R (R Z7761 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1129,(R Z4779 u20 20),Z1129,Z1129⟩,⟨Z2153,Z5507,Z2153,Z2153⟩,⟨(R Z2989 u26 26),(R (R Z6688 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,Z4898,Z1389,Z1389⟩,⟨(R u78 Z2390 78),Z5743,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u63 Z3127 63),(R Z6982 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4224 u20 20),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1628,(R Z5211 u20 20),Z1628,Z1628⟩,⟨(R u49 Z2597 49),Z5970,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z789 79),Z4542,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),(R Z5305 u20 20),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2776 u22 22),(R Z6386 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3496,(R Z7523 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z178,Z3738,(R (R Z7809 u44 44) u108 108),Z178⟩,⟨(R Z1179 u88 88),Z4826,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2211 u44 44),Z5630,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u90 Z3009 90),(R Z6794 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u104 Z386 104),Z3990,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1428,(R Z4934 u20 20),Z1428,Z1428⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5798 u102 102),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3190,(R (R Z7028 u44 44) u108 108),Z3190,Z3190⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4319,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5245 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R Z6034 u82 82),Z2658,Z2658⟩,⟨(R u127 Z3300 127),(R Z7269 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4619 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1977,Z5441,Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3546,(R Z7556 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R (R Z7655 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1004,Z4720,Z1004,Z1004⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5474 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2886,Z6591,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1277,Z4855,Z1277,Z1277⟩,⟨Z2327,(R Z5678 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3063 127),Z6873,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4078,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1469,Z4991,Z1469,Z1469⟩,⟨(R u113 Z2532 113),Z5834,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3226 u94 94),(R (R (R Z7140 u44 44) u74 74) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4422,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1797 100),(R (R Z5277 u20 20) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2691,(R Z6182 u82 82),Z2691,Z2691⟩,⟨Z3375,Z7353,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R (R (R Z7718 u44 44) u94 94) u108 108),(R u65 Z62 65)⟩,⟨(R u86 Z1053 86),Z4747,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2130,Z5493,Z2130,Z2130⟩,⟨(R u113 Z2947 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z3858,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1364,Z4885,Z1364,Z1364⟩,⟨Z2360,(R Z5723 u102 102),Z2360,Z2360⟩,⟨Z3110,(R Z6913 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),(R Z4201 u20 20),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5027 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z5867,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3253 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4508,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z5293 u20 20),Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6295 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3437,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3699,Z7766,(R u65 Z130 65)⟩,⟨Z1141,(R Z4783 u20 20),Z1141,Z1141⟩,⟨(R Z2159 u44 44),Z5600,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2994,Z6721,Z2994,Z2994⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨Z1394,Z4902,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5748,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4232 u20 20),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5216 u20 20),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2621 113),Z5995,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3272 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4550,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1930,(R Z5309 u20 20),Z1930,Z1930⟩,⟨(R u86 Z2792 86),(R (R Z6430 u44 44) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3503,(R Z7528 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3758,(R (R Z7833 u44 44) u108 108),(R u100 Z183 100)⟩,⟨Z1191,Z4832,Z1191,Z1191⟩,⟨(R Z2236 u108 108),Z5640,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,⟨(R u90 Z1432 90),Z4954,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2509 49),(R Z5803 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3197,(R (R Z7043 u74 74) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),Z4325,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1733 u36 36),(R Z5250 u20 20),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6084 u44 44) u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3319,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z941 u20 20),Z4640,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2002 u40 40),Z5446,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),Z6547,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3559,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R (R Z7592 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z952,Z4672,Z952,Z952⟩,⟨(R u104 Z2010 104),Z5452,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2859,Z6555,Z2859,Z2859⟩⟩,⟨⟨Z188,Z3763,(R (R Z7843 u44 44) u108 108),Z188⟩,⟨(R (R Z1205 u20 20) u22 22),Z4838,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2295,Z5652,Z2295,Z2295⟩,⟨(R u63 Z3031 63),Z6816,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4034,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1437,Z4961,Z1437,Z1437⟩,⟨(R u49 Z2518 49),(R Z5813 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3202,(R (R Z7089 u74 74) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u78 Z712 78),(R Z4336 u102 102),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u100 Z1752 100),(R Z5255 u20 20),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2680,(R Z6134 u74 74),Z2680,Z2680⟩,⟨Z3325,(R Z7291 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7676,Z35⟩,⟨(R (R Z1018 u82 82) u88 88),Z4732,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2105,(R Z5479 u102 102),Z2105,Z2105⟩,⟨(R u104 Z2899 104),(R (R Z6612 u44 44) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u94 94),(R Z4869 u102 102),(R (R u90 (R Z1337 u74 74) 90) u94 94),(R (R u90 (R Z1337 u74 74) 90) u94 94)⟩,⟨Z2344,Z5698,Z2344,Z2344⟩,⟨Z3086,(R (R Z6887 u74 74) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z513 15),(R Z4088 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1491,Z5005,Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z5847,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R (R (R Z7164 u44 44) u74 74) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4448,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R (R Z5282 u20 20) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z6210 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3394,(R (R Z7390 u44 44) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7740,(R u1 Z91 1)⟩,⟨(R u86 Z1112 86),(R Z4771 u20 20),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2136,Z5500,Z2136,Z2136⟩,⟨(R u113 Z2958 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3863,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,Z4891,Z1371,Z1371⟩,⟨Z2377,Z5734,Z2377,Z2377⟩,⟨(R Z3120 u108 108),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z562,(R Z4210 u20 20),Z562,Z562⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5040,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z5872,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3260 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4522,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1892,(R Z5298 u20 20),Z1892,Z1892⟩,⟨Z2755,(R Z6351 u88 88),Z2755,Z2755⟩,⟨Z3465,(R Z7509 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3718,(R (R Z7787 u44 44) u108 108),(R (R Z164 u20 20) u36 36)⟩,⟨Z1155,Z4806,Z1155,Z1155⟩,⟨(R Z2183 u108 108),Z5607,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3002,(R (R (R Z6743 u44 44) u74 74) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z374,Z3885,Z374,Z374⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4926 u20 20),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5789 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3164 127),(R (R Z7004 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4246 u20 20),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1659,(R Z5235 u20 20),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R (R Z6012 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3293 127),(R Z7254 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4600 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1941,Z5432,Z1941,Z1941⟩,⟨(R u63 Z2808 63),Z6455,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3522,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R (R Z7625 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z962,Z4704,Z962,Z962⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5457,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2872,Z6563,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R (R Z7847 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R Z1260 u26 26),Z4845,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2304,Z5659,Z2304,Z2304⟩,⟨(R u127 Z3049 127),Z6840,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z4965,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z5819,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3211,(R (R Z7093 u74 74) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4354,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1785,(R Z5261 u20 20),Z1785,Z1785⟩,⟨Z2684,(R (R (R Z6151 u44 44) u74 74) u108 108),Z2684,Z2684⟩,⟨Z3341,(R Z7308 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R (R Z7681 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1023,Z4739,Z1023,Z1023⟩,⟨Z2112,Z5484,Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z260,Z3830,Z260,Z260⟩,⟨Z1349,(R Z4873 u102 102),Z1349,Z1349⟩,⟨Z2349,Z5706,Z2349,Z2349⟩,⟨(R Z3095 u44 44),(R (R Z6903 u82 82) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),Z4106,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1496 u94 94),Z5009,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2542 49),Z5857,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),(R Z7171 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4466,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5286 u20 20),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2719 49),(R Z6218 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3412,(R Z7402 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3679,Z7756,(R u65 Z116 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z4776 u20 20),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2144,Z5504,Z2144,Z2144⟩,⟨Z2968,(R (R Z6684 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z334 79),Z3873,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1382,Z4895,Z1382,Z1382⟩,⟨(R u78 Z2384 78),Z5740,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3124,Z6974,Z3124,Z3124⟩⟩,⟨⟨Z576,(R (R Z4218 u20 20) u102 102),Z576,Z576⟩,⟨Z1617,Z5056,Z1617,Z1617⟩,⟨(R Z2593 u82 82),(R Z5959 u74 74),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3265 63),(R Z7219 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4536,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1911,(R Z5302 u20 20),Z1911,Z1911⟩,⟨Z2765,(R Z6378 u88 88),Z2765,Z2765⟩,⟨Z3491,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z175,Z3733,Z7805,Z175⟩,⟨Z1174,Z4810,Z1174,Z1174⟩,⟨(R Z2187 u74 74),(R Z5622 u102 102),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u90 Z3006 90),(R (R Z6753 u82 82) u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z378 u40 40),Z3976,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1423 90),(R Z4931 u20 20),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5795 u102 102),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3177,(R (R Z7022 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z633 15),(R Z4251 u20 20),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5241 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z6019,Z2645,Z2645⟩,⟨(R u127 Z3297 127),(R Z7266 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4616 u102 102),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z1945 u40 40),Z5438,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2820 63),Z6486,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3540,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R (R Z7647 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z966,Z4714,Z966,Z966⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5461,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2883 u40 40),(R (R Z6583 u44 44) u108 108),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1267 90),(R Z4850 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,(R Z5675 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3057 127),Z6852,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4056 u20 20),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1456,Z4987,Z1456,Z1456⟩,⟨(R u113 Z2529 113),Z5824,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3220,(R (R (R (R Z7123 u44 44) u74 74) u94 94) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z727 15),Z4362,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),(R Z5265 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2688,(R Z6163 u74 74),Z2688,Z2688⟩,⟨Z3357,(R (R Z7338 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R Z7694 u94 94),(R u1 Z43 1)⟩,⟨(R Z1048 u22 22),Z4744,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2121,Z5490,Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z6666,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z3848,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1356,Z4879,Z1356,Z1356⟩,⟨Z2354,(R Z5720 u102 102),Z2354,Z2354⟩,⟨Z3101,(R Z6909 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z543 79),Z4120,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u26 26),(R Z5022 u102 102),(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z1525 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2546 49),Z5864,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3250 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4498,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1860 100),(R Z5290 u20 20),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2733 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3420,(R (R Z7480 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R (R Z7762 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1130,(R Z4780 u20 20),Z1130,Z1130⟩,⟨Z2154,Z5508,Z2154,Z2154⟩,⟨(R Z2990 u26 26),Z6694,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z3877,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,Z4899,Z1390,Z1390⟩,⟨(R u78 Z2393 78),Z5744,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u63 Z3128 63),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4229 u20 20),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1629,(R (R Z5213 u20 20) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2598 49),Z5978,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),(R Z7234 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z790 79),Z4544,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1920 u102 102),(R Z5306 u20 20),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2778 u22 22),Z6410,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3498,(R Z7525 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3739,(R (R Z7810 u44 44) u108 108),(R u100 Z180 100)⟩,⟨(R Z1180 u88 88),Z4827,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2212 u44 44),Z5632,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3010 90),(R (R Z6795 u88 88) u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u104 Z392 104),Z3992,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1429,(R Z4935 u20 20),Z1429,Z1429⟩,⟨(R u104 Z2494 104),(R Z5799 u102 102),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3194,(R (R Z7029 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4321,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5246 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6046 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3316,(R Z7270 u82 82),Z3316,Z3316⟩⟩,⟨⟨Z917,(R Z4620 u102 102),Z917,Z917⟩,⟨Z1989,Z5442,Z1989,Z1989⟩,⟨(R u127 Z2840 127),Z6534,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3547,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R (R Z7662 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1005,Z4722,Z1005,Z1005⟩,⟨Z2083,(R Z5475 u102 102),Z2083,Z2083⟩,⟨(R u104 Z2888 104),Z6594,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,Z4856,Z1287,Z1287⟩,⟨Z2329,Z5682,Z2329,Z2329⟩,⟨Z3068,(R (R Z6874 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R Z483 u26 26),Z4080,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1470,(R Z4993 u102 102),Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z5837,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3227 u94 94),(R (R (R Z7147 u44 44) u74 74) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z733 15),Z4426,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u100 Z1798 100),(R (R Z5278 u20 20) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2692 100),(R Z6194 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3378,(R (R Z7357 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R (R (R Z7723 u44 44) u94 94) u108 108),(R u65 Z65 65)⟩,⟨(R u86 Z1057 86),Z4748,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2131,Z5495,Z2131,Z2131⟩,⟨(R u113 Z2952 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1366,Z4886,Z1366,Z1366⟩,⟨Z2362,(R Z5724 u102 102),Z2362,Z2362⟩,⟨Z3112,(R Z6914 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),(R Z4203 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5028 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z5868,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,(R Z4517 u102 102),Z758,Z758⟩,⟨Z1873,(R Z5294 u20 20),Z1873,Z1873⟩,⟨(R u113 Z2744 113),Z6310,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3439,(R (R Z7501 u88 88) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3703,Z7767,Z139⟩,⟨Z1142,Z4800,Z1142,Z1142⟩,⟨Z2167,Z5601,Z2167,Z2167⟩,⟨(R u90 Z2995 90),(R (R Z6731 u74 74) u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨Z1400,Z4903,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5749,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),Z6997,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4238 u20 20),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5218 u20 20),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2622 113),Z6006,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3273 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4552,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1931,(R Z5310 u20 20),Z1931,Z1931⟩,⟨(R u86 Z2794 86),(R (R Z6432 u44 44) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3505,(R Z7529 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z184,Z3759,(R (R Z7834 u44 44) u108 108),Z184⟩,⟨Z1192,Z4834,Z1192,Z1192⟩,⟨(R Z2237 u108 108),Z5648,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3019 63),(R Z6802 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4008,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1433 90),Z4955,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2510 49),(R Z5806 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3198,(R (R (R (R Z7048 u44 44) u74 74) u82 82) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),Z4326,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1734 u36 36),(R Z5251 u20 20),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6102 u74 74) u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3320,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z948,Z4644,Z948,Z948⟩,⟨(R u104 Z2004 104),Z5447,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2849 127),(R (R Z6549 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3572,(R Z7562 u88 88),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R (R Z7607 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z953,Z4684,Z953,Z953⟩,⟨(R u104 Z2013 104),Z5453,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2860,Z6558,Z2860,Z2860⟩⟩,⟨⟨Z194,Z3764,(R (R Z7844 u44 44) u108 108),Z194⟩,⟨Z1235,(R Z4840 u102 102),Z1235,Z1235⟩,⟨Z2300,(R Z5654 u102 102),Z2300,Z2300⟩,⟨(R u63 Z3035 63),(R (R Z6824 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4036,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1438,Z4962,Z1438,Z1438⟩,⟨(R u49 Z2519 49),(R Z5814 u102 102),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3203,(R (R (R (R Z7090 u44 44) u74 74) u88 88) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R (R u78 (R Z718 u74 74) 78) u94 94),Z4340,(R (R u78 (R Z718 u74 74) 78) u94 94),(R (R u78 (R Z718 u74 74) 78) u94 94)⟩,⟨(R u100 Z1753 100),(R Z5256 u20 20),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2681 100),(R Z6138 u74 74),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3326,(R Z7292 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R Z7678 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4734 u20 20),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2107,(R Z5480 u102 102),Z2107,Z2107⟩,⟨(R u104 Z2902 104),Z6622,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 (R (R Z1339 u74 74) u82 82) 90) u94 94),(R Z4870 u102 102),(R (R u90 (R (R Z1339 u74 74) u82 82) 90) u94 94),(R (R u90 (R (R Z1339 u74 74) u82 82) 90) u94 94)⟩,⟨Z2345,Z5700,Z2345,Z2345⟩,⟨(R Z3092 u44 44),(R Z6891 u74 74),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4098,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1492,Z5006,Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z5849,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),(R (R (R Z7165 u44 44) u74 74) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4454,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5283 u20 20) u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2707 49),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3395,(R Z7398 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,(R (R Z7743 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z4772 u20 20),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2141,Z5501,Z2141,Z2141⟩,⟨Z2961,(R (R Z6681 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,Z4892,Z1375,Z1375⟩,⟨(R u78 Z2378 78),Z5735,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3121 u108 108),(R Z6955 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z565,(R Z4211 u20 20),Z565,Z565⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5052,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R (R Z5935 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3261 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4524,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1893,(R Z5299 u20 20),Z1893,Z1893⟩,⟨Z2756,(R Z6354 u88 88),Z2756,Z2756⟩,⟨Z3467,(R Z7511 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3719,(R (R Z7788 u44 44) u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨Z1167,Z4807,Z1167,Z1167⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5617 u102 102),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3003,(R Z6744 u74 74),Z3003,Z3003⟩⟩,⟨⟨(R Z375 u40 40),Z3886,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4928 u20 20) u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5790 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3165 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,(R Z4248 u20 20),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5236 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6014,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3294 127),(R Z7255 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4604 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1942,(R Z5434 u102 102),Z1942,Z1942⟩,⟨(R u63 Z2811 63),(R (R Z6473 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3524,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7633 u94 94),(R u65 Z19 65)⟩,⟨Z963,Z4708,Z963,Z963⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5458,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2874,Z6566,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z207 1),Z3773,(R (R Z7848 u44 44) u108 108),(R u1 Z207 1)⟩,⟨(R u90 Z1262 90),Z4846,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2312,Z5660,Z2312,Z2312⟩,⟨(R u127 Z3050 127),Z6842,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4044,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R Z4982 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z5820,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3214,(R (R Z7094 u74 74) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R (R u78 (R Z722 u74 74) 78) u94 94),Z4356,(R (R u78 (R Z722 u74 74) 78) u94 94),(R (R u78 (R Z722 u74 74) 78) u94 94)⟩,⟨(R Z1786 u36 36),(R Z5262 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2685 100),(R (R (R Z6152 u44 44) u74 74) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3351,(R (R Z7309 u88 88) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7683,(R u1 Z40 1)⟩,⟨(R Z1044 u22 22),Z4740,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2113,Z5486,Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z6658,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3831,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1350,(R Z4874 u102 102),Z1350,Z1350⟩,⟨Z2350,(R Z5717 u102 102),Z2350,Z2350⟩,⟨(R Z3096 u44 44),(R Z6904 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),Z4110,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1497 u94 94),Z5010,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2543 49),Z5858,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3247 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4470,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1854 100),(R Z5287 u20 20),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2727 113),(R Z6222 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3413,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R (R Z7759 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4777 u20 20),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2145,Z5505,Z2145,Z2145⟩,⟨Z2971,(R (R Z6686 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z340 79),Z3874,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1383,Z4896,Z1383,Z1383⟩,⟨Z2386,Z5741,Z2386,Z2386⟩,⟨(R u63 Z3125 63),(R (R Z6977 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z579,(R (R Z4219 u20 20) u102 102),Z579,Z579⟩,⟨Z1621,(R Z5209 u20 20),Z1621,Z1621⟩,⟨Z2594,(R Z5962 u82 82),Z2594,Z2594⟩,⟨(R u63 Z3266 63),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4538,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1912,(R Z5303 u20 20),Z1912,Z1912⟩,⟨Z2767,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2767,Z2767⟩,⟨Z3493,(R (R Z7519 u88 88) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3735,Z7806,(R u100 Z176 100)⟩,⟨(R Z1176 u88 88),Z4811,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5623 u102 102),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u90 Z3007 90),(R Z6754 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z379 u40 40),(R Z3982 u20 20),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u90 Z1424 90),(R Z4932 u20 20),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2477 u44 44),(R Z5796 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3182,Z7026,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),(R Z4252 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5243 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6022,Z2647,Z2647⟩,⟨(R u127 Z3298 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4617 u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1948 u40 40),Z5439,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2826 63),(R Z6495 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3542,(R Z7553 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7648,(R u65 Z24 65)⟩,⟨Z967,Z4716,Z967,Z967⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5462,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2884 u40 40),(R (R Z6584 u44 44) u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1268 90),Z4852,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2321,(R Z5676 u102 102),Z2321,Z2321⟩,⟨(R u127 Z3061 127),(R (R Z6858 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z463,Z4062,Z463,Z463⟩,⟨Z1464,Z4988,Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z5828,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3224,(R (R (R Z7132 u44 44) u74 74) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z728 15),Z4364,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,(R Z5266 u20 20),Z1791,Z1791⟩,⟨(R u100 Z2689 100),(R Z6174 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3359,(R Z7343 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R (R (R Z7707 u44 44) u94 94) u108 108),(R u1 Z44 1)⟩,⟨(R u86 Z1051 86),Z4745,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2122,Z5491,Z2122,Z2122⟩,⟨(R u113 Z2943 113),Z6667,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3849,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1362,Z4881,Z1362,Z1362⟩,⟨Z2356,(R Z5721 u102 102),Z2356,Z2356⟩,⟨Z3106,(R Z6911 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z544 79),(R Z4194 u20 20),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u26 26),(R Z5025 u102 102),(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R (R Z1526 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2547 49),Z5865,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4504,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5291 u20 20),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2738 113),(R (R Z6276 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3432,(R (R Z7481 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,Z7763,(R u65 Z128 65)⟩,⟨Z1133,(R Z4781 u20 20),Z1133,Z1133⟩,⟨Z2155,(R Z5589 u102 102),Z2155,Z2155⟩,⟨(R Z2991 u26 26),Z6695,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z4900,Z1392,Z1392⟩,⟨(R Z2395 u102 102),Z5746,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3140 63),Z6993,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z599,(R Z4230 u20 20),Z599,Z599⟩,⟨Z1630,(R Z5214 u20 20),Z1630,Z1630⟩,⟨(R u49 Z2606 49),Z5990,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3270 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z791 79),Z4546,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1922 u102 102),(R Z5307 u20 20),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u86 Z2783 86),Z6414,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3500,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z181,Z3749,(R (R Z7811 u44 44) u108 108),Z181⟩,⟨Z1181,(R Z4829 u102 102),Z1181,Z1181⟩,⟨(R Z2214 u44 44),Z5635,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3011 90),(R Z6796 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u104 Z397 104),Z3998,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1430,(R Z4936 u20 20),Z1430,Z1430⟩,⟨(R u104 Z2495 104),(R Z5800 u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3195,Z7032,Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4322,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1712,(R Z5247 u20 20),Z1712,Z1712⟩,⟨(R Z2669 u20 20),(R (R Z6082 u44 44) u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3317,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z934,Z4624,Z934,Z934⟩,⟨(R Z1999 u40 40),Z5443,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2841 127),Z6538,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3553,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,Z7663,(R u65 Z30 65)⟩,⟨Z1006,Z4724,Z1006,Z1006⟩,⟨Z2084,(R Z5476 u102 102),Z2084,Z2084⟩,⟨(R u104 Z2891 104),Z6598,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1318 90),Z4857,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2330,Z5689,Z2330,Z2330⟩,⟨Z3071,(R (R Z6875 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4085 u102 102),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1471,Z4997,Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z5843,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3228 u94 94),(R (R (R Z7158 u44 44) u74 74) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),Z4428,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1799 100),(R (R Z5279 u20 20) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2693 100),(R Z6195 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3380,(R (R Z7365 u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R (R (R Z7724 u44 44) u94 94) u108 108),(R u65 Z68 65)⟩,⟨(R u86 Z1058 86),Z4749,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2133,Z5496,Z2133,Z2133⟩,⟨(R u113 Z2953 113),(R (R Z6677 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3860,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1367,Z4888,Z1367,Z1367⟩,⟨Z2365,Z5730,Z2365,Z2365⟩,⟨Z3115,(R (R Z6927 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z555 79),(R Z4204 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5034,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z5869,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3256 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4518 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1874,(R Z5295 u20 20),Z1874,Z1874⟩,⟨(R u113 Z2745 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,(R Z7502 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z7768,Z141⟩,⟨Z1150,Z4801,Z1150,Z1150⟩,⟨Z2168,Z5603,Z2168,Z2168⟩,⟨Z2997,(R Z6738 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z359,Z3882,Z359,Z359⟩,⟨Z1401,(R Z4922 u20 20),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5750,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),Z6998,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4240 u20 20),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1655 u94 94),(R Z5219 u20 20),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2623 113),Z6007,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3274 63),(R Z7249 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4592 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,(R Z5311 u20 20),Z1932,Z1932⟩,⟨(R u86 Z2797 86),Z6438,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3506,(R Z7530 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3760,(R (R Z7835 u44 44) u108 108),(R u100 Z185 100)⟩,⟨Z1202,Z4835,Z1202,Z1202⟩,⟨(R Z2238 u108 108),Z5649,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3024 63),(R Z6804 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4016 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1434 90),(R Z4957 u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2511 49),(R Z5807 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3199,(R (R Z7083 u74 74) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4327,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1735 u36 36),(R Z5252 u20 20),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6110 u74 74),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3321,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z949,Z4652,Z949,Z949⟩,⟨(R u104 Z2006 104),Z5448,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2850 127),(R (R Z6550 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3574,(R Z7564 u88 88),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34505 ok34505)
