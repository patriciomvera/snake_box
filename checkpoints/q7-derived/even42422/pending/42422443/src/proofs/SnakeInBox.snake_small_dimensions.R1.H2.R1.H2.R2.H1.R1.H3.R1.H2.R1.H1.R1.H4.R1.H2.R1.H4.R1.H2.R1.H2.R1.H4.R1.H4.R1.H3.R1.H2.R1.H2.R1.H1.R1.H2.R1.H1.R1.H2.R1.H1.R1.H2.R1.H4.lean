import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37021 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326221) (lf 8117450174931155845132) (lf 90117)) (node (lf 1826977) (lf 756683904919994384) (lf 9002956961756329164850) (lf 1826977)) (node (lf 5839118407) (lf 9150666037728258162766) (lf 5839118407) (lf 5839118407)) (node (lf 16577781959) (lf 122608163815484) (lf 16577781959) (lf 16577781959))) (node (node (lf 92368171745412) (lf 3342667) (lf 7231970434992514236436) (lf 92368171745412)) (node (lf 101716168335497) (lf 954848888546885656) (lf 1098981670956695612) (lf 101716168335497)) (node (lf 6510223439) (lf 1062924286098661384) (lf 6510223439) (lf 6510223439)) (node (lf 8855513644349823500462) (lf 14497079376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44532435656717) (lf 3375485) (lf 891803992664358950) (lf 44532435656717)) (node (lf 1089973376418857106) (lf 783712103512260636) (lf 990907373722501202) (lf 1089973376418857106)) (node (lf 134704738771093) (lf 1004418175557320724) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577650871) (lf 7305577260705321746440) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598996) (lf 1080956280485314600) (lf 118760409694256) (lf 10330428900450345598996)) (node (lf 16644513960) (lf 7822239238048180518958) (lf 16644513960) (lf 16644513960)) (node (lf 139103053766869) (lf 12818448432) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527037) (lf 8117459179931387346952) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1204363) (lf 3440927) (lf 747678905225494548) (lf 1204363)) (node (lf 2214797329) (lf 9150287701274697891856) (lf 7305793459875714990136) (lf 2214797329)) (node (lf 7047012361) (lf 1117010363385905238) (lf 7047012361) (lf 7047012361)) (node (lf 7181262891) (lf 122610043617348) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3539285) (lf 891794095449096212) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 981880382318559256) (lf 1062957271447371844) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 1004406080392364044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17181843694) (lf 118761349439570) (lf 17181843694) (lf 17181843694))) (node (node (lf 87970662154376) (lf 981874338628845584) (lf 7453286339975785627690) (lf 87970662154376)) (node (lf 499733) (lf 954848889352650780) (lf 499733) (lf 499733)) (node (lf 119311441748119) (lf 860280998456541222) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315284664) (lf 801715503818473480) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 954870335600754742) (lf 115454224498736) (lf 14698111123)) (node (lf 138001260044443) (lf 9150539919346505515054) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 860288695843356722) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 990866691792273416) (lf 974943) (lf 974943)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 828743699055116308) (lf 10000343173)) (node (lf 10847144907794660253702) (lf 8043564121643404345360) (lf 990893079265935416) (lf 10847144907794660253702)) (node (lf 15772377291) (lf 1004384089891045384) (lf 15772377291) (lf 15772377291)) (node (lf 1639371844329750628) (lf 122608834707526) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731940485) (lf 3440993) (lf 945837292588253204) (lf 9731940485)) (node (lf 11142328842871013425166) (lf 113256140750872) (lf 990900775847329862) (lf 11142328842871013425166)) (node (lf 8929188018558074372242) (lf 990868890211549196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 129756869156972) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46730922074131) (lf 116561319460888) (lf 990885382684540970) (lf 46730922074131)) (node (lf 101717107859607) (lf 8855220874082240544808) (lf 101717107859607) (lf 101717107859607)) (node (lf 16644776148) (lf 105014501376038) (lf 16644776148) (lf 16644776148)) (node (lf 16846315707) (lf 7453286321284087955464) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 113260637192270) (lf 134148204068912) (lf 86322065875085)) (node (lf 8389107741) (lf 8855364996966898057270) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 1004423675128807474) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 765688907835981836) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 7748434233061047418900) (lf 13355901063)) (node (lf 3288670247) (lf 8043735258429244735504) (lf 882808886426894396) (lf 3288670247)) (node (lf 129755929673868) (lf 909832137216704520) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484325) (lf 945866978798223434) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956875) (lf 3342701) (lf 118758396264486) (lf 9731956875)) (node (lf 3288670225) (lf 138546787385368) (lf 990907372917112912) (lf 3288670225)) (node (lf 12544308438262509764628) (lf 828743701672427540) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1117027414004498644) (lf 134148204068959) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558702747780) (lf 927831143905607708) (lf 101160438923312) (lf 116558702747780)) (node (lf 8120639543) (lf 8855392010868080934952) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817045) (lf 122606955855914) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 7231970428395444469768) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414155484147122316) (lf 119857706958938) (lf 972885283597484082) (lf 8117414155484147122316)) (node (lf 1441222253261226016) (lf 9298140900131284402234) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7852630117) (lf 118760075100216) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 801717704855011340) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 9002920912068589207564) (lf 155659)) (node (lf 1826971) (lf 981863889643962384) (lf 1098997068280528946) (lf 1826971)) (node (lf 118211393151111) (lf 8855401042256591503444) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584161895) (lf 891820491177246788) (lf 7584161895) (lf 7584161895))) (node (node (lf 1812045835) (lf 3490127) (lf 846758100785922068) (lf 1812045835)) (node (lf 101166412513416) (lf 1134992876326060056) (lf 1098997068951617596) (lf 101166412513416)) (node (lf 53331750412305) (lf 1099000913752653832) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 120952655151184) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82209907356971112272592904) (lf 3359103) (lf 9002956955159259398182) (lf 82209907356971112272592904)) (node (lf 3825623061) (lf 6863008536317934354460) (lf 1062970472834891868) (lf 3825623061)) (node (lf 134704470204565) (lf 990896931314827284) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259515448) (lf 8707529810309797806088) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 1134999476013858856) (lf 1098986069003108400) (lf 1269787)) (node (lf 67623924949035) (lf 837765194645454894) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 14496292912) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 945830694042075144) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597587) (lf 3227941) (lf 7748380189865518874644) (lf 1597587)) (node (lf 6509830161) (lf 6862945479326081286160) (lf 8117450199120411656248) (lf 6509830161)) (node (lf 7047094281) (lf 1135026961187078234) (lf 7047094281) (lf 7047094281)) (node (lf 15906726059) (lf 107759119622212) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559941) (lf 3490135) (lf 909808493958610964) (lf 15944059559941)) (node (lf 15906349197) (lf 1135002771930857496) (lf 945863680867319876) (lf 15906349197)) (node (lf 120410953392339) (lf 891817738975625228) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 1004423677276291154) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570256915) (lf 1080971122617221136) (lf 7453331375972059414570) (lf 5570256915)) (node (lf 11363716799950966112276) (lf 963856088607408156) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 118211661586583) (lf 860288695038050342) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410180837560) (lf 891787497708060680) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1286173) (lf 107214598307894) (lf 134148203872304) (lf 1286173)) (node (lf 9224227824150619963546) (lf 981880382721572910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695200) (lf 882810542271004722) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 666609713886167052) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3309873) (lf 81369229557780) (lf 13221666949)) (node (lf 127005338443943) (lf 9297942718657935556624) (lf 8117513249515194957880) (lf 127005338443943)) (node (lf 14832722117) (lf 105012487651336) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091627) (lf 122610043633734) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187981) (lf 3539297) (lf 1062968269248233492) (lf 1187981)) (node (lf 131403384938639) (lf 116554675683352) (lf 972892981521170502) (lf 131403384938639)) (node (lf 51132995625029) (lf 122604942589964) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 134154915053663) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677893637) (lf 13087014936) (lf 846774590507466800) (lf 1677893637)) (node (lf 7010591510958326464662) (lf 819747497601056808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 860288695306485802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 801715507442368520) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 1135020366734786638) (lf 972878686527619122) (lf 88521223348365)) (node (lf 16980091037) (lf 8855401025763917086774) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 1098983324385181746) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 882782497342357516) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1140924423) (lf 3547567) (lf 8707664924895688933396) (lf 1140924423)) (node (lf 57727649128487) (lf 963849491537641488) (lf 9002893916859104002108) (lf 57727649128487)) (node (lf 1695823) (lf 74773166686216) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 122610043666506) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3482023) (lf 6936777503711955402790) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 6862945485923151052828) (lf 14496366672) (lf 11216124826914795094032)) (node (lf 119311307530389) (lf 882810540257738772) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 630578717843881992) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175955) (lf 981874339434151964) (lf 1062950674377408560) (lf 3691175955)) (node (lf 466969) (lf 8855401018067335692328) (lf 466969) (lf 466969)) (node (lf 51133398294557) (lf 105015708942384) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 846751503716155400) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778273) (lf 131952334995552) (lf 9002893911361545863218) (lf 778273)) (node (lf 680003) (lf 8043735292514105196622) (lf 680003) (lf 680003)) (node (lf 958565) (lf 122607895380024) (lf 958565) (lf 958565)) (node (lf 3219847) (lf 828739302619283468) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 76972793921548) (lf 1138821)) (node (lf 1564815) (lf 1134986279256260624) (lf 1098976173398753330) (lf 1564815)) (node (lf 1035941177349128326) (lf 9298140914424935563348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032745) (lf 909834883244310596) (lf 8121032745) (lf 8121032745))) (node (node (lf 9597722763) (lf 3162451) (lf 882786896194338836) (lf 9597722763)) (node (lf 1342130966160039946) (lf 954855485616750616) (lf 891820483728162884) (lf 1342130966160039946)) (node (lf 7583965201) (lf 1004393985764278284) (lf 7583965201) (lf 7583965201)) (node (lf 111225344864161882050265136) (lf 14966128720) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82209907429036952849055752) (lf 107212047581200) (lf 828755793683021866) (lf 82209907429036952849055752)) (node (lf 417813) (lf 837755299040804892) (lf 1062970465587101788) (lf 417813)) (node (lf 9002984002601856041108) (lf 81370840555540) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775554777) (lf 6936723444023752441864) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3959644179) (lf 963865988708352046) (lf 118760543928368) (lf 3959644179)) (node (lf 11585104750433446215706) (lf 7822347324439237607470) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16980353181) (lf 6980100144) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 1062924286098538504) (lf 1056891) (lf 1056891)))) (node (node (node (lf 73733) (lf 3162407) (lf 6789167512429386874900) (lf 73733)) (node (lf 1368227) (lf 8855193839290336739344) (lf 891813886658396216) (lf 1368227)) (node (lf 12175328519692063694914) (lf 105013293342740) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 1098986074036666436) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206980094170578948) (lf 3195229) (lf 945837291111841812) (lf 1206980094170578948)) (node (lf 129754989936780) (lf 1116992771199516696) (lf 1062968272469459012) (lf 129754989936780)) (node (lf 120410819158163) (lf 105012756348940) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 1098993770618060882) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 107212852920344) (lf 882798990822244394) (lf 12013707411)) (node (lf 65424633258007) (lf 1080949679992864796) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061472918) (lf 1004410480183771174) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 990866690986606600) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 120960775323696) (lf 33537050976269)) (node (lf 4094124061) (lf 1116988373153349678) (lf 4094124061) (lf 4094124061)) (node (lf 876645) (lf 1004411580500721714) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 81370840170516) (lf 4765048839)) (node (lf 127005875364007) (lf 9150404794865009737744) (lf 1062968271664152632) (lf 127005875364007)) (node (lf 14832722061) (lf 846751503112175624) (lf 14832722061) (lf 14832722061)) (node (lf 16980484331) (lf 108858631249990) (lf 16980484331) (lf 16980484331))) (node (node (lf 1286285) (lf 3309923) (lf 1062930883168501780) (lf 1286285)) (node (lf 1071961176664227982) (lf 117654187327512) (lf 1062958370959196230) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 1099000914021089292) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 1062970465587028060) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980732527781374738436) (lf 138549404860440) (lf 990889780730806320) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 9150422822457658785832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 891817740988891178) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558109) (lf 7231952413996934955016) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103914386137229) (lf 116559172075604) (lf 7231970451485188653106) (lf 103914386137229)) (node (lf 1564847) (lf 1135007169977778230) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 882806688410271800) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 945832893065068556) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2751602697) (lf 3293509) (lf 7305739396888977145876) (lf 2751602697)) (node (lf 7046832169) (lf 9298140877041540218896) (lf 891816087292264508) (lf 7046832169)) (node (lf 131405532717255) (lf 118760074706952) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 122609103339594) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 3252619) (lf 828753597881057318) (lf 13892968591)) (node (lf 7718002739) (lf 756690505747988508) (lf 1062970465587003472) (lf 7718002739)) (node (lf 134704470319301) (lf 1004411578487455764) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 972854494452875272) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 1116999920441557020) (lf 118759872757808) (lf 12282159239)) (node (lf 3825541145) (lf 9150566937645734903848) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 122608163455024) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 882780299124572168) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 188431) (lf 138549404860512) (lf 909824988243640370) (lf 188431)) (node (lf 1728707) (lf 963883576398102606) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 882810542942093372) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 7231970430594467725324) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 990910674673303564) (lf 1138823)) (node (lf 2214830105) (lf 7822122127965194256400) (lf 846777890384609336) (lf 2214830105)) (node (lf 7047012421) (lf 9150666041026793046100) (lf 7047012421) (lf 7047012421)) (node (lf 8255283307) (lf 122608700489796) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 3293523) (lf 882786897804951572) (lf 11476787339)) (node (lf 15772016811) (lf 1134999473395925016) (lf 909834882237677636) (lf 15772016811)) (node (lf 50033618231379) (lf 860285394758287372) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 134153237332048) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 720655664502898824) (lf 819744752043212816) (lf 118758664699946) (lf 720655664502898824)) (node (lf 4094107669) (lf 8043708243428550230044) (lf 4094107669) (lf 4094107669)) (node (lf 47834326425623) (lf 1062972117538930708) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283577) (lf 747672311913824264) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 1080959579020197934) (lf 1098987168514752560) (lf 10537361547)) (node (lf 138001394393259) (lf 7896161322331974303790) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 129757338239024) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 9002956938666584981512) (lf 1007735) (lf 1007735)))) (node (node (node (lf 172037) (lf 3162411) (lf 765693305882492948) (lf 172037)) (node (lf 1368103) (lf 6862972500923845558288) (lf 972888582535069752) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 630578720997998600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930667) (lf 909835982755938374) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731940491) (lf 3342685) (lf 1062930883168305172) (lf 9731940491)) (node (lf 26941189349415) (lf 1080966172666970136) (lf 1062957271447568452) (lf 26941189349415)) (node (lf 133605092909203) (lf 1004418175020449804) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 122610312216668) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 107214061027352) (lf 972888581595545642) (lf 14161436819)) (node (lf 11437512781245968597014) (lf 6715398561528040243240) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14564376788) (lf 91265841102886) (lf 14564376788) (lf 14564376788)) (node (lf 16980599019) (lf 6789203534629336137736) (lf 16980599019) (lf 16980599019))) (node (node (lf 85835946946058649289785356) (lf 102265520914490) (lf 120953259130928) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 9298276001523035996206) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 118760075051058) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 9002677717688710758412) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 6936777493816350752788) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 8855364976076177129488) (lf 1062950674377801784) (lf 8486285992611741450374)) (node (lf 15906414733) (lf 1004410478170505224) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 1098987168514957382) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154255887) (lf 3178861) (lf 828753594659766310) (lf 3154255887)) (node (lf 62125695688745) (lf 1117012562409111576) (lf 1062960569982255178) (lf 62125695688745)) (node (lf 64327672045589) (lf 122605479002132) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 1099000919389798492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954848892909928580) (lf 783715955829489692) (lf 846777889042399280) (lf 954848892909928580)) (node (lf 3825655833) (lf 9150512894450206359592) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675162) (lf 118760074985514) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 8117396129536604045320) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6936696433977169445004) (lf 1135023667417153620) (lf 846774593460338738) (lf 6936696433977169445004)) (node (lf 8657510449) (lf 954865382027067450) (lf 8657510449) (lf 8657510449)) (node (lf 7315726437) (lf 1004411580903374904) (lf 7315726437) (lf 7315726437)) (node (lf 1056881) (lf 1062926485121531916) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92918464454789) (lf 3195211) (lf 8117396136133673811988) (lf 92918464454789)) (node (lf 31339370061833) (lf 9298239956233342550032) (lf 118759872921660) (lf 31339370061833)) (node (lf 999912930287337614) (lf 1004423672310235144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 1099000918181838922) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898509) (lf 3506553) (lf 7748515307749944885286) (lf 44531361898509)) (node (lf 133603213598867) (lf 7600842270470639566876) (lf 1099008059235991632) (lf 133603213598867)) (node (lf 134705007239381) (lf 81370236452884) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880279) (lf 6567707497755597504520) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 819747502097350696) (lf 1098981670956531760) (lf 31337759285257)) (node (lf 136901614297257) (lf 9150666016837537234984) (lf 136901614297257) (lf 136901614297257)) (node (lf 12839492374438441861148) (lf 108864469516336) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653533) (lf 882780300735184904) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 1135039058432458864) (lf 990889780731052082) (lf 1319067)) (node (lf 14295801989) (lf 9298140911126400680014) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 103360469008444) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3457297) (lf 882782499758440460) (lf 548869)) (node (lf 1269911) (lf 783705503086870544) (lf 990910677223440434) (lf 1269911)) (node (lf 56630687948871) (lf 9298239990318203011150) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 1062952873400983612) (lf 16577781927) (lf 16577781927))) (node (node (lf 92368641532038) (lf 3359055) (lf 7305757411287486660628) (lf 92368641532038)) (node (lf 101166412513416) (lf 981870486713761816) (lf 990910677894529084) (lf 101166412513416)) (node (lf 7583965263) (lf 1062972116733624328) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 14496292944) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398541) (lf 3391869) (lf 118758396526630) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 8855220867485170778140) (lf 9003002015344788996178) (lf 8929061901273685835922)) (node (lf 134705007206597) (lf 118760074805268) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 666607517010395144) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 1080971124227833896) (lf 990899676335603760) (lf 10330428896601853558792)) (node (lf 1531963) (lf 819750796135940142) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 6375997488) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664395965) (lf 891787499989942280) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335435) (lf 3490079) (lf 6567788569145960087572) (lf 1335435)) (node (lf 270361) (lf 9297861653864642740240) (lf 882806687403638840) (lf 270361)) (node (lf 7047094341) (lf 1135024762163822678) (lf 7047094341) (lf 7047094341)) (node (lf 16040960235) (lf 990899676537126980) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 972886381095862292) (lf 7453250302387237781643)) (node (lf 12684976269) (lf 95663954444312) (lf 1098986069003206724) (lf 12684976269)) (node (lf 102158438002440724053245970) (lf 882810539720867852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17181843692) (lf 122610043732050) (lf 17181843692) (lf 17181843692))) (node (node (lf 1204243) (lf 89619862126608) (lf 9002812842170206535722) (lf 1204243)) (node (lf 958525) (lf 8855392004271011168284) (lf 958525) (lf 958525)) (node (lf 135804250415303) (lf 122606686961702) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 828737101985349640) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 14496170032) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 9298113871936450363438) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1004403883919212594) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 9003001974662858768392) (lf 909407) (lf 909407)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 846758097833033748) (lf 13221568645)) (node (lf 10847144912192706764806) (lf 783705506442493968) (lf 101162049732664) (lf 10847144912192706764806)) (node (lf 14698504331) (lf 1004393985495842824) (lf 14698504331) (lf 14698504331)) (node (lf 1639378441600868458) (lf 945864779774967878) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731940485) (lf 3473761) (lf 9002956945263654748180) (lf 9731940485)) (node (lf 11142328842320922066958) (lf 1080977167783411736) (lf 108858631127110) (lf 11142328842320922066958)) (node (lf 8929206032956583854226) (lf 1004423672578670604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389599349) (lf 129756868477023) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946329107) (lf 117658683621400) (lf 93465468338218) (lf 1946329107)) (node (lf 135802102669479) (lf 9150368779262130241576) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 122606687420454) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 801715505831755784) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186389) (lf 113262784675918) (lf 1099008059235991600) (lf 103914386186389)) (node (lf 12685107357) (lf 954863183003811894) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 105015306682418) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 801717702841729036) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 972875385979420692) (lf 13356032135)) (node (lf 3825541159) (lf 954842292282884112) (lf 972885284268572732) (lf 3825541159)) (node (lf 129757137682572) (lf 909801897895477256) (lf 129757137682572) (lf 129757137682572)) (node (lf 1941733) (lf 1004418179181199434) (lf 1941733) (lf 1941733))) (node (node (lf 9731956871) (lf 3285391) (lf 990883183661023270) (lf 9731956871)) (node (lf 7583703081) (lf 1117024657037197336) (lf 115455700910160) (lf 7583703081)) (node (lf 121510599237843) (lf 1004403881905946644) (lf 121510599237843) (lf 121510599237843)) (node (lf 1135041812513980628) (lf 134155384815720) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237015) (lf 954848888547205148) (lf 118759604289584) (lf 1237015)) (node (lf 66524279136297) (lf 9150539916047970631720) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057755) (lf 1099000916034355242) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 7305757404690416893960) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414157133615890572) (lf 119859854442586) (lf 8117450195821876772914) (lf 8117414157133615890572)) (node (lf 565315) (lf 1080966172667281466) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 122610043519032) (lf 7315693637) (lf 7315693637)) (node (lf 141304157634800) (lf 972875385442549772) (lf 141304157634800) (lf 141304157634800))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 945832893065330700) (lf 548875)) (node (lf 1237135) (lf 79171279847440) (lf 990889781536456754) (lf 1237135)) (node (lf 127007486173319) (lf 9298122900026426048596) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584161893) (lf 891820484734795844) (lf 7584161893) (lf 7584161893))) (node (node (lf 2885787659) (lf 3211601) (lf 9002857866071852417044) (lf 2885787659)) (node (lf 101166412513416) (lf 783718697226534936) (lf 990895279094595644) (lf 101166412513416)) (node (lf 62127843434513) (lf 860268902083624972) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 122610311200848) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82209907429028706310520840) (lf 3383707) (lf 118758396723238) (lf 82209907429028706310520840)) (node (lf 499763) (lf 819740900531290140) (lf 1098999269853921372) (lf 499763)) (node (lf 9003002018649834406084) (lf 990873288258060308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466164280) (lf 9002677715489687502856) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946378259) (lf 819750800632234030) (lf 909835981346619440) (lf 1946378259)) (node (lf 11584825526706189451290) (lf 8855274920576303972398) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16980353237) (lf 14967046192) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 118756383260680) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 972868788909555732) (lf 7158066364012550996100)) (node (lf 794657) (lf 7822176171160722800656) (lf 882806689014251576) (lf 794657)) (node (lf 1477237857080344584) (lf 9298239996915272777818) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16040943819) (lf 122608700686404) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3539287) (lf 972888580119150612) (lf 9887580933094851559428)) (node (lf 12617859212) (lf 954863182198259736) (lf 9002956971651933814852) (lf 12617859212)) (node (lf 133605092925651) (lf 1004411577950584844) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 115455701016658) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 1116982327450206224) (lf 9002857878166480322602) (lf 5570453523)) (node (lf 1499191) (lf 981870487116922908) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1004403883113906214) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 74772159791112) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 1080963977066709046) (lf 990907372917112880) (lf 51129237069845)) (node (lf 9224227823600260169882) (lf 8855419035764380090414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095471648) (lf 882803389875388466) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 6567707499954620760076) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1105927) (lf 3424565) (lf 945837291111579668) (lf 1105927)) (node (lf 100616656707719) (lf 7896026197850478526480) (lf 9002956965054864048184) (lf 100616656707719)) (node (lf 15906463941) (lf 801715506838388744) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 990900776048754758) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246853) (lf 3162467) (lf 1098997066267262996) (lf 10537246853)) (node (lf 855780147877691534) (lf 1080980466318344216) (lf 990910678565617734) (lf 855780147877691534)) (node (lf 64327672045651) (lf 1062954524816015372) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 134155385634932) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46730922074117) (lf 131952334995480) (lf 882803388063301680) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 8855256902879259574312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 882810541734133802) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 8707664918298619166728) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 1135020368882270286) (lf 828760194950823986) (lf 103914654638229)) (node (lf 138551150198940) (lf 981884780768084022) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990891) (lf 1099000916571226162) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 891789696731316236) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 9002812830075578630164) (lf 13745036271621)) (node (lf 57727112241161) (lf 8855401004873196158992) (lf 891816085681651772) (lf 57727112241161)) (node (lf 44535523139655) (lf 122604673957896) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 990902975072010314) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3506545) (lf 9002812839971183280166) (lf 13892706443)) (node (lf 1466419) (lf 7600815248872875294748) (lf 129756868477008) (lf 1466419)) (node (lf 121510330785989) (lf 882786897200971796) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 6936606350433440595976) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 89620667432988) (lf 1098979471933243440) (lf 5838921751)) (node (lf 991289) (lf 9150548923247225389096) (lf 991289) (lf 991289)) (node (lf 68725718605853) (lf 122607894986800) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 8707709954294892953608) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221207) (lf 131954482479200) (lf 972886383109128242) (lf 221207)) (node (lf 1614019) (lf 954876377143345230) (lf 1614019) (lf 1614019)) (node (lf 827461) (lf 1062972119954849848) (lf 827461) (lf 827461)) (node (lf 3227907) (lf 972878683977482252) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 1062926485121794060) (lf 1204357)) (node (lf 1826959) (lf 6198808649475800924176) (lf 9003074055346641010738) (lf 1826959)) (node (lf 1035945575395639430) (lf 1080980466318442580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 1004413780731969604) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403029131) (lf 3195219) (lf 7748515297854340235284) (lf 10403029131)) (node (lf 1342130966965346314) (lf 92365419511832) (lf 972886384317087812) (lf 1342130966965346314)) (node (lf 62128917192721) (lf 765688908842614796) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991998988336) (lf 129755190755408) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 79724190736521) (lf 734172510832263184) (lf 846770192460939306) (lf 79724190736521)) (node (lf 958515) (lf 8855274910680699322396) (lf 1098999263142936668) (lf 958515)) (node (lf 9003002017000365523092) (lf 122605479460884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554745) (lf 7231871349203642138632) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644171) (lf 981880387217866798) (lf 990900775847247920) (lf 3959644171)) (node (lf 103916399648939) (lf 927837187193028654) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 14966128688) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056887) (lf 1098953083654373384) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 6936741465019331723284) (lf 1409392645)) (node (lf 1400995) (lf 9150341744470226436112) (lf 972886383511781432) (lf 1400995)) (node (lf 12175256455500754599946) (lf 105015709261880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 1098986069003329604) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206980094371930116) (lf 3244381) (lf 118757188567060) (lf 1206980094371930116)) (node (lf 129754989936780) (lf 954865381221548056) (lf 1098997069488488516) (lf 129754989936780)) (node (lf 133604958691475) (lf 76972189941772) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880275) (lf 1098993765584724050) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 92369915805720) (lf 972885283060613162) (lf 14161191059)) (node (lf 65424633159703) (lf 1134992876326617116) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 1004411579695415334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 74773770403848) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 927843788759089210) (lf 14496366640) (lf 51129237020685)) (node (lf 8389107771) (lf 1135002771931267118) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 105015306485810) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 666609716033650700) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 1062930883168043028) (lf 9597689991)) (node (lf 127005338427527) (lf 8855274904083629555728) (lf 1098997068683182136) (lf 127005338427527)) (node (lf 15906463885) (lf 1004406080123928584) (lf 15906463885) (lf 15906463885)) (node (lf 1941739) (lf 122608834904134) (lf 1941739) (lf 1941739))) (node (node (lf 1171471) (lf 3342691) (lf 1098959680724336660) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1080981565829988376) (lf 1098987168515031110) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 860278798225293332) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 1062972122370768988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108525670547) (lf 138546787147800) (lf 97863514603568) (lf 117108525670547)) (node (lf 1515577) (lf 8043708250025619996712) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 909832139498405930) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889492573) (lf 7305739390291907379208) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572181645) (lf 116554675683395) (lf 846774591849726002) (lf 121506572181645)) (node (lf 4094107697) (lf 9150666024534118629430) (lf 4094107697) (lf 4094107697)) (node (lf 1990819) (lf 1004410481391730744) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 118756651433996) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2751668233) (lf 3342661) (lf 828743700665794580) (lf 2751668233)) (node (lf 3825541129) (lf 1080943082923098128) (lf 909830484191166524) (lf 3825541129)) (node (lf 113813078204559) (lf 118756383383560) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 1062960575552520266) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 846767996390572070) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 8855193845887406506012) (lf 1098999263142838352) (lf 102816619585683)) (node (lf 117112149942421) (lf 909808494965243924) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 8117197971152999383048) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 1134996726765027356) (lf 990895278289027120) (lf 14429642887)) (node (lf 8120639529) (lf 1080956277062631464) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 107764957872176) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 7748515291257270468616) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778263) (lf 138551552344160) (lf 9002920932959310135346) (lf 778263)) (node (lf 1613893) (lf 8855401038958056620110) (lf 1613893) (lf 1613893)) (node (lf 134156258156740) (lf 882808887433527356) (lf 134156258156740) (lf 134156258156740)) (node (lf 3293443) (lf 846753701128798220) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1098997065730392076) (lf 1204359)) (node (lf 2214830097) (lf 8043483056850111528976) (lf 972880885953560632) (lf 2214830097)) (node (lf 4765294601) (lf 9298239993616737894484) (lf 4765294601) (lf 4765294601)) (node (lf 7315742795) (lf 945863680263340100) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3342675) (lf 8707745989688981749780) (lf 13624270987)) (node (lf 12550758539) (lf 819750793317302296) (lf 972888583340376132) (lf 12550758539)) (node (lf 63228026216531) (lf 860288693293219852) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541484) (lf 134148203995216) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724123619464) (lf 837759150552727568) (lf 990885382684278826) (lf 79724123619464)) (node (lf 466965) (lf 927827291588378652) (lf 466965) (lf 466965)) (node (lf 12618104422856248672278) (lf 1098983322371915796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641107641) (lf 9002758780282980319240) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550643867) (lf 1080971124630487086) (lf 111056043720752) (lf 12550643867)) (node (lf 102816351084699) (lf 8043735274921919152174) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 134153237332016) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 990910674404868104) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 972870987932844052) (lf 4630683653)) (node (lf 30239724216359) (lf 7600842263873569800208) (lf 909828286778523704) (lf 30239724216359)) (node (lf 14698537163) (lf 1004379691844468744) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930661) (lf 1004413780866187334) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537246859) (lf 3318163) (lf 1098959680724140052) (lf 10537246859)) (node (lf 26941189316623) (lf 1135009369000722456) (lf 1098986069003403332) (lf 26941189316623)) (node (lf 133605361344659) (lf 118760074739724) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 14497079400) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 107214597963800) (lf 909820590197129258) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 7822203205952626606120) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221012) (lf 1004418176765280294) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599003) (lf 6936777487219280986120) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 1080966176089964602) (lf 1062970465587003440) (lf 85837127663781805736280084)) (node (lf 499741) (lf 837769592691966006) (lf 499741) (lf 499741)) (node (lf 1925349) (lf 118759201955890) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 747674507178983436) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 7231925398996240449556) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 9150512881256066826256) (lf 1098979471933636664) (lf 8486322021408760414342)) (node (lf 15906611341) (lf 891817738707189768) (lf 15906611341) (lf 15906611341)) (node (lf 16980517101) (lf 1099000917913403462) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 3244397) (lf 846767993437683750) (lf 5301739535)) (node (lf 3288719377) (lf 1135026961187029016) (lf 1098989367538090058) (lf 3288719377)) (node (lf 64327135043605) (lf 860285395295158292) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 129749620686943) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 116558702747794) (lf 819744752848519196) (lf 882806686598234160) (lf 116558702747794)) (node (lf 8120639543) (lf 9298086847040151207976) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029609626) (lf 118758665084970) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 828737105206640648) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117288054694580748428) (lf 117658683703382) (lf 9002857882564526833714) (lf 8117288054694580748428)) (node (lf 1441184869865881632) (lf 8855392020763685584954) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7852597349) (lf 1004413779926663224) (lf 7852597349) (lf 7852597349)) (node (lf 1056865) (lf 1098955282677366796) (lf 1056865) (lf 1056865)))) (node (node (node (lf 756683911430455428) (lf 3244363) (lf 828743702276407316) (lf 756683911430455428)) (node (lf 57728186064937) (lf 756690501989793816) (lf 990895278289190972) (lf 57728186064937)) (node (lf 1071978770998050958) (lf 105012488110088) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 115461539381328) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175837705) (lf 3539321) (lf 972885282792177702) (lf 26939175837705)) (node (lf 837769598262853778) (lf 7822203199355556839452) (lf 990910679370924114) (lf 837769598262853778)) (node (lf 121510599237781) (lf 122605479264276) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338296188937) (lf 837761900606865448) (lf 891820483057057840) (lf 31338296188937)) (node (lf 12416630952) (lf 9298239969427482083368) (lf 12416630952) (lf 12416630952)) (node (lf 12839492372788973043740) (lf 122608834625584) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653501) (lf 9002893888271801679880) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319063) (lf 1135039060579942512) (lf 97863514849330) (lf 1319063)) (node (lf 15369543813) (lf 1080977167783559246) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 118760075132988) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 7453367388276404027404) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90119) (lf 3490065) (lf 891789697402585100) (lf 90119)) (node (lf 1269903) (lf 819734300642705424) (lf 118759202029618) (lf 1269903)) (node (lf 47834057990151) (lf 8043744303011894837332) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 1098983325056270396) (lf 15503777959) (lf 15503777959))) (node (node (lf 92368641532036) (lf 3440975) (lf 846758099175309332) (lf 92368641532036)) (node (lf 12349415590) (lf 85768349646872) (lf 118759873118268) (lf 12349415590)) (node (lf 5436465169) (lf 1098983321566609416) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695761) (lf 14967046224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398537) (lf 3416479) (lf 91266445082662) (lf 44533509398537)) (node (lf 4094107699) (lf 9150368772665060474908) (lf 1098993765584797778) (lf 4094107699)) (node (lf 121510330671253) (lf 118757188689940) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 972858892499451912) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345598984) (lf 1116985077504344104) (lf 107759119401008) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 8855256906177794457646) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 14965932080) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 8707754990291166740488) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597579) (lf 3178789) (lf 6936723450620822208532) (lf 1597579)) (node (lf 6509830169) (lf 6420223621556246741008) (lf 7748515317645549535288) (lf 6509830169)) (node (lf 5436383241) (lf 1080983764853325914) (lf 5436383241) (lf 5436383241)) (node (lf 16846266603) (lf 1004423676336767044) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3424599) (lf 891794097059708948) (lf 1155085)) (node (lf 15906349227) (lf 1080959575597105176) (lf 972892981386952772) (lf 15906349227)) (node (lf 102158438020455122562727954) (lf 882782499154460684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 990907379560972370) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 107212048171024) (lf 972878685990748202) (lf 3422724115)) (node (lf 7852236821) (lf 9298113862040845713436) (lf 7852236821) (lf 7852236821)) (node (lf 119311441649815) (lf 860285396503117862) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521802424) (lf 846751500763267080) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698111115) (lf 981884785264377910) (lf 120952453726256) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8855401021365870575662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 70925010313297) (lf 860290894866645042) (lf 70925010313297) (lf 70925010313297)) (node (lf 14093889000144529899614) (lf 1062924286098735112) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 882786895388868628) (lf 10000375941)) (node (lf 100617059377319) (lf 8855220860888101011472) (lf 1062950674377605176) (lf 100617059377319)) (node (lf 129207314800843) (lf 860280996443275272) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441399517284) (lf 1004418178912763974) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537279629) (lf 3490145) (lf 990910675210174484) (lf 10537279629)) (node (lf 96218744414351) (lf 1135020364117164056) (lf 1062958370958999622) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 105012756545548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131093) (lf 129757339123820) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946361877) (lf 117660831105048) (lf 1098971775352045610) (lf 1946361877)) (node (lf 100617327796375) (lf 9297942731852075089960) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 1098983323579875366) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 972875385174114312) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 1080977171206242382) (lf 6936804531906789441586) (lf 121506572230805)) (node (lf 16980091067) (lf 8855392018564662329398) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 97863514972210) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 828739301008605196) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1122313) (lf 3506497) (lf 8117369114535909539860) (lf 1122313)) (node (lf 2751782921) (lf 8855391997673941401616) (lf 8117450201319434911804) (lf 2751782921)) (node (lf 1062970471896088716) (lf 1004413776705437704) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2072813) (lf 118760813355082) (lf 2072813) (lf 2072813))) (node (node (lf 11745239183) (lf 3441009) (lf 91266444820518) (lf 11745239183)) (node (lf 62125695639569) (lf 1135039055815114776) (lf 1098993765584617552) (lf 62125695639569)) (node (lf 119311307530437) (lf 860290892853379092) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982748884) (lf 1099008059235991647) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3691192343) (lf 954870333855924252) (lf 990893079265738800) (lf 3691192343)) (node (lf 66524279136281) (lf 9298113868637915480104) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555816989) (lf 105015306240048) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 846751502105542664) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270359) (lf 1117012567442522202) (lf 882803390479368242) (lf 270359)) (node (lf 581699) (lf 1135009369001033786) (lf 581699) (lf 581699)) (node (lf 893029) (lf 105015709335608) (lf 893029) (lf 893029)) (node (lf 3162371) (lf 801717706465624076) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 9518817189505810874372) (lf 3375385) (lf 118756651696140) (lf 9518817189505810874372)) (node (lf 1564823) (lf 1080943082922508304) (lf 9003001997752602951730) (lf 1564823)) (node (lf 1035945575865442498) (lf 981901273442500692) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121098345) (lf 1004411581708681284) (lf 8121098345) (lf 8121098345))) (node (node (lf 5033271307) (lf 3260753) (lf 7305793440084505690132) (lf 5033271307)) (node (lf 12349415560) (lf 819747494782369816) (lf 9003002003250161090620) (lf 12349415560)) (node (lf 7584096337) (lf 666609717040283660) (lf 7584096337) (lf 7584096337)) (node (lf 70926083956785) (lf 12818645072) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 82209907429036952849072140) (lf 3506559) (lf 1098969576328986662) (lf 82209907429036952849072140)) (node (lf 4094058517) (lf 8855256896282189807644) (lf 129756868477032) (lf 4094058517)) (node (lf 8117540287063797563540) (lf 1004423673115541524) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710259417144) (lf 747672308155727880) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 108857020432432) (lf 3959660571)) (node (lf 11585104750433446281258) (lf 9150422825756193669166) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832803997) (lf 120959097602096) (lf 14832803997) (lf 14832803997)) (node (lf 9335178535360133824700) (lf 990866690986868744) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3309861) (lf 9002758786880050085908) (lf 1089541)) (node (lf 10805813393) (lf 7895963147455695224848) (lf 8707746009480191049784) (lf 10805813393)) (node (lf 1477237857751449608) (lf 1117024657037197408) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040943787) (lf 1062957277017636932) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206973497100812292) (lf 3490139) (lf 909808495569223700) (lf 1206973497100812292)) (node (lf 15839232170) (lf 100062001020952) (lf 990910678431400004) (lf 15839232170)) (node (lf 118211795902611) (lf 909832137485139980) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 122609640210514) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 7305793452179133595690) (lf 10134659219)) (node (lf 30239992635415) (lf 8855419025868775440412) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 860290894061338662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615731) (lf 945830694041813000) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569883) (lf 1080971125167358006) (lf 115455700910128) (lf 51131384569883)) (node (lf 1548349) (lf 9298140893534214635566) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450596896) (lf 1004410480989077554) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105567) (lf 6789068428839538032652) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 118757188304916) (lf 2617319431)) (node (lf 127005875314855) (lf 819734303461523472) (lf 990910677626093624) (lf 127005875314855)) (node (lf 13624713357) (lf 860288693024784392) (lf 13624713357) (lf 13624713357)) (node (lf 16175177963) (lf 1004423676470984774) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246853) (lf 3228003) (lf 990873288862040084) (lf 10537246853)) (node (lf 1071961176664260774) (lf 1117009263874179096) (lf 118760544206918) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 1062926485121916940) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 120953259155548) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704458261) (lf 131954482479128) (lf 97861903990832) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 9150404808059149271080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 882798991828877354) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084829) (lf 9002812823478508863496) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506840682645) (lf 963886881576763476) (lf 8707691962986127622194) (lf 121506840682645)) (node (lf 1564859) (lf 1080963973644025910) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1004406083345154104) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 909804095509233676) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 6936804515414115024916) (lf 22541666230281)) (node (lf 3825606697) (lf 981863890047156240) (lf 972886383780216892) (lf 3825606697)) (node (lf 100949364644900102929465358) (lf 945830694914506760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 3539313) (lf 6936804525309719674918) (lf 11745222791)) (node (lf 3959873587) (lf 7822176177757792567324) (lf 134154915053648) (lf 3959873587)) (node (lf 134705007206611) (lf 1004410478975811604) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 7231754255613330292744) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159251) (lf 107212853477404) (lf 882808885621522480) (lf 12282159251)) (node (lf 3825541145) (lf 981877084186689576) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 105015977410608) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 9002857859474782650376) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221199) (lf 136350381572192) (lf 891810589734125618) (lf 221199)) (node (lf 1630403) (lf 8855392031758801862734) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1098983324787834936) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 828739304229896204) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1098955282677628940) (lf 1335429)) (node (lf 8191210140627507527822) (lf 6420169578360718196752) (lf 7231970454783723536440) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 1117009263874277460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 107764957970500) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3227987) (lf 972885281584218132) (lf 11476770955)) (node (lf 12550791339) (lf 1080956277062172696) (lf 891820485338775620) (lf 12550791339)) (node (lf 12396716473473078771728) (lf 105012756086796) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991730552880) (lf 129749620613200) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 88520417976457) (lf 756694357259911184) (lf 891806189405732906) (lf 88520417976457)) (node (lf 7852154901) (lf 9297996768450533867548) (lf 1099008059235991656) (lf 7852154901)) (node (lf 9003002018649834291348) (lf 1062954525352886292) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775325369) (lf 747672310303211528) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 95668451147822) (lf 108858631045168) (lf 6107389979)) (node (lf 103916399648923) (lf 8855364992568851546158) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 129755190755376) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 972892977360420872) (lf 1056879) (lf 1056879)))) (node (node (node (lf 106501) (lf 3227943) (lf 7231889370199221420052) (lf 106501)) (node (lf 1466531) (lf 9297915697060171284496) (lf 8117459206319666413624) (lf 1466531)) (node (lf 12175328513094792527882) (lf 107764958093380) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 1099000917779185732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720907) (lf 3277149) (lf 990873288056635412) (lf 86321394720907)) (node (lf 15839232140) (lf 981886979388424216) (lf 990899677141106756) (lf 15839232140)) (node (lf 133605361377491) (lf 122604942393356) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 120960776134748) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 107213658325016) (lf 891806190077001770) (lf 12013723795)) (node (lf 11437233557518980268054) (lf 9150666010240467468316) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 136903762043093) (lf 909832139229970470) (lf 136903762043093) (lf 136903762043093)) (node (lf 8255135803) (lf 1062924286098276360) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 954865386523361338) (lf 129756868476976) (lf 51131384569877)) (node (lf 4094124061) (lf 9150666020136072118318) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 97862910869554) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 972858892767887372) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 1098959680723877908) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 7822347307946563190800) (lf 990893080071340088) (lf 6715398561535624495238)) (node (lf 15906611397) (lf 882810539452432392) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091621) (lf 1062958376529264710) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973579) (lf 3211625) (lf 9003074038853966594068) (lf 1140973579)) (node (lf 3288719401) (lf 119853210615832) (lf 118760812445770) (lf 3288719401)) (node (lf 64327672045637) (lf 1004396185324437524) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 1098999268176199772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670533) (lf 138551552344088) (lf 1062947375842476080) (lf 117108525670533)) (node (lf 466999) (lf 927833888658145320) (lf 466999) (lf 466999)) (node (lf 9224371956933029675210) (lf 105014769614890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 828737103596027912) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730837) (lf 116561319559252) (lf 972880885550907442) (lf 121508719730837)) (node (lf 8657543217) (lf 9298239977124063477814) (lf 8657543217) (lf 8657543217)) (node (lf 8929278100447367282850) (lf 891817741928415288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056889) (lf 990868890009862156) (lf 1056889) (lf 1056889)))) (node (node (node (lf 79790579942186610048679940) (lf 3457353) (lf 7748461254658811691028) (lf 79790579942186610048679940)) (node (lf 7046897705) (lf 1134986279256850448) (lf 909830485801779260) (lf 7046897705)) (node (lf 131405532684431) (lf 122610043125768) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 1062960569982378058) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 3424633) (lf 9002857875967457067046) (lf 1187857)) (node (lf 133603213631667) (lf 9150341751067296202780) (lf 129749620686928) (lf 133603213631667)) (node (lf 134704470319253) (lf 1004413777510744084) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 6272559592575707807752) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 783718705078321192) (lf 103361072824368) (lf 14429905047)) (node (lf 8120639513) (lf 1116985074618466344) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 107758515421232) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719069) (lf 972885280778911752) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778255) (lf 1117024659922944112) (lf 945853783786258482) (lf 778255)) (node (lf 11953940565910645915652) (lf 981897974907617358) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 1004411581171810364) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 972880883000770572) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 9003001976861882023948) (lf 1335431)) (node (lf 270365) (lf 702640713149677584) (lf 846777891995222072) (lf 270365)) (node (lf 7047094343) (lf 981902372954128470) (lf 7047094343) (lf 7047094343)) (node (lf 7315742763) (lf 1004418178778546244) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3391829) (lf 9002893894868871446548) (lf 11476885643)) (node (lf 15772115115) (lf 927837185984806936) (lf 118760409792580) (lf 15772115115)) (node (lf 50033618214931) (lf 1004403881369075724) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175186156) (lf 134155384815696) (lf 16175186156) (lf 16175186156))) (node (node (lf 87970662170764) (lf 927831143100301328) (lf 6936777505910978658346) (lf 87970662170764)) (node (lf 958521) (lf 8855364982673246896156) (lf 958521) (lf 958521)) (node (lf 12618104422856248573974) (lf 1098959680724262932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956054201) (lf 6936741458422261956616) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698127515) (lf 1135002774548742190) (lf 118760812396592) (lf 14698127515)) (node (lf 138001260109995) (lf 954858784957300782) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 134148203995184) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 118756383457288) (lf 1007711) (lf 1007711)))) (node (node (node (lf 565253) (lf 3244331) (lf 9002776801278559600660) (lf 565253)) (node (lf 56628003266567) (lf 7822203192758487072784) (lf 9002920936257845018680) (lf 56628003266567)) (node (lf 15772278987) (lf 860268901815189512) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314408036) (lf 108864469598278) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155211) (lf 3375457) (lf 972892978165727252) (lf 1155211)) (node (lf 61026049810471) (lf 963883575726948376) (lf 9003074065242245660740) (lf 61026049810471)) (node (lf 8929206034056162730178) (lf 118756651819020) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 14496366687) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 107214866432024) (lf 9002920928561263624234) (lf 1220629)) (node (lf 101717107957911) (lf 7895990182247599030312) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006221012) (lf 122610043371558) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980598971) (lf 7231925392399170682888) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 1135009371618508858) (lf 1098999263142838320) (lf 85837127663781805736280076)) (node (lf 1024061) (lf 8855274924974350483510) (lf 1024061) (lf 1024061)) (node (lf 1990885) (lf 122610043469874) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 765688905688498188) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 7305712375291212873748) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 9298086833846011674640) (lf 9003074058645175894072) (lf 8486322024707295297670)) (node (lf 129757137682628) (lf 891787499385962504) (lf 129757137682628) (lf 129757137682628)) (node (lf 1974509) (lf 111063492853834) (lf 1974509) (lf 1974509))) (node (node (lf 5301723147) (lf 3260781) (lf 882796790993518630) (lf 5301723147)) (node (lf 7583703087) (lf 131948912312344) (lf 1062960569982451786) (lf 7583703087)) (node (lf 12544200348022960848916) (lf 1004400583371014164) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1135043461982863588) (lf 129757338239080) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 116558232961156) (lf 878301993364799516) (lf 891813885987192880) (lf 116558232961156)) (node (lf 3825655849) (lf 8043735271623384268840) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956382669815962) (lf 1004423674591936554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 8707691939896383438856) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939732) (lf 117660831187030) (lf 7305793456577180106802) (lf 8117414157133615939732)) (node (lf 1441222253529727008) (lf 9298113878533520130106) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7047258181) (lf 101161445752888) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 6789203536828359393292) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79174032212100) (lf 3260747) (lf 8707691946493453205524) (lf 79174032212100)) (node (lf 57727649128457) (lf 783712100156669976) (lf 103361072988220) (lf 57727649128457)) (node (lf 1071978770998018190) (lf 74773770788872) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 115455096930384) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 3187075) (lf 882796793409601574) (lf 44531361882121)) (node (lf 1089973376620322978) (lf 7895990175650529263644) (lf 1062968273408983122) (lf 1089973376620322978)) (node (lf 134704738771141) (lf 945860935041040404) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 6936642379230459625480) (lf 16577781975) (lf 16577781975))) (node (node (lf 84626873552489231146975240) (lf 981877088682983464) (lf 107757508788272) (lf 84626873552489231146975240)) (node (lf 136351858475176) (lf 9298275998224501112872) (lf 136351858475176) (lf 136351858475176)) (node (lf 12839492374438441811996) (lf 111063492804656) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224522429) (lf 891787498379329544) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319055) (lf 1135043458626453624) (lf 1062947375842721842) (lf 1319055)) (node (lf 1026937276495052932) (lf 1117005965339394126) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 122610043551804) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 882782498147827724) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3522833) (lf 909804095912099852) (lf 155655)) (node (lf 1564827) (lf 954842291477086224) (lf 1062968271261499442) (lf 1564827)) (node (lf 127008023109831) (lf 963886874932985940) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720617126) (lf 1099000917242314812) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1138699) (lf 3457359) (lf 972880883537641492) (lf 1138699)) (node (lf 11342758024) (lf 1080949679992307736) (lf 1062968271932588092) (lf 11342758024)) (node (lf 62128917192783) (lf 1098953083654496264) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 120959097602128) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82208726765350394861289480) (lf 3539325) (lf 1098969576328790054) (lf 82208726765350394861289480)) (node (lf 466995) (lf 9297942725255005323292) (lf 120960775422044) (lf 466995)) (node (lf 134705007206549) (lf 122610043224084) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950943288) (lf 666607518621007880) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345582600) (lf 1116985074618228776) (lf 1062957271447273520) (lf 10330428900450345582600)) (node (lf 32439015923739) (lf 9297978763947629002798) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 14497079344) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131196) (lf 9002902895471056437256) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335443) (lf 3195173) (lf 7231871355800711905300) (lf 1335443)) (node (lf 270353) (lf 6715371526736136437776) (lf 972885284000137272) (lf 270353)) (node (lf 7046995977) (lf 1117012562409160794) (lf 7046995977) (lf 7046995977)) (node (lf 15906726091) (lf 107764958167108) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559947) (lf 3473751) (lf 9002902902068126203924) (lf 15944059559947)) (node (lf 15906201741) (lf 1116988373152940056) (lf 8117513256112264724548) (lf 15906201741)) (node (lf 102158438020456222074355730) (lf 1004410478438940684) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 990907373118521426) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 828755796904312874) (lf 5570207763)) (node (lf 958485) (lf 8043744272225569259548) (lf 958485) (lf 958485)) (node (lf 135804116164807) (lf 1004400584578973734) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315055288) (lf 882780298319101960) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698373275) (lf 100066497658934) (lf 6979977264) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 9298122879135705120814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600452128) (lf 1004406082942500914) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105595) (lf 1098953083654569992) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 891794094777827348) (lf 13221601413)) (node (lf 96218610196615) (lf 9150368766067990708240) (lf 1098979471933440056) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 1004396184519131144) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868452) (lf 118760544133190) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537279629) (lf 3514795) (lf 118757188763668) (lf 10537279629)) (node (lf 131403384971431) (lf 981901273039798296) (lf 1098987168514834502) (lf 131403384971431)) (node (lf 1744981) (lf 76972794044428) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 134154915668084) (lf 8389566565) (lf 8389566565))) (node (node (lf 46731190542357) (lf 10939531288) (lf 828760191729549360) (lf 46731190542357)) (node (lf 135801968418983) (lf 7600878305864728363048) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278171) (lf 1099000915765919782) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846119099) (lf 8117369107938839773192) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 1080977173353726030) (lf 828760193340211250) (lf 121508719730843)) (node (lf 139100906021021) (lf 963870382258569270) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 122607492726834) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 846753699786522636) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13745036271623) (lf 3522881) (lf 801722104512135188) (lf 13745036271623)) (node (lf 7046766631) (lf 9298113855443775946768) (lf 882808888037507132) (lf 7046766631)) (node (lf 129757137633420) (lf 105012487913480) (lf 129757137633420) (lf 129757137633420)) (node (lf 1957999) (lf 118760812568650) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3457393) (lf 1098969576328527910) (lf 13892722831)) (node (lf 7583703057) (lf 6420223628153316507676) (lf 120960775323728) (lf 7583703057)) (node (lf 134704738771155) (lf 1004406080929234964) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 101162049536048) (lf 5838675991)) (node (lf 466985) (lf 963862685677174824) (lf 466985) (lf 466985)) (node (lf 68725718605909) (lf 122607492284464) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245805) (lf 972880882732335112) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 1135026963804553306) (lf 8707746006181656166450) (lf 270351)) (node (lf 614467) (lf 9298239979323086733370) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 101162049855544) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 9002812825677532119052) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 990868890010124300) (lf 1106053)) (node (lf 1826967) (lf 1116971880478343184) (lf 1062947375842918450) (lf 1826967)) (node (lf 963883583311200390) (lf 8855419056655101018196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161833) (lf 909834889686761540) (lf 7584161833) (lf 7584161833))) (node (node (lf 5033517067) (lf 3293521) (lf 7453367392674450538516) (lf 5033517067)) (node (lf 1400875) (lf 927833887449874456) (lf 1062952873401057340) (lf 1400875)) (node (lf 6510223377) (lf 860278797688422412) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991999184976) (lf 6980100176) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82209907429036952849072136) (lf 89619861536784) (lf 801734195516145706) (lf 82209907429036952849072136)) (node (lf 7852236851) (lf 7822257242551085383708) (lf 134154915053672) (lf 7852236851)) (node (lf 9003002018649834406036) (lf 105013293416468) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872528070710125199416) (lf 6789149491433807593480) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107144219) (lf 927837191689322542) (lf 945864778902454320) (lf 6107144219)) (node (lf 11585104750433446281242) (lf 9297996778346138517550) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103053717661) (lf 122610311200816) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872510601273245884) (lf 74773770665992) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 872488965) (lf 3326245) (lf 6567806583544469602324) (lf 872488965)) (node (lf 10805805200) (lf 756683908678221840) (lf 9002893914660080746552) (lf 10805805200)) (node (lf 1663051) (lf 1135039055815114848) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 1062957271447494724) (lf 16846250187) (lf 16846250187))) (node (node (lf 1206980094371930122) (lf 3178845) (lf 9002920916466635718676) (lf 1206980094371930122)) (node (lf 15839084684) (lf 1080963973643681816) (lf 118760409989188) (lf 15839084684)) (node (lf 133605361361107) (lf 909804096918732812) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 1062964968028889170) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 89620666875928) (lf 7453367404769078444074) (lf 10403094675)) (node (lf 65424633258023) (lf 9298140883638609985564) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 1004406082137194534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615723) (lf 118756382998536) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129505521685) (lf 1135007172595253302) (lf 1098993765584617520) (lf 51129505521685)) (node (lf 499771) (lf 1080959575597514798) (lf 499771) (lf 499771)) (node (lf 843877) (lf 891817741525762098) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 7231790286609372577804) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 990873288056373268) (lf 4764803079)) (node (lf 100617059360903) (lf 8855256889685120040976) (lf 118759604682808) (lf 100617059360903)) (node (lf 15906611403) (lf 1004403881100640264) (lf 15906611403) (lf 15906611403)) (node (lf 16980484331) (lf 108864469794886) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155205) (lf 3260771) (lf 9003001981259928535060) (lf 1155205)) (node (lf 1071961176664260750) (lf 1135023662652096536) (lf 990900776652734534) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 1098955282677751820) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320661) (lf 122610311299164) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5704491029) (lf 136352529055768) (lf 118759201587248) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 8855274917277769089064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 1004410480452206634) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 6936804508817045258248) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121508719763613) (lf 981901280086278228) (lf 9002839868166017318962) (lf 121508719763613)) (node (lf 1564855) (lf 1116992771199860790) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 882810542673657912) (lf 1925283) (lf 1925283)) (node (lf 1056893) (lf 76971183046668) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1677860873) (lf 3260741) (lf 7231952420594004721684) (lf 1677860873)) (node (lf 3288670217) (lf 8855419019271705673744) (lf 8117459208518689669180) (lf 3288670217)) (node (lf 100949364644900102929432590) (lf 1004418174752014344) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 111057654505546) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3277173) (lf 972878685722312742) (lf 13892706439)) (node (lf 3959840787) (lf 8043537106642709839900) (lf 120953259130960) (lf 3959840787)) (node (lf 121510330785941) (lf 891794096455729172) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 630578719991365640) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 1116982328255512604) (lf 103359462211632) (lf 14429642899)) (node (lf 8120639513) (lf 8855419032465845207080) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 103360468844592) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 7305793433487435923464) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778267) (lf 136352529055840) (lf 9002902918560800620594) (lf 778267)) (node (lf 1663171) (lf 9298113889528636407886) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1099000916973879352) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 9002839847275296391180) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 8117513225325939146764) (lf 1597573)) (node (lf 1318945) (lf 7600761199080276983824) (lf 7305757431078695960632) (lf 1318945)) (node (lf 5436399685) (lf 1135023662652194900) (lf 5436399685) (lf 5436399685)) (node (lf 7449976939) (lf 107758515519556) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3277139) (lf 8117450179329202356244) (lf 13624254603)) (node (lf 11745452171) (lf 1116985074618007576) (lf 9002902928456405270596) (lf 11745452171)) (node (lf 1728595) (lf 122604942131212) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 129757338239056) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 720655664502898824) (lf 783715955024183312) (lf 93463857463338) (lf 720655664502898824)) (node (lf 499769) (lf 7822347314543632957468) (lf 499769) (lf 499769)) (node (lf 1761367) (lf 1062930883168428052) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 972868788104249352) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361555) (lf 95663954616366) (lf 1062958370958917680) (lf 10537361555)) (node (lf 138001394393267) (lf 9298086850338686091310) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 129749620613168) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 8117513223126915891208) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 7453250299084138692628) (lf 4630618117)) (node (lf 160535408869380) (lf 6715398548333900709904) (lf 891813888269008952) (lf 160535408869380)) (node (lf 12175328519691862294538) (lf 12818645087) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 909835989198389318) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 3293533) (lf 81370840432660) (lf 9731940491)) (node (lf 1433647) (lf 102261024309272) (lf 9003002007648207601732) (lf 1433647)) (node (lf 120410953375891) (lf 945832893937762316) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 120960775348316) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 95668450738200) (lf 909820588586516522) (lf 12013756563)) (node (lf 11437512781245968695318) (lf 9298239962830412316700) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 136354006221012) (lf 1004413778718703654) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599027) (lf 1098953083654111240) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 981886984287633466) (lf 134154915053616) (lf 51131384569869)) (node (lf 8389107771) (lf 9298239972726016966702) (lf 8389107771) (lf 8389107771)) (node (lf 13060808272824844976194) (lf 945860937054306354) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056383) (lf 8117234002149041668108) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 6789203541226405904404) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 927820694518611984) (lf 9003002001051137835064) (lf 8486322024707362447522)) (node (lf 14832672909) (lf 882780300131205128) (lf 14832672909) (lf 14832672909)) (node (lf 16175177957) (lf 1062958370959122502) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973575) (lf 3342697) (lf 7231889380094826070054) (lf 1140973575)) (node (lf 26941189333009) (lf 1080983764853276696) (lf 111057654382666) (lf 26941189333009)) (node (lf 51132995510293) (lf 105013292957716) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205973) (lf 1098999263142862940) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85771907383428) (lf 756694358065217564) (lf 1098976173398310960) (lf 85771907383428)) (node (lf 3825655849) (lf 8855364989270316662824) (lf 3825655849) (lf 3825655849)) (node (lf 8191345281055680184474) (lf 93464864358442) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 972878683709046792) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730829) (lf 1080980469741125716) (lf 8117414167024857743410) (lf 121508719730829)) (node (lf 3825606689) (lf 927843784262795322) (lf 3825606689) (lf 3825606689)) (node (lf 1876069) (lf 891813887665029176) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 76972793659404) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 92918464454791) (lf 3162443) (lf 972878684514353172) (lf 92918464454791)) (node (lf 7046766601) (lf 9150666003643397701648) (lf 945859281344397372) (lf 7046766601)) (node (lf 1071978770998051014) (lf 990866691188293640) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 1098989367538212938) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854093) (lf 3449251) (lf 882796791798988838) (lf 26939175854093)) (node (lf 133602945163411) (lf 9297915703657241051164) (lf 134148204068944) (lf 133602945163411)) (node (lf 121510599237829) (lf 105013293219860) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130743) (lf 666607514862911496) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 878297596123529256) (lf 1062952873400696880) (lf 963870385950048390)) (node (lf 66524279021593) (lf 1134999473396383784) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839366271999406669852) (lf 122608700391472) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719037) (lf 8117450172732132589576) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551960966120767406094) (lf 1117024662070427760) (lf 118759201833010) (lf 10551960966120767406094)) (node (lf 15369674949) (lf 9150566958536455831630) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 105015977574460) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 846753702739410956) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1062926485121990668) (lf 1597575)) (node (lf 6509830173) (lf 8855139796094808195088) (lf 9002857885863061717048) (lf 6509830173)) (node (lf 5436399625) (lf 1080981565830070358) (lf 5436399625) (lf 5436399625)) (node (lf 8255266859) (lf 118760409915460) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624369291) (lf 3424597) (lf 7453376399873705295892) (lf 13624369291)) (node (lf 129205167055019) (lf 954858784151683096) (lf 107759119499332) (lf 129205167055019)) (node (lf 102158438020456222141603906) (lf 846753702135431180) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541484) (lf 118761350226002) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170760) (lf 963859940119330832) (lf 7231925411090868355114) (lf 87970662170760)) (node (lf 7852204053) (lf 8043735265026314502172) (lf 7852204053) (lf 7852204053)) (node (lf 119311441748167) (lf 1099000914557960212) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284696) (lf 7453250292487068925960) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627475) (lf 927841589735833654) (lf 990902974870536240) (lf 12550627475)) (node (lf 138001260109979) (lf 8855392014166615818286) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 134155384815664) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 1098997065461956616) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 801722100888240148) (lf 9463472261)) (node (lf 56628540137479) (lf 7895990169053459496976) (lf 118759604486200) (lf 56628540137479)) (node (lf 13893197963) (lf 666607518017028104) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314408036) (lf 108858027147334) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720901) (lf 3408225) (lf 8117513229723985657876) (lf 86321394720901)) (node (lf 11142328842871013457934) (lf 981897974504865816) (lf 118760544010310) (lf 11142328842871013457934)) (node (lf 8043744303020015894674) (lf 122610043158540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 14967046248) (lf 2007157) (lf 2007157))) (node (node (lf 1677893651) (lf 113262784528408) (lf 118758664962090) (lf 1677893651)) (node (lf 135802102669491) (lf 783718700582027304) (lf 135802102669491) (lf 135802102669491)) (node (lf 16644776150) (lf 1004423674323501094) (lf 16644776150) (lf 16644776150)) (node (lf 16846315739) (lf 7305712368694143107080) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736230924) (lf 981897979403911246) (lf 129749620686896) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 927841585239539766) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 990896933328093234) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 7453250294686092181516) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 801722102901522452) (lf 11208417415)) (node (lf 1384489) (lf 7896161305839299887120) (lf 7305793462074738245692) (lf 1384489)) (node (lf 120959836651660) (lf 1004411577682149384) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980484325) (lf 111057050402890) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 3309933) (lf 91264834207782) (lf 5301985295)) (node (lf 62125695688721) (lf 136347495694360) (lf 118761349333072) (lf 62125695688721)) (node (lf 12544308438262509879316) (lf 860288693830090772) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135043461982863572) (lf 134153237332072) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 954848892909928580) (lf 837759151358033948) (lf 909828284765110320) (lf 954848892909928580)) (node (lf 3825655833) (lf 954855486422417448) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 93465468461098) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 9002839845076273135624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 1080981571400237142) (lf 882803388868755506) (lf 8117414157133615939724)) (node (lf 1441222253529661472) (lf 963872581281824826) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 860261) (lf 1004418177973239864) (lf 860261) (lf 860261)) (node (lf 17249050865) (lf 7231925394598193938444) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 756683911430455428) (lf 3293515) (lf 9002839851673342902292) (lf 756683911430455428)) (node (lf 89464347826477860678582280) (lf 927827290380009496) (lf 1062952873400860732) (lf 89464347826477860678582280)) (node (lf 8781650092016033906830) (lf 122604674154504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 122609640030288) (lf 16040714415) (lf 16040714415))) (node (node (lf 26940249612301) (lf 3219847) (lf 9002893904764476096550) (lf 26940249612301)) (node (lf 1089971177395601554) (lf 8043564128240474112028) (lf 1098997070428012626) (lf 1089971177395601554)) (node (lf 119311307415701) (lf 945837291984273428) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 7231790284410349322248) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330320810210796666888) (lf 92369916264488) (lf 945863679390810160) (lf 10330320810210796666888)) (node (lf 16644513974) (lf 6863008546213539004462) (lf 16644513974) (lf 16644513974)) (node (lf 14832853205) (lf 122609103093808) (lf 14832853205) (lf 14832853205)) (node (lf 139104664527069) (lf 972886380290555912) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564833) (lf 702640708586242064) (lf 1098976173398556722) (lf 1564833)) (node (lf 1630279) (lf 1135020364117311566) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 103361073111100) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 972885281047347212) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p37021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x501e39e83a48b5b165c2d643fd80860ff2a02d2af218e135c983466f8ce219bc2ea5403918223d647b88f4a803165c10f856f0b514c0e86792b709a24c0a884c7a90f621e12260c6bb098143fe816910909a243fa9ffd18920aa13448d744c1827213029fec3ef0c6617521d3c3cd074d210642d8840a7f704cc26153f5a7e24fd29fcc04102b2006c03d53f78b4214ea9fac05704b54fce2cf85a109794fc630185ff0f894fbe14a83a4a7db0fc409984c0a7d71cf41d353e987e213023fcc8bb0ff14f9e0208080a7cb0d3c0b880808583036416043a9879a0ea29f1c3cd0e7a0ea29f0c19b03bd4f7e3e486c30ebd4f7611693db818a0472168c3d105a14f6616693d78cfa19e42ea53d581160a4a9e9d3d3255e108494953d3884e106c96653d18f621e9c39353cf8f961d7a9e6c3cd0d5a1ac41d5535787ce18849ab93c8a79700dc9c253c9811e0a4a9e3c6df0d5e14329c2c5e307e94d062f1861d07c6022c01b8293270a0fd2438c8bb10e1202645d88089f4717b43c086dc9f2f1e0c7bbc4f90dbd202e42d880a90873e5c7d184cf1eed20f62e185c50e91200e30293408ddb053c0dd4169892608a43eb85970cd603641c188bd1186242c474881f1086242440188e7278a0b04086810f0d261a5414785f9009a022c017861d0bb20a4c41f883d117623c43f988cd106a00342db824302d21bb40fb87a503121cac1d453c58cd60b7c06c82bea787039408e53c18f9e0f729dfc5970fae124c2d548978bc2225a9ded3a30fba1f129ddc3ed0b46168420a4121811e0a4208dc12103fa046a9dcc0e702314af62f485e52579437613290dca76f04e426253b586764d029d9c02b268e0bdc1a653b18b424d24015819704294ebe42e93ad9216210a9d5c1ff042204629d4c8bf1033241440c53a38e721cdc2ea539d8c561a0212cc23104b14d061189340a70707b408642d98cd60b6434a447b8b4603c423d537f8e7e12bc2ac524d81ca046a91cc5970456236c2d5921b90ca231646388c491b708ac1f047ed8e6a06541c747298b3e0f343a387c483c71aec09c82fe83c307840fc81e28c7f19d434f4025a49e00947ab827700624e8c91c85d70e5217bc928861b046e20a43f688db24364dfc31f521b804a3d5c13b80310bae1ca42f79251046e20a43f687fd274648e490d92530eaa49349ce808d270602b29c7c04503a2055a394c025271e3d5a392c7290f521c929d3c7df0f094e8e0128f572436494c2eb93a3244e17bc92882770892493491f87550d0a08dc32193a5a72220a29d1c025084e3d5a9d0c8a3121620329c7c427244d4e0613b8236a1df1d543224025804a49442f793868fcf09c411b40258c6e4e3c90d85f3004a1f9a41cc5b711b223f446540258c3600923f3c637243617cc9c792532472025c7f58035270220e43f3882521de0c4c8e45381a71e48e405091250c3a18dc90d85f3010e0a4c1c19380a73f1a1c320539d88ae3faa9cdc0f500f94e6634293978c3619029c7d21b24a64e3c020832720ed4e3e9c7921b24a617042df802b064e0c4c83b813123914e56322939390da4e4647888daa71f01649c6d233083a48fa9c5c1a902b14e169c28838a43717c490d9226a70f4e1c913521b884648fa877d24f0bae17042df85bd0b7237846f18327046e41dc12f827704ce0c8c02481311eae43bc18082ff2436015c1a28259072a00ac07482150396055a9c4c70102ea0d329c3d23f0846493a43bc877270b23f4435538381f6458a9c0c5bd004600842f8925306260c048e440258bde494492785d70b72021c1f3923f0d0a0094320883b08690096012801908d211ac2089232a6ff1a1c8b1537d8032004403e537b90ee23f441253798bce00ec26d83f4a6ef1ae43a38300a6eb1c040ba852ea6e721dc47e87faa6e306cc059536f82ce1ba49b6c18526d71c349b4c815118e23e2323c50101090586339869e82b71cec2ac408582c2004c0ad4083810a003c04146438c8e16c432146a3a6ca055a34ec69d0f561a8a9b3c61b0c894d96097812d042911ee33f847aa6b70f44167478f8b4619fc23f478d8f1a1e9c3c75339846a4ce2001c00300024d6a9b1c5a308f54d8647e8876a6bf23f441c535d8002235630e8290912f1d5c32247f18fe2225a3f4c7e911a94d6e30d8434a6b321ec4788894a6af10d43fa883e90ff191441dc87711fa2362165c3d105951fd63fa887e906720cc47f883aa6ab13fc9a9483191fa20c29a9c3eb07f94d4609984e902bd4d3e461934d91d2200a9a5c22d017e076a9a4c16f02e600aa9a3c17102da00aa9a2c73b033a15629a1c0d905b6043a9a0c06304b54cfe2cf843b08f54cf609882fe8dcb01dc03c802a8dbf1b942de86de969b0dac1aa836716992ac61b5835506d22ac299dc68b0d12496299cc1310d620bfa99bc1fb0406077a99ac231003e171c12e533383fa08140ef533189aa1324925532f8832109c7bf532d86760dfa991c2310b8a0bd412e51cfa39e4c8c18e830723b5473e18b91cea64b0c5c992532b86264522991d1cf26454ca6098802b0ba20c028e7c3230616473a993c2dd05ce28e2992c32322d54c8e8e28313243d4c8699086890d0a45d2990d1770d164a3a98fc36906d6253a98ec05b00be085298dc2dd05ce291a98cc04502bd3b9e0188039006a3b9a98bc22b07b9) (ReplayFast.packedGroup 6 0x8aca1a54d582620572a69c5bb0b961b82a64c29b2991229645288c09e2b3e3c1338f14a9a30f7c0de94cf903621929b8c66901b64dc2a66c7b328c1532e45188bd0b595326179802aa98f065c0cc86e4a76302fc9d854a1831a5282a62c197033200aaa50c3b92941530e06482b4a98305940c254bf868a0bfa9abc60f00e24d5a0eec19702a60772a5ec5ad283b50740c354bb8f521ec43c554b990022382a5bc6f90f8952d6336846ca9671ad43e254b18cda0afaa57c7e9104d528e0cd94a2a95b016403e54ab877e1f3c1ef54a98ae21f342d554a78cba0ad216cc8c311c64d3445e93ad05ca036433582d9058209ac08754a5852a0ab20b4c2df02d1528e14a94610f660ea2a50c7330721527e2f89352a93b1f3c1ef949b8ec25266469885ea92f21d44615495914a1472a49c06f021d52460ce944ca91f08a4037948d8b5a50740c2548b819a05540ed5489885e11b2a43c82f10e55216a3f9438818301e4060811aa9070f74a158184a9034d1c1a7547f90ca23142d6547d81be11baa3dc4930b5951e63a3855c8317062c0dd54778552046aa3ac6570ba951ce20094718dde51be0b5851ca8db197434e546b89260b9ca1a546981b611bc2108694a8cf0b6c06c946587be50f408642f98e82067c17c83aaa8c70394a30c29526b5517e40e8906a8bb0a84157545b851e0abaa2cc0e527b9515e02b8258a8ab043c9a688c30b59508ea1185aaa7074e0c0de545382ce0612a28c19d0ab5513e31b8466a89b10ec2ad544ba74a1912a1fc0c7045a50faa24c43f0145511e21d847aa7b7039c9ed544588761e560d387470ab51a5e0a381ba8d231a5c3ca8690a8870874a20c7d907bd50fe073811ca87b2014432543b81ca4d6aa1cc7db07bd50de32c8160a86b1f6c1ef9433a43616aaa18c6650192119aa17c669080211baa16c86711d950ae40a8864a8534e1403f48eb918a23aaa13c67f26b54d5e08793570d2950963f8886ea8471d849fac8d3117d4efe9df934f021d4fbe06381daa7cb21c441053d99082208a9d9c4fb01094e16029805504291e960fb87a4a6e304343499357900e23b29a1c67308f94ca633986a0a1df1f342b89420a1bb133c822490d8cea0b32485c1390d760c02484c8d30ec92416052811a82d30f340b44903879e4eca167c231059d23fe1e793e491fb0f449ec48f784624fd2478c26f21b916a63e985a891df00cc9b848e98bc243ba473c2352651231e047935691770f449f748ad87c64e12090c62102411f9e2ef87e688730f9c21c4869844e4d0a2d5c5970b5510d61f3843487eb0f8c1fa44a387d2128a24fc3e9093d129e1f484a689430fa425045498b321522236c59d08d9219e4348866902f21a440b480790d2201a0fbc8c703ed206e463881a9113231c444485b918e22b2402c8c7100920564638814801b216c006482f90b620ba400c85b10011fce45d87f2916f22ec45b488f9176223a3ffc8bb0ffd226645d889891c723a4473488791d2221a43ac8e910e9227e47b889e909723dc42548a591ee2292469c90512052276482889c90ab241442a48cf9216233a3fbc90b0fed228e48588a29107242c44148539216214a426c90b1099234647188ee916b238c45a48b391e222ca43dc8f110f5211e47888468ffb23c43fe488b91fe222a422c8ff1089232e47e88ca8fcb23f43f2489191fa22423d2c90d0f49233e48487a48b6f233c2db48cd919a16da465c8cb0b6d208e46985b6904323442db41f7904607da40fc82103ed1fde40f81f6801b1fdc00647f38fe600323f7c7ef00191fae3f5800c8fcb1f94006451b8b36146a28ec59b0a3911be2ce846e88670f9c219443787ce10da218c3e7086112961f484a4a843165c2d445a78b2e169aa0ac22b2829501e1e6940687fb0fac1fe415b8b3e056a9fec23327f94fae1e693eaa7f70fc49fd53b58c0a4ed29dfc229277d236e3ed88daa79318849e453b78d764eda9bcc3e326f14dde11a9376a6ff167c9bf53458b124d12166c3d105990b4e1e882d288ff168c23f45558b3e1552223c3ef088d4cf611a933c88f3168c23c44778b4611da23ec5a308f90d2e1e7834a869f0f3c1a74351879e0d4225ec3f109790eae1e683aa874b0f341d243a3879a0e8a12dc23104b5095e118825684bb08c412e42fb846a0bea17fc23505fd13161f884c4897f0fc425f425584620952209c3ed082514ce2d085328a631684298452f8b4214ba1a4c3cf06910d361e7834c860708d418142fd846a0bf2180c23506010a8611982a0882b0fb420a441187da1042206c3ed0819103e1f6840e89870fc4261452b8b4214aa296c5a10a5915762cf855c8ab3167c2ac45578b3e155a2adc59f0ab550661f69418a7e70fc49f953758b424dd20f1c23503c54e261e79388a83f0604a0ec8c1102323dc40842cf84aa096c2ff82cea83704cc0af50ff8b8a1b7241bc8f7106d22a646388a8909f23dc42750298336076232ad02921fd192632486550ba9506603186050829505e07680e9005550562cb87db0b5145ce827917303623f52a09c7db0ade051ca0093a9282143e687c84d3099e425287cd0bd09b64a92260c3f1098140a6a09902909b643e2a09c4d3099e409aa08c21d076206340dd52a789a64a9aa07c4db09a64aa2a06c0e10429502e10f9409919206ec40ec8691039)) (q (ReplayFast.packedGroup 6 0x177c64795db079a0f4463082772bc208dc41687ff2bda02b4622808727b1368674381b71bed311663d8c8f2bb635442108c4498ab31ec64795db1b4231547044dcfab4631226d0cc7b191e576c21184191c793216310846b0869315620e8e14987b00c401e802d060e0c4c6d08c3d18aa535c6424da1991e1ebc1e787bd07a2015cafa825d1b9e36846f685b90b8a56d428487270dc1393e20e8e9298f7323c63d95f51bca0c1cb034c7b9c9e31ea746cd2d046d393e64795db1c9e107c74656159ae611646ca561380ae549a633c7fb26c210d2630c2110f8211f462d8c4918ce3184345810308d62962b06c83f0ffe34826d0d5f32c1a337c1888da0ac1b0c6cb064c3d807200c461e56118d5e4fa2b07c3cd07a25822b06c3072be6336ab05c08b011a352caf58e0eac130ad415593d98c520a829e4c62127b24f22b03d5f31b8558160ea8158ac071fa43095601a6d20602affc54b097957f62e28256abf7172c36e55f98d5e04cc27a93e8abef003c00d815cabeb0a04ad155f3879a0f3c1e895f185fa0bec2e2801b04b938c61e683cf1c6234946d455ef812a0a82af6c08b015957ae1e683d12bd318cc05082a0abcf188421a55e588d63a1c2a28e7aabc73a1c0d98cf6abc303ec07e8d80abbf0d845024899913220b2aeec7f3105933163e087af0d42084423e8cc5195232b464a846b0d162962aedc3cf07a25766302806304b9516e046945aabaf1a1432055d58a3e574e02c8412aba3023c3108436ab97023405855a78a3e14e2ad2c87107e9516e41687ff0161351635786da9a830f341e7830382721aec1814d35814a516a696d5a9015934a62ec939e9a4b1ac417e4d21811602c2669c02102b9323ead3825f2b4a3494188830b0626334c6968d451a5235042ef8d3503a2323c01a82371a4256a63fe88289a6b0f34ad480849a430f341e881a903a2323c0588087011602346908d350c660a82694d5a51a4a0c1cae58d28ab9f0124a6b55cd879e1c6c1bf55cb879e0dfaae4c0412b71571e0e99318ab8b1dfc36f55c38d5e1dfc37155bf904e1fa441493910bbe1a1cadf55c18e060dfaadfc6410b66184aadec51f27d956ee27a95b982660572adbc5f109fa0ff2adac0410a02527aa6bc5f129ad56ce3a581a9079556c60249352ab5f17c41fe55ad8d5e4feaad5c3cf06f5569ead28d25079e0c1cad355a98daa0f2aad3c37b1a5156961e683cf05fa545c3588cd3064e3512ad1c3cf07a2015c12a55a1877a4f02acfc733119d547e0fe82052a3d56761d9816b0dde0bb41aa83372782213442e54658fb2089c1739464ab3317142089598ab3708cc11882ccab3312e429955978fc21a6aa59c6b929655656399876090b700aca0b885aab271b4436c93d6ab234d6c168829904921752a5ac0df29694fd62b187310f9a087ca5483c127e9563e063822d03bd56360d387470ab1544e3e69512ab170894037848f2979562607080e3005550f6a1e83e0ab0f0634ac2c733071d4f8e1e293e2ab071bfc1a855818fb655fe114848f0b590ce6377816b0671146e0b386e90a3555f64278856aaf7465420d9184aaf315c45b25577aaee09dc1379166aaef3c8c1388f5aaaeb139c29955738ad615a460b4c01891a300258ec48d09022c72ab8c48d185555961b29564aadf0d940b286eb067155b63068b72aad705d42994a898ac62a22a11c731284555a61128184aacf1ba4384556582ca556aab1c04301015586254852aaabf01040ac555d80220064040555b8fa65236112948caab3088c1de87cf2aaf0da41ee5555879a066c10a555383360ea2aa8c19d0882156aa60c06f298152fe99194beaa9f1634a458197005555362418bfc98031204600554b8cfe03c423e5549833251260759448aa1305aca84554783964d929d7d517239d21561c8885510bd0afe9d782bea87308aca1c5545891e120452d55438792199406882b4a7d7066c9f555418d621b829e2c227278a1f649d6885d07c154fe0c785690dd94e0e10d880510364e0a9b8c7d704524dc2a9ec0ed049e0b42a2ac22928a954ee254852eaa7317b436e5537809a090aa86c67f2a1954d6165820b06a154ce0378184aa63051410c81baaa5f1cc43b0552d902a2142a95c3131e6d54a618093770d761562a93c04100f9549644388c2aa4703441e193e0aa4316340688197832e054c0ed551f81a20762a8ec2ed0fd9546e176838eaa3315b41129512aa2f04c417d551582ea14c2a89d42127eb4fd43af54238f9a508aa88d41705a1541ea8384a90f621562a87c3f107de155aa86c0f105a1542e0c281f1021d54263778336aa0f12a42ab852f08864d22a71c165091e538aa82c443034a156aa81c04100fa540600d8156a9ff03b403e54fd887653e2a4ac6c9029e433a442d495110953ee0b586ef0f4953e63d387ab29ef156ca7ac20526c5517ea2f81bca88b15fca22485990362162a79c811103d53c612c834ea9df517c3af485b852e4d6a2a4c39110b61522a76c8530fee0e3c0b182eb0699216e42d8858a9d708142ad54e9814a0abaa73c245059a0b2c3dc820b069d539630280630825509e14a818b81e2509a0a1c1430315538e1ac948ea9c3031c9dc54df80824e1401554dda7ea5082a6dc205023d5366408886107c1513639d944ca83b087c0a3941d2801535e2849352a86b) (q (ReplayFast.packedGroup 6 0xf2406e41af8b421c0cb1840ddac66344c06e81ab864e3b8a06ed6331a2600e43c4962f06a63b3c55e85950b3e168c35f87811dba0c442f28dc709363ab41f48127099a2a0436a963b1ca6146475f84fd1c560fd44358873101605440d781ab08062b5455f8ad9080a1f4c38787e511f203740fb4403ac66344c1888dc709363ab476784032c712a062cf8a80ac77168c2d086d50a7e103c02c961e893716842cf960688073b3cb1d96331a260c446e387890f023b742f280392c5e2af42d0859f07de4edc75681270932126c2018e530b42167c2d1840d081e170c00c844688070fa42d0859f0b4610142018ebf0e3614ec27e8e2b07ea21ac46587e50c2a021c223563b8b4629fc2b28ac0ac7315147385633ac5e1e24b1980850f6a1eb4b1c86650f0958e626387810daa142476e83811c56179412f8c7b807a31eab19c3c90f1158b602484ff02b91e263da87ad0402082470087892c6658b40ef80450616371c098815d2c6f140475f562dac661ed43d6962d0f1158d6007840eac6738041908d12ac5f58bc771831d1bd12a0e541963315aa15c456d56338aca15ac5704a81958e2b242b28a80ac6314fc75f562f9bd258bc18b831b060e38046898dc70d6204c41e18300ac5f37a418d8d132c5b191c75f562b8e4214faa58c0df296158a62d085391d7d0afe06f866d057d23ae47586948fd71ff43f5562797e2120c60f4bf389022fcab12c7bf0f5a1a82b11c65d0d352af63df87ad0d42168c2d08abd15a22b4c2438e90ac4308ac3ed87310ac60ef4ad094990ebd587e75f8c7508523a1261dcc3b1991587602b8080ac370cec1bd56178b42167cb0b56198d5e4fcab0bc133097d581e1f893b6abeb1684655c7030a7d32466559419192157ce02c840e987716842d184191956109c2078059187557ae3e68764abcb2c9458fc563163d578e3a381a70751354630d85e31aa157861d783150fd92a2611882848b53165c2b686c10b52500c3844a8395062a2454255c389e20ff2adac0510481569608180acaab70c4c1938ef8916f16d425245a5824e06cc2a28d21094a22443fd457d89a61a9c09381b311d2236446f88dd1122202445b88d1094605440b385e109a61a9c09381b30eaa23a40a8857d0d96169418f955a8b4b1d540d985e109a61a9c09388d911be237444888090ffe22dc46884a302a223bc2be86cb063e04042d2936eaa6f1ecc2aa54d187260cec17d48418c42022c21b8881108220044178291015a0b5c11b54af8e7615529ecc5c504b54f56a578236a66b02340564eed8e3a1f12749c19d0ab93a1e2a086f50a7139ee1c98300886b023430d84349cbb18749ea4e558676096a727c5f92a6d38f619d82fe9c631c04ab5487f811a186c43f84349b7f00d40188eec9a370f3c12f837a9a1350941fa4ce984c208da672c3cd03aa373a66fc03d0bd60fd264cc7d507ba322e6bc870883af31840eb8da9062233a20ebcce518c2075c64c83111915336e38d8f9683af38c466f8cdb09ae136c6df81d71b91337e718831119be342418981d71a35337e26a8d1b1a0657341838cde9c6f0874a684e318bd600f471883f510e620bc71b4da58256369271bc5eb007a11ac11b82671a1d38c618885eb007a11ac1fa8873105e08dc1338dc283af0f340eb8dcf8f060f2a6d2c6a9094933966308dcf1b4a0c446724e158efe38262f686e29bef021c1504dcf98c2373a6f6cc61061636a26e7c30b0642336a6d9c61d0c8936be2f695c29b431c6c36f4d7990ce23ea5f0cbe117ca159458a4d6d91a2237267ec83104813216437937898c30bac63085eb0bd238c2630cc611952321467e832719623b7a6aac61d0c8135461fa8d41a726190267ecd4119fa32c468d84cf19ae00f4235826118f5331626783f498f731ec11b4cb1879a0f3c6924cad80420bea654c3cd079e545a642c3cd079e545c6308c85084633da647c4d107e93216630803d1a820f341e7832705fa1ac475884d118f61f9c6cd4c7bab4a20b2630c2eb079a0f3ca8b8e31064e33a262dc61d11d130f60468545086d11ae2358c8f2bb630f4af98dae98ab4e943204c3d98f61074647846b2be636ca235cc7b0bbe30f462a846b008e113422b8c5b07ca17dc6428237104a20a49c88c61083a3974743861b26ce232c3aa86a91d3239ec2f884f126a5318663d8c5b18aa11ac22c8e4e98b73154235844d08b230f463d85df191e576c72a8e3d1c6e1a1430d864111c220bc11b825f04ee568c62d446b987a31ec2ef8c8f2bb611ac642823718c220a46bc93911a52187430d8d512bd638da642cc7b191e097c13882771b9d318663d846b187a177c11b8829272210746c08d290c3a186c6aa95eb1cb93116058856b26cd11ae2358c8f2bb639547278c7a88d7315463d8c8f2bb61f0410887af03fe0f44225847d023a1a846228ca9196232b46628c950d1611ac16d8b94988b084462a844b08aa30f463d85df191e576c1e783d1266a08c41038c452b46015c021825f04ba08dc2e18825105a4d843ff8c61014600ac6b6808b2bda34846428e3d1cba578c3108133086e579421a4c858116323caed81031af232146be4d6d98f6323caed8d51083a3552630cc5508aa30f41e683d1054a0a8404380ad016236840818d8d036e35b2622c7c10f5e3154350821103fe04742258c3d18f6) (ReplayFast.packedGroup 6 0x350c05584c9006e03342ee83f510d622442a284a50246188430d886f11a221cc4008dad2bea1b2c3ac842718a6311c1528c829b5b02340208dac9b8f2034451851c9b5b055c6b0c1a90161353e24480db28a902ae0558e129a6316842d185f90bee316669894191c1902ae71a857b1c3a132c35380cd0bb602343d687bb19ea1c846b08e0d084217dc62c8d191a6201440558dad006a1012055cd191a62010404680a50402082409881570352077c6a782fb006a02aa6a7c3e71a9d02ae1958379010603d405582670ff620c41214d4f87060e4c9e48d4e9ac315ec70e808d014a168410082090b46103420785c5001e012c00d805918b200bc2028dad0602055c1e181de880b0f9c3f7812b0809350e0d78ecb2c3e01041898dbd093604c4285815c9a7b16842d18d3d2832392268cc04119ab0a04b0e4c7f8b42168c6a394191cb5311663f8cd51889344e02c93e699eb168429f4cd99b26393266ac4ff1d7133260248cab8bde4d4a28ccd3f283239320d7c1af0a3221046224c7f8f123ae2632c4c90f123882622c0a508bd2c9e2138c64908317c4ad845198f12341a0d7c0cd098e06bc6868cf50a32346442084f119da177401b83f510e620bc3f38cd89083343405282010412076c2cf85a31a0215142ef884119ce06dc58c8b2b0cba2cb42438cfa908300d41528cd5108233623f7c5451b49146604684c7019a176430d87ef1a0213c4676803707ea21ac439886d26c220049c88519086d1fbe30d80cd187a4d8446c861b0bb24e7c66c47578d6215f609883008a33023462241af8a02142426380cd0bbe00d471083f510e620bc11b82711b15046619d933881bb1ac473d40cd823238acb1480cd01ba168475f85011a2614fc38d8de902f231fc28c8059035d14662d081191c56168c20781af9ca6105c7484119ac52033427e8ebe819b3b8c3df87b50f5a167c0668e2b02323afc22b8ecf2c5213947568e91089a11647388edd0f0a1a642a287552ae230a208cc0cd1c563b8c08c8ebf1b26394c66485a1040208242cf85a30a7213dc27284ff1d9e3ab468981db036606bc73885451632100459341af8b4214e427f8d1309ca3ab427b8ecf00ca00cc55e844b1ac23b7430e857c823303347158ebf0f1231fc0d78ecf1992084c10082090b4613fc68981db03663a4408c80fd142e120450e44058fe21fba0d7c4f71d7d033677180cd098e1462066c03d1dc60c9c06641aba8061c32066c1af1a263b8c20286a7019a179c1fa886f11a221cc40086cb19563b3c0d58edd0eae38040ea8d428357344c76781ab0352350e9d98ebe8357116c2278cc91d2239c404681ab015532ae2cf85a30a8a15ac3aa8e711dba114c31384471992021c05844059dc616842cf8404819b3b8c2d0859f019a101675683f1276e371c75f84050af713a4b0b40cd9dc6179c1fa886f11a221ac44886a7093e12940938d13019a3b3c6a1857b0d961c0c6554d438f5a1eec1a9872119573afc3a8c4fb27ed15ee7678d131dc603743d687bb0b3e15ec60684fb0d861c7c613457b82ce08943e68129a83e5082066cee30bce0fd443588910d4e12940938d130252048c00480dd093e059c43788d110e620043d685950f76167c2d1857b181a2fa475f822527ee1c0c39086cb06a615c40c0808502ba203406696328af7037477185e707ea21bc24b86a710d6224424f84a5024e157c6898129024600240b388b510e620041f985950a1632ac0328041063a055c0c181a9101a15ec2bb87510eb20894a468e010fee074466480f9015532ae63f85e707ea21ac44886a7094a049c09180dd093e059c43788b5063a32ac3a88d42ac671fdc66480db0155350e68980dd0b42168cb1985770352106c6a18156ac6708940c08811118210942d64cab91a2179c2d08cab0d954fce30d88950fe221ec4378437000222b29ddc0592775146626d84cf0a32344a25fc4bf27e6004c2de9352ac631c6c9fb562f8be213f4ad84d938b42168caf94d43ac6a394a684c4f32c2d2b6627283fc958b167c5928c110aca305a55fc38307952af62cf85a3156b0284319844692a71e0c2c9480b8d620c020d5c1031b25037606e8ebf2c5213ec68984f903551e262d085388a33585c7564405862a344a201c8d10d95037610082090b3e168c76780dd150610145628ae10806076c0638a1109123a42201c40501ba3b3c570859f15b61584567963708051016767859f01ba2a0c1008209080a127606881da880b1274767859f01ba2a0c20287cf2c5e100c1d686bf06a604f40e88cc90a32158c2b69317158e218427a850910963ab471583291b4a178c01b8d088a333b3c2cf840315aa159cb1b8ac8893b3b3c2cf80dd150610141e183ad08061afcb178353157a16842d18edd054a1274a0c8e530a32100456045198f9e158c98b8ab510be1ccc469875c880b0ef470044039d9e037477184030356344c20287551dba0c4c6e3859f150658bc1e182a52a2e0cec24ecd610f7e084c6a182d30a32158c24e8aa28a33167c550849d8572364a202c1ab1a263b3c2cf80dd1506100c0e88cc91dc606a455e85a315b6254c5628ae10ac22b3c0a98313006a371c24d8ead093a15147388519060217142e58447010e006405093bb1ac2394c69084050fd5146676780dd0b3e2a0c1e184039dc60c8c70040dd8f12)))) (q (q (ReplayFast.packedGroup 6 0x3ab27bccf6f1d463dc420e8f789edf3dbc75f8f831d593dbe7518f6e9f073afc21492909d5b3ab494f4ebf884a3afa7becf7d0832105c97b4f7da5a6108c9634ee38bf2090276ecedd06220c9c8ff4edda1760c4c82f4ecf9d9e0c4c18890a69d9f417419391ee9d8b3b14908832720cd3b16189831121a53afe213841b25853ab6214841f25293a8e7518f8f08323df2751c423082e3e0a748c46b04ca09846244e7ba9660c0273cc5a301ce0852738c223030139a611883ed0c0a4e8a4a2d56b02ea139c2984943928625142ea4e63843a089c11189fe9ca722cc44a4c218b2e166c6104e458ade4312720c2ed065138ee33480db10ca218c402888911c651a40874e2ba16a0c9c9794e198cee175270ac7b326c538363ed92389beb1eac3d987849b171f7438f4c47845a53821b0c36106be2b7a621c7d32acd146e3e982252996146a08ccc43188e04626bdc6af098935c602b807c9a7b1ac471e4d3b8d621b72621cc4319ea386420e81189a5756c425f4d27abca2c8267ac4fd0f1123ceab388a311e5317e5f68c130912299245bc545116e30f262cc29527c5310e20c8118859f1334751411998be0b3c63f81191886109c69e8c5909fe0c9c25f42cf99ea001c25f8c911a7a14046d682cf1a5533d618d8d2b1a7a1c6c67a4c598b42168c62c42cf808a0c5c18382cf1a4e34ce0e88d2f8262057a62fc7891a791f0e207800f26a50b3e2d085a31a5d04666c98e411b260b3c6fa8d331a7604642fbc321097d046618583171a4e046469542cf9b2635ec34587ad0f7e1a846998d3b0bee170c2cf8271059e001c25f8c911b1631ac6b88c5f1c9a38ec2a28b6f049a0a0499c8d2b060e349a167cd931a66015c2fb85c50f86084c188831b1a4e34ac19d828105fa0e4c1674d3b9b2631fc1938d330bee171425f8313063a349c695833b267917de2fb8d271c2a34ac9dd8d331a760c7418b8007097e31fc6fa8c910262074471593188bef17dc1838d2a8bef4eec18885f69b632dcc2408b568bef34cc68c84be815717d42fc85f70156310c9dd8d331c1a12fc6d88d27060e34646954db18bea17e42fb80ab18864eec70684bf1c2a34ac18e8db118fe38ae2808d3c9c1b17e42fb80ab188617d46998d3b86220c6c6938d3b1a5534c600d82fe9a4f16842d18d26815717dc2fc8d3d0156109c69840ab8bee17e42d080ab1a560c7463f84fd0a7136c62fb85f9000e12fc6488307062e36c47068df4815702ac2fa8e130bee17e41938c7f09fa1c6c2f886e10d620c446d840ab815612fa66ac04319a938566c98d331a770a0402b8e549a5f37d4a0c8d2e9a4f36c4a0c8d2698bf16842d18d3b28323912621c5a10b46317ca0c8c429c2716842d1840c9a5716842d18dd9283234aa648c5a10b463242706c1311c03074498c4dad8e3636b26f4cde9060e0c5c6d34de99b9a0c2c6d14bf997d215b45fc4dad8a024fda6c5c4f52c2d30ee61d8ca69aff015cab14d7786760bf26b8c59f0b46025c2234d6b883238826b3c1d50109354630d88ca9a8f0da46a0c1811a6f50ac1ee4bf797ee2cda691cc2f0902300a622cc451c3134263aa86ca99f70f2404247ef8042057a003c007157a1fbca744bf79856159461747ef819a3114003844b1aee00d406680070b3e168c3f3882d0ffe1fbc313844b088e311404395a51c311fbe0038abd29d1001e0668007097e177c01a8cfb1a461f9c3f78bf70f123b125fbc0cd0bbe00d43f387ef1a6e34223f7c82d10e22fdc282850709f61fba691c007097e33ec01a80cd0bbe35fc6cc861b1a6e348c6b881d51a82021269bc61b011a2fdc69b84c70a0a141c6a34d23806a177c11b825f04ea099c1858d6b1a46586c6b34cfb9b1611540668bf72c4a354467d8e1c9b17033428384fb08aa00d42ef8bf70fde21cc41787e71b15358e09881568fcf00d43f34cfb9aee029410982011c32047434581030b42167c67d4d51988a03326a0c007097e141426380cd0bb22fdc6a88e631afe384c1f486871a824f2a6a8c007097e13ec28284c7019a38846a886850d0e36126a3c3e7104a20b443883f51c3a38d469886a71195350e9b084349a6f167c41688290ffe4e44058864503521d2c2c94d098f1239a267dca6514de12645354cc58bbe4e02641c5df046d31ae0ea859f0a0e254a622c4270832108c7208d9318d52fde2779616964f1ac42838e148fdf38847658cc51d45001e00384bf819a33ec20e8cf11b2610a462041af8b42167c27284be800f06bc62280070fde2c9c0558d090f5a1eec38f859f0b463a8c2a28c2717ee12047424b27800e2c9c637c0cd18a7587c6c98e49188f10747424b278e0613fc9fb47ef9cd202ae27f8788800f31140d780cd1a8615ec05583e30bba00dc00387ef1cc639e426486a707ea21ac46585a10b4617e42fb8d37283238ea3f7c0cd0bba2c9c21387ee964f00dc2648c3d10ee0fd23f7c0cd0af61fba003cc45035e350c05580cd0af6001c21387ef98de364c20c8e44800f31140d78d43015603340038b27035e001c6228d43015603346c984191c75001e62281af1a8602ac01b80cd0bba13241fa886b112220c42da85b3014a1eb42d0820104121eec31085450fde12940038123188e358c6e584271912010429f87211a32055c6a381df04ce090c1c9832b05f5311e2da81af188a) (q (ReplayFast.packedGroup 6 0x48c420c9222ae2f139429957159efa4aec20e9296ae2709c413091048b5308942d486c10f325302a28c58928a11fae3f580b0ac03580438441bf828a06fab88c7d30b59227e426971089bf230444f84deae23214c19a82b907195c3e0ba8350837f0f040df55eba9ba57aab86c27125ed5c2e7628ecf0842556a777c48d1ddd5c260a2814d16455c1e0328286ae0b08942d688bf10320514b3194bd03d603ec0dc540ba81616aab81c24505095c061128221145d5bfe3e98b78adfb3b743458ec491f3434c211909c901f1b0c3e4880f102a234c47c96fb8eba1e64384564791a657aa777c60d2c8d23967779011084e3ff2347c68f11ca1c3ab7cc05908f15b6e24696daaddf0c4c7a44885891a5bba237c88508dd5bde0b296d2adeb0d7c0b296d8ade708b473c53a1a7420612455c571077e5962453c16f0985221e0b284010dde147445388ab110e205ca1781e703095bc684a90a30832431ab77c2252db53e0e01081991f0544d689a841922615bb643395a0add73df495156e784e25b9ab74c20306a14fa62ad855503424fa2b73c26f1f1d590e306822b2c8550ce3ed9433262d5b96374851cadc71f5c2d656e1850e09141bf828cadbf15c494653d387765972997d3d3265d5b7601e83f487370e6c10a56db8c1a590e3eb96430b595b663ed948c9a6f088c0a283bb1a6e060ab6bc13704292426484885eadab1f5c246948cada71f6ca4156bbad760a1ab68c541095214fab67c3bb2cb15b367bd83271dfd5b2e3e99369830a4da438456c982ea0d3ab63c4fb1acd5b162128fa4ad87010c6b84cfd99fa2092b60d5a52d7f006c03e534fa69e1912962cf9125ea1084962535d8c3a19049a7c8d911c24d7c417935d046d042611485ad269e0422adac5fb2b695af617f83a6ad7709141bf56b9a18e0c449025683826e5a0ab5bc21d2d6b0efc9e056b3864252f2b58c3bb07b95abe01a8f4b2bd95ab6116811ca41f00d40578f4bab5208da784cf0906223d2a868d20f06224342b55c18f28be54bab54c14502f9556eaad8f0b06223d320f2c1e51e0d4dee9bd8436ad4f00e411b41e586223d220c3c70f11f220540c1c18703ca060aa54c1eb037506fe2b894a9275206faa47cb7b15e6523c5b056a5882203b41655637ad22018cb1b56a38a8214fc2718532ad43067c372569f8faa520ab4ec36f16f12f4e5e9933b86de0d6c5574bd397a60d645715245a67649143439242acab0d545a55259acaa4962a41c22329055a6e2af9658ad3301542995697928a14fab4ac22528455a4e2c28784ad23018c12c536b8dd64daca4a568f84460f746bc870cad1b596456e568b8d8a05348654bc982ce05945e456899f3e4c3c21392b2a65f3e749978f74ad0f3e1c7d384191ef55a16030852508255a0e1ca8300ad032cc4609948f185d566611286eb02ca1f4cacc567f8afe12a428555998b5a2304408884f11ea5662b3ed2f70d0e4be2accd59903020c5438456798d0e4a82b3bd6792ced59ee974868725d53dbe84c8f6f21a559e6345868921a159de85c8687216d59d638d85f2acaf08acb2b56738446595e2409656ace3015c02a8350acdf1f4cb36c2250b5920ce0b2948c848320cc120566b898e0212b34c4c70a81525ea4b85acac8f1f44b2356678fa6594ab32c2232cad598ea0f85acacc3100428e565f83d606e2b2ec22b2cad596e1058116acb3505490d9316acaf1f6ca3f9316acab48b42138f5caca706ac2d656518b22057ab27c7ff266920d627c85408ffb02bc3fe8834ac9b131c059c71b0a8102be0598001015d592e212927cac93500c2d656478dd61a3c38688e591ea2392b22c0e50595590e46188e30d1d59061b5836915c558fe1638680880b0234202563d83f2081408b563b845a0762b1cc059082158de33f9380abaf00240584e55845a045a698c33b1a623952adfd2a3084e3e4a71dc4911c75216eacd885aab234f5cac854bd844a52f2481c5d1120534262f08d08991f00ec64745a98f9216a2ad1c5d92bad546613895bea847158ca1154bf80be52fa9b8c48b26e153063e69518a92b0884a605467844e519aa47c57329293afe247948e91ef568c47b4ea39d7e3a8ab1ac035046d58ce01b83f4aae7178c9b353998bb24e62a51c5652ae54f1617393c4a9170f0ca51546b8b1a522aa17c483285d4b0e114946a9b5f13b46d74e4f82e24b0a4a2c701128933160188cc484d709ac72755c38be2570a6dfc03d1b7d561e1dc9586ab7b13a4ade55518b0e5542a55c21d295552a610f94a8a89b1614a2654918b0e52429e5c3e327954c5e3ed9316ab5b13d4ad6534381ce4d0a9a2c59f268958a60fc8205023957d6afa89bd076225caafac3b3077e257aaf2c26d2aed235604588d4abc74d940af55a580820572a6bc04129ad54563809514a9d3160ca7455998dd60cdaab8c2952bc555ae2d5952508dd53a62549468a9c3116408d5469833a15629fbc04300f94f8e030840ea793080c0fd81daa777006c0b79598a73f4e7c9dd848509222fea9ddd39f14ae120c53953b78c56111a9cfc48f091a120452c53818bfa104298cc05d04294b0e125834ea52b4a54778cef101fa04147e94ef19de2040c7975295a34648e67c580fb20194176190830b20c53e0e0ae81da9ef308b407182149edf135426d90cc9d5b3dbc7bc8ebf0842) (ReplayFast.packedGroup 6 0xd4c0c380c5045a5ec4032979d0fae5b5424697e302c652f41e4813d055658ec0cd940cafc71f5c112848d0b5a232443397ea830f2b5cbd880650cce5f8c31b8665030e08acb6d57e3af3a5f8cbfd56d78f821efc09a96d6af5f4334188920aaeeb07642c7815c95af5ebcbd880c915ae08b4bba980181925dbabf5c2dd2ab22ee2bd7d43f15ad5dd603c82af056a5dd4a0657a98536028aa06c7c10f7e5f44c01940cad43068cb505775aec65ed43dc82af0c5a0a6c1c9868105020dfc9a38350ad1b1f641ee4ad781925ed4bd880650f725ebcbba97c52fd66004bd497bb150e5a34b2b856515862b5cb14944caf531f543d987ab2f7a5fcc430881103065c24bd596652cb2157cbee97a90f0a1b4470c8d37163960060649800afd75f14bd0980b2fd65eeac05c0652d3e058c0b28bd5055e0ad41e5839330115dd6be29774b0030eb415a5775af5e1f4406498012f7608ac306848d0b5a2324433980b056a0eb4bba580b84565e84bf95801af625ebc3e880c900ca600415a83ad300a5eae69b97aab0130d34c03c28106a16016b32868b2ee9600e04e97d0b0035ec4bd780c900ca061c15a83ad3001061e3e897e10c1a1b0c0c381452f5560062469664af5f5ec4032979d2f7e5ebcbffd7c52ffb1f6c69b57fb8fae1234a5e54978a820092340c6810bfe0a12216d49708594c463449310aff33b1420e8eceafef1ee41a697f5af260a122e7c5c90b9e1a02bf9c7d507b95f761f697dcafe34a04bf7c30b23fd5fb68e9831325011a3e30687d10d1d5fae54388ab15c90cd60b28334afd30b745ce57e78bfa105293fd27f0d0e49f2bf2c33b050d5f8ebdf81452f5d5f8616e8bb297ab2f5458688ab17993e3e7c7868b0d0e3e427c7cf8f0d123e92befc6b105fd5f761f797632fb7039c23c57d9862641a2bebc7b305460e9cbe857cfa4a21a1c92757c586d65f12b47c7d52d1d59ee256852e9eff5f3cb3d8429083a3dfab3dcf9d083e4b32986d67b0d161a2498657d5a5660c4c8f057d3a50a498c2138f66afa318b415057cf9f164ba421092beaf9b3e2c94e842725d15f2e0bc90b2af9308b40628116af8f17f4206565b83f6596abe2c3692f7f5efc57157ad8b725eb2be1d793050d2a6e16e8a9aaf830b745d0416b95a62abc0b58ac2af7f0b7455357bd843a088c54382dd14f95eee56e82dd15453e6e965930708423e6a727ce4f12055cc6ba09730962b0ebc1dd83bd16295dc60fd9770af730abc15a83c305415ede0b38d40af6b08cc15757b38f661eac2c0878aaf63032408d57af960a0b7459a57abaf562cc2bd6c5bb0d015eae16e8b00aeeb596498b855f10c237d447a9774af531b646fa57a7843a0eecb5894cf03715e961dd83af16255d8e2e39762af435e8416e97a387760ef458357a187760ef459b57938f821ecc3df87ab2f255e7eb2e8c2caf3b30b416e8bb08127024c0488214af37003c00880f2af3304dc1ca82faaf2f01742084e0182663802bcac2ed2a115e4e9f8825caf23053c54254db83f2536a161c23905855e3e0ba973f06a15e36116962903b55e2e10283aaaf1315fc2aa57758d7e1c2abb7c1fb2edd08660a282190f921b0cbba53df8d861f4c9ef574f8afe5632b88c1670dd20dbcba746c18d825dd20d5d7110dd206aabc3c55f0a2554d61198231046a54d2bc2c3bb2a7d54b63c086e2867354b419c578380fa010c2305781890210042d6952528f95dfe00e8410ae2b04c4ae356b1843a5ac2b75d7152dd55df625a86bcae4315b4b9056cf86d65b3abbdc5c50b961a02bbcc145077652a610c94a907b95dde0a38223077e15cc9e094a990c22194408881b29515dd60b286eb2c015dce1b4965ca8131f6c1b4940882e30d341a5817104b104a63e68128aeaf1f340a285712ead5dc6105811e832f031c2c6811b023a58a40cb81db00825622bb7c20b02395d863d987b905ea5d841a8576d8f6612a471885550bfa10ec9ce4c8b86ea55643618c8aa8130eeca04576b895614babb4c225091a1f5c2d6976791925d964339558aec7173434046ed831a0ed43764129844a05342b68128aec3080c1d5575f895e10ec2aa575d808a055abadc58d03c15d6611882350695500ea01870aaeab0f04baa57578432508446088bf10222064a54d4a903015d562b886c327bf4f7ca10541f8c6e5b6aa04c225028a507c2b7940103d6502270cc67b1c315d360ba974d1c615d4e1b48d40aea3432434390c69a83088c6a0574f829a1b14b00574d8d760d429e9c35527a55d1629a9744ae9709141bc96c89a8305141dd8d40ae9309141435747848a0de4145574589565d0e297852b02e61042ba0c3f107da14aab9fc23507e21aec2ea573d84de556ab9dc03f0101507e1128147283e5002b9cc271249d5cde24280db02d55cd635d8510ae6708cc1189644ae634d24298572f84e20984885470f8d5e1b82385c70f0f261c2ab96c7830dbd5cae0798214ae5316142ad53df918222fc47a88d30e121e649ef48a78a62229c2955727aa5a0cdab92d2e9253a106495f55958aba080c299446f829a2bb20b5c16b08dd0e36399838ca9bb5374aca56fb91ea234cb7d566586ea5992b7dc6c32df511be20086ef08dd5c8e4278336ae430ef4b2c571f84e2098478c571d8f9a5232b8dc3bf2d3d24263e49559077a1b0c4845719a486))) (q (ReplayFast.packedGroup 6 0x2164a9f4b059ebe03ec7f7489f90ba214c539889e95af1f4cb248c4295371f043df862d0542600c04c821494e707ac1c74a6b85ce594a501c5810f0927d66bc870a8b5301f4143451b8cba5ed2161c233055506fe4858e3082d751b4161851b02d60b0c48481bf044227dc44182e72ca65f141de85a927be158cb2196530f660b6cab38bab29d229ca0dfc2c3037e146e1e487b30f56164454d41bf82d60b0c98d89f7037e220c5d289090f66089450189f5075a16a49ef956f0abe158c53594e928d228fc56b84970d16146a501c6c30faa322cb1097210dd229bc53294e9140529ae16e8a4093eb24241128667283e0ad2161c9f502d624244fb82c305b62c0c44183bb0faa0dbcb82810314d527d617382c28d2f15cc34b42c382d624244fb94dd04be199c3ea903b26365d8c4fa8a1f148a2184432885d11ea206c9d696cf14ca1b146a08d37160a1c2c0f880650bbe0a1cb5782c2ad9f05ac4fb890926360514b678a532822220c2af87d50aca350453781672eda280ab67c3c52eae29bc44185652d9d5d8e0b5903b2ec6242498d89f711061994c02576387765032babc6652f6540ee0b5890913ee2e94bab8a1f2f4240eababd40d078240ee441836f2ead08661b2821897ab01040978158946f2f5451b502ba0560ae481d4ad395a6282abaac0db01b22e4a0dfd46d037d5c6e1468341050d5b6e34586892629559e36187c9044e0dacad08d792acd5b2e19090baad1f01bc0c154dd86fe5372535c36f0faa29aab2fc2e72c85594e16d8bb6ac870b6c5cf41bf82d606fc4414b059cc62c12aefd23f25da1c14974559594ca55be16e8a3ca38b41b418891c495bf08ac2d641bfa8da06fc0b5890915be03441b787d3014a29aa56fc0d115bd551633085d495bf05ac4848225037e1f4c052931b15bd5376146828500ae5e4a535c2e705b629ac5814bd585ce2f5256fcadf160b0b744fa8a1f10ca05146a083bb1036597a54dc6650f152886b6b802a837f05ac0df8a9b141d06fe0688a2102d627dc33980a5037e05ac4fb8a5b8cb61a720dfd4dd0f9a0894aa2957f037e01bc4618b05269a21a2510c0d102d628840b589f7263619cc1dd967314b5537616d8bb8a8a304c4bae41ab8fa606aaa06c2dd14294f6e09880d12eb94dfe09c84c2a6370da41b58a0e82130dbc0844a4f807e01f251bca37149d294652883752bbd2946507835f14a148e611487d3091e594a778c3bd0776288a777c2db12712b5e7778ad714e53bbe50186e92d1d2f8616e892697ab0b6c5c24a3785ba28da084c7d300de123c75f81f102112e9652482dd14f12cd6485937495bf291450a87d914d705146a081eb2f4d28fe5398a0394d628fa441ca03110529ce16d8a7295af1f4c112936f0dd20414b294a0385ce280a539c2e71749220e4418a7294d70b745354ad385b62a8a54dc2db154d280e16d8bae93ef27dc98d82db176927de98d8a769213242417382dd140527d6b588a1e9213283416d8aa4920715fc262851091070b74521481f8266142a3a7cf8b2f9648fa3a6c48513811a0677892388b9f42cc19392ec8b1f0dac56f446d83be13ec0ec41ad8f661ee4aca41878cae1a720b5c16b0cba061a0ccc0351f69061e34e816baf6201dc3338ad70c6e061c0d6822d018a05ac34093812ef65d8c2e794c72f7e5eec3e98199154a2b0cbe2822b2cae5e041d683bd15a6077c0ec8ae51c6213bc2c493fa83335efcbdd82bb2c8505ae0d680c5045a061c56b86372f6201dc34093812ec6173c55894c72ef65efc3d986670f725eec0cc85970fa62a945578ac30dd6037c240822b2cae05ac2d683ad118222f40ef88f51106233c384846d0e9e10bc57294510b1e15044534681a87e06b60c38ad70c6e199cbdd97bf04565b6cbe281ad150d0aee2468483158106b6455866515c90666bdd97bf1dde2a6a0c3d7b115ae188c0d680c50576061c544976f045a01e403b87c10f7e1ee41a6868101ce39e4aaa96d70332240c180418785765ec40c381ad2f8a031456b976f0e9a0a04062822d0c6e01e403b87b9281a0d44155823507920f0c485943f27025decbb197ad0a661b742be8301298e14fc0ed95212d16157c4848c1a8e9b0a04062822d00f201dc3e089f5185a27dca63976f281a39e41558c01075a5e7a15dd7b100ee0dfcbfa41ad95ae1994bd881872f8a2cd43ea8ad700ee019433387b92f4206b4b4f97bd2f56058c0f597f32cca218440897dd0192198c0c196292e120aec3a698072fed1d36bf9885d10a659642af87d5046a0bac70c82f526fe0f2c155828f07162c4cbaa8be08577051458e41ad8faa2f540b281ad16625c6c61741ad82ca1bac2cb82252ad25b2c4068811109a233c460956f28421d3459b8bb72d3e0aec0d6881e966b061cbd88b35185a0194bff48858ae253720c3cad70cca5ec4bba8ad7030e5facbce822d110a5f8430686c324b617b436e93db2ef522164428ad6af3b0314032979d0fae1234bf194bd079204f40a681e10b1e5f02bf5c187018a08b4bd88ad72eea2a2431187c1263e5dbca638e790d01061ebe28186aeeb2b5cbd8807900ee0d4c1408187045a03141bf97eb2ff60f24155940d040605b4bba9336a81b08cc11687c10f720d44a06819b299239e4bb157fb910a5f8430697658d861c2cbb288fa910b18dc3338884afd7) (q (ReplayFast.packedGroup 6 0x620e099802a990f623cc44989108763b242ce85971dca3b843428bfb0a821f84c41841d0d32321cc108e58b123622477285990b2e3b84342869d1849623ec428e33311b13fc764588bb11a622c24a588d8d123672c45c1031b396226c42844b1c65621ec418c86b10b108c770588388523b82c22c591308910de30d843699d317ac67448a5adc6229428e58818ae20efc961587f8fae16aaa19c22b286561f636686d31c3151d61e786f70f8919363269474ae5f018cb97587b8dea1c8298ed31d04b961e6193831320b55cbe3028410a04f5cbc81358778dfa14c2c3ad4b305f91ace35b86b30f8921661768858aebf1ab435587c49bc71cfcbaf4de19bc6378410a58738cda08ec160547f8fb208ac246947eb0e31bcc37885d4b0df0f840f88861102254caaa2c6512a8919263f086490de21b3439046938cd2122c349543d844e50f2c36c6f50a6a1c7ac35c22700da0b84a1ed43d021d61a61739704adcb059cb725533844254caa15d42b2e0951ee3eb947ab0cf1f743c258658f3e1a52a3dc22928f5618e23582671d7514a629480610825618637a85309a6f0da469b585f9e5e46cc2139180acbf61645a082db14615656b2f9594a1b34364131c27504c5189e3138446b0bb18043e2585b88c632ac22f585985ce0b74512540fa9ca0b4433f97c6a60b132426a9304a7ff566c015941700ae0b427b7d3ff281e3dbac2bca3305ce2de2878c26104da43c2169c23105a5615611398049af714546bd850cb0a7089c1ef55a9ab52348271dc2270fb238ec1ef5851a87a0432c17d82f216d613e95a84cd255161362e286e080bb017423b53ffa7fe4aeabdfd7bf23015dfe2e4977eb0231714bcb504fb022460c8de84db209d612e26b917ea1b343648b3405d882601749b14f29885210747945849a306109c7985847a30646ac268904eb08b0f24c21c6650f1929ce430885d109e214c5398336b083162c3c64bcf8fa212345e7583f81a20782158c0a5056160f6990916eb07708aca3f58398f661e9c34f583787020d2a08cc119019960d63f086a0b067186c6944ae795ce0b745795831836606dc821582fa1221064850582787da609ac16c3b3166d60ae6128c2f0ad62cc2b8fcb6d16ee15ac5784aef8ade2bba4c1d71f13055c668dc91930832460a348c60f0d2142feb8c90bf2456105c91b57bd85ba2d0aa5fc135297d58fe316963eaed7074cbde574d8df25daaba5c6f72e955b26380974ca8fb19b4a3e53bb8df24eeab4cc5e52c695a4638096c8aaa31814b4853eb8e8655421e3c3c727d5541ea879506a6af12449ab50e580b25a62131c26321c958de2ff963691ff23fc1a7803f2edd60a6299853ea1b3099c86c58278bfa175241bc0130036020213fc27f106e2182bc7d78f26e96036b89980cb04b005400e8080b0474a142119262b04301649c050f3a206403489f92e90bbe099cb575027a366099c87046558caa409c21190f327fd607e20b842324e160768dc841d2325606e0c29819a8560f6ac0bc5fd08e258e2c0ac0572fb9604e2ba886d916621b29ffd30509a2434a879c4cf09b6099c86050278caa409c133940f2575409e81382672131437687990dd27fd6046c08905509aa4112c08c4d909ae4622c07c2d505c62e7ac06d1a704ce437ac05c0e5022d601e0b28167178d5c7e16a82e3175d3c36b8f8f0c96972a5416e8a8a96732ce416e8b4aa85b50b4b82563f8bfe58fa78bcf9d04ce3c5ac02d42d28813c8e8b3915b084e3c8ac01c4d507e95ffe6d88483091a2d52bfdc42708364b4aa16d42d2d9d579e04795e69f3313542648f9895df1584577571f84de5c7abfbcb3b05ba2d8283ad06f20fe133c83a57f588ae1e12bf5c5e923853c662ef93149e1f5fac787827504c63c62787cf0f1eb55fae139827704ca43c2bf1c5df0bca17ac95c57dd8bfe0962787c2671e1d5f2e294855caf8b5f1426d84d124955f1691784d324494fce9f98da4af831a1479a57bfa36e136c82657bd808a13bca0d4f0daf7a3c3479957bd84ee099487257bb84ea3cca879d3ff09a6136c8bf4f0d84ee099c7864f11a1e63da41338f10a1e7099413b90f2af67464479784212365266e5a783b115e5260e5b982dd167d25de4bb82e305aa266a4bbc98305ba25daabdd57b2f5b3cac8d397ab884e45f2abdd57b084610a4793557b9e6610948c2517ba2f63ccc79484191e4d45eeabd8421084e45eabcfcf2f04ee46ca882c48316a93c568828f14af3b488c7aa842724855dd684c84251e0d441613b826522095db6bb68f691ec2108c7b2576dac9610a42139260ac97592c933576388e24e72510c23514414dfe35d937eaca700e477f5195aec6594c8c2841723295d8e8be918d0832469ab8bc5412e2e14fa85fd719084610749104bcfadc61834475436186c22f3c1ba8aaca12f42fc2679096aeaf177cb5757058fb20f82b67c7d90d25437686e904aaca71074211917aac93088c0bf5643979a0d7c56e547fa8fe236aab7d16323661c148db4e45828e3912a42c22b0fb65212ab3d21b2871553621d8478aa7f13ec2a040b7852e02dc15754dd8456088c10e8a84962353741d983bf162153765f283b11665507e0648460a0771504256853e9a8304e42884c43852a066c1e183a8979f0d845e74c01980255346164bab8bda34ea42cc3b50fda) (ReplayFast.packedGroup 6 0xfec20e84291c16317427b83fc8baf321c21c84230bae387c4588eb70aea3a82458c5d708720fec643842918e63a841fe8449098e399c61a93590861175e2118e1f0bae32f445884571d6d22c664384390846387c34285db0eaa18f42268e668baf321c21c84231c3e1a141fd859d0b2e10a463983fd098e13ac75b8c371162222c63184948af301242799352887310e42bc84231c5d15e621c8c870bae32bc22d84530846388c20e84291c16315c01f80591aea15e470d851f2baa57cc2fe8d89a6c6039c03e4d75898e132c660d5a71c3532be21c8caf084632947088ccf19822202666c41d1c1532be2118c870872175c6578ca5083a382c6668cf38852315a666ccb71c3630d444d8cc1905e35d265bc5990b36165c28f95f308763072657c44f0846388c26c84cb19d6386c20e84291c16315cade85c52ba9324e02094ac8baf10e42eb4c63820636222ebc4231c3d10e61fd8c870b32165c21c845908aa112c2eb8cbd1d6e399c667887d0fe222d42148c7307fa131c2bb8c3503663a842798d048baf0fec2eb84c707fa321c61c84d90852225a61cc42918ed175e1fd8c870bae0ff463184291871318e1fe8c93199e10a46314c9387fa21f445a842918ee0ff42cc85970aee06cc44bd5b1187d175e2cc859709fe13942eb8895186a32dc7538e6119fe333c0d9887d112722d42bb45d78b32165c43d88b30bae33046578c8d0aee023c0da8c93054a327a2ebc8b310f616642cb8ccf1cd662446794439990e16642cb8ec30bae224c6668897199e39d42248ed1087213fc2728d171d5e06ccc4a8c3488730fec21c48978bae3b0c1fd8c8710fa1fc461a8eaf09ca10e2449c0471d86321c1fd935309fe0c9c68b488d808e4d4a2ebc3fb098e10e61fe84291901023e2ce8599011e188421c4579986a226c4178d751be632921fdcc870b72224c2f783fb1db610742148e5719023b0caea8eaf0bde3b6c1fb85791da2115c2248ccd1cea333c440882f0fce365a2bcc5990b2e132c61a8895116615dc19381a9010a345a1fdc5790bae0fdc1fd888d08923b342ba8eab064e56e4688488d9cde186c218887d26c21fc446c88971bfe22347558e391d9a1d549b34e399dca3b82446c5990b361a9c2ba8c35094e3b3426981232c0a34422bcc5d70b32166c20e84290d0a15e49c586a707f615d41fb93fb18c639ac71c805908ae32bc01a8327111a33cc3f88d13094e097c03e812301ea05640d4920ea7f710c431e887d0fe21b2461a538b8b724fec9c58c631cce575471c463d8c3610c441d863ca7f739849c5c43126c223649cc4d9d8862367461b457988521074226938b0af139de2728e428af316e42de85d707ee0fec2248e7727f610ec2bc53fb881a58e4639851f18d939de62e8e471cee390a2bcc57918e631b428f84bc8af3574ca2885791d424fec1938d048af31d5402c86850b32165c28f8cb7006a223445a8579064e06a40428cfea8a33a9c28f8eb6a71711343428429083a17042df85d70b7216642cd86a707f615d42248cc118ee392c01a80592c72223421f87f1271600aa685c575064e3adc27f8d0aa84b16742cd859717e230843399596a717048c2534ee1864e3b82772c327064634440ea8dfe9dc3506c6884d758fce35d276bc4511c2121fe364887e9cb31874a254df386460c9c1898df319d636ac729c1d128a1224e4498c86999f16742cc8cce9c6713bc9fd4c378b32165c72c4c358b32166c353849e912717042df85d70b7216642ca859b11261094211841718fa30dc75e8e512c725a1402c95d30a3e3aac26786a7093e1fc44378c3501ce0fd49bc802d006e34446638eb31c6530d603e802d07e9224e714841d0852382c62b80591126394c03e48939c521074705842918ae387c2dc95d30a3e386c353963900b25a142ce859701ea039c61a8d750d163b5c449888b09293b5e2cc859b094e127c0918127098e557c6754c35986a17042df8595045a0854a628e5380820c9c67545758b32166c35384cb0aea394c24f45758b32165c3aa84cb0ae93b2604b802a9a3b010435385990b3600d468e8825105a22443ff849f094e131c0048123271602c268ec0411a3a5a62759c093022a293a6a1c5990b36133c3538d43115939de1938cef09d2572272cc7550ae938ce015811526c9350ea12849e8123024404b9362886316742cc861b0861347612f8080999f02342194c87990e62147194c87b10e321c68e8043311a3b946a18ccf1d9239dc2dc85d71dc2107434280391cb20164ae9851f1d663b5c3f8888c9cef6234772859d0b324d4c22684c709ca39dc759861b08624d64c474ed7b11e133422b8ed69a87321c68e8043311a3b942ce85990b3600ccc4593531dc216e42eb841d0d0a396476480592ba6147c7598127111a1fc4c4784a7099a16d476b95a3089223646a18e76911b16742cb882b111a08dc24a825f01ea01fac45cc871a3a624c446988ab12f06ccc4798959ca615dac45cc871a3a010cc468ee50b3a165cc455893898e16642cb87f1116a623c75984eb1dae62460d98576b11f16642cd8127094162362ce85990b2e17bc22c9353199e115422584c71dae39dc0d9808d0aee62262198d9da6c222ba643cee1190e62147198049311a4d4a643cc871cee6214719859d0b3217bc772861b08624d8446c98331b39))))) (q (q (q (ReplayFast.packedGroup 6 0x3aac09584a7112a21ec218808f199e3b6c6af82a7198d153e039859d0b32166c2a78d110f7219fc45386a50d621abc458852f08e2080c7338ea11b7604ac253889510f6023c2198ccf1ab6021cbeb8cbc914f1ee433b84c700e6229c66085f126a60054c134d11898e01cc2ca936308fa32dc2038cc11a170fbc2f89353002a026a2a7c54f267d32debaf86af0d560834297454f99fe01cc65b86af0f725d0433b867b0a9e175267fc07319d717c4660ce1f08463af265bc7b9116214bc2388bd48a9f1ecc2a7820308765f2c23c454f802a19cc3e087b9098e165c298852f08e24d4c4f48491124632dc73c854f0192117a65bc5d3098e01cc0fc944d0dc517262e285c9080e3212646c1a1005512d637e84418a4212d42ea84410aa9321e723841f18e512d625a86f92e85321670c847708fa111410598770ba931f670f842518e52f56101820b1c2a1572510c20508e61572458c52d0a56082c3dc847c887308b49dc43fb86ca4daa0d6d49b07b9027ea6783dc80e701cc21c8ebc813710f42ea40738b3a16642cd85970136027c60e8bf500e6147c23b97db0ce629b42488c2480e701cc21c83fb190e131c75584cf09a622c2061c47708f21ee41058532813f06b404d83fb0b36165c061809f07e228845ea8c2313e232325eac1ad01362f542c2889697ab027c03984c72b4d28862cd859726c611dc102851f289a308a04fc0c3035a026c1fd859714421cfc1f6809f26c630e410289f10e76157204fc09b0f66157474981ad0186288439f84090b0201cc21c83fb190e165c5ea84910b0a29d44f8809e97ab026c0d68673018616042cb8585185d28862c0859b0b2e161461140c380e61b24643409f834206940fc83ed098e00ac06193b900ca0ff404f8e28912f11dc23c87b329d516062aa85570f6653d20d6c59d0b2e321c03981ad112d12be0d39478835b01cc21c83fb190e16142638bd480e7026c2ce859b0b2e06b403984af17e22fac5ff84a90b0252ba257c59b0b2e12bc03981ad01360fec2cb8b6d0a6a28825b6c9d113aa305c61c873b1c3212d42c2855494430fec04d8073035a165c2a096d114424d8c23b820507da155c61c858113e1288603996d10a82026c3d9978880e7026c21c859d0b32166c2cb8c1d17ea303423d853515aa309c0398a2116da4d8c0b58d90835b321c2cc859718fa06b460685350d86309a510c5970b3216745fa80e714da01bc64241ad98fa321c2ce8597035a2fac29a86c317f906b61fd809b18fa165c0d6936308ee08141f6851f1872155c3b0c57f13a106b604d8c7d0f6606b42549788835b19cc3d987b907f6026c63e879d0f2e165c4e889d51826386424884b514c606b42aa8e930aba1af407384090abe2c840fc81a5034e0bac5108bd92b0e030c1dc8853277224041fe87610c6e1182646c4b51c3131f62cd8597095f301c2cd8597013616745f88599183a0fec257936301ce29a42488c1f0afe53e4b1144af8b36165c4ed859d17e2166460e89dd0f6638642579788987311dc9b1851f080e0814290855c8e7f06b423b45218e7e1d0c2ea409b8b3a166c2cb8c3908762fc461c843b013610e41fd8c871d9a2f5421c84c7095214847554bd58b3a165c5ea8bea9873026c21c8ecd1872175c2a084c70a423aac28f84e518c7394420b8e288a4310e46438575186a3b6c3f8844b08a621bc7148cc70bce58ca039c0730a413176073847c9873026c2eb843907f6321c2cc85970a6a30345eacecd09aa1364458ce292b6234422ebc5990b36165c60e409b8b32166c2cb809b183a16742cd859708762fc2290c37718f9026e04d8449087238a204fc4db099e33fc5ea8c6c8137148445885d7191a026c04f8447040a080c1f783fb190e317423e8523080e318c27d8c3898c7165c2cc89e1040e16546068c6309b6133c0e28cfe991b22c41f783fb190e16742cc85950b2e07ec0fe81ff13c22fd42908c5d08fa148c2038c8d181a136c2678cff039a318a646c5971162166421284390a6a2b546138c8586de31f63d081e903e61e5c9b64c638b264ef42a04c5d8f7211c429945218872147c20b8e50813722c42ce85990b2e2fd4631851f013608443e0847c813722c463184e30a42147c1f78c870b3216542cb82150136278460684db0b2a105c2128cef18ba04cca6f4c6398c622c421c8c8718fa133c7554c7d89f616642cb8c0c98c7321c2f3845118c6133c61a87f110de4de41fa80371919318e643832719fd30e621c8c871d5634442678c350fe2321246ec42518f922c6643859d0b2e161421d857f17d6225e3648bfe9117005401381588fdf00443f745d78882175a43cc7df0d3d175e2ce85990b2e10f45fa443991ba225c45884390846175c6528ed708461a142ce8597086221e4214888b18ae125402c803f2735175e46e88971162175c6438439084610a462b8059064e33ac27d8d1d1981237644b85d7190e0fec27b83fd26a601242148327187d225e2eb8c630872321c44b88dd09ca342c75348dd98c6225c1fd83fd1871225e21483fb190e237426384d907fa225a46ecc8708721a143aa8c37116a23743214caf808652b2631c8b10bae321c21c84230d0a176c71185750eaa386c31e8e11085232dc62b48b19162175c643843908460fec20e84291c16392c62e85751cee0ff2458c5d70846) (ReplayFast.packedGroup 6 0x1eac03985990b2e278c4f08c270e2e1f846128cff092229b40738cbd01364d8a1adc75f29325fca10cc35b00e61abc2e985d10b7a030c3d787ab0f5216642cd8597183a11142979375040607ec105816f17962b549b1843f269211d425786d10d9e51ac6148c2704322caa257c5990b2a165c6068ea118e60ff4a6f8e1f09a2341223ac5990b2e01940378c7d14da1134b2d444586b6030c0398717088a13f42a044458b32165c03987a103d207cc3cb88dd00ca309c35f88b115a90d6e03986af01861eac3d3843b08ee28849b140c380e61e740f4859708ea2f7c1ad855f088a16f435686af0d56149c06185811d2612bc5ea8a210a5e4d8c27c8b6d0ce62c845ec8c130772229c34586852939149e039844508ea1e842cc87970b2e10ec3a18c0c888b0d6c5ef847500e6165c3258527088a13e44e8854f1c3210ec61c454f8b2e11d4039835b088a13e432585ed02c2304c21d80730bda17c42af86bf0f3a07bc0f485970b0e16142308b21182e02941e0854e888b33fc5ef864b0a4e0d6c23a85950b2e1d8422245c986be520a293c3f107de0fb439f44459c32172464285210baa11149b182110a4e1f12325c35b08ea160603985990b2e303428184f919810d6e5ef847500e61e842cc87970b2e16044f18c0d13c2192c1ad84070e86308467f809a984301cc5ef85970b3216043cb87a108ea303435f81e903e613f429a8ad5184e237403288b186de4da23a1c6d10d9e30a46138c8b15a90d6e2cc84750b2e16046068bdf00e61afc3d081e903e61e5c4a28bcb0e861b3c3578c2711622b541ad84fd128e4da23a1cbdf0b02166423a8597181a1d0c32589e113c601cc70c847d041610f42ea86fd2aea61da3a1c0730be2318a325c5970b3216044f089e317be01cc3a1864b018611dc3578e188c9716042cc84750b2e303403986bf0f4207a40f987970c961b3c6138ad506de58049b4814500ca01bc5958c4714d9192e2c087430b2e16644f089e31c32192a3a1c0730be230c2325c5970b0216645ef840713c2278c039936301ce29b42488c251866175432581608b032f7c23a80730b2e10ec2c0889707e21abc25484070a3e274461094f70e8614846668c318bda1172610c0730cee33346604bdf97be11d42cb859b180e16642cb859b183a10ec2cc85970b363074039858109ce13c46604bdf8b36165c23a8c070b3215fc60e4b118d5a1abca34454fa8be4f3a23ac54f0e06131c03986df0b32165c2cd8475183a01cc2c285990b2e166c60e873b098e10ec9f486af0b011a5e1e5843b095d153e23a859b0b2e2b4423a8c210b32165c2cd8c1d00e6153c594814d1622308c9a295f918621a5a588c59b0b2e11d40398c210a9e2ca42cc8c1d16220edc5ef8bc78e8e5242588c74b0b36165c23a8073184205342a78b290b3230742638b110dc61ab4a484b1180e6166c2cb85f10bda509460f8b111c5e345c70195f903aa3abc2648ed096231a243428d908d2f166c2cb89db13ba166460e85950e7661f4a3a87c5178e1c4c1ac8ce08a9f051c0d4859b0b2e276c4ee8599183a131c3ce859503de07a43cb854f18461cecc3e808506d230c467087130f89153e35f83c10d2d11d62a7821101ce11d458880730b3216542cb89e313c229b461386f509223094339975f0f8a1a642f686250baa101c631844b08ed2c462cc859708ea153c0738a6d098e01cc2488c250ce62c44619c5ed0d312c46108859500e616642cb80e714da124461286732ebe1c0ca1b86da928f109420f8e0a91bb33cc46e8e288e0f0f846bc87068a4f1ec42938a2088eb11d42a78205289a08442ca80732ebe131c4a386db0a8233aa4a3c475087611dc20383ed0a9e0814a2682110b2a01ccbaf80ef01ce082c263879d03de07a43cb85970dea1ca43e28743199a251c297854d08be293c63e4947898e101c1f68ccd08761afc28f85810b0e251c2ea85ed08c2293c58883cb2ed911d62a7820b098e01cc3dc867b0cee11d429983f10d5e3334631454f98664cfc2a78c332a9a147c0398c6d08e216042c28f7698db30cc3d9854f098e553428f84710aba06840d284af0b023a4c339867708120fb465e80730d7e1e740f781e90f2e165c2c289470056342cadb8ccd0092229c636842915ba5c2461f494793e2251c4b58c811371342e1f6802b00e61c6c2cb8ca5019e11842f698270d6231b49c4964299e7108c6794cc786ca4da234bc5730d2d32062b983b90d2f53bc34b4c33986632049b18cc708f133362f89353002a1752663c6730cee01cc2cc859713c23094c1384910be217b4a0f8a6c990330cc65e854f098e01cc6858c810a3e318a65ec67b080e11f2631cc6308463332640c4c70a9e30cc2a080730b32165c38d8ad5190211f42038d0b06d232966f384231ba1320633d84711a1638c485f8c7786b22f2a619c54f00e616642ca85970d6231dcb34871b27122b545e583591866379cbaf841d08e2375a63bc54f26c619cc2cc859718da3092453c0730d5e1ac435288a698db01cc35786b10d4a229c34284230d1610a46408c6d1b5632f46524c6d8d5e16f426395b726a61154636804918ee133461f4ca58b32166c7088e1b194a04ac2539359199d32f62cc859b197a11647088e1b1a9a04ac2539359011d320671795b7190132f61538d96914f16642cd8e6f1b8a)) (q (ReplayFast.packedGroup 6 0x1c0cc3182372a32361a092c3d1079a57a46238d03024a0a8c65d83ad18723b1c31b83f308d611943c18c6303522e1c11f823d16fd2e1e1e883cd2bd23994046803707c61faa5bfc55f079a0f3c1e88b7f170e1ccc5c1822b2a25318e1e683ca988f399461c8ec70f6e081c672855b1d6a56b474f854509924fca61cc3cd079e0c9c1898d032a2e36e2349c8651112122c33480db2912036c245886510c62014471810d0d26029431b84628fdf14143f74c3382325d7a618d4cb28e5309e2d094b6984312a4ba74bfd85ce122cc024bf182ea1c049c48351048a0e02258c1a10962155a5efd36502b9079e1f18c8f0d524f92088c0413105042e08581e702212f5e3e8886110c623d4471870db0ca1c3244ec2e328fd1386a1084e1113a22fa5eac7cf031e15ac71b4bcb87020d3a42ac3b12886063442a4b858f320e3a5b6cf372382109c8c44ac18b72171437148eb85be19ac3eb947b092623aa55ec54d0979295ebe2907494434dfc71849e38306088ca6c49d1a4ce498420e925e856708cc159462788be189c2334947ae8214bc10a81332b11241ec3c91e906224272480c5eb0bbe48aa46ec5e30bba179c98a48b18d124e5a169c23305a5229e9ba880290db1bdc1a64761a98a0762384c66f0d351c1e6308da91ae61d8438387091c5a0f343e087af079e0f44713869b0d0e2e2c1768b848fe703ec05647619ae61d8465187f307a20f34af48e0f0e1238b430d87a10d0e389a3f9cd7304c211aa3d0c5e518aa5a623ced6990eeb00d4b27882c8ec30a8c6f68df08e87008400881568e1337b46b98df11c4e0aa465180350fce20b43ff86651946582c1e68d6107951c1e23582b91a95192e86492b109a24bf22ebc223044e282a2d7d8311f5206d47e3457b823a4e7a28cc08b0fc90d661ac8a3687cb3a2c06685191c4a15ec7268d9318f23314414939107ca113473693990c9515ee066841d1d15146628c870718f11466066841919b10f962eb8cc30af638941f28e6d08963b4cb4c882927222af46ae861d0bca190474586891b1d0f9628c8c790af638941f285e91db256dc75c43e59986023428c8c79006a08dc00383e5064e3b621f2c82d1b2639341f280070b5e1fcc02881188af7330c01a85eb046e20b443883f5098e15ec76c96191d521344003457b89b6133c75c8d0d0af63aa228cccc31b1e14647268421019914661378519006a16842d194191a7e1c247368abd1aba1cfe15c82408e1302341f380fb0a3200d405687fb0fca16bc00345198b42168c026804f0a311c1e21380cc8c97116476945af824e04942d745d7819a09c46c745af9b82126c75445958f9e0dac9e088612df6217a2c0c7cd2bd5153e36a8d8a8a4f1a9c25244b5896a41ac2679060896b136c26892008483022c25a85b10b5e090414844b5846e12bc41285b326be0a42257ccfd046d11d654a814515e51116aa880f12e5d11062b8821f2a250f7ea3d921b30d107ce36b86cf0ba907be1e8867d0f89069633786a081870694646409b807e3b22039c1ef0b36165c2ce809b17e201cc35f87a103d207cc3cb972f07be3304061853515822ff446e806526d20d4c1b29691177d030e1ef8cc100e6030c38b85408187026c0f783df0b2e167446e96390b8a60842cd8bf11982148c28f80c30b322fd4039859508821b6c39d85850f8a081c0ad444183de026c1ef85970b3a3304b97859b17e201cc38d9691194a2b041ac8bbe87bf030c1ef935307fa011c08d809b03de030c1ef9353001e10442e2938100e64e7c23a962287bf165c04d859d0186270c4e0859b17e216645fa807309fa140c25483f90882541c37e82032a7507be061859d0b2e026c4e189c10b362fc42cc8bf500e607bc6608c8707fa570c28184b52ac107be2cb809b0b3a166c5f880730d7e1e840f481f30f2e2b040f78bfd0a8213f44a28947198e2efa0f7c597013616740f78b1b0186166c5f880730a6a2fac63181472b6e4d4c0248cef083e30fa0f7c09b0b3a16642cb8bf50b0e026c2ce85990b2e2fd40ce89c10b362fc403983df03de13f41fc950683df01cc04d859d0b32165c5fa859b17e227044e180c307be12bc58893eb0baa1bf40ce879d03de07a43cb935300924d2c9cf866f08ea1ca45eb84450d3112be0ce844d008e155c254935287bf0344039809b0b3a16642cb8bf50186166c5f8846707be2f5c3a394e91622199437143df8b36165c2ce809b17e22704039859917ea2c4406189c327d6175437e8637033a1e740f781e90f2e1114257958f14ae0f7c3328bfe87bf01cc35f879d03d21e5c1d9875d193e241c081886707bd12be588819d0f02072c36e86e328d614d4a8344458c6e1afc0f093c9075a1e045608bff0eba2404483885310ce0e3c1ee82eb06a60d7c1a68bbe843321b42bb40c380e617c42dc809b18c658e446e409b888a33fc061809b043201cca7e87750afe1b8a23ac7e10fbe1b6a222c09b018601cc38b94fd0eea3dda04dc5970b32026c222836f15a9111604d80c30b32165c23a84af18521f7c2228c24895f026c29388fb10ce07a4ad044758136149c061859903d2165c2578475184912be3ef84af1851149e03986bf0f421e5c38444afadda23ea23ac09b0e06030c03986830c1a1f8c3b98eda888b01cc35f87a103d21e5c34286890e0d026e06185d70432) (q (ReplayFast.packedGroup 6 0x36c467e80e700b2356c9f38d9301025cec41b8043023a07fc452871b0e3a1c541068535082617f49b187c50b8a10ec26285130b16113c41e82af07320ad2106cd5b114a1c6c02c808100864f9caa885390a3e195467e8d5b00b25cec29c84070e2a1c741a980e7023a07fca1f89830102609441b95511b262b9c1bd8c7911fe19dc1068b3d915637b2106c043167a0bd4332820c967b0fb4aa29675304d23fe3e294b31bfd229667e943f29ba260c6ad95511982229428f85351bf522965a5955100b201941ff8413167a18040b388ff1672352c3779655091a22926fdd55100b202040218cc119fa039cb9d811d03fe50fc4c198251ab64f9c6c983ed0a723a1c20396911c0637ec64087209c071c5c3ee8dfb0cab5c4c32a980e9bf701945a58b391bf605941af96d499fb01646ad95511b26019467e95f308224e042e2973b1c061c7447f8983172a60347058b4a9c0720dc0328983172a60345a58e0311fe382eb7a8b389c072d2c1a996d902ca2ce4a3a8dff86f631e4180839d072e0aaa6adcd5b1b631f843508d5d8ce660826adc0591aba0204021822d022a03d4aa883ed1ab636c4329843d283d36c6040898300ca36c410682b5078a409c5a58ae71bda1f3469b4db181020104c12898301ea36c43318665091a61c48138dfb95ce37b4455835311fe59526adc059010201043819551172a36c46ad4d5daaa201641f680c92ede047407380e12efe57cc20885b90b86357402183fd1a3600aa6aed76f19d6047407080e71bf6507c6ae84669bf704740738b9501c25dbc675811101ea36c687990b3054a0c8493c4b95930612042468b9505aa36c24bac98105ba25d26f9c37b10160d426f8c5712d6a0efcb23885e9bdb2d1416e8b7a9bcf188c31287c496bb2d94a118b5c9baf245416d89748127024cb954dd18e025e3a1cdc6c9073528061718a009b8f17b46e2c6af0dc53706865831320c536ee33186530ba936e61708a788b034f5c2ea862926b50e6e2b68580868b0d141cd4dabae12053c5434d3f9a7e2a526d4cb23182622ac60d4d978f4e1af26c8c60504620fb433085d51cd21af26c7d4c5045a085408e80b5268d361e13894049af3152c2c94d75889e14526b9c6230c5250ea6afc59308bd229e23d88a697cf518415a8299079634446c54b139abe2c4c1df8be69abf0ec4c164d5d8a96111a6add2eb25d24034a8c87e69ab316ecafd4d4d943e0b6c5814d4b8dde059c9d0946e955f0d545574d3f85c22832500ca0105ce2a5268ec16f19d5346e37a967a9a2f1ee43d587269a231b3436985d49a1b343434596789a1b4a7c34492b89a170dc45bc4a77b0ae0b8c1708a769a0b29941708b609a074c8493f4cff82ca08943778dc703092cf65b482dd16792abe1b48aae99fb180437a841499e70ae430e8ee3000a0a421acc359121133be9c8864299d71bd42974ce585aa0b8451e4ce18a0e359a66cc1032bd9331e138826121f92e1e2e58b86998b0b8c16a82e11489330e3ef86a09207240c28a4cc184e243c265dc67502d5025615a8095055932963d487b90d41328e0b393a12dc9327e33997e6991f03941684c8d81b650bca92947a990f087c2b285aa990b362c640d87d0da64ef263ec1f330d931e6380970e98e3455c188905498db152c9bf4c47ac1a397261ccf6d01f645e25c3c29911f92dfe1db82ed2a3a55f4a8448a7914e506251ac4ed0d5e152c26148d586260c8c1939058907720ec188832123b520ee845830b20d51cfe12282d08c8b20ec21b41bd831a0ee40de43e38ad65aaa0dfc1bf27110c362dd85cb0dc50836008803f28b9079e17182e7146904969e386dc809b0134760830d1bf6049465d82a31ab211ac7408d870bca098415c868926b904966c3804d1d8200d4106846b079a0f441309699104a20b49af87ff0e7e3564af495cb1cc9013609287070bde0c346fd846b079a07fc1038b7f0f020f2c6c382a904c232ec01a81e7009a31c4a6b83fd0a06076a106c30d1bf60f340d483cb041a1994760420d861a37ec1e681a907961d2c23583e30bca083465d82a31ab2361c15c8261269d08362f288d5079a0c346fd81a907960f8c75a874b041a08440ff8207079e06cc3228d0311c2545c4178db92d320c1c68d8de091ab0c346fd83cd03520f2c3c18b7e8e7f0ae446a43e3879a0f4430e861b1ab257a4732430d8e7e0f8c681830d196236e239fc3e31a060c9476343e3879a0f3ca8b830b1b71079e23582a51ab21cfc6c34125824a3b040f383e3055232ea1f1c1251d82079c1528d5916fe1e0401e846b079a0f2c0d48d872b5233a20f3c3e303ce36e25bfcc391d8d232e26a963287c70f341e78cb11d8e0c9ca8b8d02824b0f341e78c391d8e04946928db8847b152cad64125847a02941f981d7024a356401e85e3041a0f3410881ff040e0c2c1838dfb1bc207441e58d1b0e96396411b423d824a356430e85e307c611ac65d80370116232c0d48d21047a1fea465c1251ab232ec1858dfb011600dc30e85e307c611ac5bf823da6be397446a82f105de232c11e87e496ff0f3446c8db3047f1d2c1e54125824a079e1858dfa824b0f441e695e918723b1c31b83f305460494631878308c9049661c8ec707a20f34af48e65054632ec6238d030c36178c09281e71d3e00dc0ff820703b613b43c18ebb0dbe) (ReplayFast.packedGroup 6 0xfac05787830642498a4b6c5d1005216fc00b85072ca21b8a057ce0b003e005c057807c92cb17ac63d40af81ea2d747058029003e0fac00b83ef07e2020412f8e1b25364a942a28e1f12ca14340ab81a9018a3ffc90780af0b621fec9b08c3c92cb273c4b68b1312ca276270fc3f107d64a940148017098e13340ae90949c37382c00b801f0102097c1f683f10bd600f411b882d10e20fd426492c9082e4b7a5aec3eb07da2d7270ac3230642432a708d3770aa90b661f5801723c2358c84a416982d2124c16c4241806a090262ac0310bca315411b4e0f86020a54a734e0b87da0fac9974e038a221e0c2864d918bd608da6c3d0f92566432c26892fe9af31c846aec7b10f0d356e66090d896730fb41f78b389a1703241554907920e3b3c20c8ec48ddb206437648d591aa20ea651c7b90599321600f83eb002e0fb403e8eac97cf14d45f3495d92ba38c44b34c81a2a20c4c8de496d87de0fc4a57496592ca15cc2b889d492cb25942b6896c97cf1bd4ba0463f8fc218fa23fc67f07da0fbc078847e972b007c00b807c96cf4c0426890cc96bb4b2c9568419260d2cf60688464967319cc23b4b13833a543a577c2e72d9d2b8e11583b3284526861f683f102ca059c4d0478f81e21e3a4e6c63708b926864d08e3113991116405890b026e056a14fc8032a19037e14f8d5d0d42037c14f8b3d088a3574a30805901065ceca53844527ba1f7c1e54a35a48e0c5c94048cf8cba18fa3bcd4e52a1a57ca14fc0df00b20a7c59c43a18e76153c261429f8106539440180df07424ed45f883a1053e1c6c9da80590102010c02083459dba3b142118906853f0e849da972f00b20fb46c980df04621114a7296371006062c0c2973b0102010c02081750c0a0a7c1e8852f023a4d8c116838117ce32141a28d751af25bf4a4743a181be5394b1b8803030a05d49c483a10a5e518c48543a1ac6e1114b9794e5100605d406f83d10ef239e49b1822d042e4e2402c83ed1b26062c0c2973b0102010c02088370c0a0a7c28f83a128c6202c73d83cb162a1f8c15a85350c6e113ca23948f119e1a2c844831b2439233e93d8b5d15de5c7a1d0d38904620e842a088cf05ea0e749fe8b950f89233e405858b0a251de602c973b2c511606a86938105a10a7e06f83d11b260fb459e8231088a5cbca7286052c6e200c0c5818502ea0a7c2978581190a2fc41c093630d762d9c9fe45818b022cf4a72880302ea061414f852f2e5e020c02c973b0102010c41b80df031658dc3028445023a08b49b1944708ce28d42c985f32e9a4ff22c0cb3d2e5e58dc22283730b020b8c1f680df167a08c4222860529ca200c0ba8185053e14bc1a2808300b25cec0408043008220dc6c9806507fe14543bc88cf1b0e2b2c6098c190fa62b8a467cd9301be2cf4401818501060164b9d883701020104021829f05c616043bc83ed0462111430294e502ea14bc1a28725276a3b723bcd72f031650fc1f68231088a1814a72880302ea14bc1a285152c6e0f44b1493630eda1e9c3f18725276a0a941d38b1330451db63e28553119d160617183ed01be2cf411884450c0a53944018175030a0a7c297834500b2020402180412c6e0f446c98d8b0b0214541368d871832184492793b51d8916063bc876d0f890dce2279362868b1abc2f68580853f0b8c59e844501060164b9d811d07da364c06f8b3d088a5cbc302963710060614a7281750106016404080410086147c1b98535053e20dc11883d1045a0d149c483a1101609b452b8d0b18250e863ee8c8130f50d1606f8b3d2e5e062cb1b844501064d8c31983ed1b261814401818529ca05d402c973b01020104021851f06e614d414f822d04620f441a993b50e360d149de8d912ce90d161e582b5089e328a14fc18b07a20a7c6ad8215068a0e84776886c9ab708b49b18d5b10da0d4c38d871d0f8a1ca439e859319475a0465182711edd356e118833b05ea0e742ea87c50fba1c5c2f9844f2d0209b4685ca571947306c4558b2286e72cf4a72851f2e5e016404080430082200c0c280df031658dc302823107a2364c1f6854106e60a7c5f882f5073a17543e287e3172b1b6428987790be50dce59e94e51006037c1b98bf095c7089467e4373967a200c19d80590102010441b837315c6342c1388b9486e72cf4401833b00b20204020883706e618445cad07b064e202c92d4b6784da009259ec0df00b22ce6a86938105a2039404140df81be020a467c6b309851fdeaf48464841b0dacb2e4189878640a206fc0df041a55440328e0303121fdcaf983812d22233c32e8b4b1ab6559459c48cf8cba2e523fbc1890cba037c1068e031ab62d2c0c4943f15ce0dd43328b3c8313037c1068e0300b20204021973b056a0eb434e8b4b1ab60dd4b4d8466830b180438095d281bf016441b955d2e760834aa8806507fe382c7018b672be610441c085c52d222d345ba8a9316aa2d243ea82230b3a037c33686eb02ca0614a41880d075a1fdc467960903121cacb5e4b6793062dd45498375044650fc52d8ca315e22ddc5b383bf07025a7cb4881651691382e59f8e03841a55441c08cc09bff068cbd44dfb8fae18342164deda53a4bb426d90b29b63087c2b2940a9ab75ef45bc4cfd8c2210b25aecb5d16bd23fe30086f52ba5229631883990541195602c9562841b)))) (q (q (ReplayFast.packedGroup 6 0x2364af68db309262bba49ec23504660f14a03493785da262c11a823118f226441dd821d13321f644a483dd10c2204459c893687df0cdc4ce893d12b2250c432885d1036214c4aa8993034e26341e59587129a04f418a83ee92ab063c2b58c7b126d25361df821d031a06e405282c2927b24f44a4c369126d24f649e8865118a26643ec8949122e55fc4ca4949933a24fc4c683b3287e263c4ca9673126d24f64a1899c927703441614337933224ec4ca899d077a17042e986e30dba1afc11a8027046224f44ac893f131a1ccc4a1886110be2044425884f11a64f3c2af85631326034449b8369066e262c63c834b0dee26441bc8df3167204f49e44337926e0da40b282ed1c825e5419b813d13221b9c9e485352a75250eaac8936927f08d411983c313b124f64ce9881122e24f44c681a7132612349fa493d819206a41c183cb058524ee4cc893d12b224e41e28781131a063449d87d9126e24fc4a0c0a52f6924fe10e81450372206442f9556927b0f2449c493b846a08cc1d69407075e263249cc2331263199415649298466342a492c22100da05f241dcb85066d1d960a2893687df08d441d41a7834e0fba3b1c7650f221d8a488c015003a01f2443c51f29c920ce29a98608e8f1c4438b87c48ba3135c26892488b9b1ee43d5871e8b8f1bcc30340cb83fa081406581da80ff010c03f45bfa65645e22d7c5690ae615bc614442d8b5e45ca1f8cff324f606cc84243ef846a08cc3a383aa87db3314b2f43eb877a0eec59243d796be2bb44558b6486bb05d438096a32a290d6e68282e705c628aa13dca011a7d09e613c8f610842499a13cc41b08323da2057c0170d9e1b5cac8402980de50f200fc5330a71005e1ae827b002e120c248893f1c46244200bc27b015e00a4589835b2b4a0f5c494814f015e0d7413c801f07d6005c1f8807d126208b4a2c80c5127258a416e963b03b6458466d90dc86b72c4c13d835d04f20d6c2e8801f0b7e17342e3801707da0fbc5f38949128601f43eb97db127e08acb2e8977077624e4a2c893087af250413dc3d704f627542168017005202bc1eb827b02ba24ea216c35d15ae321213dc35d04f6124456b892484f70d6c5f389dd06ba09e400f801707da0fbc13d8b13010201f4bed89c30802221c216923087af0d7413c835b003e005c3eb848d044a16b4460881104f62c4c1eb81832ad220cc040807d17ce04f40a2816302ce0d6c2e880291346259c37b822d018a60240c4830084f70fac1f6827a92770534494c27906b60fac1f890b120e61c6c4e6442d86f226a21ebc35d0fae09e4a4694bd029a26821aec35d085a09e4a3689ad07ae24a4a4a8811118256044f543d7a8da0fb41f797db06ba0d6c111842d135a05941f889eb0fb60f5c4b889c700ca1bd4bb8853288db08b4236435d92920fb41ae894d268624fc216893b0ba200a417f82790902595c9e983bd075e24c44aa83c712790d761f583ed172a25348bd891106ba3bba589c3eb07da3ab2216c35b085a0fb41bc8017003e02041f58eac93bf1f6cc1d43d784f20fb41f783d72db124d6910922b08423d42467cf5308323d6a23fc41b084e48da216c27907d60fb485f43d98cba0ab21ebd7db12e109e613c8b1284f70194756427984f20da413d83d705ce25321ebc369122109ee13d835d919e0d6a13dc369127209e41b482db122109e6707847f07b20f5c1b485d10b7e17342e383ed07e224d449f894904f609e41ae8481085a24ec2008e24938f271c4d689eb1862277a707c3d907ae0da42e885bf0b9a171c1f683f11c1e0d5449c893b05ba38c44a68943268624fc4bb89489c4b38c44a14e0f86d20d4c1ad85d100520d5449d82451c1e0d2a467c7e1119d2cf63f0872095af0fb41f78483091a5f6c4e149fdaace56024fdc6f7069d27ce3e6942087f71f4430683fa93df05941b294f329291bb610f856f28021bb445f49e5a002405c267901c86b70d6c2a080ae939b42ec267909086c718441b1923893970894b31435b86b60fac1f7858b0cca11724d8c16b08ed25c6240848d138d2576115836b15ad1e6611680c530150d6e1ad89fd015e255429f836f07da0fc471889b113e61e64acc494fa05e0c4c81e4799939612344fd4583877a0dac98b435ba63e17442df86dd06b6253c3e7858286b717442df86dd06b625c44a4435b877a1b0c3e483eb07de322c71282230f3225742ca835b0c6e157c59e4971877a0fac1f7822b2cb216542af89cc8b07556443288c51c4a25c42c189ef13ca158ca0a4e2580520fac00b83f103525de40ab97869673059c738473f81ca1cfa589c3eb07da46524e5c4811672272a4bbc66d2f0111fe1f6847f268625da172c2e526ad160e2c18b129c470fb41f797da92bb0fb41f886e90dd6257242bd72310ad2ff63348bfc9c3f11dc9cf4e1b8f9e50f2705c40128f931ee1df9531299e5562149c08d0c420a4a61ec2090f892d76283815c86971bdc1a549d983360e8a4e7d26d08324a12057c0af07d60fb44e784172e49273e05783ed07d64b34211972492db5c9420b842325990b662cd8599094d02be1f580af05b225b4959830b0622498c670909492db0c4c16cc3eb015e47844b692b3064e4254191926303aa0b624b6c3eb015e25b484a8e0b0ba200a400f85bf002e0bfc4e78d3b0636489c1bc8080939f) (q (ReplayFast.packedGroup 6 0x17f4c2e4c3d90623b8c3f282b71bed005e00b8d8e9867005c6884c31802e36ea5fec0172a892f9e00b9510970f005c5c34be1802e31f2088c017022107ce00b81f297ab005c666409b802e026a290c0170a411c2600b87088187005c0614761802e1d820d2c01703492e5600b93fe970b005c9d84b65802e5312324c0170c912d7600b98709627005ca404aef802e61f2326c0170c992b7e00b94c895af005cb504abd802e531a501c0171c31065e00b81969403005cac9485b802e216a4fcc0172b1127b600b959093d7005caa749dd802e4f5a4ecc01729bd19be00b866e91fb005c47e49d5802e4ef24e6c0172745272600b9346938f005c9a446e5802e1b92015c0170055175600b85d49077218442e884f10a620ea4e2d62901451ade35b854d0989270e3aa8642937f0b1c15749bb84be08c4c128f0c935f058c49e83c912bd26b662d8d6d1a1126a61e18156934b088cc0d4387870e11824d1c5590c4d26861038c3c910b087c442497585ce38ea1f1c7cf07c51bae0208b5c86c71bac1b14331866225d24cfc0e706e526762358c329333168465b49958e76280a1efc22b07bd264e01e8ce893230b5cc39498f85c66162487c7d5121d24362e9890c8f4b1bc43d2498d807a36424c5c5351a3525c63ed8ade92df1adc55e49698e765ca2465c5e71195175e11585d692cf089cc3449618afe378a039c07319f1256e0398d8292b301cc70b495780e631a24aac0731d1d25460398e88929b01cc69c494b80e636d24a4c0731bb9250e0398d56927f01cc659493b80e63a5249cc0731cbd24de0398e7c926301cc74d492f80e638fa494c0731d05245e00b82b701a6505a2d2c4cd0b49244610f940a910b1f34442490f86ea5eda486c6fb1c9d1e962e297448d271f3c645458986d25de21e3c3752d3d0e2610e9784870f119c2c38446870b034c16d8be101a50d5e0739362866f1624ac7410780da041a199c01d046200542d4433185aa034a196c3db0faa0d4c1a589ec82c724e40b142c3866e0e144b442c18ad654c215ed43930a6248a0fbc85d275a219406c822705820ccc0fb42b38f9e614ca55891282c7058c1598027002a0af449d89730776055c4a8814506ad0af616180d106a60ef419682bd04660ab418996b710be234c10e87cf0c6e37c4198875c86af034c1188233208640cc15c9024865b0ef415e87cf06a608cc156863705860cb41bc895b06ae0bb49e0895f10be069c46989692a5e158c1c3432d81a6174c2e0823104661b74196896e870f24fc4b54357844e088c48780c5125d0cc611a82330e561ccc1d289b885670acc161432f846a08c41bc834a865b1b0c8bc90f5057244aa15ec0d3046a08c4119911d22920ae487442b384620a0c0648910847701cc6fc41639252058c11d80d305aa0b0c19680d12be9058e11d80d3056e08d41188233131225ec15987cf1252375c48a90db1ade444c8a480d9044e0f8c15e838710ca21740fb959f02c60cc4373835112f10ace4c483b312f50ac60ce85872b1d08ee1588989065e26bc11a82330746066c4b980d304760b5411883bb21b50ac61de80d305620d5c11d82b2856308d411983a303360e94395832f034e034c4d2897912b60b5410e856b05610d5e118832f05660d5c1bd90ec856708d411983a30336069c4be89570f9e087415942b197aa0ac4a4e43858ac625aa19bc5710ad62782197c235046208cc1d283a30f625ba2158c63705610cb600e8231002a436c03d82651e490b4e0528916837308c478640d383720cbc0699733126e0f1c244894d124d034e19781b901a608d411882332e66566c16587b90f660814a9a83ab12320b4c1aa965c85a70eb449d894881a70cbc11480f50b2e06e419b823104661f6c169869305ce0e144a194390712566c16587b90cce034ca9a832d133d0e160dc832f05a61a4c1738235046645341c291168d2708cc4a68693075a0ecc49889f88d27566c3dc9535135659741af894a85a706e419782d3046a08c4119959b121a0b2c3d9978b13750f1e19b8231046624344e242d38fb608a419b823505ce0b4ca1a9439071226cc0d389bf0aca158c4b083c713910e262af82e70d250b4e19b8233075a0b4c4d982c3055a029431b9370865f06e419b89c1129a27a4334859d046a08c411997332b360b2c49189370f721ecc06982052a6a0eac4d389b9065b08d4118823305ce1f64113914d222e437c1c38389065a0cbc3d2494d846208cc486493783720cdc4a68937124525360dc83370926122c4e0494992360ec44894943a58650d449bc487123920fe2b8943485a708d411983a3074a08143d982d28ecb089c5fe43e38766614a1ecc37130d50cde078867f05a506e6119833703720f62159c233055a0aac31b80a507c506e619b865d2f6a20fc4ce80a50566256449e898d031a0eb410e893710ca206c3b281b8926f25241d69317132920fe159874b107d245e31b97b4907f26744ac83cb12aa069c4c9438b9032217c1ed42b3932a0cdc1c580d10cba0aca1c5c7db0716245c1e4899d12860fbe43288c52afd0e2e19b80c50a350cde19b83ef071661144ac461fa51a0c4c8eb438b8eca0eec10e89990fb225241ee886311c62174429886110960fbc49e898d031a1d2c49b97a7071e0ca41c5879b0c3e17a401a808b0522265441f935f0ffe) (ReplayFast.packedGroup 6 0x1ed43d6859f2c4a15ec22c87850f7e210474b86870eaa30bc61580d10aca2cda420c5a309391efe2d18d851b321a143aa8d228f13196464b457bac4a196410982010b4615ec65a4659864e001a2b4c0cd0bbe367c13896250ad2334400381b3241e040c74e45698b463a7424ec0c9273d12665118a1b0ac6287201dc5dd00760fd20d7c7892c3e03340d782cf9ad60b066c98e48835f06bc25f87890ad20b3c24c82c10f7e330c24e8e848ad30b3c1608a80893b168c0a297091642121c58b41a7834e2faa0d7c841035d0b3e0d7849d0be20b3c2668d2a893b3194167c1af2c320b041678e1d09ae021468042cf835e58642f882cf2b623402167c1af2c3233d416741af8f5a1ed42af8499035e1e1224cc2c1093a1264562449d8b3e16bc24e85610ace2cca24ec59f0b5e2cbc2b68b2a835f0b042cf849d035e246c48c8569123a16bc2b78659184924762cf8481165515a62b085670ad22ccc32c8b30923324642b4859f0b462c642b78bf4923712740d7859f0b46246c2b4856f09062fd248dc49d035e0b0424189198b3e168c58d8561163106be48c8e7f2c2e3a7426c81ae9233132c74e449d858212643328ac489330b042cf8499163e2c8224cc59f0ae215ac60641af9a0e347c26584d51a0206bc67642c18582157c100820909390b0648d83c92c2e246c0e8813d123a0b042b389190932001c65c42c19232246c1d6855f0402082406883c903b6167c61487cf027a167c2d08c1d15aa088c160491992360f2448e85610ada246c1d6859f123259741b48ada9233084c9ee8918923b246c1d6855f0402082448e80d103b604f42cf8c0d0fb608ac2d08c0505822b1a48ec91b075a157c1008209123a247c49080d103b6248c1b48ace92471684605813d262e21844088b39159d24861e4891a923f0f2460b491d92360eb42af85a1040208242b18c0701a2548c0ed8bd9123a2dfc5e1891f047204f44908007192124862d08c070b4610045f5491f841e1eec1a882eb0fda214c42e9559159124761b48ac89237157c100820901a2077a24cc5a10b3e308c6148499182d24662d189190ac2158c5f7848914cd24662cf85a3122a12245fc491594c215b4538491389162faa377c6ef06aa0bb453983dc913f0b74c02488982ce272a43cc3111b7921a64348d1f06263372434c3270622372a3a6c6f30de21ee432695968e63162c36a91088cdb1b242b9875e834b0dbcbb24187830e069232dc7cd1d7d0cce19397d88567193c32f8b5c834f12242458c12821b0a14041407b821a01ec33986a10cb60ccc0d3823504621ea43369837056519b606982b71a09196e03d87e1021a19cc34f865d00f516a61939056870b1cecb49437d8ff63482160c1671a8d06e60c782c080f706e400e8231002a0ccc48a807b1e190cbe63c837e865b08d416bd14d062646a2169cfc305870c4c7ed42b386fa2d3415941b9870a069c00e801500fa08c416181b900de0a1c49942c3846a08fa159c23503ef45ac1899146834f07dc0d380d306660b5448a41f785ae069e19989bb021a07dc48a86bf02c60eb42e985c105661b744c487e10f9e614c42f88d302c218dc3ae87310e6625f40d3897a8567058c3c0877702c107de19982b3137624540fb8980857b10ec23142b3821a0acc15e8927091e27a215ec491091a248a159c673306a058c2e985c11f4621e436e423faa563c82086c23f021a123c086874d047f043448e848112450436086823f01a6058c1d682dd290908fe491810d03ef034c06c82df0cd6058c1d681f684374154189903e83ef61541699464821b058c1d680d31a160cbc0fb823f056626e44b581a7127a086c4f089f10e620b6c44f82c3293a18dc08642b38566058c1d680d305b61f6ca1a943928ce157c2b885650ade21940528889057a26cc4de89b7136a52d43ef865b0e762654217846509e2155215ec1a7127a279a159c163075a034c4af89af034e25cc16182db286908fe0fb832f1226248c48d81a7124215940c78163075a24f449687db28664fd418f8db083ef058c1d6823f12320cbc0fb8abf02c507de0fb8d0b0cb6034c0b183ad0fb62504a3341f7847e0cbc6858163075a08d411889c112d6086c0fb89f10cb604344d382b3065a0af2159c231046a034c10d810d134e31e4434410d81a603640b183ad06aa0f6c4328805128204320fbc23f13820cbc4b5818d01a619b42ce8163075a0acc44f87cf10ba07dcacf423f847e0b5e19982d6847f0cbc685823f14b624b211fc383047e058a197c32f02c60eb42d48919a90a248a2d4c1630b52346c1e489f08b5316a468d889f82c60eb40698235046227044d387cf18f2614c434c9db10ca222470545a982c60eb40698d1b13821f3cc29886510ba20149d68869132201944bf8231050d0cbe00e8231002a0cbc2d482d6865f058c06982350462248c16a83c30792245448d892d0e66227c48c8c79065e247c49586c312b9227e0b183ad01a60d54176889f262d346e0b18d11875a5212685c9e902c60eb41c294849a0b0b546eb42d781a60adc16b8dd680530da40144cf98bda54b2662c587033a3312030c061263133a64ec81da999b2d940ed4cc5845a4fba65bc0ef005532ceaa8847b2e5d322e2498229277d321609384a498fb1ee43d5872098f70f240f04c69809204cc279815c98b7))) (q (ReplayFast.packedGroup 6 0x31be3ee878698d714d4a724c678f621e9c3904c65ae5e3ab2631c4b70b25316e02c972f0b013156226936298a705dc1074c4fa4e2109c7b14c45a43e0c9c836498993124a02620c27104de3da261dcb5d071530ae39185d498530a04a2b4c0b80fa2d4c9cf4c05867657625fcc5010dbd2f7e7f88eeb084e3fda5e0c3e904b92d6e02c8a4e96ab04c40154b5380a65be25a6c5f109e2371259bcb37029a053c4ff4b37940e051450c4b1f8bbe179480f4b198fba2b6e4e68784959f14843174ac58b960bf255fc9c70a652a06061855894e707fc108811c93e312344f84a23817a118c05082ae943714842aa4a0580aa600403e49f189022f024f4d1b70626453a4f3c32718e127060d985e5241d16c64ec85b113812786b4c89dba74a270a2a1c5b50c2a12942a1844693b3040c4eac0351e9626e24e0c103011a319c4dc49bd863a42ea4ddc689138526e601a9334936f04c40cb8156936b0c7482a49b38c364dea4d7d2ed13230c4c8fb497b92f6300c2468bfe93130c9c842497f864e4a224bec59f05fd25ee2418481185d25ce2418b1a919b0c8c18592008c5f18bc223427f84fe0f822adc5210ab5169601985a49073186c1f385e10d4e20e49cb45b7a09a0c448a740098bc2186c1f385450d4e23342db887b0fe20022221c0c30886028a0d1c1a3005525c6190832320a925ae10a878518c5257e6e08327062248224aec95d06360c1c82f495da0e60c448e3494786220c6c8e44941a1660c448fb493d8346067c01547f3805e1fca499d195304255ea496c48d12e124ae24789de924f1f4c114807119f9248e491848d090628bc62e8b5492472dcc518848118ba2d5a490d3fd0c52118243cc87904de09c47d3491f8726242a02fc05f00b6083a48ec1390d7638f248dc52f02de057248cc9191236430c26a909292371324265909c9233425c86748f7aaa257641bc9388916f08741b496a890f3470413b8f3690d3045408981c1041d21063dc860106ae1042030cb530ac62d6a003c00700c11f160038c5a8f87001c6744747800e1d1a3dfc00730e9024e00380928f77001c6f3476d800e1db200bc007002d1ed60038bde8f5b001c4a341ef800e07ba3c4c0071d651d460038e7a8d67001c3594723800e5d7a351c0072639196600394288bef001ca3a45a3800e578a2d0c0071ef1167e00394b2897f001caa3449d800e555221bc00713b11056003938487d3001c9f843e5800e23da1c5c00713a90e2600386a2859f001c9b24215800e1f12107c007042908261a982732bca5eea0cbc22d032d027e10e83b1013e50420e9c21d07760e2c1c441c1800e070435141af800e0184208418f877e50ca066d3a5272d02ae0c78db0800f001c0d783e518de5b1c63781af07ca168405584f70a7102ae0e980cd083231bc0558d93019a0824107842703a5083e0d783e50b42168c70984f70b721f0a055c0ab19e20c9c72d4209815632241938c4083a702ac71a832719d904662828d668157001c05581af07ca336c06681190cb2001c0d783e50f0602ac66d84370a0617c437186b11b79046600380ab035e0f9466d8119035e0f94710815f8a0656ba08cc0cd000e02ac0d783e519b60fcc1674007823206bc1f2800709f2141c2fb8dfc800f04640558437035e0f940af8007097e36b46de9715197d057e08c80ab064258c46fe41198232381c1908ecb086e372c68f8131035e0f9427d95c7000e334208cc323086e369c1938ce7026206bc1f280071942074cbae40ab82be04646f780cd0bb602ac2cf85a1086e368cb038ddf0d4e0fa40d783e5064e001c1078c9d1ba6127426784511bd65b741048dda841f06bc1f2800708ae3272104cd5110d504660af84371b4606bc1f2820f0b421eec2d186b1019a046411c834f26720bfc00d82090f061c8c2dc85f1082a374c20c8dd88e471ac40d783e50f5a1eec69d86e309f21c9a21bc30b062210da32ccc75084e38822b4c909029a565221bc2eb02be06bc1f284370ad2338c4348cdb1a0d15ee00795008ad306bc1f281d518d60c4c9d98eca893b06bc22d83e4886f10dc673815f1b9a36b46fe42c186aa2812100c4fb2b49057e24e82c10ad204c4100831d062e31fc7038659035e0f940ea84fb2b4a057c6448049083638d22b4c307063a372a24ec119040308043df42c1863615ea100c3530f76083c11c834f0f5a080439081af07ca1d441a987bb041e08e41a782010f5a1c8c1a987bb041e08e41a78ab084030d4c0d783e5267231ac6f441af841e1eec0d782c10ad2080424e45698f7e0b042b48dd3019a109c62784190f1115a616081af0f5a16843dd87b50ad11efe18d84be8f6b13f4b1547899b26376232cc31d1d95080608c850104720d3c100457b863a347a109d361112222da104c20919c60c5c673420986360c846e642018582084c10782010412378499c83071b7915a616082090426083c1008de08a4f09bc62a449b8082055a21bc4371c0e0c2c6e542c1819a12740d782c109fa314a160c2c1093a168424d871b0a7d126e09e81af0abe143424d8878858312740d784bf0a0214246b58e21084e0b0463a443786260c8c6d34009886e0024293449d819a177c2b4857b093a1e243da8659194d1ed606681af098e5b74439882f0fce30ea24ed625019a15a42bd85a3093a31122bdc0cd0abe) (q (ReplayFast.packedGroup 6 0x2c744b98b3086633abc1984ec996622b74bbb8c2e9d8f1ecc35e4303846604e4181829b0055171e2e38c309227124c4894ec384da5ce2760ca0308f93afe4ee82d08aa7485c90e8419242915362a9854d08bd0b5657382d51605018624380612cb13af659696589d77195475cd38d249d0ea626383a89d6f3adc190830b20cd3ade8ec831121113ad6828831122a527168f88311215919b61e0866c815f3abc057473781c227121b2c7c906c90e8639b83a08ec3058c3b04927891e249a759c5e51b652f9eacd8be6970f16ec5c349ed9d5e27b247eceaf11f9396635c8e588c9b087c877451b8a3619324c5c16f1315146e28d807a9d5f5ccc03d43e984720fa2360c59b29f50d961b286c087431ec41d0478980321e226a3c2231a8d37ee17398549b5712346fd436d86da5a7256fc4c71b552b3e11a8ade85c30b844ef49a3889e2b3c4d14e57864e395c8284eab86420c8c83f4ea99d2e172c4814ea7a08a0c448a54e9b88ee03ca672cce51d3524862e589209d43462419390449d3f46d48c0911926823f4a74ed28124c2136c8424e9b94560b6c59d4e9788c2111c74ac57f08cd396e3588e5a9cfb0ef473e4e9386d20d9c5494e8f869a5d644e44de384de3e721a4cde304620d22746c02b13f22712745c2af1d060a826b6c4cd1ada4aaa744c26d1e5d3a161378f549d070abc1c982b49d0320dc155839d0ea139361169629023658ecaae8e4c9cff09c49214e7d87762cca73dc0351d192c4ebac8b129c070f144858e02959b0dac1b48acc93eb27d491a4e7785360eaa64ecc9d243939d61e282a09ce304dc1074e6f82c627e24bcc35512f139b68b3842322b539ae7048dc70a721714b1c8532998f60341388261198e105c88041ad84460ef40d64e6985f64eec17e4e6796ee2a4c5af977715e106b63e781ac9c5341747144ad795ae0272732cc1707662f62730c9c70a5d027604e82a09ad74c0c6b592a712311f7e1ce82aa8a37032428d46498fbe1a8434e867118fa19243c0816293eb106492a46fd8dfa08524f3c6c313ea160a442c13d13cd0ee61dc88849cbf088c2cac3bd0b293976b6b82fa9cb71abc09d4d019a020c8413c4e59872e0bf272bc267204102fe05a80bf005539461cb8750934306744d04e4f864e4102726c837086d392e3e986c528065002724cf1704ee09948854dcd883a3e1a4d0c2071342066c6e64e3f8d620d4271dcf67250a10a493c4e398a7e1c04b8b4e37a49e09dc7ab43e988d60fa2003c7c5000d1d763e7875d2932556271ac0e10c4d38bec36853509e233aa716c16303be07840208b648187030c2ab4e29a10e0c448ea4e27aaf22bb2712c203014627221d4c4c11b0d0e961d4819f12fa0e92711c165025138867ac827724a9376e2d08dda96932a4c1af8b4895ef15bc2b68af684130824abb46db8e461b6a4b6d72512da4a4c20e92ae895b05bc25644bb8976056a70ed1890626452a597c8f11e4d168e02285a28ac315845974e19af3a38642148425245538667a884231eb5385e39095b70e4d0d761ae853e9c2713f436f4e0fa58a383c96884291f09383e20e841f1f49382e65a93529c0f31e429f4aeb94f62bc4b398aea9bfb0dac54b4df9884e3cd26fbd1751e4a109c8b64df3a2ea09dc7924df1a2f20c9c8214defa366108c8c04debb0ee09726f4d1b3232210748d14de78bca5faa6eec1151bb926f618d89bc9bc71bec1a64de18df60d426efd3892bb112b6256852c9bbb044c16786e48e8b05340a78a7c8e830eac3a087448d671c8c35985109bb703844f54b2d97ee15c42b18b2c9bb31d041d546358f6218d26ebd43f2c712e1605a8b848c6b18d437d4dd395ba05145984dcd8f761d226e5c6070ba93716391953882ef00640bb4dc1a71253926dec43f26c536eeb848dab159536d62b58c24800f001c2094db1845a076a6d6c7e304291df63d8839706a11dc63b8877c9b4f1bec10a4d8387a20b349ad805b1b05368e398854e9b3f001c2074d9980de28c26c9c37b1a2d33c6678907c9b231f742fb4d8f80924d526c2c2c506a1360e1f4825a9adf0d0c10a4d6d89ae24626b5c91909b64c0a312c6250e82175237ecc270dfa17526abd1e70622426a6a8c54130f614e21cdc2250735245648a85610ac6299a69fc2f907561d163a285d494ab29542438a629a731484bbe4d2b8a962ad22c2cab50b0a119a691c5390fba61ea3bec77d0429347e55a845c9a37552c55a4d0b9a16135c26c922e9a1748a426d92569a0f135483c4d058f8a1042680cd0121323c1c20d90a49a03340421384191e01340677f8421211933f67aa9243084248c237dc6ff0df6175233cc2b701a619f433c8cf583e61732678c311239933b63898719042933a68028ffd08324042673cc8f29fe0b42671c6290ba905de010817699bb0c4c7f04c538276245a4cec99d1f451dee25f81cb0386314a3b7c76f0ef60852668c37f197f1c5438e821499734e2429f4099813203ca65ac4f708c5329eae1813a99431b944fc80a2993b108c90a49d193a2607c93e841924d5325e89a9142992340ecc144c7f98fe3da46488f6498ff31fc938841f24f931fe63f8c91883a10a47b14c89a43a3d3c2149218989f2d74390427984f2313c92f4c7f884249aa632d36318c931d67f9810301f63d92638c23908d6167c1a387bb0ba9) (ReplayFast.packedGroup 6 0x59c41578e832a52346caf443318702037c198854b8e3625b2198c37b07021bdc041946d06625574bb79629106e24cc03080df00ca3d8c561871d0dee0aec5a382e3198a1b3c4b985391a6e14cc3ed854b28625a02561c0df18ba552cc0a8cc68d9f1c7415d8b4712e60b8c2bf8d370fb61f3ca188c2e84c70e041bd86f701066094aae88372c525dbc49982630caa1b3c38d8de88d9f010cb0e86ce8edb112c74546cf9cae2212131c06107020dec1e780832aba1bdcc1288372c525dbc499946d04c62b0c73c822d08761b3c36b8c5d2a962bbcc0a859306a2119c3588e088daf1c6438d86f7079e605c67687230eda4dd4a7295d306a216e4405873d0dc51b3e21e80e70e361b5c36781f3140632f462e94e5204d2b0e38c871b0dee0f3c15d8ac315d646525a3c62f276e17da575c059270257cc3b68cea9587065c4b981452099098e1c0837b0dee020cc12955d106e58a4bb7893304c526d62238cc529ba25cc1dd83db10c220444bc82bb85762b0c2408adc92f305140c14933879e24ca4b4c5cd2ede14446ba896918ba10f42f9821b2e7e101c77749699d523a5cc3085c32c7120d634291b48fbf0bec76e4775906a117a261c31b1369098e75084231109018613180df0eea51b4030835312ee130c02195b72c3a020c41b8c7d198203d43ef44c388c2020c53996292ede26f4030826301be130c327c31b305d130e131806101be09b404197db2ede25dc1a9946d0eea117c04180f501be248c3dc8c7d0cca13e4735406180c2098c06f877528da11840218081010620dc705805500a658a42de93dd056a0eb423183f70abe3a1c29c8e670a6625a42614061a8da098c198877500ca25e402185ef08aa0ff456c80812c3a020c27f819716a658a42ab80612e26199432782d5168e05145a5464fac8a0a9414a8b1507e22baa030cb5712e60eec332864f00c244125abc2e30cca193e4b983bb0c9e2fdc75e8db492f3098c06f90bf0eea51b413180df010629ccb14976f137a25e41c0871b16ad0626116818896af5bac557c327305d26f641b8dfd010525e6bed8978882f105c852497988be19942af897912e6193c3468589057525e65398331045a393408e83ad01ca59644c1464f92e60eecb2c8dd3185e2b743e794a887cb189435e42638eea51b41f2835312ee020c41b80f50c9e195402195b72c3a31f413187df924658b44de43e5810620dc53996292ede37f41f288370eea193c0218e0b2b6e02042de865f07020dec38a8f592ce1193e23083e58eea0f942f795b7304a1f7c327897906a62d5c4bb49798eea0f940418043304a1954bed85ef07fa065c27f961d08aa56dca368979303a25cc442841d1f9606cc82347df8eea0f9404198250bde2b6422a96290aae1954bed83fd032e13fcadb946d155e1f7c18e91a8955f1dd41f28083008660942f78ad908aa58a42ab86552fb60ff40cb84ff2c3a56dca3687df12f33f3c824980d234a0c840d98aea8fbf60744b988851506051420e90468cbf393c8b543e59ae61f7c3ee8aaf06a635fc63e8c671b220f94327865f04c625e46274aaf81065dbcb148a73155e20dc6fed3e70b42126a557cd730fbe1dd45578b499d4222142118f4a955f1c6c3c09041064245623efc7df1a2646523efc7df06a6020cbb78d7328da46546598d5b13f62abc5a4848d1abf0c6c82449339a323b2c1a847df81063c5c1bd87751ae61c7438a976f2c5229cc8ca883700b232cc6c983510a3e14d43ef83571cf21ecc116855d1abd1f7e8ca89331a0a1d4472887de9b2757ccae9867b06ad35fe3bf845e9ae70e0478b897786ce0da46fe477592ee1dd46b982b51ef2118c3c187250b9a36441bd4d7392ee3d840418f6728da0abc15a8e3f13061f6c231855f261a08aca1088c910ce35fc8138b4b2ab22dea4bbd46d01061dd47b386551ec217bc198976f30c25f6cb148f771ae6260c3ed8d9308aa563c81394dd05aa260c41b849b12ee3b5a6c9d76f0bde0cc46b989830fb66184bed82a5204e2d2c1128d9312ef12344bb4d93a206403495f913f00a20ae41204d7381ca35cc6478ebf16ba364a7bcc76b1db138fea2c82950795364e2e68e3f1b253dde6bf8f669d9701047658d62951f2abc547848716913dbe099849a9d771b4c1c54775810603d47b080df2fb63d9c3ba946d070230041b58eba8eeb4ba480692d50eea1f9a7b3cf611ec7037c4b64f619bde19546f44def9bde468a6a0c1311a812a6e23c84772a9607f41058a9a9eb33a0c1804e5784ce395c8734f4f902224927a5d0491dc30c9c8d4462d8c6218b46764da79d06202a442d051064e470210dc88504352da601e8ee096af1f746274b41879e369a0d8d27b201e06c485a429f853e552a16ac2d505c62b9a4bbcb6916ae2dcc4bb8b409243170c2dd89209e2f456c8b0842322cd3c068b09167083a4572777d73512053b263d984e507ee156435e8a031569399eb2c8e6705c63b246d44eed842a323c4524ee5b01e5fda771c5b51a513b8601a80391f5d3b6e0cd809c895f00d425746b7a09e1adc86e4ed98f621e9c38f4ed7a16640340d892789d8f1ee47634ed388fa3b463dc87b30d7a280a695c4611a56119a767c4c925fd2d1e4c187db297a2d2a547ca8f06be2d1a766c5ef07f93b2e11684368d6f57543e2851f0d6d2c762ef920e92e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b5c29741cd9de25fb20e2c1cd038a083a7c2c32106464272669c01119a50a4e8478faf052640d27bcd29f25c6133c97b4f77a3a20c4c9344e4faa2e4cf435c9552873f083c1cf8e4e9ee72c8c50c8765162d3d9e4e483509ec70bf446a4f61836e2c725f7c5eb0bd2177c95d4a6798362fbc3b28a669e2f4c1495484cb25753b3e98992b5099e4c02713cf991ee6132c7bd4bdd877a0ebc5ee4b7f9c4e13545bf4e279d9e4aca5f2c3bd075e2f92599ce2716bd1bf63d486fc8aaf06742ab4b2b9666159c5954eef8e7a1efa37ec7b10f721bf230fceef0c3d233618588cd064613248f44f0185fa5dec3df4ef186465fba777c32306164832775ceeb06460c2c9044eeba5120c4c8ea4ed78f621ee43de86fc96ff132c9524a5d8f8a17524c4ca5d13112b865568ad115c22adc5bf8ad49d975a1cbfd929708424aea578c57315e139f63ed80aa98eb31d408181051dd5399e7e3916f01fa3c9249ace7d091e3bc2467c4671cce118234fc1310ea111fe49a847f119d05860b0869e9a0b14e4682853281e7006c07989fa9d7f1dac3a34ebd877a2dda318c4070a710e761ce86309d5313ec2c94d0bacba28ba0b0c161276d341e685906f1a0e41fa74fd50d15692946528848f06c138961058e248b1f0da42c746d18da21b642ea434b86963a02744cf5f064e3bea4edc5e513b608da740c3671379399e21d85928c6318c43a4434fae5e0d3a726ce67238d10369928e4d063a45e21a7d691081a4f8c300834e8c5f5f343178f9d08463dd2317c429084a4aba04bc0970c5d39c63ca937e9cd7088cb8246f38646486228dc6f30a3526f61b489bc9ccf0c4c9234e578ad629b271bce3704e63a2228dc6f10a35393e4fd83009c9b4c948ac4e0b940611da6ffcb75092628ca6fed70507c21f5461645618b5e15b42b04dd383a62b526bfcd7f212936d618891d0929f253c1888327224535fe18891e0997b1c643918cbc9af7425485e84c9218935d623384610aa218ba6b9d56d16e935b618891fa9807300c2094d6b877625ca69fd0c90622481a68dd1d30622421252ec3232d9512262448a5d14ea122c5ff4a5d890e124c52e4659808207340e2865899eb37fc0154cc7a5460c4c8ef4cc1a56e0c4c8f14cbd8e9233b24d0c9a103b1313e3eb87cb182d16162c28460980720f43e241cf8cfe5f9a0e3c1cf038e083a030c08301920182445c16303a2222a0cfc19f1a7d2d5e34291ba96971a148294aaf8f7a1ebc38f48a7914e554241ad1a3106a46ca31ac7b90c692a3e2dc90fe951b0c04bbd8750891329e46178489180527ee09a8e708ce3146c3388606886f013421b49199ad6246426c8d6c920f0bec48349bd86aa2a324c1c5110edb078c4af465fa0f60c448e5464fa08a132482542d5a302413426b91b084c70bfc10d40818f2a242a030c0832ede58a4539865f0eda193c021826300c251b40328449010256dc4de961d1b625c4c15782b505aa16866478df51c7d0b5616a8a8f1305020632780832ede58a4539865f0eda010c131946d13f602042d0857b261a11d485949fb80865874b89476d8c9e112c030464f8eda197c131808314e658a4bb7864e92471f74390464f81be26f4327476d8cbe037c85f838106f61db438d80832c525dbc1e780df04c65bac4de8aae8edb3d8c32fc2630cbe020cbb796291b0226f46af465f84c6020cbb79161070258a432f82631b021c6c8d489bd0d1b0c9c824465fa346098e32f82630eda020cbb786551696248a32fc0832ede58a4539865f0eda010c32a826300c251b4032844b0892288c4de961d19821a3232fc76d0caa098c041865f13f62d2e62e897715d71ee43d58e1693f7197c041976f0eda098c491c04328da5874491465f8eda19541318f008987130c32f476d84c651b4032808314e658a4bb7876d01be27ec73c954b18ba08b44c182d5302a3304547ca8f16952b9e33282af056a0f14af44a8f8fb634da4fdd46d12d21db406f8263217d1db60418a732ede58a44fd89bd06361db2491c92312ed27ee1318e6c936b07cc619859292d30da415d49339a560aba491cd5b13f62a3a41bd0410622451a3b6d04508464142367d77b0e451ade5918a1909262c821ebc62b0cf633d2131c35300c251b4032838106f61bdc1318083304a557441b96292ede24cc1eb80df0d1b03d4491868d287e552c57389832ffa2d2a346c2bb276e33144b98d370d1a1f6c5b943d7936a0184a36826307020dec041955d2ede58a437b9825106e24cc07a83d70d6e248caa5867b28ae1bdcbb783512a9610f43b691948d6f0e0438d871d106e0dec1e7946d0caa1adcc0b86cf0daf2d842468b5e8d9f0dec1e78381197e1c7441b853529ca574cac18e511d010f5e6f4808306f60f3cbb79629136a39e411683810dee6094aae88371266018413183530caa1b3c36b8d8b2f7e0f5a367c061302e19544da838106f60f3c041955d087610f407386f7304a20dcb14976f1266131c2a7896919da07cc41e8cbd0c0a0e0c6bd9583089e1b3a4dac37b07021bdc04198252aba20dcb14976f1266098c1a9808301ea5574030946d00ca2bac491862b13692bae041955d00c251b403280590822170c4da4ac396be2d842498a2a8d9f0e7474f433185ee0d42131c38106f61bdc030826301be020c41b96290662112c22480430102) (ReplayFast.packedGroup 6 0x18403c80c9140a117c2978daf024a188c18785fd304219fc6148663174a37442e6837e898b04942fe830f304219fc6148ba500f6188c02c806506a601f402086631862374426286b10ef237ba262c5cd157637ba25ec297122d0496187812501ea0164332806104be01e425e80c9140a131447f83790e321acc263850d131633aca9d8daf08be1d44119839f1569143602c86b3098e032407a8d93089e143428882a50ea325947ff92af2eae44ca2a6c96524c114464b28902898b54e454786df2e9a104a25ec30f00c2049403c80590a9a0de40648a05097a1314ba68ceb131659fc0f187510a2a267c227977f0a211d460648f6f1c664f74a1f8e34898b364caf995d3089e10ec2e284c4897b049418780610502199412f80790a9a0de40649629140a194c3318aaf0f5a12f43b68cea8a233a3415288d4897b0324b1480f51b262674af995d3087608b42e284bd1b0e0fac3a89823054a2594288475193120a94879454d824a0c3c33280c914e6018403c8a050a9a0164030837f0fc60614c0482151a821d447288acf055515360648a7300c201e4502807906fe1f8c0c29809042a260c9ba854d26fd260e11a80591b2657cc21d839f05e6300a3d6c0852b7256941168027133a1eb43d48ef08a233ffc8009132873f00ac65b8dbc824b0c3c02c866500ca0d4c0308281024a0de403e801300820e7cbef86530a2216dc3bcc909146e220c0b287db20ba520a359cac11c12266420945118e3223fc02c83d10ef219442c082950e46082c65e953b1c110e7e02c807d00821444359898318c90dce4848a37110633fc51f4125861e0164332839f0bda54e454786ab0d5e01f42088413008214bc092820b06e5240e8f0830b24c51ace3b68d868a231de4328950d052a0a9473488d4873f0c3c02c807d0082004c030828104be01ec332837f079e2cd461c85110a2a198c329858d0afe1f8c11786b31682240c7f88c7902ea5e6c1cf4c39987256546cfc9651d413196aca8ea1110a108c8d14b358ef2194414a8b3517e130e6bdf89092d1627da5fed099062247925d2c5fd2ba5026e65b809b08f12aee06f98212a1a05aa4cece791b3d1dbe1438380861f5ec41874075806201d21a1c6512bb10c3e18782a52af63ab4328834320ae0fb21a1c30f054a3ab4328957b07da0c3c1528ead0ca255ec143816b04725764aed83430ede207c3f1899d13c929ae38d932e94b3106479f481f93ee1b0c46644c58a16207c26249e59f32272e80b8423084a3e9a466ca6b174909e67c382788ca3062c81940eda81e03b4078840e864b23f417c8916861f0d4cabd976d0c5e2ff438d865107da220c1bc8909146e0c3c247848d0cca0ef453c430f82ca08947cc8325061e272c0c087932e4d19463178bfd0e362964bb68ead2af606a484d82a717de194419190d910f24e7ca86847b1b7e113c44393b5119a2792328d09b052a0a9c3178bfd0e3a1c541e887bb0e36296475681a900f60a1c32882c5058e1814a72972f18ca2f84227908f288e2aea5fecbdf00f655ec1f6957b02d618bcbb68ead050e0c8c185932d17fa576c3f18dc52fe22f96908842323d12f7eb5d8380957704f41a9825f06f2545c30f8abb17be3ddc2f5900509aa30e49074abb97ca2aec3ed958b1229296652c909b212d43661918f98a14b424485b84271e054276c2491b8a137062c7569033a0665cbc2dc96a494b3296484bc6652af65e84bb64a59852a199458a976c947728ec16e8a589ef73dec1898f3ca12b439c1328f369ccf13e49d9898898eb31d473346258c4a40bc17a83aa953757a454d41b5836a06dc7d9481f903e14527cacf9f099e3e5282fd16f064646a268dcd1b06420c2c82f50939e1a0cec8494e5dabe21efc1648e5ca1275cf410d508faa3e0dccc1f4af795ee2cca83fc8fd0966245e48b82caa0eb0b1c42d4a6d94da298a831cb7d16ea15c457a4a6d94ea159c5365061a34a403c07d8f8c940f2b2c1738a06893b1274150409d83be4f8404e5059a2fe462426591828cc3611c266984a8ca30f443288661050e0aac122837f187708cc12482c71875415e14383792bb127964f2920f108603ec4f24c53867657c25fec3810a821944330837f0a7e4cb437d824d17fa1b442558c52a09f53949ba95d895d30ebc574504bafc230ba821c47908ee03bcbee503b8a3e1302819c18b2e5e23f4c0882ca9947109c7954c5397fa273435e432f865e14ea5f4cbab158d2b8e4418909111228fa563cd591bc20dfa559c2cb040a082c62941d983fa0762198cca30661298611c846a8d470a1c1bc86a28ecb299c3b28a6118260b9c5314a61ad2a2aca3b2cbe914c21d946074ab395662b8c56347418492091c61882f910b5068e1bf833b049609341e5866318621d0417c81a2a05f080c1ca8350a0533b641d54dfb8b5e158450e8dfb1661409eb7391a704ee3caa812c679122e4d6a80ed1b904ee3cc2198c8fd0596082c19889169b7f36fc5f78237064620b47cc887119be405a78dcf1b06463e9c132910c9e370c8c13b82671e35405e7bd842925752aee1d783bd157540162f5898d290e58ca800cbef2d5d143699c81e30a192fd62b8856b184a2fd43b28a6c9fef123c2468a309fe330c426284072a293e9635d850a996f03ac65b4f9d80b611f27ccd5bf25ed3e1e1918eca9de3)) (q (ReplayFast.packedGroup 6 0x17c9cf802b0146082c074852d0a21068e152866500f6540c0ab83cb050e04bc81481a28527565446689090736220a025c01f08aa01242f784590af20a4ca6a84ff0896358c99b804b095e189414344af8502171a025cd630262097c09e83530c460a1ca93804b16a601649cf852d0a220adc95f910325da40342f485fb095d188e1a983ab067638f4202852d05f61ae49cf8c430a210a4e149801f0896157427f86230c4b549c5a9939f2345188e14385c787565eca2aeccc9003d0a4e00f8459089611542f78c690525152e1239074885715b42704293809204f41a9842b050e0ff427f950326fa549c2928a0526662d4c02c852d05264e7c288442b8556012409e83532b6213fc1d584052c7e10ac0a993370a5a4e7c28884ad848e216a215c2ab06a6055c256823908d604f4117939f059e0b142884405aa9611dc2e6816a87575cbc23d904e865f2454536426b9e5e46cc8708fd3252a1ff4135430f9e6e47047ed80fd1639013e795918d234a45348cd8fcf234200c4027840485272e5476389ec803f0c3c00f80608407273c9314125852a2c5200fc01f024a199410185d30755080e19782030cca007c062842b287e0c3c14082a52c8a0a4c38c8a73032e1b3c704442b845a0314187807700f217b414081631c5a1d843758b27025a141c0108ac71c12583c38c943f28b21b3a197c203003e0494332832f05520a941e59629279a0eae2a59538865f080c06481630406007c09286650a960a4e2f6830f05025dbc5f44203803e17b41878281024a199403d829326fa25b438d837f1ab234ec37d9671149e17b41bf8d5917d21b7c37d9671040607ec4f5429380f6007c2f6830f05020494332896d0e360dfc6ac8d3b17d254e454786fb04061ab421583a70c45098e47e82cb040a3762090cb15052a5e8200fc7510242049431282a914e658a400f8263078650fc6d8896d0c4e0de438e8f010689098e00f87510c4a0aa4bb782a5061e04845f7828104be049433283cb070625b48ca96eb16d208dc412882d26be21c413183790e2a0d140f18533065e144c193844f0aba0a4a197c53912d9098ebb7962914e60dfc0b5877d07560cfc6d6401f8ea21894154976f061e01dc03c8bef0502049413193dd07860384473896d0b8e0cbc38a801e8b8f06a407a825f098e483c4b28ffd200610747fc401fab72007a131c7510c4a0aa4b1482a5061e01e414081250cca0f2c0ab8d6307560be401382630f66171c1bf475182420494332875106f2465440f96ea8ea3048418781250cca01941a9896d232a5bac51b88cd12120c9c40f83130d92060c38e9595101a61b44269509147d1ca6a9386b38396070c20a4121861e0a0431282a52c8a0b2c029952703fa0814154812502420f0c0ed86b306f2149448346b392da189e1ae837e82430c3c1408625054a591416580532a4e03a410282cd0cfa1ecc154950d1d5e0adc5f7825f024a19941e583ab0c4e0de40f1852500fa0bfc01685bd13464654b758237104a20b43ff88710aba04847fd929919b244ba313c30f0502189415282cd0cca0f2c33e8eaf06fe5d846184625824a274419196ea8c472c544e84581a4de4a2c20c92648abb4de4c1784178846105a292c0132d7d144644187db15c504869af8831024244b4ada90d6898b4a4cada90fa88570a9431283ca87d732dc23e426389360f2c097812d0efa0eaa0d6d081064e49a2092c30f024a06b4c0b826307d61c6c064877487d70c3c0d681253042098ca1f85fd2baa2e94c0b87b300c20a0412f86650192117cb14855d0b2614d427d8abb0c4506b60928665035a0c3c38d853f0a4a17b403082812a7234ec2e98ac6835b0c3c0928061098a0de447f828104c6323c03c80f504be016433280650c6e0d4c0648a73197e10ac28f853507d658e4bbf85c50a2206a411693dd035a4ccc66683ad1cb204f42c082bb0306088c40888612ab24c5c82583da8b032fbc907854d99ba40520d6c72b01920d4c2af8587107a06241e1813d29aa0aac14781cd0576060c0d6880d10224eb446094151766412ca588bfe8a230de438e80850a221ca42c9862700421aca288c37907963d8a1f5c353287e267c04289191b520fac6278511091a2b2469b8b208a23153472c8edc88570ffc03295f32ba614e46c9943f133e171421d842b2b7a078c1a2442b898e144c09e8d630a22160454181831026204443a886112ca3874215868b2ab22fda2c0c965198115fe2468b2c898b0494187866504c614fc292851f0a46016426285408a23259466344c5819258a4539830f00c201e4140837f0fc60d4410a82350b3e065c6188d630a26113c2bf883d05e62b3c6504263861e0494030828104be0164332835300fa0104262871b06f2098c28f85350a221604311d0dd1b3d16064419595121223347118a368a2319442c0950d052a0a94a8f939f162a3a742a644c58a22198c187812500f60184140866509891446092830f00b201f4020853f0a3e018412f86650a82131c289858d0a22367c2a0858d0abe0d4c31146b392fa0d12311d4dd110627dc46697a127bd14461878059024a01f402085410a26018414086512a1a0a949cf8e668a1b25948be44c58a7e14945f44373879a0bea131c05900fa010400983ff00ca03b4ae985c506e6098a092c125061e13145d298170f72) (q (ReplayFast.packedGroup 6 0x82c09d8cb6909b0a741564261965e23c41308f128dff1f8437f4843848a543241ecef7064e3cda40fd015064e3eca1b9c37312f920563dd8a5c9027135426491ae901f070c0ab46ff993e1a820f7c6ff03dd1ff626692248f5b3e7c1898f448f1f406c1898fe284db09b4742427584ea09b473f4275a34e09d48b0477d95ee2bc45bb477984de3e823bacf93202a03ec8d4476d8cba007a3b2c3e904b9068e1ec852e820b418408281a28a230574adc85108ebb46ac26791bc8eb319740034099858a02623a8cf171d9d0a4e149927884e709cc13a8fa08e831ac46184207a5823e3421092ee8383081c0e0472984d233ca2fdd3af070510163c78404866f067419b44bb8f4e17ea0cfc027033d02ee05d95488343068425d41898a0e5cb2062c0c503111bce7578b868ddf08d45aa46eb8466338a367d46d13551ae6a3689d68d6f51b44c041698fae05a200bc3cf002d002626580088cd308d463841f9808a21a20e0c1f90381189e1d786ee8c4b0f3c1c4462386d6279a2fdc7b31ca1171e1de875c8ac3349c2b08b2a8b4b2dc42b28b748abb24342abc24d1861069e62f81a714a91476274903a869b1bec1a641a78926069a0efcb6503bd06d60aa8153005506c60da81b0820b04140818ef28a2304b429944d3a66248ba1a6ce2506990b3e16790e6886f0914b48442daa7a093c3dc8b1287c3277c616438387063aac62243d98f523b5a1cbc397063a28d21cbc6f314690e0e18d8317063a422a192ce2710850b264fb836f1211017e70a805e85270c8485941218fb20f841ec886103e23d3a065c2110f824d8a02fc97f210d012e9b184790cf6104a003c01f0cca112c09082a50552028c02585ef0592134c149821b1e96032c442800700be0c3e738890a800f3d2c442871d04360fe429a8c0b061e0f341e18397072a08bc0038f28861f22141e58c5303523c341878429064e3bda02fc3fd064a314c786828700be2b0a192c32500bf10a402f40cb8096048400f86650896134c05182c905263d2c9cf821b00f617bc06583f90a1e0cd635d81390801032e00f804b0146048433282c909a60a4c17c82a508963d2c9cf85ef26a60c941e580cb0b9a4d8a192d39f08d20e0c1e187950a221adc19794a3091e3032149c44b075a18dc1a9829311060fb43ed8379146e24240b283f9064a0bac0f1850f0a6a28fca848851118a22a440a966d28e2107cab443259dba302c82b970a85930484152804b03164e7c7a5801f0096048433284d30c6e028c152844b03164e7c21683f90bde14742ae850f0e3a14d419a83c3064a10dc164837a866b0fe40c583d1075a0f2c2ab8335122e0b2c0fe9520866b0d4c9cf82eb047235dc19d859f1cba199c10b965d15c21694ad08861109e0cd45e682e7149916966118bd114ea5cdc5ff455d923a41fa28ec04b1db9144688d88c7233d0b2603d822f059110b67a583ad0526062c715842d07863b7448585570eca03a607484d9099642c2216c3ad07961e540c58e2b085a15846fd85af166219a458d442d9ee62fd453343e58bbe2762090c01f0cca112c26980a3009618dc22c983f07ca0fe4090851d13110486155812113124e7c605847b07da415c63f43e58a2210b41f2851d926a37c2288c2ab024226249cf847b0525134e22a801e895f0de414382c72f250f961f2916e80ff015c03f443786760bd447e42f9a09a46dc26c91b08593199415282a90492091c6188ccd07961d0417c82c919e9028e051838087cb41248d491a507ca1364592433188f6554482140a38ca6007c22a84590896012c03d85ef01460dfc37d8331086e0a9425783c327920d4448582870086149403e830100b21a947a5981d110a10747e591152316411c2d2918e895f10dc00f85ef0ca601ec1bf86fb014619941e5902f079e0a1c021807d045e1052200ccb714064d8a198c01f0bde194c03d837f0df6028c332845508b2112c025863706a610dc1d682a5095e0f0c9e4835112160a1c021807d06622d4c87288cd121227dc40f8a3f0f92203c1958167080254cc51d44af86fe17bc1e5807b0df60a1c021807d2ce20cc402c82f502d6372a21bc01f0896012c21b804300fa2d4c9cf8988886f028c14343e5a3521d648d240a38ca6007c22c844b009601ec2f7828107ca0dfc996971b0df6092c126895f1c7230c4332972f110e028c35e83cb0f664d8c2a0820503fa03ac4f5440588ee11e402d979287e33b1476e84292ab50f96025932d11a90e6e77b90510842411a195c6e902ce23cc28e42cf864e4082135c039006a3eca0dac1b507e1079e0f38db916f5094e07492e109a642d20d1cf3101fa3f52074d0bb25ca1334979404fa18a4c2c26992fa8097007c2ae84f309fe012c074837b07021bdc195806102a606a4263804908aa17bc2e68ed908961164329804f17ce0fb4135404f80c2586c4538e1f00f61af402785d507da094c42d40e981d2012c00f855d09e613fc024807b2b56173476c844b06f6055c6b1857b045e1bdc010812d059e1af41a88c31114e094474d40e980960e02051c3e51861017e79b8f3109963cb2025c01f0092012c02f813102ae32a41e187292fca545a02fc04b054a007c22c844b009204f41a98c690aba13fc0d181530386072c05182870756017cbd940a380f64df421b405f80f608e41d5846b080a) (ReplayFast.packedGroup 6 0x152434d8d9a8a93168c57b8ed501961224383804517ae131c267854895ef032c38384890b4611ac4c9882d10e201145eb8b95098e1354adc8eb08913097c0308e908197032c244871f842207fc5fb448994c20f4406583ed0b4611346cd83f30f6e1f0410887af15ee115cb0a8d8126c636343aa84888197032c02684ff0a81032e2d187af0f7a1c7c02284ff010a57dc0e88c45019601f2530c7c10f5e1a8234dc3131ac9168e2d183cf14c23a042d195ab1bca03243e087af07a231346b4842707da1c1c22c869a94c301842d1c46b04720134ae6828482b301140ac85a30a491526adc8ea4832b06542a445a3822a044c2d18a611941195627f8084819713fc063822d07fa17042dc8b350caa0164b1c9685157a38b473c844901952cd627f80411d0e2cd26a9cd5309fe0ff42dc8e870a7201046eb85109aa71494b164d47949e015c6504d4189c615021c3c0d1070d34c60cd8e4f074534b6076954a901f04bc4074d279ebe0c4c79c4d21806a57b2681c0351a5a5a625b8c4f90dc526a609889a92a2d11be0a2846e86e71ea419f83729177533445d46fda9ca552c5b8452b8dfa14aa1f2c5f109fa22320fcc3e503f244ec8978423226d2f9627e80b287cb3c7c5f2913683f307e489e95b7227107e60fc83e497cb10a489d43e5864644a20fcc1f9064e40da0fcc1f907ca354c35981d11f7e17a4030825f241e03d4a9343e5835207e60218327062640dc6b191208393012427f94d4807747fc90881f9039248448ff8d41242247fc69091e90076010c0fcc4291e9900ee01d90eb2422099c2ef91ff1b9210a47a6920907ca484c5f296a72d3241ac7f3962d025a07e25f2d1ff242210a47a6865500760a141f2921322ae1a2c87585f904ce177c4128829104e4d7c41893910fd21ca49cc8613224647cc381823301420dfc0c28f66896b01049a8403ba422455c1388be523d2263420c91ef0c0a20b44388d0301ea12d4b09803a896b48445f284b523d133d6153865097cb2f949098d0322ae47fc0818cf497cb48445f291ef083a47fa5f2cbe523fe349c8f99157242209c49cc88d91a622382693cd0322ae47fc081844d1fcd340e6818f4d00c248448ff8d271a8310748f74d279a063d34140921122ae349c909868700ae09c43028413271257641a182b705d2211441387e71fce0a8c8e74d31a6c220bcb978c8308d2000a693d157242209c42ef8d2123d211648ff8fe7089627648f94d21a422108c8ff4d03a42210a48ff4cff8dee248a25ac4271e9900ee835803b096a106490495d523dd07260e4921099eb11647f343e5a3fe2f9422c8fe7089647cc908915700c2097c1f24be597ca47fa679c28100c107268ff841d084647bc65791e8838315ec029800f0382072420a4cebad321e8441385b32c05338e02c85351b2601f266ec61d1a5125c64b88df099b31c6c4814cc19006245265ec36b06d22a9a65ac9dd2fa114ee1c0853a99471ea46ae48139f0a06b229dc9770a7600923aed05910261d72650c28500c1327e633878498e300d4a2d963498df00d40188ee898cb097c030820898bf1c6caa04c539a4252e46d94c4594c20a1a621c0412d8130e602080611ae20a12615c5bd0b7234c24b3c2e7092230aa43ac23908d608c475d472185ce21d44b3465b8f9a196c0f8945485c30dc4170469982ce54ca28dc7210a361a62615c22100de1f541ba8c29b0de50f2611c0852099302e1b489de980751b415d8c0112e61f5469b4bff80c2046a5fbc061023d2fd65fa87d72dfd2fd65b987d116e927c627495b889df13bcadc434b869625da4d2c369134922a6a3682bb06be27c4a3682bb06be22a4b214bef8a722afe37a8abe97d35d3402549a7855e025414d83ca8d9f269c24686ce97af25943834bd192ca456a5dfc96524512cce8ad916522d613544b2477d8efa2cca5cac4c919bd2e1e10a833f0f7d2dde651917c96e357647ce825c96cb131c4b24b57a2a609dc790484f840a213a5aad50d0cfe35ba59ac5110a712cbe3d48d969657596cb1e822d1bb63952592cdf9230d1e7e3cf96668f0f1f743c38eef18dd2c6e85b832725ed2c4e38a871d1a092bde22c97f495e31a2c5ab4ae3996a1182570c5ef003d2b162fe976295872b0c214841d1f012b0e967841f1f412aee55d84291b992aee969841f1f4d094e7c992f708424b1a074c0e904a52abe3ec8d46951f0a8c1a14a6d8d0e0ba2533c68b26210e762cf839d042926064c0904494bb17e41214a55afd2304a526c01f2f6928ee0ea8e6f03891e1e3d587b30f0d28d62f2944b2d312886681983c8c5b17c438c862d185527ae3e284128b4b169457a48698e7a31ba1f0c3e110d1279ea70801e93af0cecafe8e3c939f28849c449abad8a4ae2199c33324260c4486a49a38462018c01542bf97d6304c5908b9d057e510a4cfd2290ba241e2139c2731c4126762dc984c922315bc488499987b214ca4c1c4e30275237646e92bc930341442138ef692ff109c8f1497d92fa3d242118f3c92fb10a421291e4926b3e4c1898f42922b11fc18e8eca921b007c1574907a4aa41ec0d98fec8ef309c43bc4903af3e09c46f148f3adde3e9a478d30f11cf0c4c90248c7a4060c4c98548a989062efa453ce83158a3a2a43ac60d17ad0f86308860f07c121a64ef8d7290a33e9c1938f06909f)))) (q (q (ReplayFast.packedGroup 6 0x38e00b8988813b2ffc5398233013a1f8c10a816b12e10316aec8c90813b0f645ae853e80335164153809d0032046a04ec6291db60a9c152846c80330314314853900320272062c6290022010406282a0803308b400c80e302e6127204ec2a7045a18a414982a50ec213bc04e4293995614e474382a7287e5dbc299972f0271065e31482330bda0a940a3806100f2199415382930502065c3d887a70f661ab437582490c0a2b5c1e383d5056208b423689a10e9256b429c829b13310f560a382a500c201e403b86650bda0a4c14081970d5a1bac12483c72b6e1ecc3028c5d0e56097c0328443002e129429c84c709ce14441ea8a8309b91446119958d2bd2030a26ed719177e0f4c2c044a58bda1ab43758ac10d5a14d4a9c43d58d7e18dc29c84c70b8e0da45e8855320960f54b594443828e018433285ed05260a040cb86ad16e20f1e35693d12a710a4e2f682a70c52051c0308077054a08cc09c8ca1089656dcae795c306a629ccbb782931b2621042974293afb614ac2c88292832f051c1528197089656dcae795c307565f6c00b8292832f08e423585ed0cca065c37585ff0c0a54e43a3896c832f0a940a38061047211ac332807904661abc3558197052a0a5c16387230fc61c5c73080ed28b22c5410141978d561ac42e2814700c201dc03c825d140a60220a3c2a7023504e600f8ca0804b280c1ab4017828e04e400b806100f201dca3680c92ede29cc30b8ca12e5e065cad783fd195616e415782b504ba58fc252885b004a14c464889231c7d00967438024832f20cc1fb81970f521ec437c8bc1060703944f64197ae2e14c20a3c139002e018403c80c92ede58a430b8065028e0f1c37a8303032e262c29a87a51c5e1b9417f81570a9e1e9c38c8e7707962352181c061078e185c37a8139002e01e403b80c92ede56bc1fe8cab0b720abcb1c85330a220c0cbfc43c7802e0dfa0a3d46d01925dbc15d85c102c61b3cbbf9353075a059441983c7180104e6030946d019204e45268a888273018403b80c92ede29cc30b8147042e04e43b682af283e02843198d751d2e2c4c2a041398c2e0324bb7806100ee051c10b8065027214ccb978284857f3a5c2a041398dea04e474342178a5e14b43008410828f005c030807701925dbc30b81471152085c15f85a305090afe28f90be842f005c45480e518b642fa0a3c76d1265005e030807728da0324bb7861700ca1c04c048235002e10441a785b90b8a0de40a3854107fa1b042974147846a04e60cb8c02802f51b4064976f0c2e1c040309809046a01e403b82bb00ca5454718849702721aec4fc86e5023a005c10b89730d820fcc71c95b709ca5d2c1bc8c67139e32aca828443056a157c14783ad057e051c26e88a1103a205c0dd81eb2c910afe15f8481091a2fb215fca55057d1b06499801f18620934b484617894a1646032946d0576185c36e85910d811b7611194531022218440688a302ce5b4ca41968d0f2659845fd46c1a8da35aa2c8d46d00c201dc30b946d0576031c11680650446514c40888612b4225ec2c883c91c59185eb13848d17e516ce3a186ee894b51b44b4440b88b2007a203cf0708463bfa051c10d01460cae8d191b308523cba086c67b08ee102c1ab84a5195e0cac20386050dfe04322b5c5df0bd64a7a086c01f0219129633d847708160d5c5279782865719ec23b8357094a0cac041456792ca488a2a1c3272575129633d847706ae324c051936301d6102c23d85c50b8616e425285430ace3a2c36e821a8acf19749fb801e8a87170c33284a7856a39d415744a58cf611dc1ab840b149d0cae3028284814719ec1ab847b014651b41f640a3a8da19ec9b180eb08ee101c205835708f6150c25383ff0c0a12941438c9313ee28fc1a980a30d7e1f5419589088147170c14380a312be293c74544a78cf60d5c23b8605094d150e33d8477080e14fc33d8477080e18141ff835708f6129651f84a5094f043414544a586a60de451b89090bae5c1c6a54243aa1a1814aa540f9a17603e447c4101abce4dcc69040f9a176434c20e90a701f23ee46228f0b00860324a5640f9988a3c2c02190d301f2097c133961d205903e685d80f9215e434c2ef89d920a903e622590d501f2112486740f9a1a6318486990bb0d0a3114785803500865a6420e87a1104a20b441490a70b6a187430c8617106222443ff888f2722016481e8643046602843a990cb0056048c07c83fd0b72574caea85172186129c2b384a281f316d42d984c709ca430c2a184a3094a11a428b856b0ac6151c24a94e5016203e4080902d000a1b0412149b3811a5a644d9861b18e215ac51a4c45988a434a001c8d911c24d844178003190531861389054989b097c0304c45885242ea613c30700752f5e2e69834972b38bc1bf42018a4a08023ddc6f91a7119a667b83271d31076e10281fd03b5104e9c486692d2108c62f680630c0a104c29184112bb608c438b87bb0baa1ab43588c270cfe23da4e3c501016526664e38998965b2cb4c154b358ae2395a34dc4271f11168eaec8dea89a7168c26992568b47168c92484cf2451168e99884cb2449152605e86ee891359ac4b240cb809a1524b6385492ed6032c383848918c2168c34d8af700760c2c7024af7899e259234dc0cb18c2168c75883131b6d15260658c610b46) (q (ReplayFast.packedGroup 6 0x190a2c8c9df16e901360268590902b0134b7946b3809a1aca3c3c04d0f0d20360268b868fd301344f547c5809a2d523e1c04d16551f060268a3a873b01341ce462d809a18b23dfc04d1029071602681c488db0134236469f809a1a7a3dec04d1d7d129602684a48cb3013432c47bb809a27ea0e3c04d038d0e9e02683a68f6f013477646db809a1b6a3b8c04d0ee11ed60268dc48ef701343bd47af809a33423d3c04d19d91e960268cbe835f01340d7479f809a1f123c4c04d0f851d1e02687468ec301343df4093809a024a3a9c04d0f691c8e02687228e93013473c459f809a167a25fc04d097d10560268414871701341c54389809a0e2210ac04d0429083e026820e8b5f0b9c2499484827304e467e45618ac2528c2d78c110ae2303215cc4d705711ca6183831b20cd068601094d30dc20684223471f89fa527a387c31d01f103ce0268a8d004203ca383c22129251bfe7fb8a2f09222dca309d3d50c2519be5e7860d091a1e7a256c011004212b225ec011097906f645f8819117a214c33781bc86071b4c3668302897b008425e44ad895a2f9a0c7c571031d1be629a89ce8d4314d437a953a8a330514ba98d3703d6019448297a686fb14641be4699844227ba341c1670fb65d4a337cd35294119a61378f0688d70a546e743d184be018478643cf8cde565a149d089210a0f3c1e69081052610746579082879f10a477e43cda112108c84243a3a6be20c439442b989aa03e2145c3ad052509a60b394f30d310846168843b2a6d07fe110942b2a65075e14a83a3040a22ea08fc5e50bbe46fa065c14f14f50146ad885bd2b7901360268051042207fc0eb811d0196047c3e0826918aa005a134c26900a213f433441d783ae0f443e0828b0f5e1a8448483cf146e0594134805108d608e43db82111106013427b84fd050a0a1c1a9800700ca32bc3c2847d119a4e7cb8e428b87a2075c38f8a6107d909a60eb821103fe0f44530826917ee0fb2134c269019229ca134c05108d608e414383fd0b76010c65595af07a21edc1e687c10f5e1ef49be82a1055e0ab422b80d112d5075e0eb870e84cf354c32a41d79952359402895cf0626366a028c46b00a208e4650826880a3075c028801f0d0611ac37c85f90e0e17741e78267131a209c3f495c10c2501460288d950e0e325437c85dd08d60f341e882af056a099c4c695e9105235f49c886fe84d3014437c8707084e3122028c1d70e921be423582690bf21c1c2ee83cf00a21a1c1bf87030c26235c417899280a31db437c83d1079a0144af4846b04d21c1c2ee8ccb1ce631c44b282b508ca053c2638d671a2909063b682ae80a301441e7837f08d61be42fc87071326209c3f4805104d2177438186130d062432028c2410df211ac1348239050a0a2c6a48c9b01be0ae4028424186a61d22028c24100a237523a4c46b04723284145c46b04720f44145946d27560fb20ebc0a503ad1cd63b682b48e1f335c3878cb1064e366a387c3111ac91bfe63895b32ae51bf64b284c71acd1be637c8ca91b861bf402689c7060e379237ecedf0df232a41898dc28df3343c37c8edf19620c446e146f9864e343a29bc51f0a6d075e06581d68dd71abcade46dd8a3e5842367ce9f2bd11b0665b84788d570f6473046a389e21c3a32bc71b1c2518a6aeb81508bab51b454a4397872e175230bc04f09b2133497f4407a14a5dd48528429080d174e27385408b4706141a8459186f2396465f458186624e7a2a9c0611ded14c68848d8a8a5b2b642dc95d485ff34749ba82fe8a57032c6ee41958e6a0652288c5e51365070606581c089df08cc65a43978ba60e5a26ec0cb0f11068e2b681a286e71ee41b944bb86f2018204cc05b01310cde1e4833689731edc25d44af8cae2b8200cd46d003112967438d04893b13f4764449b9a762b1a236c6a3051905a61148168888712bc146412185c604821f0c8db1bf9026e01f809a87ab0f4461d43c7a0ae0a321d2c3cd07490e9e1168b8483bf058c0ef4335846a0cd21cbc5c50f750b4621d8356856330ccc33429381920892129c6d530cd0896a3682b500320aaa0d1c22513e5065e9d296a682e70124279941a828f2aec1294139827248dc20f8f5a827310742148f52813b58fc1454019828e018403b80790cc60a9c1528019032e18a411996292ede027437d9809159e242c9ba8173003e04e4b81839729ca57a4bed801682e711541fe958f1ac6143a04ec2a72ede018412f8663054a00640cb80f50c5202746508139089611541bf85cd06ae005c80692e924f23d84973409d99e601840608057072e005c073809d01c75e4caec8c5c813b08cc12189ed058e216c37e84b90345006600c809d054e493200cc09d0032065c07182c70cfe0a9409c80170caa2622071c09d00c203941688cf3048a0a940cb82950bf503161f091668187148c076409d832e0064152809d08aa007c9d98382813b0a9c5ff82a70236027465080c12ede58a41528019032e18a4061849b0e86358c15083a70f62319c74780c48187027415281970705027615282a70032065c570801f0896046c5ff80c107fa195404e8ce32fb6038a04ec2a70cca2b8400f8bff0182112c119811b00ee2b640618019054a19545398197013a1ec43d387b3073a235204ecae1003e0a9c332862900320a9432a81970139) (ReplayFast.packedGroup 6 0x623a047c99d082102360468051025601cc0db850703ea02340f483f308c207a449d8051025601cc0db808d127e08f449b808f113620bc4aa8219084e24bc4ab8d1304be5a620fac94b0262255421382d883d304ac0db83ff047601440398b271296141c49495c500a21c6c1828948836f04ac039808d00a216642cd859703d224ec17281b704761e04218893719be21ac448849f0942369435281231296382499c880b0a024dd4ac68c1c836f0b944a8808d127e16642cb81b703e910c627a86af19f10b964a8808d099224dc494812b00e6014435795bd125e131c099841b05b356944ab41e9811a0fcca27412b927e023401b85990b2e07a449d812b12a2135c3a688ac825724a40f48955043224bc028812b126e13b404686af07e6147caff84608433106404641e983d225520fac4b50aed07a60958937011a24fc2cc85970bba07a44a884d703660864b1941e9811a01442f6877f09da351420c8427125224bc4ab871702e7016428f896f0fd104ae49f808d09a2623c44a87f110f622cc43793cb127616642cb8ccf1272113cc488950811b24fc02889592b9e17c4039895502e656bc9a98957002610844948277125e1b7449b808d12a21154224812b1275023626681b30b32165c0468577127222e4225882f2d3224ea0b9c0510b32165c263850309e22544c4b8936825724e42ce843526c22364440882f10021e8c0f481f50f2e1794b4c89b905ca4e5a047c6a902560b62028c051126224fc0b9808f086224dc228895909b65dac039445180a224fc22b81728863133c218408f82e6014449f808f0863115c4ac408f82e624c4047893b0bc2014449f803d07ea21ac9b0843108a224e20b9c931011e24ec4a8817308b6256461b84b5916a21bc66f445b80a224fc4a88173011e24ec498844d1b3a24e20b9c08f127624c43aa85e100a224fc26a895912aa113449c863d0d0e256a028c08f126224ec0b9895100a20c9c039405192521d542d6895909b224dc279845b00a224ba22dc4d9126e1d542d6895909e657244aa842112ad05ce498808f1276136449b892909c605cc4ac845b127231b4189894a88b717842ce84b508b505ce22489390b3a10d4440880109b224dc01a83272b9605cc03944d989b225642c189390aea11244a845838b3a10d443e87f1096a30d226cc0371a8505ce0d48172896b178443f408d811a16742cc98890fa510ce32c93f8811f13644ac86d700e616742cc8611011e02342198881100224c42f3845b099e00dc494893712b6160cae58957035212d2047c08f127d184630889388daf1364308808f0dae24c23e9c5990b2e62423a6c86f0366224a36bc93f127225642f384db08b51366308808f126217bc49f893909b211544a844d98b32165c667887d0fe222d436b807309b2624236bd5b109e6131c61a89368c23023c498893f0c22112c4ac461192aa18444658873105e1f9c4ad4611889e25422d6c5990b2e232c26a98128b07023466793730fe5116e66788772c65114e138896487ff01ccb638928811f24c4153845308b611644a1893912b2254404784d526c221ac66f436f84de08da045c08b011a07e21adc22730a106ae772835b056e1b5a0c3c36f19ca0dbc072959514b62e745d183ff0356034c1b780e52b2a1d342c18b3d0d7e1f8454f83bd06d25884b2c8b9b0abe2c440c345838f9e039454f81ab147a0de4a718b8087ff2e8c57d85710f9e162454f436f953e0da41b743fb80de088446088c310224d34a85437783e21c1a1b7c0e5147a24ac5ce4363803e0ad20d5cba1153e039451e806f04420dbc5c88485173a06ac1b187d30b5a353c59d88c91976219c661858317450dbe45d81ab973e2e845ce80e5147a08a454f854100de36ac1ff81ab07f62e64a8a8b808357039451e860d0452123c1b781aa86c72e845ce80e5147a249c1ff83631702184403882290fa62a7c2a0837726de54545cc48bb973a039451e8ba1091e08343398cc311b50a2e02c83ea81cb51b414580e50dae2a7c5cf8ee506e222ec73546d785160184064924c8cfb2b240a28b2088d703245ff40e585162cec5af80e500c25f242358a9128da1b5cbb9446b87762bb2181c36906aa2aaa145c28b117e03949ee88bf08d6091c12488f901ca034cbd8807919e60c0c06482250cfa0f2a181c30312463a1c392467da8c20a5449e8c7d055e4f34618446b91f222fc0698905050e039416582950032323c33e87b30de611ac15883cb298511ae07282cb191e24cc064846a9267543400b84bd0dca323c33e963900f2021407282cb052a1bcc29c974b1cd22afc25b89b51db911ae2e6846b04492416a2c88be91f322fc07293dd117e23e4122837f159a525c122837f010a2b3407289ed0a8241dc4a383270d62494a47cc0d3117e323c3dc84bd0cfa543456685412dc201e400b96392e6259745648b21182a243c60348db877a2e8a45dc865118a22ea0dec6370379235e43288c5125922fea368b9f0fb22a7c1b488bf0a32550c57d48bf953e2e8caac8865118a51b45cf88bb925a2e7208bc7530082011408b48a9aea24132451c99b19322de2450c5e5289608da288d1b51fa646c4288919c90b74e449cc4833ad860a122d4c5a901f22076188803a8b530c4c2d4461781f623ba027c617009e03e426590bc90330cec72c46458c8a))) (q (ReplayFast.packedGroup 6 0x179480a8f930eea09bc9074269a5f24054979803525ee5c346418687105a20a43d093910c3a190c8a2875b250214dc07c826901d2247c76e4537a5f24054979970d006a4bdc641882d0ff21ffc2a3868710524e4432195190d3a119c29b857325da354c5434537ae1a03fc97c92f70d0e14da07fd2f709fe03fcaef4547a02a3e4c3ba87f3000a01d229bc69d159503fe8d492f9202a5a641a9803501fe4bb2134c7ff101206cc31440ff90524e4441687ff1012209444884ff09ee139477180fe82a3405497c9699235203e49518965098e134497692e525ee54647be87030a6d03fe07c92e5024e4bcc07481b311de3214251815101ee03fc2a382688ba709c42ef8612877f0efc41f4213824e084a2d6c0330366084a2cec7770e45166e3b982148b2f41ec820859720de108c8394599ae7e0d222cbc5971df631342cc85971df641ec839841d195e41c22ccc5971df641ec07a859920fa116400c8fad2eae40c22ccd073019241dcadb80f90bb21a2c7d6859907fa33ac38194968b3341dc27b90791376238441796988b2f41ec21490728b071b2407c457591aa4ecc30f453b8fb61462277c0610c5d139e38982d90d9a1b4c4ee44d985123a22209c2710cd1077eb48824d08250776b09828482ab0a14b09828c817f08b40ee8163017e07840aa81de899b0064a1d44c18262534225ac68b0d12407a04ec67f0ca2608404e449fa8da2c341af8a86822f26fc0b540c7818e1f0a056c085045a045a045c0f5011602b224cc46f14f6053c54844718f621bd43f444659f5e0c447ef40018002191222dc2b5055e0f0c0ea87f688a33a0c1e54447812634ea15cc2b912c911160189652860b0c141574347864e4a02066c0cd2d4d084e10987fb2b950cfe24c8b3514e2159453a4305a7fa18cc74586bc85e70104a9382e38d66055a144c31b0e1d094e8728a4e83df179cc0141bf8da61b344ee8d9083430b9ca064161875a05840ad82e32f490586a5283ec82b70eec5744159a65a1dba079d3931d65037601082f30541024e079876b0f02024c3bb86d3088e17dc06e82ae81e7032422240dd8d620e4c06e802109dd024e22386b12d061e0c12980f30db213040ad809305b20d1c19f86e7037e1ddc3b586bf02b103ce04982d9068e0cfc3738253037e1ac4b4187830eee1dac35f80f30d46056c0acc3c9078a0c0400d87e928da3284a6e82891c6e3e6c4bb85a5249e183445140f38d620582049c2530f021ac40ac80f3012605860b086e081271e0407980930d625a0c3c186d90982056c1e286b106020084228846482c306fc1e287571c05056612987770d621dac0ac81a1078a1ee4180801b026a05845e541a18d6208d40698a010a75056618281bf0eee1ac43c0876b046a056419d8de902d60f1437981ef0f8a28040d08bd5283d056622d807904a606fc3c186b1046a5c0c0b5847114061b642f89497098253540ac8acc88e3005c0b591a288b75f94146430584a61e0c3588781046a5f1c50184710be21172129c1bf26ea0f1448541bf8ed61ddc22383050eee1e0ca3684470f021dac358823508b6280c4ee849f04a61c6c29c834f037e5a4437c83e9273a1e5224fc53f0a8225143cf9639069e5cbc3b743058bee0c12223c3c51a4911163c0844683431e0c3bb86b1060211140d0445b8db21b4c2a0444781e6024c3c1846681e71ac41e2830100261c7c07986b1078a0bf422382d9068e17c43bb876b046a2d04406845b093e12840c2843d1c1512861448f0f0dfd127e35883c505fa111c16c83470eee1dac40685f7093e0a244bb923e893f1ac41e282fd088e0b641a387770ed6203465040f38d620f1417e844705b20d1c2f887770ed608d45a0845b2a861bcc11780f2888f1ac41e2830100421e0c222844688b71ac42f88777046a1c22223c5f1012608d450193b708c5024e1e28092886b2594793416d806222820b0c3e904b1024eaa186b106020a8c17e816d00365a0c11a81610be2113431a82d91406034c117809282c31ac418082a300421e0c22282fd12161d5c3bb876b046a11740b08447086a0b644068347059a0a141f681591ab625dc5e844358d620c04151878308ba1114010823505fa111c0b6801b0f7218ac9db84710cf61b440c5843502d64652223c7770ed617dc5778b46834300842238b470b760682228c6b1046a119c9db85f11405034e15b80d313b9113e0088f82818b25dc062443587022674a784431850a0a3402b876487ff45541889052860b14fc38082d880a3014434c426980a209a2172c05129d90b663bb876b042908f601e8039208908eec1c93a684331f7464f41e9a4f20c8c97641b784360cec26141598cc2193cc23412b823604740738016816b031ca1f8073802e046a028c05112522554039842712b1023627386dc80e707a40464051843202d44ab805100e604ac49489370e36139c29b412b80e606dc0288e471c861c6c2e94073836e24bc046805100b224a4b9d89c7050201cc4ad894d025622644c940b5929202d4639808d00a20c6c1838317187e312c62880450a0234ca05ac929036e24bc02c80b5063601ca05ac08d00c2014428095271116056405a852a8433014449482192b6e256210cc929011a01441f28c5683eb37041a141b7925202340db81e9808e1c7c02841b792b210644aa412b89a2) (q (ReplayFast.packedGroup 6 0x11dc35287e10a35078e0cc946d16d23b9c01683fb00fa078c2258b53273e09aa0f1cee716d21c6c1fd81e3005a4df403d8caf157e01f4292871519aa51b429c826b273e54345a983eb0cf60fdc3d9830487f73b9c5b4806100ee1c5438e8cd528da12ec135962907f614d409586a503fa5434025844b087e0ad427b82af2f6a229c24e87b687f709ac7738b690e2a1c7438d81e328da12ec76683fb1dce2da41fe85bd0b763b34bb7826b01ea335429c86a5016a14cc234950d08e2530c1358ee716d20eb43a58353078a129c17e8a230042157c76283330d16190c46f888f2cb21252238c593056a0abc4d38463158a1eda1fdc385198a1a9434b82b483c73b9c1fd8b690a5a1c6c25d81e32ff209aa1fdcee70976078c5b495c312bd0f5e62e8016833300e40cc4347991200cc64e42cf891e0fecabf425980820a3210bd7672afd084e1a9965c839b1f74a72847110ea61ea0dec58d07f906de39982ed076e0e3a0d8c5c50b7a09646f04163837a1932089c18d2a3502fe1888ef6817306dc167409186ae005a019c1b1039a02fc284809102c600cc03080b9002e346a086d39f04e900ce01980bf2b6e02441a340bf821a02fc089817781a2540a089c10d039a141427f803300c2097c10940bf839a043428284f309fe0244021806100ee02fc089821703f6082c1c44113839a0434282806100ee02fc02181630362137408981150a5618940bb4347a4f21a749cf410d8526024401983470d3a04321a3c0910526005c1a3410da73e0d1a041c8330105026e23c83d708f902460e6816303620244086850307ee010c226845714062d4c04d850f096612ac65b804a813711345a987b9008613cc76886d102622e9404d4503821a02440d881cd0086058c27283f7089a3b445a9806100fa02e608a80b90c8904360d88043089a2d4c6c44091836200cc0e6804302c656dcae795c30be2140c2268b530d320434ae986d10f720242368ce610172094a048c16301220e7c73086ab131652ec6ac46b38bca33aa109ca21250e3fd494189e1251106c615a80338066112c22c804316a6089403e402596a6281403e83572fb60094ba68ba4806719743529279039a131c22c844b08aa13fc27286b3052649ec7f99273036249dc01982128d67197435246a986ae32bc23b46a5802e4e7a351cbe900491a6670584790d5e1ac442741cd80861a640e68cab14421a74351844d05691a8e149846301a236ea34cccab08ae0ad20e6c08501a20184351976f00861a8c34c8163157a08b4ad787c10e9204c400b81cc8d47010cb60469982c62af4ac7468d85260c6c8e2466989623842286c6b101261b8a196c02f0fca1fec6b0808485c7097c030902684eb09d48d142d78be21a8a13ac27505ae0b8c8d484fd098e409c28642e385ae0b8c27f868c85af0cb47a591a704ea3cacbd5832d03920b5a244c6ad0e8d0cb619690492b9e0b8a196c275234e2ddc2f8813d1abe0c448b08c5f22990b8ebd68275989a0cb4286832d22fa09d41719049098e136c8d4871b0a7a0b8c824832d22fa13448d0851f23290cb617190492b6e3b8213ac2752b6e46a41719049063e4582171c66900820b8c244832d136e0b5a334c0410912535416b4489938e1c7c13ac27522f90b8e020807d2bee140400d804105c6417a13ac3f304ea19a434c806119422a2402b91952a4e1814b97968509ba58a440a848889bb1374295469987e655ea334cd5f22c119863028ca08cb31b442a0459b8ece166a2c0c3d10b02409a327c31322a9191637281130f7518f636f85828c6b05a4a3d462196a64fda2e8c5d11eae458c31080f5019232849278ec31fd6177cb5787e7163a449441688290032223c9c892512f9e3ae4321972f115648fc23484948c4318849c3462b850a17440308f568c5306a4a0d4621a47e493c2e88f57083a32bc91945d1a49e10a491f43e787ce0b7456543e781ca281a161c99f0ba21ff20cbcd27160a03ec1898fdc823f070c0e5820e81bb1f744ca4023995e01847eb8fcf0042008c7ec868505023eec2fc82af04661b9408f8fd30a5a3f447ed976f2c52005c05a950d298620e44528fcd0caa605c21e813b01ba1eba08fd5b71fa5008e0308fd70bbe0a047dd85f900b2010c2f7844b195600647e6976f1f9e364c4208fbd07ce188400b846906ae579c3d587b30fea38bc41086a50f7e08d40b18fc31f460b0a010ccaf00b2010c0108023023e18a43158197023f008c0108caf00b2010c08f844b0c570064746411f995e018404380f504be340c08f4197810e047c030825f195e2c7c7eb86291f9a038423193dd1f9e1fbc9cc81971f5118a621f80171f9d047e65780f500c2097c7ec811f1cf5187e57891b88c273d2cb3b8687064e4be2308d0b524820c7c97945e7a9aa073220fc421083e42da2eed07d064e497229bc321064603e2134c33b151d05461168ccc81ff0c7461340f7aa962a6a028d70d202a00d497b8c8325f25464381805108ce4bb4a9f815080a35c3480a803525ee320c97c8829272260cc96d9519105a1ffc412883108924bcc1348537008603fc07c81b311de02c407a80f7000a022403e805100ae297488340ffa5da03fc2a3cd53010914de97c92f72e1a405401a8c8310524e44c1992db08924bb4979882d0ffe3e4c29b86170352195407c4537a5f2) (ReplayFast.packedGroup 6 0x2b7221cca0d091a282a179c52505e510b60288274885732bcb8b441fa5ee09d488383a32289103e2f28f1888033a042e840cb88de032a08fc11f0af50fee55885d087d719ac44f42558b520c7412a43e18e8a03921e6ccbb19850f0621384e08747187469483a311b10ed67ca8f74874f0ab40e882ae872f16ec9a9436f98ee2b521a7c02b048e2f9a090c37102410d2e191932a82270ed408941b9878206e21a0c00f0859037636a80dc806300c41b74187807a1112072c0e5030d0cfe3dc849c8663424c1044325891e196a090c22302410c36248872085bb0d4c1a542b1846618b20eec06103ba1db412dc4ff1d9909662cb832724b5095607c803b061216a2108c33f09222cb20ebc1d7219a426426490c083af613c26b8b6682df10ec258896108020fe4067845e826f2054073816f074e08b43c48438813f2dd412d825928da2de409b8dff013e29dc12d83c503ae55c42d28af5077650d20ebd46d013e04dc5bc8a33078a261c31a8b42826f027c1e2946d16f2096c57a897704220b740308b4303ae316412a8381026e58f41dd975d20d908464bb946d16f2096c57a821f11ae0f8204fc09f16c62d4412d8af528262a5a04fcb5104b62bd41d882b114662a5ca368bf516f226142c5897707020954341809f0b2e2dac2d2857b09521cec1088a8116b200442438590856351b42d78b7884b70c34158954304b65212186d46d16f229dc16e8b4300c21e62182c3bd29090ac6a36848d16f1096e1de8b7c84b32a5c5be8af50f9e418c2c441ff892201bc70d81f103fd095654b814515e909062bd80410b6507de6cc8a9483c7107c85041c586620f420e1c5f118bd06c642d8828832f0c6c18b83cc82eb21d449140ff863a2db2020c04900820044abd40af81fe07da056ca2905ce2d3a04dc341058a083a03ec20b1b09004602480110eda01040228049056a119cb63862e802351b40088041008a046c12c804907da3ab470c8651063a0a543ab89e480230104022811b04b20044024938928da0fb40768eac802300441bf807c811f17cc1cb405385ce304a00ac2e7183d004e379950d1d2d004603e8049008a0904020801300fa01240228011001e110c00a83c7265e1e944528734802b004c007804108860a1c03e8049008a0a541628015010a02bcc1a801f06c617cc02983ca802b0104009800f088660d400a407d84b2004e1bd8e810ba205d4022809b055e010402480131d0202b44018f0f00fa0fb414a950d05f6023c0cb8a311452289c92c82ed0d0e472a047c045056a003c280808f0e2210442fe82d9158105d634e809ba8da026a056ce810082012423f409b8092007c020800f0136096c4018cc1265e16e42e286030bfe166c28086e2813701f41f68049003e0104787809b0ca226f423f409b80fa0fb40208049003e3c3c00a8295054a056c2fd86472fa501f60228041023500560208049008a0054008800f036a550c04d807d044a596cb1e80ad0f3220540ea845b003e0a3474081ab04aa18ac23f840f2f2e147c0f1409b8136550c00a8011001e06d40208049008a05d4112965b2c7a1e6440a83c308b6007c1a78915002a004c007830d101606c47044175802a004400781b5009201140ba8363003e359c23341af938e4cba0bac27b008201240ba836908fd05ee52c8f4882eb0054008800f036a06acaa181e70d9209ec1f680410092004c09e834f0ca203b4078867f052a05d49c481c510161a7c2be86bb0ea2134c19287c7084e3a4c0bd842a80fb550c00a8011001e06d40208049008a026c1bd8e8107da174423f865100fa200c14a82b52a1a17ec9c086df0912382203ec09b07da012402080150022003c0da837b1d0206acaa185d108fe03b428f81d50386072c03e950d035e078e56084d280fb0dec401807c8137012402281e303aa026c23341e38082012402283630519026e0208049003e0a3203ece8108fd014e14c83d4806f03fc726402d807a00d47fe4027afb601ec36040238b9a19dc33d81f2803b05440f1801d09f613fc011952700b2014c02b847d0ce60c14650402383c6007429a802329ca32840a8801d03c651b427f84fb0609008e0a8801d03c6140407384e909fe13ec62e8c7d006e009c0988ed3095e119a00ec1e3005a01f40738023003a016404d4023805a078c03e80e70046009c01bc151005a5ab40ab4023805a05440f1807d01ce026c47f854f056258a4bb788151ede358c297804b07d63b6401185050f1e00dcbea4023805a358c7b7946d0a162a0422583fb261a00d401143fb965a231a1f5d46d29ae141c182c01f08cd0ac6016815103c601f439294d70a0e0ac400c84668563078c0a8802d00fa1c9427a80e70136062c8278ca080fb01f4a56807b013501f6077807c83c7054401681e301ce0214116875283c7054401696c08333299c30f41519dce2da40f181992b6e05442248c7d0d52078c1828ee716d20664adb8c7d2b2e1a94135428b8072165a0a8c30516d23b9c0cc95b703c600b41f583fd0b7216ec2e08c7d18ce0ac41fd826b08c6565c0a8843b0d4905461fe85c10ac21a940a8801b051505461cf81510a490fee01c80351f6d0fae0cc853516d23b9c18295b703c631f413595970d4a0faca728ca087d70f5c23e80ef27ed0c165b48ee7033256dc0f1802d1d9a112c1358ce318fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c1948e4101f2157c1758bc30e264f241bc835116be08e4090806d0d0a09fa0a8c9d30d8e0c4cac281eb0322064c492817d02a208dc03395dc824b0674531802917b22c840928bc3159202141b481450b2e0de45af8491024104960928ac8840f2bbc16c41db94c6089c0ce8637021a12440c583eb01c900a60ce8a6300a6076c07280d909221f640148ac883b7298c0299427021906760ed819d014a04dc53281ab159636ec042806d0aa506760ce821d1832081c4308811159604dc53281db1b765a3a10ec1db043a306c0e28acb03b62c8c1bc80851b762f141dd812505260f145ed421d83b62c8cb5b886110222b2c09b8a6500de08741bc8bc502ca22da10ec1db0389081e3ea81db2d622c8a0edcacb026e2994aa18c1b0f9e556443288c52afe304a0e2c0851b76165a09bcacb026e303c0e28c1b18261f6caa18b230aca16220e2c19d026e303c56583bd2ab2219440d81b9164650fc5f69673182506761b48aca82c7058c1dc4137826e2c8c56583690a76304a09bc0c915961ae41168cc5033a161c19b958f078604f460d8bdd089e57dc1b4955910c220446098b39038a302409b8bec838b59cc565410781b2041a092c18d06d208741dd816505da20ec1ee87910f26215c08940ef8f221e6c34a40eb8ca2004a03fc4590bde1154ad881e0803f03bc0ed80eb0369001e32e8006801f0924a864007800e17b400f826326a6003c09286650896071403f8e090dbe1ab41bc87a7040e4e7c23d97c2840f001c09282630cca01fc00f84551b8e01ec2f6844b1582286c05981c508b20a1c13a83ab040e1a041974263838a001c00f807f09fa13c4225828707563dfa0e2c01f000e049403d95b70bda01fc2258621273e199402182812b9e1494502849b06f25f7c4a0412b962a00ca003c007024b102c00c807f095e007c2258737023601e49a9828100ee5dbc0e2812b002e07f41ab804b0f5604945ca41c5823601e49a9828101ea09d40e28d8f21e5071607a81c521e508d67d990b72eae40e20e2c26b09fa2c6c40f808b0ffe20b43f341258f720d4411a86e505ee280a03fc65d003e01fc5f284310eb101fe32e8431024a007c03f844b19663dfa092c061038a3c5409286650cba007c25780a5038a10c41a986370eb21afc27e871b0fc6027c36d86670d1d04960e2865d1e2a0db43b6845508b219942f780a5086211c44c780072b9e049415288fd05961ac40ed8263079504961558c7f03c204921b6c4310cba071478a80a50c5e11d4332845908aa19742188651000e0a9414a95cf06da38ea23ac98f04e911c60e2827488df1de480e41c588621db432e844b273e071437f4431a8da01844f3441b8e9618f220bc7dd1af10fbe0428b370b2d0ede0378a9086db078458a435d87a2027a0bdc17b0836109c8f640c7889a11da052c0c7014a2d8454a8b73069f5d9c0d141f78d921ccc1db94c0818f2dec0529543152a2d84579940916e502965b980a516f61f340638a3104520ef40fb83ef278107de1b48a94814b2dcc05286d50fba031c0fb83ad07920f145798b4f031a199437f899516de15941ae93a9069d07de2c580a50daa610a052c0a5152904261dd820c814b162c5b9809f17ea031c51881f72afe2304408836d021225e4ac580a515e604f463d40c7882e031c5b0441796e617541b485d528125c84579954316f5031e2ea8b730fb60da435b80610a32031c579435d95e6087423a81ba869f08742b285a6857f5f0479941778de21af2009d46d02ee0afc1ae801f00250afe15f8ead05020d72009c46704a625b475691950402004c1a7435da17e094c756831706362744179834e82ef3ab41298d4702ee0d3c7568cf3002646520bbcead04a605da1a7d82f082e0d3a009c96d1d5a328419380130e365baa1a7d82f211a107484c41a183423532166d32717160b6c529425381923ab4030825f01ea094c00c82cd002e094cbb796291d5a018403b8079232a51b44b6954b18ba039cbed943f087e05ac00f8663151231f4760802b0c8e396a129d76f2c523ab4030807700f225b42338461055e08cc49080a10056094caa5943f094e3a2c46793b31305094e23080a1232a2484233976f1d5a018403b896d156a34ac1298e970aa2129400987ab0f49094e75680611512118403c896d124202846958e9717de094a166c56b192e5abc67442bf80c23ab2129c96d217e3ab4129853f0a825dbc0308a8919420afc29984ab0aae2ac215fc7a90f621ee438084cd0861094e4b690bf08ce0d74558401392da3ab4679846f2a9651b4009801f0de612f406482be802751b4237954b1d5a25b467982cd0f72007c9be85250a8214fc009803f04a6245c2718470859b25b4756937d0a4a11bcaa58eaf00c233cc1a782cd007e24843b682be88df3ab44b68cf308de1a74652853f06fe5b24338446f9d5a25b4030846f02d627dc484837f08fa5bac23f88cd1b42251451f86e90d2511fe756896d00c205ac23789f708fa5bac00f852500f633cc23f809306e6202c303884d0cb111fe1bf8cf31c0d11f675685250d7e1b1436183232b2a23344e883c505e60d141b9890b0ee2144a238c4a91a3d11be00f8ead12da01840b58c5d283e0324486853f2bd22ad4610854088bf0044a6a4445aa9626c217ac5cb05ea0a82221d5b7051910e621c848f0922) (q (ReplayFast.packedGroup 6 0x119c04783d90a9602dc4df877102663aa435542c3857a2594b9783f3098e37b46a888870a821eac3ee80e905a2164a15ec3f30025096e28a825b0a2505c674087b902e217fc16e42ab878a21a2148c67f0e7d02c6058867c84ff001c2ae427da8da30b41ba8adc84c719fca31425b8a6a581a12cc60d0c1e027a10fc44925b1026600480df0092573c04c84ff0bcd07eec1982748133573c0f4403780c60eac208843f1345002606f82e30012573c01b92ed013207ea01bc04909fe0264ae7821f03a234bc01b421f813213fcae78049195610b42a382750d3a0a34052831d248902660248d1904b213fcb6380852c5a074425f985b0236064c10f809884b3573c976800725d6178468c8f8b18d209d498680311efe20a48278651108e0adc151929505d108b62908a80843b09d434e82870d0e029210cc1c1039b0324527400981be00240e684ff2b9e332497c842d0546107a0e6d5cf25d9002606f82e3039a002410c96c70439087e23983c301ed087627f808501a2001c10e831323f90876634821d062647d210ec21d062647e210ec6bf0a9a132c35380352d3220ac4ed831311a247ec3068d0884332644004cc69000e012409881c909724ba488192df25d6176c2fc880f0232055c9c7855925ce06a48068755001200d496a8c53227e0e4c36741cd81be07340e481fb863a17420e6c6bf006d06263438274822b1d3c13d40e180821bba06fd46d002609d408a80df1a1a001c9118651054a0c5c93040df81c2045494f818904ea001c0098651052a0a5c14c80df04be3ff415b83630fce20a442382e901f63dc4140950d0b0a0e1c1e54189822a004c94f80e11ffa194407680df04be09d4911843707a6498415292a126761aca08ec1cd17a5038600980e116b604741519261022a0a5494f8275002633d468680df04be4a842ec82b71ee200c4414884714da01bc55c83b107662a1caa18ae4823b004c328811481bf004c13a80df014a09f47b84115822a498408e83212121047608e8115056a498406880410616358c8ef4115823a004c08a846708c20abc56295e91d060e648ef8311060e331c84892230f4e062208ac11d2542045400981fb04320a0460291df198e18bc18889c7212108661519131253e09d41d190f683f704540099223051a016401f831b060e42442a491de823b001c91181150026038414680592a4e086208ac0e107da09d2070c25303f6047407097b1022a00b413a846b04be4a7c6418829108e51b407a82b7013a29b426692a083f711ac08e828529ca488c070822d018257649c48d630431047607097b1022a00b413a846b04be4a7c6418829108e07eca3680f5000e243467992a108c2014c68680a121ee29b42fc82b70026174c74587030b460dfa070c0e12ee2536c3a48f7108d64a7c14384212e5e4a42070c0c9253e11ac03b946d04ea3ff4b14976f044a4f0c08e87e70e92038400984112e5e60842e1860119420644253890d25421edca8c87030fc5086618d909083f359040f5c48d0b1d076e07386a2836f0ef454c41a381b20b7c6454193800e0aba095c3cb025506460038ca0825b164c27684f90a5d04a62638041010a0574a6a9543025a23340c98191147e059c0d181291105068e1a9886d06b106460c984c7010a550c46680410322334ca6a807b157e23dc4418c79146e0d6471141938bae131c0429543119a27dc3e48cd3008253540a683652e2228dc51f9389000e034422d83972f7101360a681a3119a550c0d08e63009a27dc16486c51106392c44187d50ade0f04a0e404d898e076c0c981b7009a24620edc1a3119a550c0d08e45110506de0a6871b06d2165a026c1a3119a550c0d0814d098e0fb433288830ade391402680b30885013607c8df504321e34189804d20c9068e1a788828327220c24b85692b2a24240c988cd2a860684aca94091211064e2b686c909be068a0c8c0412b71058e10f816282a30c6c183906880b7001c0a8825b03260544193825b032206dc12d80f90bde2b64003805b0636492a02dc25b01f21154003805b0636495a02dc25b01f217bc1fe84c700b506de22c8007036e0a247f741b7800e0c9c0c9c2890b2d064612d844b08b2064480483271f61064612d844b000e06440c98327213e42a420e90ac83270a2491e419184b6112c657801901ea07e40039757051209620a8c00709b217bc6c7413f800e0a32092c14d0b05047e00382b4820f130c72980ae81b72bbc1c540b1829a5e42044c041071101b6161859680cf3bfc1888f3c80b7049c2d6405392420aba017c05b023d00a60149543024900a6564806d0052399460b812503522f645318053033a124409e83e310ba214c4e9812116be00bc0f680d901b606dc0728beb10862f0a017c3e310ba214c43288050e66089ca32810f005e019c05882ef065a0df40448390816356141c6819106f901b6531805300522f6460b83e310ba214c43288051cca04940d4822713a60674068806d029204fc05895e1062a3034ac2838d0b0e07b414781db020e5194087806706f9041e15e8912816301b40a483e310be234c42e885310ca201439981a90fb2089c2e3875f0c7618e41889585071a1fb40c98577115e22e49af8801105e0a440588107046d01b61b483e310be234c42e885310c2212c40887330fb2089c2cb81510b8e) (ReplayFast.packedGroup 6 0x1fc01b87b30cf65cfc2aa8211020a0172047c007051a024202ec00705120fba01bc0070ca64e7c23d807b26c611dc10281fd041600dc618973f00ba156c35a82110a5e1504236808e80ff1ac45ea8e0b006f18c4051401f889617bc003801f08aa332403f80b70a1a4e7c23d84c32b2a0134484401f88aa01ec2f7939f0896116400f8a03016e1ac401b401f803e4d8a01bc44b273e11ec03d85ef000e007c9b184790cf60fe405b8335006e078426182a5078632bc1f680bb050609fcaf8403787f24e7c27f81530c4200dc2504025804a014205bc00728da046c12a80b70d1a112c071895d023a13f4012c5ef000e51dc02186a500c22a24012411d8bde0ff4a3b40e3800e046ca3685ef023a0ff4071895c823b046c00380b70d1a095403d946d08b2112c15285ef07f2194c4ae834d09fa001c9cf8621051a100208dd5cf000e473ca3683f30132046c057801d05e5046e00391cf28ee038e14682090dfd030e34680b7862e0c842cb40918dfe0844237408f8c2209cc37f40798bd2103a039cd6d216d008e45382af053632b200ec0f528da007415b945900a2032408d8bff044a01e403b825f002e0eb4234950d0cfe090c0c5847b2a9634b4131829119e6152c266828f085e0b4401184670abe01cc1748849111e1254b2c8bd3023a262c4674073891a4914047819506dd008e00e80510192046c00b867f099a2ffca868cf30522098c11283ad00ca5164a3680730046023c5de8be3157205943ed85c8811f12349228ab706be2eea039c073091a4914585835f150901cea368a8716622c3424f96f68047007402880c90236005c23d84490cfe0b442668bff00f2062ca86854b19e60a44696954b0486008c246924514ce0d841b788ff131605d4a514023803a0144064811b002e11ec224867f05a22ffc03c818b2a1a152c67982911a5a552c121846904be516415b946d01ea0ba44248845111e209c24a8023018601cc29a8175026e1584a09816315c901ce2a08bd309fe0a2c6418906804751b40118bd30ba1008e4c595af0e490076064822501221c0c047805101922ffc08d807700f258a4bb780b72f6a038c67982af00e650fc073801d030a131c0c4802318ba0d5c1cf88ff087e2b9c4c587b72ba61c742fa819108924c342e98965255d0646064808f28da4c345969309260e1acc80c4023855e5ed43d586770cf6008c5f08ae3174a10fc0098e8b08920cfa0c4d33f2a9a1a845d241858192014405b97b502362ffc03980e7287e58a40c2933f2a9a51345d289a70d2e12dc37241858192014405b809117fe038c039943f010a06441bc8353075a061457384630abe0f140c44191891a02c4b3b4189a9ba51b409b9659166230945e6885917c50616064943f00a2046ca368593119e1584ad781992cb25a02071c0510192046ca3686a5016e0244064976f17fe046c071818506ae10fc21e82851d1621b4aec418591fe1eacc0b8e1708c1038e62e8aeb002502de0648bff023601dc03c9629000e00640c881891512512413f80e2812303245ff811b00f206145448091016e0644225818904a610fc13f95d8816f02440c280b701922ffc0b580510236066c1298017087e10f433095d3050a3a2c6ef419b97fe0144bb7811b28da0a1415795e90c660f0c1c99641038a0fdc1a495d907ad02460648bff02d60144048811a831351b402880c90d4a046a02dd5b700b506160648bff02d6046cbb7800719e60abc096c05128da0404af483570d4904060808050816f03245ff816b011e0144bb7811b0d161a2424180b7000e33cc25a82af0b624b74af4810187260dfc2d183d6816f0144241868b0192023c07a80b7248a3fb400c91272d5e0404480844b247502de0f58050811f097c235408b800e18fa043c2950786066ca458d3103b1014e4f284db080d0146064811b00a60b8c04c80f500a2001c00c8235010e0c6c921408780a60264171826b1906014c171809901ea037c0288019046a112c003845504d6209441693610ffe022c80790071fd23f04ae885452016570c18f901480a3014c06f82e3013203d4028901325ea42e458e85df0366275410f92f080a3014c06f82e301ea0144224808720221e7496b408780a6037c0288449013209ac1718c8310524e4404381fb200d021e02982e30132037c1358c8310524e44423882d0ffe1764028844928da03d44ea8b1d0116340c85481a90466021c13a80612c525dbc3438a6d1a521b9415b86151d1604ec2758dba80a3014c171809901ea118c0478051201e42d4bab96991a06450441480870c66211c13a8a6d056e3a2c18891f880a3014c04c82e301be023c231826b01ea320c4148847016e08d41198633014209d403096292ede1a1c53686e513b60adc0288e8b194d02de029809905c6037c047826b190620b43ff80f511de06244ed90152b6e4032047c0f520224bbc4e090b680a75ec462697b100c201e450280c907e651b411282bd011e001c140890d283e119c02980a1302e339c74588a50b460dfc3d287a712ca131c6b38dec811f032415e822500c201e4502807707e63284544808f2e5e5394302943f016e0abc3a081f4816f032400c8921283e119c21d8783136a254c09684c7030a2ac42b3408f9512032411283f3057a5cbca728605287e0b0c12081f527120064490825d0be6))) (q (ReplayFast.packedGroup 6 0x1bea129c0172a05090e00b8b368477005c53b4235802e09ea119c07b186107ce03d81f2845f01ec5ae4225802e0fb210fc017146d082e00b9594840b005c98d41fd802e28fa0fdc017121107e600b888283eb005c4fb41eb80f6280a0f1c0172e01076e00b937c83b3005c9cf41c580f60e2a0e1c07b139906ce03d89c88337005c1174199802e28e2015c07b0055065e00b8a2c832b005c5124193802e289a0c8c0171425062600b8a40830b005c50a417b802e29220bac017148505ce00b8a1082df005c5344163802e292a0a9c0171431054600b8a2a8277005c52f4137802e28ba096c017148d04ae00b8a0a8247005c507411d802e27fa08dc0171439046600b8a788223005c5224105802e285a080c01714e903de00b8a6e81eb005c504407b802e01ea073c15119e1032650e8a1f091a5972005c00b187103060a296f0816f19241e640b58066080a051d56f0e4a0d72050d4e50509024602c80778016549a01ec03d0eaa1354048405186360a4a00cc0192eda38ec1f280511ed900667b280772eda006415a4097a8da029200cc01901e501debb68f6500ee3daca7080f280ef3c747b2861d012e01dc00f85df0d0a1904470882f2d4e573c14940979eda014471d407798823c92028c033064e0c4c14981c91e75012e2f884fd0dc1009632e823a804305ec8f291dd08423cf200ec45d012e119a00bd7b100170324012800700c20a0400e800b08ce507c00b943f2a1a10ec0108ae70b26138c6f74017802e0142010c0c9004a5dbcb148061000e5ed40c9800b283e0284372892108ce0a0400e943f2a1a10ec5738e8b0b2604ec27d8dee8017002c03080c9004a001cbda80210dca08942318119050201dcbb7962900a2005c05a80e7009654341ab86771d16129c09d84eb18c5008606480250326014400e829b004203dc00b400b819200940c9800700a218cc05084490016066405b802508920324bc68061000e028c0c980a10c660a04112976f003a03d414a8e830732030409687a513d103060648025000e028c03081930c66028422480f51d0608941e297b505020304b1480510f723d9c1bf80170b9a10ec19f856081eb028c0648061004a064c1408007054203d409540b781460324030802503260a040038225016e168415040f59bea323a05bc025019208940308077000e5ed408880e1027a01440cc8281075a0304bb7946d078a0f0cac680850caa0fdc3558de10afe2a0c01ad807155d002e2248025000e018412f80c90146007400591bf23823f5c4f091b8801701840648025000e5ed4051819301421b9409186330502089412f976f00a2007407a80b721ce3f6c8e1841d006a5a6468186b30016466205bc0a3019201840128193014200740038de704be01dc07a80b71fb246ec90781b320a6038432740b78146032403080250326028403b825f003a02dc4ed803500723ea407082d2816f01840648025000e5ed40c980a10dca048c3198281044a097cbb78051003a03d48718fd5083a00d4b4c8d030d66464c005c825000a002c3819817020230f2012c06104be03240518051003a03d405b80251bce04148b491671f8a45ac342803513aa276c8af844922c9041605b8105004b03241128061018251b4225805b004a32aa082c0a3003a379c0648225075a018412f805101ea041418e8fdb2386483cb4c868510521acc3d093910e061864321844104f90416051801d01730c748e040b799420324030825f0146014400e8e6d1bde4654b978887287e02dc00c80b9084646b457b91c0817346148c48fc9230e1c1434286b2816f08e40fa8343048202e2051c0c900a2007405181051cda028c0288061151202dc082946d19420894009972f287e07e4a7285232e5e08c41038535119d02de05b810580a2010c38f801701ce17c4ae195cf2b5e028c0308a892c525dbc650807703b610fc21e86e50d56396ca728ec081470144003806105020abcbda96292ede0414ae795c302be005c0518a232a1a18cc745813b0dc9041600e8def000e0ad466d8466816f00746f740a388c2057c231401f820a0ad400f803324ce02dc003921d032e00cc0514105803e00fc01980b7295a004a00fc0b728da49f4082928f003e5db2082c1050c6e3da48ba8a210a4e0ad430d844d24e90416b258f6881e7197400f40e39442067205bc01d22e9028e6498012812303cc456408f8be2111a02ec4fd038500b602e8fe9000e00b480a808f07e6119c80680b701c50176051802d81220144082900f023600b402e83211f6501762838432805b041480780510122023c2f583f3005a097c11b8965105a21c402e82012019046e082900f0122023c2f583f3005a3fcc08d825f046e2594416887119c2017604783f3201a01740094105820a097c08dc0610121041604783f312ca135c264900d1f66402c375801281c70c8c7f940b7ad8e207a02ec4c72022023c7d9805d09ae134438b900f02e6402a051c31d2029024604783f311c9023e80680991ffa3ecc04784fd0be202447f48c5f06223f82048c31b1f65023e04c881e80ff3a8c04c81e31e05016e030825f00ca016a02eccdf098e108c8068fb30a7a134428f900a806f0a342c086fe803f19949cf844b0c4200dc9cf807b0bde11540b7801f011d00de00f8459089601ec2f7845519920ff405b939f0ca6) (q (ReplayFast.packedGroup 6 0xd6c0358c468347036436686d302a651b406981eb0abe550c1dd8973023605a60d083691c190366aa180d90776047206cc6cd0da6054ca3680d303d6199c2af954305760eec5428a8714fa29fc11487d7034623ac06c84212ad50586aa186d50109054e36987690fba1d1c3d385f70f06550c1d783bb03ce058458440e381c61f740a986d50bee0c0c07181530f4e0cda0a9c6d30d9a07ac02b80e30fba054c2af878b0daa034ca36820b034e344401441538daa1b3436980d328da082c0f58153034e50d401441538daa1b34369946d033a034c07281eb2a860eb41dd815312c62c5c11381dd0fb2122c59081690b55079e2fb8215074a0a7411741df8d9a1b4c03d40e3aa861b5439e876b03ba1d9c3d98cc301c507761d783bb161d0416103810c802f550c3ee801709024ca408241b58be213f437141ab80ae34fa03dc65d00f5036e36980da82ef131c20d416f800e59d20b5c2830e61057612f82ca802b00540b7413f988237ca09cc06f064904be22b83e50f190456143826a81c3037c4f28f79099e1a6a057c97f2415027613d86c303e9018e56f84910485016e691854080af018c02b8007015e016c331866504ea03841618cb91a760272070c00701c22fe45d5883681c3001c04ec1150519016e057806300ae197400386650fc603841429703049208cc097809d0026016c5588138825f018c02b87b50b3e04fc02d81dd0689038632e80630cca1f8c33180af00ae07d40b5827b0f6a1b0c070801300b6051a070c007050a06d4aec40af8cba06ac031823b0136015c03080070ca6198c33287e303ce02bc0ec826d014a0c5412c8622815f0a7c0c5867f288e32e412a839c80c71974031802d00c202bc05dc26b04e902be003820880c7015c070865d00c60434003812f008202bc2068131054a055c13989a9101e072c05d81b3041d04be00384c2822b077426140ad80820572031c653000e0a1402b806318fa17fc11881f3022a004a031c06300ae001c1428c6b0026016c1464063822a02b40098007050a199402b865d110e53943028063046261ec1198b2f025e07ec0fc827b264607dc166412f800e0a14b979703284e0a3413e82fa815b015c08a8007050a19741058249095a08cc0978747015a004a08ac0071d9a0a32056c007110e5cbc3288177284e0a940564057822a015c01681ab84ea19740038c6504d5015e003828d000e015cb81811501061c940d5896c80af001c041828500ae01dc13e81150e4a5f7c06182a5068625b208ac00707f6198c08a832d000e0454142824b00260a847bf4115800e04541429703049a413c29486530b31045632e800700c218bc1f980f30132045413a41b5800e0a140ef94e48357001c142824d209e1abc119419786d20b020b0c3550ba103860038285088608c40094095812a0382097c6ad18cd0496b3b82eb20a103b612180b107c20b6ca42831913bd02b61c185fb00220d043774081810219a204dd46d044901f61c0802da8da089401680ad09dd00b6016946d054e018438a871b015a08d41bd807d01d6026c14b83d10662093c0da407d86f608d4aa181e7000e06ac092801108be03441d3815d00fa12fc15a409ba8da00b4aa181e7014a1f2c15380610e3602b41a9853501da09ac18a81971d960c9c444402186260082016c2a70e2a02b4a36802d014a0bdc0b080110482055c3a1837b052203ac097819b01350586a36823528da02941538007028a59da016c2a706f651b415380ad07a2018400396750e3a1c6c1988251010a13ec075828f052a00b2056c2a728da001c1a9833f014a0c5405683290692550c0b0965c86930cfca3680a5015a0ca413f83152dc6232443382352ab2079a056c33f28da029418a946d014a0a9c0568007261902b6a3680a50fae08d407686510a6a0a540d580ad0dda07dc17b954303cd0cfe153833f28da12ec66c833110f2240c27f86550356550c36481e6832f0b9c0cb433f86f60a9a19bc7470ba10cbe68b87271b060a64117432d80c23dfa016cb15079600b2194d54b2ffd0a9ea36823518ca0a9a016cc4100590bf617d82fd00364f62153c369054d0c56173813685ef0b9c0c842a7814a0b9c17b954303ce0ef415342f783220eec153c26b04c5064e11a80a5044a027c1c089770fa20b9c15381e72a8606440a29753121e165c0b2819704822fc40c942a7844606943438594805b029400f801905ee1a2c00382a7084e182c016921506d208d2016c44b24e631d44ea802c85ef288405242f384fa5f7a176c2e702550bae5a5827485d30c2c82d40c9adb659f203dc07b079d005e00b80c881e7005c079420780f6081a041c017010500de00b8036845b01ec11642c1802e0b0206dc07b01b504a600b8128859b005c166404d802e013208ac0170229080600b82008053005c01442df802e188216ec01705e50b6600b84388423005c10841dd802e0772168c0170855043600b810c815b005c05642cb802e1602164c07b09cd055600b815482c3005c0b041bf80f606fa161c01714a10af600b8c428567005c56941a1802e06820f3c01703cd0a8600b93f68537005c6a3429180f63d9a147c07b15b50a2e03d8b18850701ec159427f802e175a0dac07b036909f600b852484f7005c466427380f632da135c0170dfd098e00b8d0a834f005c0d3425580f6) (ReplayFast.packedGroup 6 0x532058d46d018a01841e482a9005a003c06e810706f6162c05881270caa0cc405d4127801e00f4093414d80ba444430e816c824f162c12d821a818b018400e80c507020822062d46d04d60e040c980c4823751b416c4117a8da0432082d46d04f607e404e81a12f425b7a076c5e3272a22b2071d46d2c81038608b859c81b700440ab805704fa011203fd46d030205940b38bc907be058a022c0db027a038c03f80ed008a271c1468071248a026c32882950eae0c1c8fd404581320fcc06d96e7008a03449a880e112c903b604c83f3027a01fc06d96e7084e3e447c7821d00e2221c4e380e108a5038e06d80e30852108c3458071138e03449ed86551ef5038e06d80e313561a2403889c701c6272c9ed831312f9038e068865481b751b413a957b089a00dc01ec9c7007a313413380db23120c8c16e916c81b7259426382bc807b001c02e89c701a601140688655010a358c01e84c712ca387201ec0d127664f6c4e38e1d1902036c15180e3062600f488740e3938e21e206dc34b0b7e00ee185803a81a7017406986bf063a0c8c06d8ee905a63f147e381c92d8e3f247ea84d5007a25947de826509823eea06dc0d306261afc06d81c922a6035c11f40db81a60c4c18e8f2301b6097c1e8961b16ad036e0698c6f00ba5a64414939110562344416887106461afc2f2917b1bee5b1c84e8755138607bc47491851c3a16d4306851d0eba1b2a069c0d31e6e035c8e040d3ab9e55ea02ed1b500ba036428091c301a63cd419182dd22ed03668df80d31e6a01748da8091232e151c20c918681a7017406991872b9e470c02491b509fe0c4ca6a915481a7109c8df405da37e01740698b2480bb01748da40d7885209d202ec0d720a60c9c1ff805d2385035e8b4831b20a5034e8da80d320a656dc19391c281a7461c8df842304e9032e0d78d00816f29ac76540b5884e007a058c00f0a61028606b810e811b066c20a406d8b2e0fcc2e88d0700da135c04689f481130224035915b245609c402b922d0d0e51b405282851202004c2e88091110e02842cb85172d4e20a49c888251122165c9128127245a1a1c69486432a3216d43a587030946131c36f8a568007186c13880031a510226041806b9eaa01ac7a880f301123d72045c5d9036208da044cf5b0d0a01c61468209012d01ae1f98e1880c70de41228ca12e8d016e30687d100b623b447d870c80b7201c40b870703e254ca012c00f0fba5a4a00bc00f2a860094042801700c6173c5eb82d8804b02c400bd54329ba018c02d8353003a0eb401282d92cba2b74b46886311c6217442982e70fb2005c003800f0fba1c0c1c28ad503a62b2429a858b15a21e141e2872b156e189c42a87ed155a0bc41bc84bb152601c430786911f4e26b47d0402580b61c54003835300c600741d6800f0fba005c012855f0ee2596433a82b30b160e146e98ac8804b003c012405b811201ac007805a8113003c0b5892280d7003c3924063811201ac0319543011602c602b8da2811702c4611408980d601bc111801d075a005c1b4981912f101aea36806303f200741e2806b00de550c007808903b2051403d808b0482094c49a408b9e0609f43ef4089803a015c1e2802d2a86003c3ee80f10cfe5434421818b0ec2091c14c83d50be60a840cd80892ab501ae031806a80f700b4007837919fd01aeaa1806a80c700741d6848f2ee5005e031801d075a005c4fe9543003a0eb403d802c802f550c00e83ad023a0da400b965c80f7123c2d7965d06a60da405b8a8680c7550ca6e801d075a046c542806f00c601ae01682e705b62cc4580808b016d018e5428369134a0f6c0b38b2910c214d440880b103050136037837702fd007600e804d001e001c3c68ca31b16550c2af83790f0e15d2026c00f00ae105a00ec00f00ae61040079543005a02144b8400f80ae003c00e871b051a08240b080630d9a1b4c36a95430fba01343c587470126034c24c81710b2d0136007801d0e360a34104816101c61b54aa1876b0e7a056c0658292803b058403180e30da61b5402b801d0ed6013401682b5111a0b52026c6d3003a070c3b5800f00ae05840ef806301c61b54143824901b2223415a401d801e015c0b081df00c6038c36986d50fba1e2c035807b003a097c1468287009a1c4c3d383e9111a081c9ce8510803b018c02b87dd0f16077c016801d0e26041200ec02d001e015c0b081df0daa550c104801d093222a203dc063001e015c3ee878b0da606fc164828d065d01ae0b081df001e018c07182d5005a0a3416480d8803b36ec826400f80f601ac3a3873b0e22166cadb8063003a01ec03587470e721cf43698711038a1ef42cd82b5055a018400795ee80d71ecc03d95b700d6004a03dc06300f61b34369946d01a6038c36a9543010a02d406cc04d05a902d636986d507f9013602681fa80f71b4c36a83fd28da550c36a807b010a038c03187a704fa0e846bd81d700ae192c6dd868705a901ee36986d527a201ac1fe801280c71b34369807b00c501ae3ee879f2c7223fc06d406380d61da43c187dd00c608543a38e3b11fe02d2031c06b0f06038c36686d30daa550c06980850526018caa186d501d901ae0d180d92a86038c36686d302a651b406981eb0cce157c1dd8223029a25cc0d0816916025d5459883af06d21f644f193c5285a)))) (q (q (ReplayFast.packedGroup 6 0x2c203ec7db00fa085c062407d80ee124c1d982e72909002e03e800a80ef029403b8b8d03322e24114811906d619ba03bc07f00ee2e3a042c1790282052c087810b014203a203fc017033101de052819917120ef42d7400b80162ee2035c06b019e2a9c3ed8077197a0b3a035d54300ee01fc035810914f901ae3ed966f06ea0f7c464954310ce5ac4035407f891e01da03ec077001602e401a4077825a02c43e8836b00ee061446b96b080ef002caa1817a8017002c09680b1004a0ef472f81a50d0a5992005c00b154e02ec1b483de8017002c03b80c506ea04e203bc00b045232f4337400b80ee1d2c247800b041901dea3d88c111ea18343a5809d197a1c2a03ac25f00ee01d40ba407780fa01d402d809b00ee550c5d98aa306e207fa03ec07700b601d42488b01154605140904077812201d602d80750162123c17080c480eb016c1b3889c80b7016c59f40718ba200142cb405b9516065404b8493013601c404f836900b501c60ca80970926026c00b83051689011612a829080834bb40f48327001242ca01ec0070afa4f6c741402180f208da005c3bd00690016005815506a6002c002813d007a01141bc828704fe08e4010807101b2035c078853500fe0ce406e4021807a0a1c38e8715000a00444f88015000e0924123804109fe13ec63580eb02de08b414580b7058e0e740104041807a001c042804101a2072c15a4045807a01dc00380452d8e01d42334077800a13fc5ef807080eb001406880da808b00f40038045056900f6003807705ba070415a400b800a00b41c082a7000b00f4005803d04120a3403a807d2c5e1404002909d0266003c02b877d01a2034a03ac03d0412001403a80ff166501f603e803d001501f600291b9007a082403e962f230a25948bd84c90dd646b2002c201000901c6076812701b101060208071010903f6016985e81ef015c74a40f586223d12074c0d50fd50136110804c819b0c447a1407b884e35fa031c2890bb9009609580cd023a009407a806302e6046c1dd818f27ea0c7c73e4063819a04741dd80e900c6046ca19943500f6065a074c063019a047410283bb0256046ca194063804a03d4066811d0aca04aa012c11b025600940b98063019a047406c83be80c7018c0b980258256015c39d80cd023a046c01281090245018e095811b019a04741df80cd023a03dc0c7806304090336066811b0256550c1828172819b04ac08d954302e60ef4106812301ee0364b2e806380c6065a05cc36b07bd01c603887528133053c48840618a86426201bc0590399000601b8275006e0b8c226845708b2018427e84ff09ca2c6c2ef8613013238ac171844d08b20c9c85490b921621d544ed85450001026696d92f9019a03e2030c04726a600dc22c83f30be202640308125064e59f2030c3f3006e02642268457022e03a41878edc806f04ec01b844d08ae011c22c80d10e3e04bc063847b05be026c03080b9078e041201bc459089a0f9401380fd022a031c01b8045020e0a1c080844506f21012080c28704d20fc207ec2df018d02e670781470eaa2b0a030c0b9091e124403040f3844630a2038c3a7058a0a1a02ec1490fd5001613a957b01e60cac09d800500ba034c5f2883c80bb09d4abd80f3000a0afc0384005aaf60cac09d827501e601742148fd701fa04042f280d304120014828410184ea10a4195957b01e604ec0699051064e2f948e040b981721234080413b87ca009a099c259012d04a69868834813b51b404e4037a8da00da093d46d02510466a3682cc822f51b40ce4115a8da0572088d46d03410436a36827a820f51b413540f7a8da08d2078d46d043d03b6a36820a81bb51b40fe40d9a8da07ea06bd46d03f1033ea3681f4818f51b40ec40c5a8da2a9205dd46d176902e6a368118816351b408840a5a8da2e2a048d46d175d01aea368b0280c351b46174035a8da2eda014d46d01ed005600a8085002a271c28482530c5d005600380d1002a141c2848466802b0184a3695430dbe1c4cafb89c7027a0d4c016801106f256ec48d806b075a1dec1e18029002a0764078812903f5005613f86df005a0de41a980352cba51b400a8c2f17c656745e64035842600d41764029a8da04f40ce8c4f00520f9c10580f103b22224173813a80d7034408f4061ab9e271c6f74027804e01d4030806b007a2212035c02700ea035c01e883c80c3113416f8116804f045c05e806b089a011c03081330af213cc013802b0b7a10249f64061a8da113422b806100d6034413a8091112e08448d84091a8da02441d5815d02290186a36807500d6115c003878d1bea018416e82a3021a0a1c634818b209e031a035c06b008e113422b93530a1e045c19a821a80d751b422b82f904ea0fdc0ce806b110901d6041807500fb02e48b34075a8da082414680a504ea01ae079868500b90016b4c8d03241e20b400281450ff201d2030c061001e0e02030c07d00c201ac0588c2b043502c6a36807d07a202ea035c06b19f501861e4806b010a0f1403080b100fa086a030c06b0792033c1c0935300fa02f41e280850e06001c06c874b11ba08f4030837b0dee06cc1a8890b21ba03140a883b70869031684a826107ea03b443785b5080502c619d82fc80d701840588381041251b40588193018a02c44bb8061070201ac15482a30e96) (q (ReplayFast.packedGroup 6 0xb61208029801600d401b8029005a111a014c0370052000c07e40178676005a01bc00b006a00a400182871032056400182871a7a006c19d891d0d621c643d382ff0eca073c99740218006008201ac003005200cc71b800c8067000c146402d9856005a014c00b004a1c6c0018158804b000c146802184120032005c0031692002c137827110a1002e001800b00a62592005c00b00c210a406f400bad9a000e00182190069000e0058003004a008400e80332b6e4172010c00b000600940618c4d004238a2001c0410006005414d80348007002c01680330642010400995b70086015ca4f815f056a113404090c7001600cc190904d00ae049486490b3217a431485580030a8a1214014402d806a00b402280372de101160058321006e080a016c041006a00b438d827d039a5f7c02c9697016500b6005802d0b2e0c841a39218808300949ed803580ae002c15a4025801614dc019881305260c9c00f84232501002e16e800a80270b5c0078b4c8017004c0128035008256dcb5c8c4d002600d4adb8025008201142db95c30086015c02a8125012e0a041518ab32056002a02ac5df189a004c01a95b7004a010402285b7089a0c44b5381ab10521a1c9c882a3272e35548904045802600d401280412b6e5ae400980352b6e0094020805500b606ac7da80450fcd016e1888013006a0094020805502be56dc62681ab0bca5a9c41687ff008a3f94bd78073020623ba022c8292722004c01a802500820154021815f0be2015c62686872a3234a451180970e061854140804506fd0156adb85b68083023c25d82f2806b009402b8c4d00f200d4762821b06661a1c04b8281007e03e4189902300823eac15183a3129d010662696350d6620a43618cee807f0c9c40e4035802600d401f844d00810146287804f022d013606483272ced01061f982df018e010201fc013006a015c13e8f590b7a1aec1fe850f037a162c22840358026015c012800104fa0a8402a837305a212ec17d8393055d00960418012804359344b24013806a004c0128cf300420dfc63c804d05ba313429f8d7f16ca015cb968466806b0094679804d00420b7413e871b006a00fc0e680d10546245c02c85b70222030406c403580ae5f8c38d8c4d16d208dc2db870303565464b5c402585360b74010805100ae039c026827d00b6009434380e3006a174202dc70300ae039c2f28c4d16d208dc02895190049014641b8307063640fa026c02105ba0d12010c27d0042202c1ca805100ae369a010c0210027073402c80128043313402b82dd009a2da401088251062016c13e837319e6076c1bf82af067a0e4c48f83010b8a0bd4a8682b72c7214cc29f83a912ca131202dc05705ba013413e84bb2f320bec1c982af00a30734068808c809b0a2402b8c4d00ca165c04483270572495c2e88965009a295c3818d40809b237462682890b2e5a9c19380630986546492d403580ca02246268f9700da2592016c31700a10096394865e803b00741908db4803b0ba4149401787a2003602b8097001a00b44bb83812489003600b801d1d7a00340838c0a803b041c04b800d0fb20074131806f01e500761b4800c802f003404b8017013e0e0400e8967026d005e1b4809703c600b400b88d72e09005e00b8136803b00341b49543012e00740a283df03210076006836900e100360128097001a027c4bb830c801b2a4c0128097002e06dc2d7400b801a007401a800b009a259c0ba401d801a0072026c00b17610076551800b80d6002a006c035001a08ac246805b003a61fc4648867077a55649618024803b003402d856d01ca158c2af801d2a8601f41e1805d009a062202ec05b077a00342b1801d2a8601f401a87d9042e25d45508bc71539016e00e800d2a8605ec0868aa906d224aa00ec00d00ae007402d805d00d2158c2b28b0680d3003402b801d00b60174034803500ea2c1c57f856d01ca5114610807f191a2bf203ac00d00ae007402d805d00d200d4c40856f175a0394a228c2100fe32345d3406982f615c40c2405d801a015c00e805b006a1234115987f1192219c02e817b2ab2009202ec00d006a015c00e805b2f464b0a02dc00f0555007601a800d091a015c3ec807700fa00743ee800f002e0eb40c2818d013203944ca81890156321c2b288bd2866214c18487ec809b563406881e109e603da006c03502ea124400681a9006a05d4173809d132e2a8c02d807707860174072804d2ab10176068975b000a0ef48b8405b80de06a401a82e7044e1ccc1d983e310c2219442e8811100a214c383810b014207b40f880d5071e0da4177805d02f90136432880510c220441738227009a02140ff400d806a05d4173822701225e8ca20886311c6217c4698865100a206c04e87d9132e2c04248805b01ca053c364866d0ae61d8c397872d01de4e0c0a181bb0c76182405380a903da208c08780690019016e02d807701225e8c0ba803512ea2e4c58082e7044e5104432881b013a51145d481b91545016e580803502ea0b9c11380912f46510442e8853013a1f6403a805b0e66044c0c68b830dee0de417281f12ea62a8a04ecbb30123005c0ba407f806a2be4c408b96806b02c403f8035002e01fc01a806b012101fe04880c50f9e085c058407d80ee0ebc03e810d28722194462892d006901f603e80252ed2) (ReplayFast.packedGroup 5 0x2400780150045003e004800b004a005c03d40098016000c00b83f3001e005400484290f59003e00580330be2000c1438017006e011c22682a301a202f400997490492091c015819f0796003c1bf40138026001c0168311004a004c001803a805b097c00b8003006a00bc77c8f41005a00e40454035800600d201bc00b0066000c1438007055e00dcba48249058e0ac41bf4037801600cc01b8311004a000c0058033002600ee1438421209e428a01bc0250006004c01ac287002e108482791ea8067005c4af400b84be00d4002800b19b61c6c0018187190620a49c8882d10e2177c0038033054600dc188803b084e0fd40178ef502ee36ca01dc0171d4e355c66e9034806f000c0c385df002e00dc213803a806f005c7538d5719ba447a019c0330622001400184068067000c0028187190620b443885df002e00dc019803b9df23d1c26b83f4806f000c0028187190620b43ff8017084e02bc75384650c2e416a01ac005000e097c0008be500063b9c64188292722005c01f8333043603e434383131f561acc36186428067005c0018066805f005c0018f08805b005c00180cd1e05009e00b800303c9009600b800301ea3c1200cc01700060064190830b1df1008e00b80030f5a5f5421388e72d11006e00b83230075005e00d8021002e0dea00dc01b00060a34143802327b6009c012833b1a4a00040038003294a30147bf4027804a000402f40238036000c08f828c80370094001828d000e0a1c48e802d0036008c013800108ae0134028401b90320cec35885f10052024c0478d3d0dc61c643d3801b0cf21d92016c02500060a34143833b009204c400284c129aa00bc8128158804700b4001828d050e247419d800700460abc7418299058a35dc17d85bd026a4cb41ea83cb038e143c027811700060a340038128805b000c1468287067620640038023055e0b1c3d74029836a003c0254025800600a4012802d002a00cc12f83d1027e4ed41908413073500ce0068025005a001c019802900065d24a528d24805b00a4001802d027e0c8c43c402d801a009400380330052000c1438247012a00b2019c033004a00a401e8131002a275c01b8034807b00cc04d8029000637dc1908980806f000c78d800c806b000c788800c806700940148003050e30140658278805b000c29b81ad016a0062014c035005200cca8b802d03a2021a01ac029006600d4017803706f500be99e85c52a2e0974a5f802e806f000c1434035805200cc99e9339000a000c14685c504ae026c0514033805200140018033006a0cec724800c806b0084019c029005a07540198015000a04c401e8fa50159))) (q (ReplayFast.packedGroup 3 0xc0038f7b12ca131cadc83b4800f097c0058013000a005400386fd002e5f52003c01304be001c0058005002a002400888dd002e5f543c788c712ca03ec5bf84c70c52483a00cc01723ca0c4c95d40138016000400b802717fa1094039400f802e3ad2005c0010016001400a801711e1002e0008007002e3ad4013800f0bca002c0188829089a4e4403988b11389002e00080171d8a3ad4001828700165ae2007c01721a1002e003871b0cae03840144009802e27a2000c017001200040058017003a109c00c400b800a004a000c009002e002c000800f00270054775400f8012002c00b80011c51002e08f80098016) (q (ReplayFast.packedGroup 2 0x27a2004c007001209bc13880268013005c001800f16ae09dc05f4007801a0006001828d0002001c00b8eb7003e005400d400784be002c0098005002a001c004801700063dec4b284c71c020ed2004c013002a001400b8009084a26ba004c013002a002c0008018800f004c12f800b000a00540048011002e) (ReplayFast.packedGroup 0 0x40108007002e000c0048015000a09bc13888f2800b002400a8017000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37021 : (runProg 6 (evenMask 217) (s37021,get4 s37021 0) p37021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h32 h36 h44 h76 h82 h86 h88 h90 h96 h100 h102 h104 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37021 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z6997,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R Z4734 u76 76),Z7622,(R u79 Z746 79)⟩,⟨(R u36 Z1770 36),Z5835,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2634 113),(R Z6524 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3670,Z7118,(R (R Z191 u76 76) u100 100)⟩,⟨Z1004,(R Z4914 u76 76),(R Z7717 u104 104),Z1004⟩,⟨(R u36 Z2035 36),Z6023,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2855,(R (R Z6634 u44 44) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z368,Z3873,(R Z7367 u116 116),Z368⟩,⟨(R Z1286 u90 90),(R Z5098 u112 112),(R Z7837 u116 116),(R Z1286 u90 90)⟩,⟨Z2178,Z6148,Z2178,Z2178⟩,⟨(R u127 Z3063 127),Z6739,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4242,(R (R Z7526 u44 44) u88 88),(R Z588 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5436,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2380,(R (R Z6374 u88 88) u104 104),Z2380,Z2380⟩,⟨Z3221,Z6852,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,(R Z7054 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4766,Z7643,(R u15 Z763 15)⟩,⟨(R u36 Z1828 36),(R Z5858 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2719 49),(R Z6552 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3715,(R Z7138 u104 104),(R u65 Z239 65)⟩,⟨Z1075,(R Z4961 u76 76),(R Z7752 u104 104),Z1075⟩,⟨Z2105,Z6060,Z2105,Z2105⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6655 u44 44),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4030,Z7415,(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5174 u112 112),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2219,Z6234,Z2219,Z2219⟩,⟨(R Z3119 u116 116),(R Z6793 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z657 79),Z4444,(R (R Z7546 u88 88) u104 104),(R u79 Z657 79)⟩,⟨Z1493,Z5492,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6402,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),(R Z6878 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R Z7083 u88 88),(R u65 Z63 65)⟩,⟨(R Z940 u17 17),Z4808,(R Z7669 u104 104),(R Z940 u17 17)⟩,⟨(R u102 Z1905 102),Z5960,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6576 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z285 86),Z3760,(R Z7160 u116 116),(R u86 Z285 86)⟩,⟨(R Z1154 u31 31),(R (R Z5032 u76 76) u112 112),(R Z7778 u104 104),(R Z1154 u31 31)⟩,⟨Z2133,Z6087,Z2133,Z2133⟩,⟨Z2977,(R Z6682 u44 44),Z2977,Z2977⟩⟩,⟨⟨Z463,(R Z4096 u76 76),(R Z7470 u104 104),Z463⟩,⟨Z1375,Z5219,Z1375,Z1375⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6282 u116 116),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3163 127),Z6810,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,(R Z4634 u112 112),(R (R Z7565 u88 88) u116 116),Z702⟩,⟨(R u26 Z1519 26),Z5629,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2529 113),Z6436,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z6939 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z7101,(R u65 Z129 65)⟩,⟨(R u18 Z971 18),Z4884,(R Z7690 u104 104),(R u18 Z971 18)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5998,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u86 Z2797 86),Z6607,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3817,(R (R Z7315 u44 44) u88 88),(R u79 Z328 79)⟩,⟨(R u32 Z1199 32),(R (R Z5053 u76 76) u112 112),(R Z7819 u104 104),(R u32 Z1199 32)⟩,⟨(R Z2162 u44 44),Z6123,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3015 u90 90),(R Z6707 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4158,(R (R Z7505 u88 88) u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1401 32),Z5295,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2349,(R Z6340 u116 116),Z2349,Z2349⟩,⟨Z3201,Z6829,Z3201,Z3201⟩⟩,⟨⟨Z722,(R Z4694 u112 112),(R Z7592 u44 44),Z722⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5701,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2546 49),(R Z6474 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),(R Z6964 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z7015,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z4746 u76 76),(R Z7626 u44 44),(R u79 Z750 79)⟩,⟨Z1809,Z5840,Z1809,Z1809⟩,⟨(R u36 Z2653 36),Z6534,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3686,(R Z7125 u116 116),(R u1 Z199 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z4920 u76 76),(R Z7726 u44 44),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2039,Z6028,Z2039,Z2039⟩,⟨Z2875,(R Z6639 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z375,Z3880,Z7387,Z375⟩,⟨(R u26 Z1291 26),Z5115,(R Z7844 u44 44),(R u26 Z1291 26)⟩,⟨Z2182,Z6154,Z2182,Z2182⟩,⟨(R Z3094 u44 44),Z6746,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4250,(R Z7530 u88 88),Z618⟩,⟨Z1465,(R Z5450 u112 112),Z1465,Z1465⟩,⟨Z2384,(R (R Z6383 u44 44) u88 88),Z2384,Z2384⟩,⟨Z3226,(R Z6863 u104 104),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7062,(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z4772,Z7648,(R u15 Z767 15)⟩,⟨(R u36 Z1837 36),(R Z5865 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2733 113),(R Z6559 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z258,Z3722,(R Z7145 u104 104),Z258⟩,⟨(R u86 Z1122 86),(R Z4965 u76 76),(R Z7756 u116 116),(R u86 Z1122 86)⟩,⟨Z2110,Z6066,Z2110,Z2110⟩,⟨(R u49 Z2932 49),Z6660,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4040,Z7436,(R u1 Z424 1)⟩,⟨(R u26 Z1311 26),(R Z5179 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2230,Z6246,Z2230,Z2230⟩,⟨(R Z3123 u116 116),(R Z6797 u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z671,(R Z4456 u112 112),(R (R Z7551 u88 88) u104 104),Z671⟩,⟨Z1497,(R Z5499 u112 112),Z1497,Z1497⟩,⟨(R Z2477 u44 44),Z6410,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R Z6887 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,(R (R Z7088 u88 88) u104 104),(R u65 Z70 65)⟩,⟨Z950,Z4812,Z7674,Z950⟩,⟨(R u102 Z1955 102),(R Z5974 u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2781,(R Z6584 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3764,(R Z7165 u44 44),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1174,(R (R Z5038 u76 76) u112 112),(R Z7782 u44 44),Z1174⟩,⟨Z2141,(R Z6092 u116 116),Z2141,Z2141⟩,⟨(R u26 Z2984 26),(R Z6687 u44 44),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4108 u76 76) u112 112),(R Z7490 u88 88),(R u26 Z473 26)⟩,⟨Z1388,(R Z5243 u112 112),Z1388,Z1388⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨Z3175,(R Z6815 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z708,Z4646,(R Z7573 u44 44),Z708⟩,⟨(R u86 Z1546 86),Z5640,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2533 113),Z6446,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R Z6949 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3620,Z7105,(R u36 Z148 36)⟩,⟨Z977,(R Z4890 u112 112),Z7696,Z977⟩,⟨Z1977,(R Z6003 u104 104),Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6612 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3830,Z7321,(R u79 Z340 79)⟩,⟨(R Z1205 u22 22),Z5061,(R (R (R Z7824 u44 44) u104 104) u116 116),(R Z1205 u22 22)⟩,⟨Z2166,Z6130,Z2166,Z2166⟩,⟨(R u63 Z3024 63),(R Z6717 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4170,(R Z7510 u88 88),(R u15 Z524 15)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5300,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2355,(R Z6354 u88 88),Z2355,Z2355⟩,⟨Z3209,(R Z6836 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z730 15),(R Z4710 u112 112),Z7596,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5818,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6484 u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3320,(R Z6975 u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R (R Z7019 u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z4750 u76 76),(R Z7631 u116 116),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),Z5846,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2667 36),Z6539,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3697,(R Z7130 u104 104),(R u65 Z221 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4930 u76 76),(R Z7734 u104 104),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u36 Z2049 36),Z6040,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2882,(R (R Z6644 u104 104) u116 116),Z2882,Z2882⟩⟩,⟨⟨Z379,(R Z3976 u76 76),(R Z7399 u88 88),Z379⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5134 u112 112),(R Z7849 u116 116),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2186,(R Z6159 u116 116),Z2186,Z2186⟩,⟨Z3100,Z6768,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z630 15),Z4346,(R (R Z7534 u44 44) u88 88),(R u15 Z630 15)⟩,⟨(R Z1471 u31 31),Z5481,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u102 Z2394 102),(R (R Z6391 u88 88) u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),(R Z6867 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3498,Z7070,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4781,(R Z7653 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1892 u38 38),Z5883,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6566,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3743,(R Z7152 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4989 u76 76),(R Z7761 u44 44),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2116,(R Z6074 u104 104),Z2116,Z2116⟩,⟨(R u113 Z2947 113),Z6670,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4052 u76 76),(R Z7446 u104 104),(R u65 Z440 65)⟩,⟨Z1357,(R Z5187 u112 112),Z1357,Z1357⟩,⟨Z2240,Z6256,Z2240,Z2240⟩,⟨(R u63 Z3127 63),(R Z6802 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,Z4468,(R (R Z7557 u44 44) u88 88),Z688⟩,⟨(R u32 Z1503 32),(R Z5504 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2510 49),Z6416,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z6893,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R Z7092 u88 88) u116 116),(R u1 Z104 1)⟩,⟨Z961,Z4836,(R Z7680 u44 44),Z961⟩,⟨(R u102 Z1959 102),Z5987,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u86 Z2788 86),(R Z6591 u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3773,(R Z7170 u116 116),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1180 u88 88),(R (R Z5043 u76 76) u112 112),(R Z7794 u116 116),(R Z1180 u88 88)⟩,⟨Z2145,Z6100,Z2145,Z2145⟩,⟨Z2997,Z6695,Z2997,Z2997⟩⟩,⟨⟨Z481,(R Z4118 u76 76),(R Z7497 u88 88),Z481⟩,⟨Z1393,Z5256,Z1393,Z1393⟩,⟨Z2329,Z6314,Z2329,Z2329⟩,⟨Z3189,Z6819,Z3189,Z3189⟩⟩,⟨⟨Z714,(R Z4658 u112 112),Z7578,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5649 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6455,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R Z6953 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3639,Z7109,(R u36 Z160 36)⟩,⟨(R u18 Z983 18),Z4897,(R Z7702 u116 116),(R u18 Z983 18)⟩,⟨Z2015,(R Z6010 u44 44),Z2015,Z2015⟩,⟨(R u127 Z2837 127),(R Z6620 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R Z7340 u116 116),(R u79 Z346 79)⟩,⟨(R u26 Z1242 26),(R Z5069 u112 112),(R Z7828 u104 104),(R u26 Z1242 26)⟩,⟨Z2170,Z6136,Z2170,Z2170⟩,⟨(R u127 Z3045 127),(R Z6726 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4184,(R (R Z7517 u44 44) u88 88),(R u79 Z555 79)⟩,⟨(R u32 Z1411 32),Z5305,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2364,(R Z6360 u88 88),Z2364,Z2364⟩,⟨Z3213,(R Z6841 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z735 15),(R Z4718 u112 112),(R Z7609 u116 116),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5824 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6494,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,Z6982,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7027 u44 44),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4761,(R Z7636 u104 104),(R u15 Z759 15)⟩,⟨(R u36 Z1821 36),Z5850,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2705 49),(R Z6544 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3704,(R Z7134 u116 116),(R u65 Z232 65)⟩,⟨(R u86 Z1053 86),(R Z4936 u76 76),(R Z7741 u104 104),(R u86 Z1053 86)⟩,⟨Z2084,Z6050,Z2084,Z2084⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6650 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z401 u104 104),Z3998,(R (R Z7406 u44 44) u88 88),(R Z401 u104 104)⟩,⟨(R u26 Z1300 26),Z5167,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2204,Z6164,Z2204,Z2204⟩,⟨Z3110,(R Z6776 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),Z4358,(R Z7538 u88 88),(R u79 Z646 79)⟩,⟨Z1482,Z5488,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6396 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z6873,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3517,(R Z7075 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨Z917,Z4801,(R Z7662 u44 44),Z917⟩,⟨Z1897,Z5955,Z1897,Z1897⟩,⟨Z2755,Z6571,Z2755,Z2755⟩⟩,⟨⟨(R u102 Z277 102),Z3749,(R Z7156 u104 104),(R u102 Z277 102)⟩,⟨Z1130,(R Z4999 u76 76),(R Z7766 u116 116),Z1130⟩,⟨Z2125,Z6080,Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R Z6676 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4064 u76 76),(R Z7463 u44 44),(R u65 Z452 65)⟩,⟨(R Z1366 u31 31),Z5209,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6267 u104 104),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3152 127),Z6806,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z692,(R Z4498 u112 112),(R (R Z7561 u88 88) u116 116),Z692⟩,⟨Z1510,Z5508,Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z6430 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),Z6900,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,Z7096,(R u65 Z118 65)⟩,⟨Z966,Z4880,(R Z7685 u116 116),Z966⟩,⟨(R u102 Z1969 102),Z5992,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2793 102),Z6599,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3810,(R Z7308 u88 88),(R u15 Z308 15)⟩,⟨Z1189,(R Z5049 u76 76),(R Z7801 u104 104),Z1189⟩,⟨Z2155,(R Z6116 u88 88),Z2155,Z2155⟩,⟨Z3008,Z6700,Z3008,Z3008⟩⟩,⟨⟨(R Z507 u76 76),Z4130,(R Z7501 u88 88),(R Z507 u76 76)⟩,⟨(R u26 Z1397 26),Z5290,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2344,(R Z6330 u44 44),Z2344,Z2344⟩,⟨Z3196,Z6825,Z3196,Z3196⟩⟩,⟨⟨Z718,Z4672,(R Z7585 u116 116),Z718⟩,⟨(R u32 Z1624 32),(R Z5689 u112 112),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u49 Z2542 49),Z6460,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6957 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨Z179,Z3663,Z7114,Z179⟩,⟨Z987,Z4902,(R (R Z7713 u44 44) u104 104),Z987⟩,⟨(R Z2025 u104 104),Z6016,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),Z6628,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z357,Z3863,Z7356,Z357⟩,⟨Z1280,Z5094,(R Z7832 u104 104),Z1280⟩,⟨Z2174,(R Z6143 u104 104),Z2174,Z2174⟩,⟨(R u127 Z3056 127),Z6735,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,Z4202,(R Z7521 u88 88),Z579⟩,⟨Z1429,Z5310,Z1429,Z1429⟩,⟨(R Z2372 u38 38),(R Z6366 u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3217,(R Z6845 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),Z4726,(R Z7614 u104 104),(R u79 Z742 79)⟩,⟨(R u102 Z1756 102),Z5831,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2598 49),(R Z6507 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z6992,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3395,(R Z6998 u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R Z4736 u76 76),(R Z7623 u44 44),(R u79 Z747 79)⟩,⟨Z1782,Z5836,Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z6527,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3680,Z7119,(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4916 u76 76),(R Z7723 u44 44),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u36 Z2036 36),Z6024,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2859,(R (R Z6635 u44 44) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z369,Z3874,(R (R Z7378 u44 44) u104 104),Z369⟩,⟨Z1287,Z5099,Z7839,Z1287⟩,⟨Z2179,(R Z6150 u44 44),Z2179,Z2179⟩,⟨Z3071,(R Z6741 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z589 u44 44),Z4244,(R Z7527 u88 88),(R Z589 u44 44)⟩,⟨Z1447,(R Z5439 u112 112),Z1447,Z1447⟩,⟨Z2381,(R (R Z6375 u88 88) u104 104),Z2381,Z2381⟩,⟨Z3222,(R Z6853 u116 116),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,Z7055,(R u65 Z29 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4767,(R Z7645 u104 104),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u36 Z1830 36),(R Z5859 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2727 113),Z6555,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,Z3716,(R Z7140 u44 44),Z244⟩,⟨(R u86 Z1110 86),(R (R Z4962 u76 76) u112 112),(R Z7753 u104 104),(R u86 Z1110 86)⟩,⟨Z2107,Z6062,Z2107,Z2107⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6656 u44 44),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z406,(R Z4034 u112 112),Z7422,Z406⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5175,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2223,(R Z6240 u88 88),Z2223,Z2223⟩,⟨Z3120,(R Z6794 u88 88),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z658 79),Z4448,(R (R (R Z7547 u44 44) u88 88) u104 104),(R u79 Z658 79)⟩,⟨Z1494,Z5493,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6404,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),Z6880,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R Z7084 u88 88),(R u65 Z65 65)⟩,⟨(R Z941 u17 17),(R Z4809 u112 112),(R (R Z7670 u104 104) u116 116),(R Z941 u17 17)⟩,⟨(R u102 Z1906 102),Z5968,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6579,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3761,Z7162,(R u102 Z286 102)⟩,⟨(R Z1155 u31 31),(R Z5033 u76 76),(R (R Z7779 u104 104) u116 116),(R Z1155 u31 31)⟩,⟨Z2134,Z6088,Z2134,Z2134⟩,⟨(R u26 Z2978 26),(R Z6683 u44 44),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4098 u76 76),(R (R Z7471 u104 104) u116 116),(R u26 Z465 26)⟩,⟨Z1376,Z5220,Z1376,Z1376⟩,⟨Z2295,(R Z6284 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z6811 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z703,(R Z4636 u112 112),(R Z7566 u88 88),Z703⟩,⟨(R u86 Z1534 86),(R Z5634 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),(R Z6438 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),(R Z6946 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R Z7102 u44 44),(R u65 Z130 65)⟩,⟨(R u18 Z972 18),(R Z4885 u112 112),(R Z7692 u44 44),(R u18 Z972 18)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5999,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6608,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3823,(R Z7316 u88 88),(R u79 Z331 79)⟩,⟨(R u32 Z1200 32),(R Z5054 u76 76),(R (R Z7820 u104 104) u116 116),(R u32 Z1200 32)⟩,⟨Z2163,Z6124,Z2163,Z2163⟩,⟨(R Z3016 u90 90),(R Z6708 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z512,Z4163,(R (R Z7507 u44 44) u88 88),Z512⟩,⟨Z1403,Z5296,Z1403,Z1403⟩,⟨Z2351,Z6348,Z2351,Z2351⟩,⟨Z3202,Z6830,Z3202,Z3202⟩⟩,⟨⟨Z723,(R Z4696 u112 112),Z7593,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5702 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6476 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6966 u44 44),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,(R Z7016 u104 104),(R u1 Z14 1)⟩,⟨(R u79 Z751 79),(R (R Z4747 u76 76) u112 112),(R Z7627 u116 116),(R u79 Z751 79)⟩,⟨Z1810,Z5842,Z1810,Z1810⟩,⟨(R u36 Z2659 36),Z6535,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3690,Z7127,(R u1 Z200 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4922 u76 76),(R Z7727 u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2040,Z6030,Z2040,Z2040⟩,⟨Z2878,(R Z6640 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z376,Z3881,(R (R Z7389 u44 44) u116 116),Z376⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z5123 u112 112),(R Z7845 u44 44),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2183,Z6155,Z2183,Z2183⟩,⟨(R Z3095 u44 44),Z6747,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4318,(R Z7531 u88 88),(R u15 Z619 15)⟩,⟨(R Z1468 u31 31),Z5451,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u102 Z2391 102),(R (R Z6384 u44 44) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3227,(R (R Z6864 u44 44) u104 104),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z7063 u44 44),(R u65 Z34 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4777,(R Z7649 u116 116),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R u36 Z1842 36) u44 44),Z5867,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R u113 Z2738 113),(R Z6560 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3724,(R Z7147 u44 44),(R Z269 u38 38)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4984 u76 76),Z7758,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2112,Z6068,Z2112,Z2112⟩,⟨(R u113 Z2940 113),(R Z6663 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4042,Z7443,(R u1 Z426 1)⟩,⟨Z1341,(R Z5183 u112 112),Z1341,Z1341⟩,⟨Z2236,Z6248,Z2236,Z2236⟩,⟨Z3124,(R (R Z6799 u88 88) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z678,Z4458,(R Z7553 u88 88),Z678⟩,⟨Z1499,Z5500,Z1499,Z1499⟩,⟨Z2478,Z6411,Z2478,Z2478⟩,⟨(R u127 Z3250 127),Z6888,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R Z7089 u88 88),Z88⟩,⟨Z951,Z4832,Z7677,Z951⟩,⟨(R u102 Z1956 102),Z5979,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2782 102),Z6587,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u86 Z290 86),Z3765,(R Z7166 u44 44),(R u86 Z290 86)⟩,⟨(R Z1176 u88 88),(R Z5039 u76 76),(R Z7787 u44 44),(R Z1176 u88 88)⟩,⟨Z2142,Z6094,Z2142,Z2142⟩,⟨Z2986,(R Z6688 u44 44),Z2986,Z2986⟩⟩,⟨⟨Z474,(R Z4110 u76 76),(R Z7491 u88 88),Z474⟩,⟨Z1389,Z5244,Z1389,Z1389⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨Z3177,Z6816,Z3177,Z3177⟩⟩,⟨⟨Z709,Z4648,(R Z7575 u116 116),Z709⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5643 u112 112),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6448,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z6950 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z152,Z3632,Z7106,Z152⟩,⟨Z980,Z4891,(R Z7698 u104 104),Z980⟩,⟨Z1978,(R Z6004 u104 104),Z1978,Z1978⟩,⟨(R u63 Z2815 63),Z6615,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3831,Z7331,(R u79 Z341 79)⟩,⟨Z1235,Z5065,(R (R Z7825 u44 44) u104 104),Z1235⟩,⟨Z2167,Z6131,Z2167,Z2167⟩,⟨(R u63 Z3025 63),Z6720,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4174 u112 112),(R Z7511 u88 88),(R u15 Z531 15)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5301,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2358,(R Z6356 u88 88),Z2358,Z2358⟩,⟨Z3210,Z6837,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z731 15),(R Z4712 u112 112),(R Z7600 u44 44),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5819 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6488,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3321,(R Z6977 u44 44),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R Z7020 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z4751,Z7632,(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),(R Z5847 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,Z6540,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z225 65),Z3699,Z7131,(R u65 Z225 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z4933 u76 76) u112 112),(R Z7736 u44 44),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2050,Z6043,Z2050,Z2050⟩,⟨Z2883,(R Z6646 u104 104),Z2883,Z2883⟩⟩,⟨⟨Z380,Z3978,(R Z7400 u88 88),Z380⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5135,(R Z7850 u116 116),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2187,(R Z6160 u116 116),Z2187,Z2187⟩,⟨Z3101,Z6769,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z632 15),Z4350,(R Z7535 u88 88),(R u15 Z632 15)⟩,⟨Z1478,(R Z5484 u112 112),Z1478,Z1478⟩,⟨(R Z2397 u112 112),(R (R Z6392 u88 88) u116 116),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3233 63),(R Z6868 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,Z7071,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4782,(R Z7655 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1893 u38 38),Z5907,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),Z6567,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3745,(R (R Z7153 u44 44) u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4995 u76 76),(R Z7762 u44 44),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2119,(R Z6075 u104 104),Z2119,Z2119⟩,⟨(R u113 Z2952 113),Z6671,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4054 u76 76),(R Z7448 u44 44),(R u65 Z441 65)⟩,⟨Z1361,(R Z5189 u112 112),Z1361,Z1361⟩,⟨Z2241,Z6260,Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R (R Z6803 u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4482,(R (R (R Z7558 u44 44) u88 88) u116 116),Z689⟩,⟨(R u32 Z1504 32),(R Z5505 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2514 49),(R Z6422 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R Z6894 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R Z7093 u88 88),(R u65 Z115 65)⟩,⟨Z962,Z4846,(R Z7681 u44 44),Z962⟩,⟨(R u102 Z1960 102),Z5988,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6592 u116 116),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z300,Z3774,(R Z7171 u116 116),Z300⟩,⟨Z1181,(R Z5044 u76 76),(R Z7795 u116 116),Z1181⟩,⟨Z2146,Z6106,Z2146,Z2146⟩,⟨Z3002,Z6696,Z3002,Z3002⟩⟩,⟨⟨Z492,(R Z4119 u76 76),(R (R Z7498 u88 88) u116 116),Z492⟩,⟨Z1394,Z5287,Z1394,Z1394⟩,⟨Z2338,Z6318,Z2338,Z2338⟩,⟨Z3191,Z6820,Z3191,Z3191⟩⟩,⟨⟨Z715,(R Z4659 u112 112),(R Z7581 u104 104),Z715⟩,⟨(R u32 Z1617 32),Z5650,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2538 113),Z6456,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R (R Z6954 u44 44) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3641,(R Z7111 u104 104),(R u36 Z161 36)⟩,⟨(R u18 Z984 18),(R Z4898 u112 112),(R Z7705 u104 104),(R u18 Z984 18)⟩,⟨Z2016,(R Z6011 u44 44),Z2016,Z2016⟩,⟨(R u127 Z2840 127),Z6622,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z3858,(R Z7350 u116 116),Z349⟩,⟨Z1273,Z5070,(R Z7829 u104 104),Z1273⟩,⟨Z2171,Z6139,Z2171,Z2171⟩,⟨(R u127 Z3049 127),Z6727,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4186,(R Z7518 u88 88),(R u79 Z556 79)⟩,⟨(R u32 Z1412 32),(R Z5307 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2367,(R Z6362 u88 88),Z2367,Z2367⟩,⟨Z3214,Z6842,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z737 15),(R Z4720 u112 112),Z7611,(R u15 Z737 15)⟩,⟨Z1712,Z5825,Z1712,Z1712⟩,⟨(R (R Z2593 u82 82) u116 116),Z6495,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3325,(R Z6985 u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R Z7030 u44 44),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4763,(R Z7638 u44 44),(R u15 Z760 15)⟩,⟨(R u36 Z1822 36),Z5851,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2706 49),Z6547,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3706,Z7135,(R u65 Z233 65)⟩,⟨(R u86 Z1057 86),(R Z4953 u76 76),(R Z7743 u44 44),(R u86 Z1057 86)⟩,⟨Z2095,Z6054,Z2095,Z2095⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6651 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4002,(R Z7407 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5168 u112 112),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2212 u44 44),Z6166,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3113,Z6778,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z647 79),Z4360,(R (R Z7539 u88 88) u104 104),(R u79 Z647 79)⟩,⟨Z1490,Z5489,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6398 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6874 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,(R Z7077 u44 44),(R u1 Z44 1)⟩,⟨Z922,Z4805,(R Z7664 u116 116),Z922⟩,⟨(R u102 Z1899 102),Z5956,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2764,Z6572,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z282 102),Z3756,(R Z7157 u104 104),(R u102 Z282 102)⟩,⟨Z1135,(R Z5001 u76 76),(R Z7767 u116 116),Z1135⟩,⟨Z2128,(R Z6082 u44 44),Z2128,Z2128⟩,⟨(R u113 Z2958 113),(R (R Z6678 u44 44) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,(R Z4072 u76 76),(R Z7465 u116 116),Z455⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨(R (R Z2291 u76 76) u112 112),Z6272,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3153 127),Z6807,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,Z4502,(R Z7562 u88 88),Z694⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5594 u112 112),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2526 113),(R Z6431 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R Z6918 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7097,(R u65 Z126 65)⟩,⟨Z967,Z4881,(R Z7686 u116 116),Z967⟩,⟨(R u102 Z1970 102),Z5994,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u86 Z2794 86),Z6600,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3813,(R Z7309 u88 88),(R u15 Z309 15)⟩,⟨(R u32 Z1190 32),(R Z5050 u76 76),(R Z7802 u104 104),(R u32 Z1190 32)⟩,⟨Z2156,Z6118,Z2156,Z2156⟩,⟨Z3012,(R Z6703 u116 116),Z3012,Z3012⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4138,(R Z7502 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),Z5291,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2345,(R Z6331 u44 44),Z2345,Z2345⟩,⟨Z3197,(R Z6826 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z719,(R Z4678 u112 112),Z7587,Z719⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5690,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2543 49),Z6464,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6958 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3665,(R Z7115 u116 116),(R Z188 u76 76)⟩,⟨Z988,(R Z4904 u76 76),(R Z7714 u104 104),Z988⟩,⟨(R Z2027 u104 104),(R Z6018 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6630 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z365,Z3864,(R Z7357 u44 44),Z365⟩,⟨(R Z1282 u90 90),Z5095,(R Z7833 u44 44),(R Z1282 u90 90)⟩,⟨Z2175,(R Z6144 u104 104),Z2175,Z2175⟩,⟨(R u127 Z3057 127),Z6736,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z582,Z4206,(R Z7522 u88 88),Z582⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5311,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2373 u38 38),(R Z6368 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3218,Z6847,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z743 79),Z4728,(R (R Z7615 u104 104) u116 116),(R u79 Z743 79)⟩,⟨(R u102 Z1757 102),(R Z5832 u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2610 49),(R Z6514 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,Z6993,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3397,(R Z7002 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z4738 u76 76),(R (R Z7624 u44 44) u116 116),(R u79 Z748 79)⟩,⟨Z1783,Z5838,Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6530,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3683,(R Z7121 u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z4917 u76 76) u112 112),(R (R Z7724 u44 44) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u36 Z2037 36),Z6026,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2871,(R (R Z6636 u44 44) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z372,Z3875,(R (R Z7380 u104 104) u116 116),Z372⟩,⟨(R u26 Z1289 26),Z5100,(R Z7841 u116 116),(R u26 Z1289 26)⟩,⟨Z2180,(R Z6151 u44 44),Z2180,Z2180⟩,⟨Z3086,(R Z6743 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R Z590 u44 44),Z4246,(R (R Z7528 u88 88) u116 116),(R Z590 u44 44)⟩,⟨Z1452,Z5440,Z1452,Z1452⟩,⟨(R u102 Z2382 102),(R (R Z6376 u88 88) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3224,Z6854,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z7057,(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4769,Z7646,(R u15 Z765 15)⟩,⟨(R u36 Z1831 36),(R Z5863 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2731 113),Z6556,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3719,(R Z7142 u116 116),Z247⟩,⟨(R u86 Z1111 86),(R Z4963 u76 76),(R Z7754 u44 44),(R u86 Z1111 86)⟩,⟨Z2108,Z6063,Z2108,Z2108⟩,⟨Z2912,Z6658,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R Z4036 u112 112),(R Z7429 u44 44),(R u1 Z414 1)⟩,⟨(R u26 Z1307 26),Z5177,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨(R Z3121 u116 116),(R Z6795 u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z659 79),Z4450,(R (R Z7548 u88 88) u104 104),(R u79 Z659 79)⟩,⟨Z1495,Z5496,Z1495,Z1495⟩,⟨Z2468,Z6406,Z2468,Z2468⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6881 u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R Z7085 u88 88),(R u65 Z66 65)⟩,⟨Z948,Z4810,(R Z7671 u104 104),Z948⟩,⟨Z1911,Z5970,Z1911,Z1911⟩,⟨(R (R Z2778 u22 22) u38 38),Z6580,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z287 86),Z3762,(R Z7163 u44 44),(R u86 Z287 86)⟩,⟨Z1167,(R Z5035 u76 76),(R Z7780 u104 104),Z1167⟩,⟨Z2135,(R Z6090 u116 116),Z2135,Z2135⟩,⟨(R u26 Z2981 26),(R Z6684 u44 44),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4100 u76 76),(R Z7473 u104 104),(R u26 Z471 26)⟩,⟨Z1381,Z5221,Z1381,Z1381⟩,⟨Z2300,Z6290,Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R Z6813 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,Z4638,Z7567,Z704⟩,⟨(R u86 Z1535 86),Z5635,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),(R Z6439 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z6947 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z141,Z3618,Z7103,Z141⟩,⟨(R u18 Z973 18),Z4886,Z7693,(R u18 Z973 18)⟩,⟨(R u102 Z1975 102),Z6000,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6610 u44 44),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3828,(R (R Z7317 u88 88) u116 116),(R u79 Z334 79)⟩,⟨Z1201,(R Z5055 u76 76),(R Z7822 u104 104),Z1201⟩,⟨Z2164,Z6126,Z2164,Z2164⟩,⟨(R Z3017 u90 90),Z6711,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4164,(R Z7508 u88 88),(R u15 Z518 15)⟩,⟨Z1404,Z5297,Z1404,Z1404⟩,⟨Z2352,(R Z6350 u88 88),Z2352,Z2352⟩,⟨Z3203,(R Z6832 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R Z7594 u116 116),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5704 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6482 u116 116),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3317,(R Z6968 u116 116),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3432,(R (R Z7017 u44 44) u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z752 79),(R Z4748 u76 76),Z7629,(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R Z5843 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2664 36),Z6536,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3692,Z7128,(R u1 Z201 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4924 u76 76),Z7729,(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u36 Z2047 36),Z6031,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2879,(R (R Z6642 u104 104) u116 116),Z2879,Z2879⟩⟩,⟨⟨Z377,Z3885,(R Z7396 u116 116),Z377⟩,⟨(R u26 Z1294 26),Z5124,(R (R Z7846 u44 44) u116 116),(R u26 Z1294 26)⟩,⟨Z2184,Z6156,Z2184,Z2184⟩,⟨(R Z3096 u44 44),(R Z6765 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4322,(R (R Z7532 u88 88) u104 104),(R u15 Z621 15)⟩,⟨(R Z1469 u31 31),Z5452,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u102 Z2392 102),(R Z6386 u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3228,(R Z6865 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7067,Z35⟩,⟨(R u79 Z786 79),Z4778,Z7650,(R u79 Z786 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5869 u112 112),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2739 113),Z6562,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3739,(R Z7149 u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z4987 u76 76) u112 112),(R Z7759 u44 44),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2113,Z6070,Z2113,Z2113⟩,⟨(R u113 Z2943 113),(R Z6664 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4046,Z7444,(R u65 Z434 65)⟩,⟨Z1355,Z5184,Z1355,Z1355⟩,⟨Z2237,Z6250,Z2237,Z2237⟩,⟨(R u63 Z3125 63),(R Z6800 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z681,Z4460,(R (R Z7554 u88 88) u116 116),Z681⟩,⟨Z1500,Z5502,Z1500,Z1500⟩,⟨(R Z2479 u44 44),Z6412,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3251 127),Z6889,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R (R Z7090 u44 44) u88 88),(R u1 Z91 1)⟩,⟨Z952,(R Z4834 u112 112),(R Z7678 u44 44),Z952⟩,⟨(R u102 Z1957 102),Z5982,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u86 Z2783 86),Z6588,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u102 Z291 102),Z3769,(R Z7167 u116 116),(R u102 Z291 102)⟩,⟨(R Z1177 u88 88),(R Z5040 u76 76),(R (R Z7788 u44 44) u116 116),(R Z1177 u88 88)⟩,⟨Z2143,Z6095,Z2143,Z2143⟩,⟨Z2992,(R Z6691 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u26 Z475 26),(R Z4112 u76 76),(R (R Z7494 u88 88) u104 104),(R u26 Z475 26)⟩,⟨Z1390,Z5245,Z1390,Z1390⟩,⟨Z2327,Z6311,Z2327,Z2327⟩,⟨Z3183,Z6817,Z3183,Z3183⟩⟩,⟨⟨Z710,Z4652,Z7576,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5647 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6452,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R Z6951 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z158,Z3635,Z7107,Z158⟩,⟨(R u18 Z981 18),(R Z4894 u112 112),(R Z7700 u44 44),(R u18 Z981 18)⟩,⟨Z2001,Z6007,Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3832,Z7332,(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),Z5066,(R (R Z7826 u44 44) u104 104),(R u26 Z1236 26)⟩,⟨Z2168,Z6132,Z2168,Z2168⟩,⟨(R u63 Z3031 63),Z6721,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4176 u112 112),(R Z7512 u88 88),(R u79 Z550 79)⟩,⟨(R u26 Z1408 26),(R Z5303 u112 112),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2360,(R Z6358 u88 88),Z2360,Z2360⟩,⟨Z3211,Z6838,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z732 15),(R Z4714 u112 112),(R Z7602 u116 116),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5820,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z6490,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3322,(R Z6979 u116 116),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R Z7021 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z4753,Z7633,(R u79 Z757 79)⟩,⟨Z1817,(R Z5848 u112 112),Z1817,Z1817⟩,⟨Z2700,(R Z6542 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3701,(R Z7132 u44 44),(R u65 Z226 65)⟩,⟨(R u86 Z1051 86),(R Z4934 u76 76),(R Z7738 u116 116),(R u86 Z1051 86)⟩,⟨(R Z2054 u38 38),(R Z6046 u88 88),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2884,(R Z6647 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z390,Z3982,(R Z7402 u88 88),Z390⟩,⟨(R u26 Z1298 26),Z5137,(R Z7852 u116 116),(R u26 Z1298 26)⟩,⟨Z2188,Z6162,Z2188,Z2188⟩,⟨Z3107,(R Z6772 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z634 15),(R Z4354 u112 112),(R (R Z7536 u88 88) u116 116),(R u15 Z634 15)⟩,⟨Z1479,Z5485,Z1479,Z1479⟩,⟨Z2401,(R Z6394 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z6869 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3501,Z7072,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4783,Z7656,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),Z5915,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,Z6568,Z2750,Z2750⟩⟩,⟨⟨Z275,Z3746,(R Z7154 u104 104),Z275⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4997 u76 76),(R Z7763 u116 116),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2121,(R Z6076 u104 104),Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R Z6674 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4056 u76 76),(R Z7454 u104 104),(R u65 Z446 65)⟩,⟨(R Z1362 u31 31),Z5190,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2271,Z6262,Z2271,Z2271⟩,⟨(R u63 Z3140 63),(R Z6804 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,Z4486,(R (R Z7559 u44 44) u88 88),Z690⟩,⟨(R u26 Z1506 26),Z5506,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2518 49),(R Z6423 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R Z6896 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R Z7094 u88 88),(R u65 Z116 65)⟩,⟨Z964,Z4876,(R Z7682 u116 116),Z964⟩,⟨(R u102 Z1967 102),Z5990,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2790,Z6594,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z302 15),Z3794,Z7172,(R u15 Z302 15)⟩,⟨(R u32 Z1187 32),(R (R Z5047 u76 76) u112 112),(R (R Z7798 u44 44) u104 104),(R u32 Z1187 32)⟩,⟨Z2153,Z6112,Z2153,Z2153⟩,⟨Z3003,Z6698,Z3003,Z3003⟩⟩,⟨⟨Z503,(R Z4120 u76 76),(R Z7499 u88 88),Z503⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5288 u112 112),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2342,(R Z6322 u104 104),Z2342,Z2342⟩,⟨Z3194,(R Z6822 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z716,(R Z4660 u112 112),(R Z7583 u44 44),Z716⟩,⟨(R u32 Z1621 32),Z5651,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2540 113),Z6458,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6955 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨Z162,Z3656,Z7112,Z162⟩,⟨(R u18 Z985 18),(R Z4900 u112 112),(R Z7709 u116 116),(R u18 Z985 18)⟩,⟨Z2022,(R Z6012 u44 44),Z2022,Z2022⟩,⟨(R u127 Z2841 127),Z6623,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z3860,Z7352,Z353⟩,⟨Z1274,Z5071,(R (R Z7830 u104 104) u116 116),Z1274⟩,⟨Z2172,Z6140,Z2172,Z2172⟩,⟨(R u127 Z3050 127),Z6733,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4194,(R (R Z7519 u88 88) u116 116),(R u79 Z557 79)⟩,⟨(R u32 Z1413 32),(R Z5308 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2369 u38 38),(R Z6363 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3215,(R Z6843 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z739 15),Z4722,(R Z7612 u104 104),(R u15 Z739 15)⟩,⟨(R Z1737 u38 38),(R Z5828 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,Z6500,Z2594,Z2594⟩,⟨Z3326,(R Z6987 u44 44),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,Z7033,(R u65 Z26 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4764 u112 112),(R Z7640 u116 116),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u36 Z1824 36),(R Z5853 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2707 49),Z6548,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3708,Z7136,(R u65 Z237 65)⟩,⟨(R u86 Z1058 86),(R Z4958 u76 76),(R (R Z7749 u44 44) u104 104),(R u86 Z1058 86)⟩,⟨Z2096,Z6056,Z2096,Z2096⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6652 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4018,Z7412,(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5169,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R Z2214 u44 44),Z6167,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3116,Z6782,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z648 79),Z4366,(R (R Z7541 u44 44) u88 88),(R u79 Z648 79)⟩,⟨Z1491,(R Z5490 u112 112),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6399 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z6875 u44 44) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3521,Z7081,(R u18 (R u1 Z45 1) 18)⟩,⟨Z936,Z4806,Z7666,Z936⟩,⟨(R u102 Z1900 102),Z5958,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2774 u38 38),(R Z6574 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3758,(R Z7158 u44 44),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1142,(R Z5030 u76 76),Z7768,Z1142⟩,⟨Z2130,(R Z6083 u44 44),Z2130,Z2130⟩,⟨Z2961,(R (R Z6679 u44 44) u116 116),Z2961,Z2961⟩⟩,⟨⟨Z459,(R Z4076 u76 76),Z7467,Z459⟩,⟨Z1370,Z5216,Z1370,Z1370⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6276 u44 44),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3154 127),Z6808,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,Z4510,(R Z7563 u88 88),Z695⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5595,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2527 113),(R Z6432 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z6932 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7098,(R u65 Z127 65)⟩,⟨Z969,Z4882,Z7687,Z969⟩,⟨(R (R u102 Z1971 102) u104 104),Z5995,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6602 u104 104),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3814,(R Z7310 u88 88),(R u15 Z315 15)⟩,⟨(R u32 Z1191 32),(R (R Z5051 u76 76) u112 112),(R Z7815 u116 116),(R u32 Z1191 32)⟩,⟨(R Z2158 u44 44),Z6120,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3013 u90 90),(R Z6704 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4140,(R Z7503 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1399 32),Z5293,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2347,Z6336,Z2347,Z2347⟩,⟨Z3199,Z6827,Z3199,Z3199⟩⟩,⟨⟨Z720,(R Z4680 u112 112),Z7588,Z720⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5692,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2544 49),(R Z6467 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),Z6959,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3666,Z7116,(R (R Z189 u76 76) u100 100)⟩,⟨Z989,(R Z4906 u76 76),(R (R Z7715 u104 104) u116 116),Z989⟩,⟨(R Z2028 u104 104),(R Z6019 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6631 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z366,Z3866,(R Z7359 u116 116),Z366⟩,⟨(R Z1283 u90 90),Z5096,(R Z7835 u44 44),(R Z1283 u90 90)⟩,⟨Z2176,Z6146,Z2176,Z2176⟩,⟨(R u127 Z3061 127),Z6737,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z586,Z4234,(R (R Z7524 u88 88) u104 104),Z586⟩,⟨(R (R Z1442 u90 90) u96 96),Z5312,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2374 u38 38),(R Z6370 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3219,(R Z6849 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z744 79),Z4732,(R Z7616 u104 104),(R u79 Z744 79)⟩,⟨(R Z1762 u100 100),(R Z5833 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2632 113),(R Z6516 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,(R Z6994 u104 104),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R Z7009 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z4744 u76 76),(R Z7625 u44 44),(R u79 Z749 79)⟩,⟨Z1808,(R Z5839 u112 112),Z1808,Z1808⟩,⟨(R Z2645 u116 116),Z6532,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z194,Z3684,(R Z7123 u44 44),Z194⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4918 u76 76),(R Z7725 u44 44),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2038,Z6027,Z2038,Z2038⟩,⟨Z2872,(R Z6638 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z374,Z3879,(R Z7382 u104 104),Z374⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5101,(R (R Z7843 u44 44) u116 116),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2181,(R Z6152 u44 44),Z2181,Z2181⟩,⟨Z3093,(R Z6745 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R Z591 u44 44),Z4247,(R Z7529 u88 88),(R Z591 u44 44)⟩,⟨Z1464,Z5442,Z1464,Z1464⟩,⟨(R u102 Z2383 102),(R (R Z6382 u44 44) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3225,Z6855,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7058,(R u65 Z31 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4771,(R Z7647 u44 44),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u36 Z1834 36),(R Z5864 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2732 113),(R Z6558 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z249,Z3721,Z7144,Z249⟩,⟨(R u86 Z1112 86),(R Z4964 u76 76),Z7755,(R u86 Z1112 86)⟩,⟨Z2109,Z6064,Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z6659,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4038,(R Z7431 u116 116),(R u1 Z415 1)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5178,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2229,Z6244,Z2229,Z2229⟩,⟨(R Z3122 u116 116),(R Z6796 u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4454 u112 112),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u79 Z660 79)⟩,⟨Z1496,Z5498,Z1496,Z1496⟩,⟨(R Z2476 u44 44),Z6408,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6882 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R Z7086 u88 88),(R u65 Z68 65)⟩,⟨Z949,Z4811,(R Z7672 u104 104),Z949⟩,⟨Z1923,Z5972,Z1923,Z1923⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6583 u44 44),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3763,(R (R Z7164 u44 44) u116 116),(R u102 Z288 102)⟩,⟨Z1168,(R Z5037 u76 76),(R Z7781 u104 104),Z1168⟩,⟨Z2136,(R Z6091 u116 116),Z2136,Z2136⟩,⟨(R u26 Z2983 26),(R Z6686 u44 44),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z472,(R (R Z4106 u76 76) u112 112),(R Z7489 u88 88),Z472⟩,⟨Z1382,Z5239,Z1382,Z1382⟩,⟨Z2302,Z6292,Z2302,Z2302⟩,⟨(R u127 Z3166 127),Z6814,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z707,Z4640,(R Z7571 u104 104),Z707⟩,⟨Z1536,(R Z5639 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R Z6440 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R Z6948 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z146,Z3619,(R Z7104 u116 116),Z146⟩,⟨(R u18 Z974 18),Z4888,(R Z7694 u116 116),(R u18 Z974 18)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6002 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2806,(R Z6611 u44 44),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3829,(R Z7319 u88 88),(R u79 Z335 79)⟩,⟨(R u32 Z1202 32),Z5058,(R (R Z7823 u44 44) u104 104),(R u32 Z1202 32)⟩,⟨Z2165,Z6128,Z2165,Z2165⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z4168,(R (R Z7509 u88 88) u116 116),(R u15 Z519 15)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5299 u112 112),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2354,(R Z6352 u88 88),Z2354,Z2354⟩,⟨Z3208,(R Z6834 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),Z4706,Z7595,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5706,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6483 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,Z6970,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R Z7018 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4749 u76 76),(R Z7630 u116 116),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),Z5844,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2666 36),Z6538,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3694,Z7129,(R u1 Z213 1)⟩,⟨Z1023,(R Z4929 u76 76),(R Z7730 u116 116),Z1023⟩,⟨(R u36 Z2048 36),Z6038,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2880,(R (R Z6643 u104 104) u116 116),Z2880,Z2880⟩⟩,⟨⟨Z378,(R Z3974 u76 76),(R Z7398 u88 88),Z378⟩,⟨(R u26 Z1295 26),Z5131,(R (R Z7847 u44 44) u116 116),(R u26 Z1295 26)⟩,⟨Z2185,(R Z6158 u116 116),Z2185,Z2185⟩,⟨(R Z3097 u44 44),Z6767,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4338,(R Z7533 u88 88),(R u15 Z622 15)⟩,⟨(R Z1470 u31 31),Z5453,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2393,(R Z6388 u88 88),Z2393,Z2393⟩,⟨Z3229,(R (R Z6866 u104 104) u116 116),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,Z7069,(R u1 Z36 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4780 u112 112),Z7651,(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1871,(R Z5870 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6563,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3742,Z7151,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4988 u76 76),(R (R Z7760 u44 44) u116 116),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2115,Z6071,Z2115,Z2115⟩,⟨(R u113 Z2946 113),Z6667,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4050 u76 76),Z7445,(R u65 Z437 65)⟩,⟨Z1356,Z5186,Z1356,Z1356⟩,⟨Z2238,Z6252,Z2238,Z2238⟩,⟨(R u63 Z3126 63),(R (R Z6801 u44 44) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z684,Z4466,(R Z7556 u88 88),Z684⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5503 u112 112),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2509 49),Z6414,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z6891,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R Z7091 u88 88),(R u1 Z92 1)⟩,⟨Z960,Z4835,(R (R Z7679 u44 44) u116 116),Z960⟩,⟨(R u102 Z1958 102),Z5984,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2787 102),(R Z6590 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3771,Z7169,(R u102 (R u86 Z292 86) 102)⟩,⟨(R Z1179 u88 88),(R Z5041 u76 76),(R Z7791 u116 116),(R Z1179 u88 88)⟩,⟨Z2144,Z6099,Z2144,Z2144⟩,⟨Z2994,(R Z6692 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u26 Z478 26),(R Z4116 u76 76),(R (R Z7496 u44 44) u88 88),(R u26 Z478 26)⟩,⟨Z1392,Z5255,Z1392,Z1392⟩,⟨Z2328,Z6312,Z2328,Z2328⟩,⟨Z3184,Z6818,Z3184,Z3184⟩⟩,⟨⟨Z713,Z4656,Z7577,Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5648 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6454,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z6952 u88 88) u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3637,Z7108,(R u36 Z159 36)⟩,⟨(R u18 Z982 18),Z4895,Z7701,(R u18 Z982 18)⟩,⟨Z2002,Z6008,Z2002,Z2002⟩,⟨(R u127 Z2834 127),(R Z6619 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R Z7338 u44 44),(R u79 Z344 79)⟩,⟨(R u26 Z1241 26),Z5068,(R (R Z7827 u104 104) u116 116),(R u26 Z1241 26)⟩,⟨Z2169,Z6135,Z2169,Z2169⟩,⟨(R u63 Z3037 63),(R Z6724 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4182,(R (R Z7515 u88 88) u104 104),(R u79 Z551 79)⟩,⟨(R u26 Z1410 26),Z5304,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2361,(R Z6359 u88 88),Z2361,Z2361⟩,⟨Z3212,Z6839,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z734 15),(R Z4716 u112 112),Z7604,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5822,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6492,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3323,Z6981,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,Z7023,(R u65 Z23 65)⟩,⟨Z758,Z4760,Z7634,Z758⟩,⟨(R u36 Z1819 36),(R Z5849 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2701 49),(R Z6543 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,Z7133,(R u65 Z227 65)⟩,⟨(R u86 Z1052 86),(R Z4935 u76 76),Z7740,(R u86 Z1052 86)⟩,⟨Z2083,(R Z6048 u88 88),Z2083,Z2083⟩,⟨Z2885,(R Z6648 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R Z400 u88 88),Z3990,(R (R Z7404 u88 88) u104 104),(R Z400 u88 88)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5165,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2189,Z6163,Z2189,Z2189⟩,⟨Z3109,(R Z6774 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z645 79),(R Z4355 u112 112),(R Z7537 u88 88),(R u79 Z645 79)⟩,⟨Z1480,Z5487,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6395 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z6870,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,Z7074,(R u1 Z42 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4800,(R Z7657 u116 116),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1896 u38 38),(R Z5943 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z6570,Z2753,Z2753⟩⟩,⟨⟨(R u86 Z276 86),Z3747,(R (R Z7155 u104 104) u116 116),(R u86 Z276 86)⟩,⟨Z1129,(R (R Z4998 u76 76) u112 112),Z7765,Z1129⟩,⟨Z2122,Z6079,Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R Z6675 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4062 u76 76),(R Z7461 u104 104),(R u65 Z449 65)⟩,⟨(R Z1364 u31 31),Z5191,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6264,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3151 127),(R Z6805 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,Z4494,(R (R Z7560 u44 44) u88 88),Z691⟩,⟨(R u26 Z1507 26),Z5507,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6426,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3256 127),Z6897,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,Z7095,(R u65 Z117 65)⟩,⟨Z965,(R Z4879 u112 112),Z7684,Z965⟩,⟨(R u102 Z1968 102),Z5991,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u86 Z2792 86),Z6595,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u15 Z305 15),Z3800,Z7297,(R u15 Z305 15)⟩,⟨Z1188,(R Z5048 u76 76),(R (R Z7800 u104 104) u116 116),Z1188⟩,⟨Z2154,(R Z6114 u88 88),Z2154,Z2154⟩,⟨Z3005,Z6699,Z3005,Z3005⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4122,(R Z7500 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),Z5289,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2343,(R Z6323 u104 104),Z2343,Z2343⟩,⟨Z3195,(R Z6824 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z717,Z4662,Z7584,Z717⟩,⟨(R u32 Z1623 32),(R Z5683 u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2541,Z6459,Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z173,Z3661,(R Z7113 u44 44),Z173⟩,⟨(R u18 Z986 18),Z4901,(R Z7712 u104 104),(R u18 Z986 18)⟩,⟨(R Z2024 u104 104),Z6015,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),Z6627,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z356,Z3861,(R Z7355 u104 104),Z356⟩,⟨Z1277,Z5072,(R (R Z7831 u104 104) u116 116),Z1277⟩,⟨Z2173,(R Z6142 u104 104),Z2173,Z2173⟩,⟨(R u127 Z3051 127),(R Z6734 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4196,(R Z7520 u88 88),(R Z562 u76 76)⟩,⟨Z1414,(R Z5309 u112 112),Z1414,Z1414⟩,⟨(R Z2370 u38 38),(R Z6364 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3216,Z6844,Z3216,Z3216⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4724,(R (R Z7613 u44 44) u104 104),(R (R u15 Z741 15) u31 31)⟩,⟨(R u102 Z1755 102),Z5830,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2597 49),(R Z6506 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z6989 u116 116),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R Z7034 u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),Z4765,Z7642,(R u15 Z762 15)⟩,⟨(R u36 Z1825 36),(R Z5857 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2718 49),(R Z6551 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3710,Z7137,(R u65 Z238 65)⟩,⟨Z1064,(R Z4959 u76 76),(R (R Z7751 u104 104) u116 116),Z1064⟩,⟨Z2104,Z6059,Z2104,Z2104⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6654 u44 44),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4026,Z7413,(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1304 26),Z5173,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2217,Z6168,Z2217,Z2217⟩,⟨(R Z3118 u116 116),Z6785,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z656 79),Z4438,(R Z7542 u88 88),(R u79 Z656 79)⟩,⟨Z1492,Z5491,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6400 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6877 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,(R Z7082 u88 88),(R u65 Z62 65)⟩,⟨Z937,Z4807,(R (R Z7668 u44 44) u104 104),Z937⟩,⟨(R u102 Z1901 102),Z5959,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2775 u22 22),(R Z6575 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z284,Z3759,Z7159,Z284⟩,⟨(R Z1153 u31 31),(R Z5031 u76 76),(R (R Z7777 u44 44) u104 104),(R Z1153 u31 31)⟩,⟨Z2131,(R Z6084 u44 44),Z2131,Z2131⟩,⟨Z2965,(R (R Z6680 u44 44) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u26 Z462 26),(R Z4092 u76 76),(R (R Z7469 u44 44) u104 104),(R u26 Z462 26)⟩,⟨Z1371,(R Z5218 u112 112),Z1371,Z1371⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6280,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3162 127),Z6809,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z697,Z4630,(R (R Z7564 u88 88) u116 116),Z697⟩,⟨(R u32 Z1516 32),(R Z5628 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2528 113),Z6434,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),Z6938,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R Z7100 u104 104),(R u65 Z128 65)⟩,⟨Z970,Z4883,Z7688,Z970⟩,⟨(R (R u102 Z1972 102) u104 104),Z5996,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2796 102),(R Z6603 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3816,(R (R Z7313 u88 88) u104 104),(R u15 Z320 15)⟩,⟨Z1192,(R (R Z5052 u76 76) u112 112),(R (R Z7818 u44 44) u104 104),Z1192⟩,⟨(R Z2159 u44 44),Z6122,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3014 u90 90),(R Z6706 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),Z4142,(R Z7504 u88 88),(R Z510 u90 90)⟩,⟨(R u32 Z1400 32),(R Z5294 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2348,(R Z6339 u116 116),Z2348,Z2348⟩,⟨Z3200,Z6828,Z3200,Z3200⟩⟩,⟨⟨Z721,Z4684,(R Z7590 u104 104),Z721⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5694 u112 112),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6472,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3292 127),Z6961,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3668,Z7117,(R Z190 u100 100)⟩,⟨Z995,(R Z4913 u76 76),(R Z7716 u104 104),Z995⟩,⟨Z2029,(R Z6020 u116 116),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R Z6632 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z367,Z3868,Z7361,Z367⟩,⟨(R Z1285 u90 90),Z5097,(R Z7836 u44 44),(R Z1285 u90 90)⟩,⟨Z2177,Z6147,Z2177,Z2177⟩,⟨(R u127 Z3062 127),Z6738,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4238 u112 112),(R Z7525 u88 88),(R Z587 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5431,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2379 102),(R Z6372 u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3220,(R Z6851 u44 44),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z745 79),(R Z4733 u76 76),(R Z7617 u104 104),(R u79 Z745 79)⟩,⟨Z1765,(R Z5834 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R Z6523 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,(R Z6996 u44 44),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37021 ok37021)
