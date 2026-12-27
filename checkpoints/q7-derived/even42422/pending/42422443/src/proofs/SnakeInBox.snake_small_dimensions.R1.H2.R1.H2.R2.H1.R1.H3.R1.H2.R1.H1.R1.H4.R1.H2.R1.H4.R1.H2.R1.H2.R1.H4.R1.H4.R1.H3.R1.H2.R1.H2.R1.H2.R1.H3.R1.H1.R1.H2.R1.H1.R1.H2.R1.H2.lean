import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s25323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102264245534744) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 860285396368900132) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089988771729391762) (lf 990873288056373268) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 114852675792889672658288700) (lf 8707836095766389784658) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 92368171745412) (lf 981884780365135896) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362477615) (lf 1098983325056270396) (lf 4362477615) (lf 4362477615)) (node (lf 121510733439179) (lf 8707709969688055742500) (lf 121510733439179) (lf 121510733439179)) (lf 3326229)) (node (node (lf 85771907383428) (lf 9150368779262130241576) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 7231889363602151653384) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 7969876238833885413418) (lf 1892455) (lf 1892455)) (lf 3244397)) (node (node (lf 8117414155484147122316) (lf 113262583251008) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 9002749775282748817420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16309182643) (lf 8707836078174203740210) (lf 16309182643) (lf 16309182643)) (lf 981891931620196380))) (node (node (node (lf 1335435) (lf 1134999474738790440) (lf 1335435) (lf 1335435)) (node (lf 11342758024) (lf 860290894061338662) (lf 11342758024) (lf 11342758024)) (node (lf 64327672045637) (lf 8117450179329202356244) (lf 64327672045637) (lf 64327672045637)) (lf 139104127525053)) (node (node (lf 1155085) (lf 119852807913496) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 1062968272133914712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 990882084955062308) (lf 68725718556701) (lf 68725718556701)) (lf 3162419)) (node (node (lf 48932092846089) (lf 1134999473396285480) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723839311901) (lf 1098953083654111240) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040960235) (lf 97860293378096) (lf 16040960235) (lf 16040960235)) (lf 3391869)) (node (node (lf 8191210140627507527822) (lf 131955758317654) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973254153) (lf 972854491231944716) (lf 5973254153) (lf 5973254153)) (node (lf 8121147447) (lf 108858631045176) (lf 8121147447) (lf 8121147447)) (lf 864791194952532022))) (node (node (node (lf 10000343173) (lf 113262583742528) (lf 10000343173) (lf 10000343173)) (node (lf 3288686605) (lf 1098983323848310826) (lf 3288686605) (lf 3288686605)) (node (lf 9076798002144061571222) (lf 765702099828031524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056415)) (node (node (lf 11745222791) (lf 1080956280014962716) (lf 11745222791) (lf 11745222791)) (node (lf 134153036398740) (lf 8117197971152999383048) (lf 134153036398740) (lf 134153036398740)) (node (lf 1925349) (lf 846767996390572070) (lf 1925349) (lf 1925349)) (lf 3473729)) (node (node (lf 12550627467) (lf 1117005968963469358) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 8707745983091911983112) (lf 1581247) (lf 1581247)) (node (lf 16980517101) (lf 990895278289027120) (lf 16980517101) (lf 16980517101)) (lf 107214867136570)) (node (node (lf 1400995) (lf 990866690986729480) (lf 1400995) (lf 1400995)) (node (lf 14832722117) (lf 7748479264659274694668) (lf 14832722117) (lf 14832722117)) (node (lf 66528306077785) (lf 882808888037507132) (lf 66528306077785) (lf 66528306077785)) (lf 113262785462336))) (node (node (node (lf 10134560903) (lf 131951864545304) (lf 10134560903) (lf 10134560903)) (node (lf 7315169293) (lf 990896933328093234) (lf 7315169293) (lf 7315169293)) (node (lf 66526426865689) (lf 990882084149395492) (lf 66526426865689) (lf 66526426865689)) (lf 17249050865)) (node (node (lf 10134659219) (lf 8043645193033766928412) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 738665109437841416) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852597349) (lf 1098971775351783466) (lf 7852597349) (lf 7852597349)) (lf 3424599)) (node (node (lf 86322065875085) (lf 131955221250102) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 666609714423037964) (lf 581699) (lf 581699)) (node (lf 16175186156) (lf 1098993765584617520) (lf 16175186156) (lf 16175186156)) (lf 13086916632)) (node (node (lf 100617059360903) (lf 1062954524816015372) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 972854492306014220) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615675) (lf 8707755023276515573828) (lf 8389615675) (lf 8389615675)) (lf 16107462740)))) (node (node (node (node (lf 155659) (lf 136349106503704) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 891817740586237988) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327403610195) (lf 882786895388934164) (lf 64327403610195) (lf 64327403610195)) (node (lf 139105067245789) (lf 1062968266563846232) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5033271307) (lf 131953878056984) (lf 5033271307) (lf 5033271307)) (node (lf 11289668611578869858322) (lf 1062957277017636932) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029609626) (lf 7969876235535350530084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391773)) (node (node (lf 3691192343) (lf 9150404808059149271080) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 8117333079141820743688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911047) (lf 7969885246033140170794) (lf 16040911047) (lf 16040911047)) (lf 3277173)) (node (node (lf 221207) (lf 131954280923200) (lf 221207) (lf 221207)) (node (lf 7047012421) (lf 765688906225369100) (lf 7047012421) (lf 7047012421)) (node (lf 13724918087124272316500) (lf 891816085010481208) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1135014318951071772))) (node (node (node (lf 7158066364012550996100) (lf 95667175981102) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 1098983323579875366) (lf 7181033515) (lf 7181033515)) (node (lf 1761367) (lf 7969939277134040809492) (lf 1761367) (lf 1761367)) (lf 9445872513899808129212)) (node (node (lf 10537246859) (lf 1117010363385823256) (lf 10537246859) (lf 10537246859)) (node (lf 12013838485) (lf 1098999268176199772) (lf 12013838485) (lf 12013838485)) (node (lf 16980353181) (lf 9003074047650059616292) (lf 16980353181) (lf 16980353181)) (lf 3309875)) (node (node (lf 84628054252200188107210760) (lf 7084369475098456277038) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 990866690986672136) (lf 12685107357) (lf 12685107357)) (node (lf 16040943819) (lf 103358120001584) (lf 16040943819) (lf 16040943819)) (lf 3383707)) (node (node (lf 4362346521) (lf 138554572914812) (lf 4362346521) (lf 4362346521)) (node (lf 860169) (lf 1098955282677366796) (lf 860169) (lf 860169)) (node (lf 16712130775) (lf 1098993765584617528) (lf 16712130775) (lf 16712130775)) (lf 1135014320695902262))) (node (node (node (lf 11074117765) (lf 1135012668878323776) (lf 11074117765) (lf 11074117765)) (node (lf 7315218469) (lf 107764957872176) (lf 7315218469) (lf 7315218469)) (node (lf 5973401685) (lf 7305676355290286866468) (lf 5973401685) (lf 5973401685)) (lf 2023615)) (node (node (lf 88520417976457) (lf 9297942725255005323292) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 6051198663690790535176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 8707836071577133973542) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 1286173) (lf 1117024660661141550) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 891787499989942280) (lf 1581121) (lf 1581121)) (node (lf 16175194347) (lf 945863679390810160) (lf 16175194347) (lf 16175194347)) (lf 13087408212)) (node (node (lf 11342749829) (lf 860278797688422412) (lf 11342749829) (lf 11342749829)) (node (lf 14832722061) (lf 7305793435686459179020) (lf 14832722061) (lf 14832722061)) (node (lf 113643749955258445950812216) (lf 8707755018878469062716) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 131954483134528))) (node (node (node (lf 13355835527) (lf 864783491727163416) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 115461539381304) (lf 1433647) (lf 1433647)) (node (lf 8120901657) (lf 7231925407792333471780) (lf 8120901657) (lf 8120901657)) (lf 17248952513)) (node (node (lf 12013723795) (lf 131955221037084) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 7453223270889304653832) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315693637) (lf 882798990016839722) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 88521223348365) (lf 1135007169977679926) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 8707529812508821061644) (lf 1630403) (lf 1630403)) (node (lf 1990771) (lf 1098997064119550000) (lf 1990771) (lf 1990771)) (lf 16107724824)) (node (node (lf 8486285992611741450374) (lf 860280997248581652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998018190) (lf 1062926485121990668) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599003) (lf 9002956971651933814852) (lf 16980599003) (lf 16980599003)) (lf 131955758227542)))) (node (node (node (node (lf 1204357) (lf 864776900026302492) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 990896932388569124) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995624981) (lf 1062930883168108564) (lf 51132995624981) (lf 51132995624981)) (lf 141304224719085)) (node (node (lf 10403029131) (lf 105558753935384) (lf 10403029131) (lf 10403029131)) (node (lf 12282388627) (lf 972888583004946506) (lf 12282388627) (lf 12282388627)) (node (lf 8389369947) (lf 9002893903664964468772) (lf 8389369947) (lf 8389369947)) (lf 3178789)) (node (node (lf 14429642899) (lf 927847087629402152) (lf 14429642899) (lf 14429642899)) (node (lf 4362575931) (lf 846751500763267080) (lf 4362575931) (lf 4362575931)) (node (lf 15503777959) (lf 7969939289228668715050) (lf 15503777959) (lf 15503777959)) (lf 3375481)) (node (node (lf 1319055) (lf 1080983770221985856) (lf 1319055) (lf 1319055)) (node (lf 581641) (lf 7969759128750899150860) (lf 581641) (lf 581641)) (node (lf 16980549875) (lf 891820483057057848) (lf 16980549875) (lf 16980549875)) (lf 864783498371137576))) (node (node (node (lf 2483101701) (lf 837769595913191478) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022219) (lf 860290894329774122) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804250415315) (lf 9002983966861419020308) (lf 135804250415315) (lf 135804250415315)) (lf 14093889000144529899582)) (node (node (lf 10537246853) (lf 136355548954648) (lf 10537246853) (lf 10537246853)) (node (lf 16443220133) (lf 6051162634893771505672) (lf 16443220133) (lf 16443220133)) (node (lf 1827023) (lf 91263223595046) (lf 1827023) (lf 1827023)) (lf 3359035)) (node (node (lf 6107144219) (lf 7084387489496965791790) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 7305757404690416893960) (lf 16980123837) (lf 16980123837)) (node (lf 9224444023324234301610) (lf 118753161838640) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10939924504)) (node (node (lf 12953329821) (lf 136355548954708) (lf 12953329821) (lf 12953329821)) (node (lf 1486246156182241290) (lf 891789696731381772) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16577781975) (lf 1098997064119550008) (lf 16577781975) (lf 16577781975)) (lf 113262785413178))) (node (node (node (lf 13221798021) (lf 16107307092) (lf 13221798021) (lf 13221798021)) (node (lf 4094042149) (lf 118760074313776) (lf 4094042149) (lf 4094042149)) (node (lf 8120901719) (lf 9002776810074652622884) (lf 8120901719) (lf 8120901719)) (lf 2105473)) (node (node (lf 87970662170764) (lf 1080963976596471836) (lf 87970662170764) (lf 87970662170764)) (node (lf 855784546461073558) (lf 7453151213295266594824) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990891) (lf 93462246850602) (lf 1990891) (lf 1990891)) (lf 3162443)) (node (node (lf 51129237020685) (lf 9150422830154240180278) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288176160) (lf 8117513223126915891208) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943823) (lf 1062957271447273520) (lf 16040943823) (lf 16040943823)) (lf 138549405024380)) (node (node (lf 88859811120685952419553314) (lf 105012756152332) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906414733) (lf 882782499758440460) (lf 15906414733) (lf 15906414733)) (node (lf 1153058410315284696) (lf 8707836083671761879100) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 13826023508))) (node (node (node (lf 1122313) (lf 819750793317302296) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 12818645048) (lf 131403384971431) (lf 131403384971431)) (node (lf 16644776150) (lf 972867685371543588) (lf 16644776150) (lf 16644776150)) (lf 3260675)) (node (node (lf 14161436819) (lf 1134992876326518812) (lf 14161436819) (lf 14161436819)) (node (lf 11511308769138242404392) (lf 8707601867903835865096) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6778560549) (lf 1062942977796014122) (lf 6778560549) (lf 6778560549)) (lf 3490145)) (node (node (lf 121508719763613) (lf 1135039059707527222) (lf 121508719763613) (lf 121508719763613)) (node (lf 11953940565910645915652) (lf 738667308461096972) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7718199347) (lf 129749620686896) (lf 7718199347) (lf 7718199347)) (lf 878297595318222876)) (node (node (lf 26940786663461) (lf 860290892853379092) (lf 26940786663461) (lf 26940786663461)) (node (lf 102158438002440724053245970) (lf 8707601874500905631764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250203) (lf 9003002007648207601732) (lf 16846250203) (lf 16846250203)) (lf 1135026965952036954)))) (node (node (node (node (lf 1204359) (lf 783718703803252776) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 860280998456541222) (lf 92919941079177) (lf 92919941079177)) (node (lf 51133264076821) (lf 846758100785922068) (lf 51133264076821) (lf 51133264076821)) (lf 141304224522429)) (node (node (lf 11476885643) (lf 1135012667535654936) (lf 11476885643) (lf 11476885643)) (node (lf 16308920467) (lf 122609640210514) (lf 16308920467) (lf 16308920467)) (node (lf 68725718605853) (lf 945846088681275428) (lf 68725718605853) (lf 68725718605853)) (lf 3326245)) (node (node (lf 963870385950048390) (lf 9298023796645367906344) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107771) (lf 972852292208689160) (lf 8389107771) (lf 8389107771)) (node (lf 7315742795) (lf 9002983978956046925866) (lf 7315742795) (lf 7315742795)) (lf 3539321)) (node (node (lf 1564827) (lf 9298276011418640646208) (lf 1564827) (lf 1564827)) (node (lf 729157) (lf 801717702841729036) (lf 729157) (lf 729157)) (node (lf 16980549861) (lf 107759119401016) (lf 16980549861) (lf 16980549861)) (lf 864786796906020910))) (node (node (node (lf 2483200005) (lf 1135007171320184886) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 972882534281707562) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116164807) (lf 6936723459416915230756) (lf 135804116164807) (lf 135804116164807)) (lf 2105567)) (node (node (lf 11745239183) (lf 6862945485923151052828) (lf 11745239183) (lf 11745239183)) (node (lf 134153036513444) (lf 6936606350433440595976) (lf 134153036513444) (lf 134153036513444)) (node (lf 942183) (lf 91266444886054) (lf 942183) (lf 942183)) (lf 3350935)) (node (node (lf 12550643867) (lf 9150449847353957941294) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 7305793433487435923464) (lf 532543) (lf 532543)) (node (lf 16175177963) (lf 134148203675696) (lf 16175177963) (lf 16175177963)) (lf 95668451541038)) (node (node (lf 319523) (lf 105012487651336) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 1062926485121597452) (lf 13893197963) (lf 13893197963)) (node (lf 2039929) (lf 1099008059235991608) (lf 2039929) (lf 2039929)) (lf 131953878917178))) (node (node (node (lf 4764852231) (lf 819740897712504856) (lf 4764852231) (lf 4764852231)) (node (lf 7315365937) (lf 134153237332016) (lf 7315365937) (lf 7315365937)) (node (lf 8120901717) (lf 882795691481890852) (lf 8120901717) (lf 8120901717)) (lf 1056889)) (node (node (lf 1812111379) (lf 9150422815860589019164) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 9002677715489687502856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 972870983906361386) (lf 1990819) (lf 1990819)) (lf 3277139)) (node (node (lf 85837127663781805736280084) (lf 8043645207327418089526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 1062924286098735112) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040714415) (lf 1062958370958917680) (lf 16040714415) (lf 16040714415)) (lf 107213658325016)) (node (node (lf 96218610196615) (lf 909832137485139980) (lf 96218610196615) (lf 96218610196615)) (node (lf 129755929673868) (lf 891789699013197836) (lf 129755929673868) (lf 129755929673868)) (node (lf 140754200477912) (lf 1098981670956892220) (lf 140754200477912) (lf 140754200477912)) (lf 16107815107))) (node (node (node (lf 92918464454789) (lf 1116988373152940056) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260750) (lf 945860937725395004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 7305757420083579682852) (lf 51133398278219) (lf 51133398278219)) (lf 3293453)) (node (node (lf 10182981044251920580612) (lf 6715398561528040243240) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550600218) (lf 8707610875103090622472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 8117414162626811232298) (lf 16443547845) (lf 16443547845)) (lf 3260771)) (node (node (lf 6936696433977169445004) (lf 9298023806540972556346) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 7969732107153134878732) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443662515) (lf 7969840214434912895026) (lf 16443662515) (lf 16443662515)) (lf 113260637683740)) (node (node (lf 31339370061863) (lf 122605479460884) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605092909203) (lf 846758097833033748) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329366109) (lf 9002956972751445442630) (lf 68727329366109) (lf 68727329366109)) (lf 85771570872344))))) (node (node (node (node (node (lf 155653) (lf 105562780467224) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 105014366765092) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970752647314) (lf 1062930883168043028) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672121417788) (lf 9002984000946279481426) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 92368641532038) (lf 131953609588760) (lf 92368641532038) (lf 92368641532038)) (node (lf 35737416622121) (lf 891820491177246788) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029675210) (lf 9002857874867945439268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375385)) (node (node (lf 1237015) (lf 9297942731852075089960) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 7305676339897124077576) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 882798992432857130) (lf 7047274567) (lf 7047274567)) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 131955221332032) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 747674510937079820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224480056519836713138) (lf 9002983983354093436978) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 131952335355932))) (node (node (node (lf 1597579) (lf 819750799357165614) (lf 1597579) (lf 1597579)) (node (lf 11342741640) (lf 882810541465698342) (lf 11342741640) (lf 11342741640)) (node (lf 51132995510293) (lf 9002893894868871446548) (lf 51132995510293) (lf 51132995510293)) (lf 9445872513900345131228)) (node (node (lf 1206980094170578948) (lf 16106815512) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12685041829) (lf 1098997069152944216) (lf 12685041829) (lf 12685041829)) (node (lf 16980353243) (lf 8707854084876131860516) (lf 16980353243) (lf 16980353243)) (lf 3195187)) (node (node (lf 84628054144109948558278664) (lf 1080983768611373096) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8389107741) (lf 846751500763332616) (lf 8389107741) (lf 8389107741)) (node (lf 16846266603) (lf 882803388063301680) (lf 16846266603) (lf 16846266603)) (lf 3416479)) (node (node (lf 2214830105) (lf 131956026753114) (lf 2214830105) (lf 2214830105)) (node (lf 7046995977) (lf 990868890009862156) (lf 7046995977) (lf 7046995977)) (node (lf 7986667575) (lf 1062958370958917688) (lf 7986667575) (lf 7986667575)) (lf 113262785380406))) (node (node (node (lf 11074084997) (lf 105562780631104) (lf 11074084997) (lf 11074084997)) (node (lf 7315267627) (lf 105015306240048) (lf 7315267627) (lf 7315267627)) (node (lf 9076798002144061472918) (lf 765702100364902436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056383)) (node (node (lf 13892706439) (lf 9297915703657241051164) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 630578721601978376) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 8707709970787567370278) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 14698111115) (lf 1135020367472984110) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 9002893888271801679880) (lf 1564859) (lf 1564859)) (node (lf 16980484325) (lf 103361072824368) (lf 16980484325) (lf 16980484325)) (lf 105564056191040)) (node (node (lf 1466531) (lf 122604674154504) (lf 1466531) (lf 1466531)) (node (lf 15906463941) (lf 7969840193544191967244) (lf 15906463941) (lf 15906463941)) (node (lf 66528306077753) (lf 8707746011679214305340) (lf 66528306077753) (lf 66528306077753)) (lf 981890282822516800))) (node (node (node (lf 11208302727) (lf 1116978477548142616) (lf 11208302727) (lf 11208302727)) (node (lf 7315365901) (lf 1098983324385181746) (lf 7315365901) (lf 7315365901)) (node (lf 991321) (lf 90166933192740) (lf 991321) (lf 991321)) (lf 17249050817)) (node (node (lf 10403094675) (lf 1080969474154692636) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 6936714436824497684488) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258181) (lf 6936777505910978658346) (lf 7047258181) (lf 7047258181)) (lf 3359067)) (node (node (lf 103914386186389) (lf 1117005969500340278) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 6936642381429482881036) (lf 614467) (lf 614467)) (node (lf 140753663541484) (lf 990910671452045360) (lf 140753663541484) (lf 140753663541484)) (lf 117658683621400)) (node (node (lf 127005875364007) (lf 1098983321835044876) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 8707836057283482812428) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255135803) (lf 9002920942854914785348) (lf 8255135803) (lf 8255135803)) (lf 16107724884)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138548129792024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 909832139095752740) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933972369429) (lf 945837291111645204) (lf 48933972369429) (lf 48933972369429)) (node (lf 139105067180253) (lf 1098997064119681112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5033287691) (lf 1116994970222805016) (lf 5033287691) (lf 5033287691)) (node (lf 11289920813158002606098) (lf 1098986074036666436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 8117450188125295378468) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490077)) (node (node (lf 5838675991) (lf 7084387486198430908456) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 765686710423339016) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911015) (lf 891806191687614506) (lf 16040911015) (lf 16040911015)) (lf 3309941)) (node (node (lf 10551816850932691550222) (lf 1116998268757901376) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 4765294601) (lf 6936741460621285212172) (lf 4765294601) (lf 4765294601)) (node (lf 13724936101522781798484) (lf 972880879511109688) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 783718705078321192))) (node (node (node (lf 1089541) (lf 131953073455150) (lf 1089541) (lf 1089541)) (node (lf 32438747488267) (lf 105014769352746) (lf 32438747488267) (lf 32438747488267)) (node (lf 12618104419557713788950) (lf 8117513229723985657876) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9335178535360133824700)) (node (node (lf 86321394720901) (lf 131956025802776) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443138213) (lf 134155384815720) (lf 16443138213) (lf 16443138213)) (node (lf 138553297944732) (lf 765703199339659302) (lf 138553297944732) (lf 138553297944732)) (lf 3359031)) (node (node (lf 84628054252200188107194376) (lf 819750795330633774) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 74773770469384) (lf 16980091067) (lf 16980091067)) (node (lf 16040943787) (lf 107756703383600) (lf 16040943787) (lf 16040943787)) (lf 3408255)) (node (node (lf 270361) (lf 131955757334612) (lf 270361) (lf 270361)) (node (lf 7047159817) (lf 7231925394598193938444) (lf 7047159817) (lf 7047159817)) (node (lf 16712130743) (lf 990910671452045368) (lf 16712130743) (lf 16712130743)) (lf 864793393975787578))) (node (node (node (lf 13221601413) (lf 13825605716) (lf 13221601413) (lf 13221601413)) (node (lf 4093992973) (lf 108864469516336) (lf 4093992973) (lf 4093992973)) (node (lf 5973401685) (lf 7969759141945038684196) (lf 5973401685) (lf 5973401685)) (lf 1958111)) (node (node (lf 720655664502898824) (lf 6863008536317934354460) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 6272559592575707807752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 9002983976757023670310) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 15944730714125) (lf 7084387493895012302902) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222010417) (lf 8707754990291166740488) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175194343) (lf 972885277557686320) (lf 16175194343) (lf 16175194343)) (lf 117660831580246)) (node (node (lf 15369314469) (lf 860280996711710732) (lf 15369314469) (lf 15369314469)) (node (lf 15906463885) (lf 7748515293456293724172) (lf 15906463885) (lf 15906463885)) (node (lf 113643749955258445145505848) (lf 7969939299124273365052) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1116999922857476160))) (node (node (node (lf 11208417415) (lf 92364614205464) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 118760074313784) (lf 26941189349415) (lf 26941189349415)) (node (lf 16644776150) (lf 801730900605157412) (lf 16644776150) (lf 16644776150)) (lf 1157563659344281792)) (node (node (lf 14161207443) (lf 1135020366265024540) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 7748371176069194350600) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315693605) (lf 891806189405798442) (lf 7315693605) (lf 7315693605)) (lf 3375457)) (node (node (lf 103914654638229) (lf 1080981570527608886) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663171) (lf 6125057699778824273932) (lf 1663171) (lf 1663171)) (node (lf 7852679251) (lf 120953259130928) (lf 7852679251) (lf 7852679251)) (lf 136352529055768)) (node (node (lf 8486322021408760414342) (lf 105013292957716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 1098955282677825548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980598971) (lf 972885278631592004) (lf 16980598971) (lf 16980598971)) (lf 1117010368419266646)))) (node (node (node (node (lf 1335429) (lf 113260167823388) (lf 1335429) (lf 1335429)) (node (lf 57728186064937) (lf 105014367158308) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135158341) (lf 1098959680723943444) (lf 64327135158341) (lf 64327135158341)) (lf 141304224719069)) (node (node (lf 11476770955) (lf 981890277923356696) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 972892981051457618) (lf 16308953267) (lf 16308953267)) (node (lf 6241869853) (lf 7969885242734605287460) (lf 6241869853) (lf 6241869853)) (lf 3195173)) (node (node (lf 12282159239) (lf 864783493069537320) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 882780298319101960) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720617126) (lf 9002956957358282653738) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424633)) (node (node (lf 1564833) (lf 9150566950839874437184) (lf 1564833) (lf 1564833)) (node (lf 7047159879) (lf 765688909446594572) (lf 7047159879) (lf 7047159879)) (node (lf 139104933028069) (lf 945863679390810168) (lf 139104933028069) (lf 139104933028069)) (lf 878307491728326696))) (node (node (node (lf 1409392645) (lf 864791193677463606) (lf 1409392645) (lf 1409392645)) (node (lf 837765199679471754) (lf 882810541734133802) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311441748119) (lf 9003001981259928535060) (lf 119311441748119) (lf 119311441748119)) (lf 2105595)) (node (node (lf 702640716170477700) (lf 138554572242968) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443220117) (lf 6272523563778688778248) (lf 16443220117) (lf 16443220117)) (node (lf 1585337443753328672) (lf 972868784883105830) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3391803)) (node (node (lf 6107389979) (lf 927847088032055342) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 7969840191345168711688) (lf 139101174472861) (lf 139101174472861)) (node (lf 1941613) (lf 120952453529648) (lf 1941613) (lf 1941613)) (lf 13087408152)) (node (node (lf 12953329809) (lf 138554572243028) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 972854491232010252) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781943) (lf 1062970465587003448) (lf 16577781943) (lf 16577781943)) (lf 102265520816186))) (node (node (node (lf 1105927) (lf 138548129792084) (lf 1105927) (lf 1105927)) (node (lf 3288637453) (lf 120959097602096) (lf 3288637453) (lf 3288637453)) (node (lf 5973401625) (lf 801730896981262372) (lf 5973401625) (lf 5973401625)) (lf 8658067577)) (node (node (lf 87970662170760) (lf 9150404801462079504412) (lf 87970662170760) (lf 87970662170760)) (node (lf 1107989974220161190) (lf 7748299118475156291592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925315) (lf 846770192460939306) (lf 1925315) (lf 1925315)) (lf 3244363)) (node (node (lf 51131384569877) (lf 9297996782744185028662) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268019740704) (lf 9002956938666584981512) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943791) (lf 1098986069003108400) (lf 16040943791) (lf 16040943791)) (lf 138551552508028)) (node (node (lf 88859811084653856798556166) (lf 860290892316508172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611341) (lf 8707745985290935238668) (lf 15906611341) (lf 15906611341)) (node (lf 140754200477940) (lf 9002983988851651575868) (lf 140754200477940) (lf 140754200477940)) (lf 117661570195542))) (node (node (node (lf 2751668233) (lf 864786790262095896) (lf 2751668233) (lf 2751668233)) (node (lf 131403384971407) (lf 14966128696) (lf 131403384971407) (lf 131403384971407)) (node (lf 16644776150) (lf 90166933258276) (lf 16644776150) (lf 16644776150)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 1080983767806066716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 747672308155727880) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 7231970447087142141994) (lf 16443613413) (lf 16443613413)) (lf 3514795)) (node (node (lf 103914386137229) (lf 927847088837361722) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369543813) (lf 6936714439023520940044) (lf 15369543813) (lf 15369543813)) (node (lf 16577896691) (lf 134148204068912) (lf 16577896691) (lf 16577896691)) (lf 837759151358033948)) (node (node (lf 31338833174565) (lf 882810540257738772) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020455122562727954) (lf 765693303735009300) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846250171) (lf 1062957271447568452) (lf 16846250171) (lf 16846250171)) (lf 136355549569144)))) (node (node (node (node (lf 1335431) (lf 864783497096069160) (lf 1335431) (lf 1335431)) (node (lf 92919873962120) (lf 105014500917286) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327403610181) (lf 9002857866071852417044) (lf 64327403610181) (lf 64327403610181)) (lf 139104664527069)) (node (node (lf 13624369291) (lf 117661569302552) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 1098993770618060882) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369941) (lf 8707809048879858073636) (lf 8389369941) (lf 8389369941)) (lf 3162407)) (node (node (lf 31337759285257) (lf 131955221135400) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860061) (lf 990866690986606600) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449960523) (lf 9003001993354556440618) (lf 7449960523) (lf 7449960523)) (lf 3187075)) (node (node (lf 1237135) (lf 117661569302612) (lf 1237135) (lf 1237135)) (node (lf 860229) (lf 76969572433932) (lf 860229) (lf 860229)) (node (lf 1135043461982863588) (lf 1062957271447273528) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878307492130979886))) (node (node (node (lf 4630683653) (lf 864793392700719162) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 990896932791222314) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116066455) (lf 7969741127546529169444) (lf 135804116066455) (lf 135804116066455)) (lf 2105535)) (node (node (lf 13892722831) (lf 7084306414808068325404) (lf 13892722831) (lf 13892722831)) (node (lf 134153036513428) (lf 7231754255613330292744) (lf 134153036513428) (lf 134153036513428)) (node (lf 942187) (lf 1062940778772758566) (lf 942187) (lf 942187)) (lf 3375425)) (node (node (lf 14698127515) (lf 9298023799943902789678) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 7748515291257270468616) (lf 516155) (lf 516155)) (node (lf 16980484331) (lf 882808885621522480) (lf 16980484331) (lf 16980484331)) (lf 107214061830190)) (node (node (lf 417827) (lf 882810539452432392) (lf 417827) (lf 417827)) (node (lf 15772377291) (lf 1098955282677432332) (lf 15772377291) (lf 15772377291)) (node (lf 66528440393785) (lf 7305793462074738245692) (lf 66528440393785) (lf 66528440393785)) (lf 1135009371618508858))) (node (node (node (lf 4764917767) (lf 864776894657298456) (lf 4764917767) (lf 4764917767)) (node (lf 7315267597) (lf 105015306289202) (lf 7315267597) (lf 7315267597)) (node (lf 5973385241) (lf 891802890870849572) (lf 5973385241) (lf 5973385241)) (lf 8658034753)) (node (node (lf 3422724115) (lf 9297996768450533867548) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 6125057697579801018376) (lf 35737953558569) (lf 35737953558569)) (node (lf 1597603) (lf 990885382684278826) (lf 1597603) (lf 1597603)) (lf 3293523)) (node (node (lf 85837127663781805736280076) (lf 1080969475899523126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441922720) (lf 6051198665889813790732) (lf 140750441922720) (lf 140750441922720)) (node (lf 8855513644349823500462) (lf 972888576092618800) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107214061027352)) (node (node (lf 127005338443943) (lf 945860934504169484) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137682572) (lf 8707754992490189996044) (lf 129757137682572) (lf 129757137682572)) (node (lf 140754200461528) (lf 9003074060844199149628) (lf 140754200461528) (lf 140754200461528)) (lf 136353267867768))) (node (node (node (lf 756683911430455428) (lf 837769590141796376) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664227982) (lf 972882535489667132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626072694859) (lf 7969840206738331500580) (lf 67626072694859) (lf 67626072694859)) (lf 3178773)) (node (node (lf 10182981046450943836164) (lf 927837192024604712) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 765686706665242632) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547813) (lf 846770195413827626) (lf 16443547813) (lf 16443547813)) (lf 3178857)) (node (node (lf 8117288054694580748428) (lf 131953878270010) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442498) (lf 8117306059743079727116) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577880275) (lf 8117414167024857743410) (lf 16577880275) (lf 16577880275)) (lf 113262785167388)) (node (node (lf 26940786663433) (lf 860278799299035172) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605361344659) (lf 882786895388868628) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329366077) (lf 972886378143219782) (lf 68727329366077) (lf 68727329366077)) (lf 92368640737304))))) (node (node (node (node (node (lf 286725) (lf 9664364568) (lf 286725) (lf 286725)) (node (lf 31339370061861) (lf 860290893927120932) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056095482002) (lf 1098959680723877908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792886373586534460) (lf 9003002015344788996178) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 92368641532036) (lf 1116992771199516696) (lf 92368641532036) (lf 92368641532036)) (node (lf 4362477609) (lf 107764958167108) (lf 4362477609) (lf 4362477609)) (node (lf 8191345281055680184474) (lf 7305793448880598712356) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3424537)) (node (node (lf 1677910035) (lf 7084369471799921393704) (lf 1677910035) (lf 1677910035)) (node (lf 7010609527555859234970) (lf 7453250292487068925960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274535) (lf 8707746001783609655338) (lf 7047274535) (lf 7047274535)) (lf 3482023)) (node (node (lf 270363) (lf 1117005970171428928) (lf 270363) (lf 270363)) (node (lf 581701) (lf 8707610877302113878028) (lf 581701) (lf 581701)) (node (lf 2007157) (lf 9003001997752602951730) (lf 2007157) (lf 2007157)) (lf 131954482839580))) (node (node (node (lf 1335443) (lf 837765197866680366) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 105014501376038) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 7748524305053594992660) (lf 64327672045589) (lf 64327672045589)) (lf 9445872513900345131196)) (node (node (lf 86321394720907) (lf 136347495596056) (lf 86321394720907) (lf 86321394720907)) (node (lf 12685041813) (lf 120959097700444) (lf 12685041813) (lf 12685041813)) (node (lf 14832853149) (lf 1062939679261524004) (lf 14832853149) (lf 14832853149)) (lf 3227955)) (node (node (lf 84628054252200188107210772) (lf 1117024660258488360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953559227) (lf 882780298319167496) (lf 12953559227) (lf 12953559227)) (node (lf 15906726091) (lf 972875381952888880) (lf 15906726091) (lf 15906726091)) (lf 3506557)) (node (node (lf 4362346525) (lf 1117012568180719706) (lf 4362346525) (lf 4362346525)) (node (lf 860249) (lf 76972793659404) (lf 860249) (lf 860249)) (node (lf 16712130803) (lf 972888576092618808) (lf 16712130803) (lf 16712130803)) (lf 131954483052598))) (node (node (node (lf 13221568645) (lf 131954281414720) (lf 13221568645) (lf 13221568645)) (node (lf 4093992997) (lf 12818251824) (lf 4093992997) (lf 4093992997)) (node (lf 9076798001593970114710) (lf 6936741473815424745508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023663)) (node (node (lf 13892968591) (lf 7084333436405832597532) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 8707493781512778776584) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 7969876236634862157862) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 14698373275) (lf 131953072963630) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 7969885227341442498568) (lf 1564855) (lf 1564855)) (node (lf 1135039063399416036) (lf 1062952873400696880) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 107215269789760)) (node (node (lf 1351717) (lf 860268902083624972) (lf 1351717) (lf 1351717)) (node (lf 13624713357) (lf 846753702739410956) (lf 13624713357) (lf 13624713357)) (node (lf 66528305946681) (lf 9002893916859104002108) (lf 66528305946681) (lf 66528305946681)) (lf 981891934036115520))) (node (node (node (lf 13355786375) (lf 1134992876326060056) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865974057386020) (lf 105015977410616) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 729113) (lf 1062939679261065252) (lf 729113) (lf 729113)) (lf 17249018097)) (node (node (lf 12013707411) (lf 9150449837458353291292) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 7231862342004387381256) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258149) (lf 7969795174040592597034) (lf 7047258149) (lf 7047258149)) (lf 3391835)) (node (node (lf 121506572230805) (lf 131953609834550) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 7969660049559096819724) (lf 680003) (lf 680003)) (node (lf 17181843694) (lf 118754235842608) (lf 17181843694) (lf 17181843694)) (lf 117660831105048)) (node (node (lf 6715398561535624495238) (lf 860277698713649172) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 999912930287337614) (lf 9002983962463372509196) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599027) (lf 7969939303522319876164) (lf 16980599027) (lf 16980599027)) (lf 136352529055828)))) (node (node (node (node (lf 1106053) (lf 756690508969213980) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 945860936114782244) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995625029) (lf 972858889278521364) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067180221) (lf 9003074076237361938520) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5033517067) (lf 1135009369000722456) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 1004421477447696454) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 882795693897973796) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 5838921751) (lf 1080966176425066536) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 8707628889501600137224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 8707755008982864412714) (lf 16577781959) (lf 16577781959)) (lf 3342709)) (node (node (lf 1319067) (lf 1135012667535818816) (lf 1319067) (lf 1319067)) (node (lf 729159) (lf 7231889365801174908940) (lf 729159) (lf 729159)) (node (lf 139104933028083) (lf 103361072824376) (lf 139104933028083) (lf 139104933028083)) (lf 819747502097350696))) (node (node (node (lf 872488965) (lf 1116988374764159022) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 860285396771553322) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104419557713690646) (lf 9002956945263654748180) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 9445872510601273245884)) (node (node (lf 9731940485) (lf 1117012562409111576) (lf 9731940485) (lf 9731940485)) (node (lf 16443138197) (lf 1099008064269221996) (lf 16443138197) (lf 16443138197)) (node (lf 1827035) (lf 6936741474914936373286) (lf 1827035) (lf 1827035)) (lf 3211577)) (node (node (lf 1269787) (lf 1080963977804431406) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 1062924286098341896) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250155) (lf 108856349229104) (lf 16846250155) (lf 16846250155)) (lf 3506559)) (node (node (lf 532513) (lf 131956025802836) (lf 532513) (lf 532513)) (node (lf 1663051) (lf 846753699786588172) (lf 1663051) (lf 1663051)) (node (lf 16577880279) (lf 118754235842616) (lf 16577880279) (lf 16577880279)) (lf 878307492936286266))) (node (node (node (lf 11074183301) (lf 16107815056) (lf 11074183301) (lf 11074183301)) (node (lf 7315365931) (lf 111063492804656) (lf 7315365931) (lf 7315365931)) (node (lf 48934106603545) (lf 765702103586127908) (lf 48934106603545) (lf 48934106603545)) (lf 1958079)) (node (node (lf 720655664502898824) (lf 7084369465202851627036) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 666607514862911496) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 1062940778773151782) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 18143888187405) (lf 837769591886659638) (lf 18143888187405) (lf 18143888187405)) (node (lf 96716463925156082222497824) (lf 7748542312855034740744) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16175194319) (lf 990899676335603760) (lf 16175194319) (lf 16175194319)) (lf 119857707352154)) (node (node (lf 1026913085091496068) (lf 105012756086796) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906611397) (lf 7969876222341210996748) (lf 15906611397) (lf 15906611397)) (node (lf 136905775554777) (lf 945859282820808764) (lf 136905775554777) (lf 136905775554777)) (lf 1135012670153392192))) (node (node (node (lf 13355901063) (lf 131952669949976) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 122610042732600) (lf 61026049810471) (lf 61026049810471)) (node (lf 1777878) (lf 846766893926121508) (lf 1777878) (lf 1777878)) (lf 3162371)) (node (node (lf 12013756563) (lf 981870486714220572) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 8117306057544056471560) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852564549) (lf 972870983906426922) (lf 7852564549) (lf 7852564549)) (lf 3408225)) (node (node (lf 121506840682645) (lf 1080983769550897206) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 6272631652368769122316) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 1062970465587003440) (lf 7852679219) (lf 7852679219)) (lf 138549404860440)) (node (node (lf 8486322024707295297670) (lf 860285395295158292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 9003074034455920082956) (lf 1728595) (lf 1728595)) (node (lf 16846315739) (lf 8707836088069808390212) (lf 16846315739) (lf 16846315739)) (lf 1135024766928781398)))) (node (node (node (node (lf 1597573) (lf 131951865495580) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 1062954526426628132) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734814781461) (lf 7231970434992514236436) (lf 46734814781461) (lf 46734814781461)) (lf 141304224653533)) (node (node (lf 13624254603) (lf 131954280759320) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 990907379560972370) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605909) (lf 891802893152731172) (lf 68725718605909) (lf 68725718605909)) (lf 3260709)) (node (node (lf 14429642887) (lf 1080969474959999016) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 891787497708060680) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121032745) (lf 972870984980430890) (lf 8121032745) (lf 8121032745)) (lf 3449251)) (node (node (lf 1269911) (lf 1117024661869101120) (lf 1269911) (lf 1269911)) (node (lf 5973270537) (lf 8707628891700623392780) (lf 5973270537) (lf 5973270537)) (node (lf 16980582645) (lf 972885277557686328) (lf 16980582645) (lf 16980582645)) (lf 1116999921246863400))) (node (node (node (lf 2483134469) (lf 131953610326070) (lf 2483134469) (lf 2483134469)) (node (lf 1053944579064422562) (lf 891817740988891178) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804250415303) (lf 747687701318516772) (lf 135804250415303) (lf 135804250415303)) (lf 2105591)) (node (node (lf 9731956875) (lf 1135043453861691416) (lf 9731956875) (lf 9731956875)) (node (lf 16443023509) (lf 630578717843881992) (lf 16443023509) (lf 16443023509)) (node (lf 843877) (lf 91266444820518) (lf 843877) (lf 843877)) (lf 3506491)) (node (node (lf 10537361555) (lf 864786791604420654) (lf 10537361555) (lf 10537361555)) (node (lf 16980091037) (lf 846751503716155400) (lf 16980091037) (lf 16980091037)) (node (lf 1639378441399517284) (lf 6979780656) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 89620667826204)) (node (node (lf 105563922071696) (lf 1135039062123446362) (lf 105563922071696) (lf 105563922071696)) (node (lf 14698537163) (lf 990868890009927692) (lf 14698537163) (lf 14698537163)) (node (lf 16577650871) (lf 1098999263142838328) (lf 16577650871) (lf 16577650871)) (lf 981886984287633466))) (node (node (node (lf 2617319431) (lf 136355549151352) (lf 2617319431) (lf 2617319431)) (node (lf 7315267621) (lf 12818645040) (lf 7315267621) (lf 7315267621)) (node (lf 66526426882073) (lf 90163711967268) (lf 66526426882073) (lf 66526426882073)) (lf 1056893)) (node (node (lf 87970662154376) (lf 7084387479601361141788) (lf 87970662154376) (lf 87970662154376)) (node (lf 1107989974220161174) (lf 8117233999950018412552) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925283) (lf 882798990016774186) (lf 1925283) (lf 1925283)) (lf 3162451)) (node (node (lf 51131384569869) (lf 927847088568926262) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115624304800) (lf 972852293282758664) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911055) (lf 972886377069330480) (lf 16040911055) (lf 16040911055)) (lf 89620666875928)) (node (node (lf 88859811120682653817520134) (lf 882810539720867852) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129757137682628) (lf 9002893890470824935436) (lf 129757137682628) (lf 129757137682628)) (node (lf 1153058410315284696) (lf 9003002003250161090620) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 119860593451098))) (node (node (node (lf 9740061028098481635332) (lf 113261374980120) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 855780147877691534) (lf 129755190755384) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2031833) (lf 1062939679261130788) (lf 2031833) (lf 2031833)) (lf 3318163)) (node (node (lf 1220629) (lf 9298140883638609985564) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 747672308692598792) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906676933) (lf 7305757423382114566186) (lf 15906676933) (lf 15906676933)) (lf 3539297)) (node (node (lf 121506572181645) (lf 1080969476167958586) (lf 121506572181645) (lf 121506572181645)) (node (lf 125357547602052) (lf 7231862344203410636812) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846332147) (lf 1099008059235991600) (lf 16846332147) (lf 16846332147)) (lf 864780749122306076)) (node (node (lf 22542605918217) (lf 972882532805312532) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361377491) (lf 9002776801278559600660) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846119099) (lf 7748542346939895201862) (lf 16846119099) (lf 16846119099)) (lf 138554572824700)))) (node (node (node (node (lf 1597575) (lf 113260973129768) (lf 1597575) (lf 1597575)) (node (lf 11342758052) (lf 860285396503117862) (lf 11342758052) (lf 11342758052)) (node (lf 48933972254741) (lf 7748515297854340235284) (lf 48933972254741) (lf 48933972254741)) (lf 139104664527037)) (node (node (lf 13624500363) (lf 16107814936) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 990910678095855704) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820701) (lf 972867686445547556) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 48929945329673) (lf 981877083783987240) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575901) (lf 74773770403848) (lf 4362575901) (lf 4362575901)) (node (lf 8255266891) (lf 1062942977796407338) (lf 8255266891) (lf 8255266891)) (lf 3219847)) (node (node (lf 1564823) (lf 16107814996) (lf 1564823) (lf 1564823)) (node (lf 565257) (lf 846753699786522636) (lf 565257) (lf 565257)) (node (lf 2023543) (lf 1098986069003108408) (lf 2023543) (lf 2023543)) (lf 963877534318641198))) (node (node (node (lf 4630814725) (lf 113262181089338) (lf 4630814725) (lf 4630814725)) (node (lf 3288686629) (lf 105014769811498) (lf 3288686629) (lf 3288686629)) (node (lf 9076798002144061571270) (lf 747687705076613156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056439)) (node (node (lf 11745222795) (lf 756690504942682140) (lf 11745222795) (lf 11745222795)) (node (lf 134152365310100) (lf 7305541231908302716936) (lf 134152365310100) (lf 134152365310100)) (node (lf 106994141370981130044981282) (lf 7969840207837843128358) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193)) (node (node (lf 12550627475) (lf 113261375291438) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 7969876220142187741192) (lf 516151) (lf 516151)) (node (lf 139104396091621) (lf 891816085010481200) (lf 139104396091621) (lf 139104396091621)) (lf 107214598701110)) (node (node (lf 1351843) (lf 891817738707189768) (lf 1351843) (lf 1351843)) (node (lf 14698504331) (lf 7231970430594467725324) (lf 14698504331) (lf 14698504331)) (node (lf 66528440295481) (lf 7748515319844572790844) (lf 66528440295481) (lf 66528440295481)) (lf 1135014320964337722))) (node (node (node (lf 4765048839) (lf 85767544340504) (lf 4765048839) (lf 4765048839)) (node (lf 4093943821) (lf 882810542271004722) (lf 4093943821) (lf 4093943821)) (node (lf 8120901717) (lf 945846087204601892) (lf 8120901717) (lf 8120901717)) (lf 1056833)) (node (node (lf 5570207763) (lf 927847086824095772) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 6272631650169745866760) (lf 35737953558553) (lf 35737953558553)) (node (lf 8929278100447367282850) (lf 93465468076074) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 85837127663780156267462668) (lf 9150449851752004452406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 6272559594774731063308) (lf 1597507) (lf 1597507)) (node (lf 140753663541484) (lf 972892974139195440) (lf 140753663541484) (lf 140753663541484)) (lf 107215269134360)) (node (node (lf 100616656707719) (lf 972882532268441612) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062970471896088716) (lf 9002902897670079692812) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2056315) (lf 7969885260326791331908) (lf 2056315) (lf 2056315)) (lf 138552291123324))) (node (node (node (lf 79174032212100) (lf 864791188308672536) (lf 79174032212100) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 105015977771068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696388745191374874) (lf 8117414159328276348964) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3277077)) (node (node (lf 10537312403) (lf 783718699776720936) (lf 10537312403) (lf 10537312403)) (node (lf 103916399583387) (lf 6567806576947399835656) (lf 103916399583387) (lf 103916399583387)) (node (lf 15369543845) (lf 8707709972986590625834) (lf 15369543845) (lf 15369543845)) (lf 3211625)) (node (node (lf 8117414157133615939732) (lf 1080983769819332666) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 963883583311200390) (lf 738667311682322444) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577880243) (lf 7969876243231931924530) (lf 16577880243) (lf 16577880243)) (lf 107212853379100)) (node (node (lf 57727649128487) (lf 860280998322323492) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089990970954113218) (lf 945837291111579668) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329235005) (lf 1062958370959196230) (lf 68727329235005) (lf 68727329235005)) (lf 95667175669784))))) (node (node (node (node (node (lf 155655) (lf 16107307032) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 882810541331480612) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972369477) (lf 846758097833099284) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067245805) (lf 9003002018643323879512) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1138699) (lf 864793387331960856) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 122608700686404) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 7748515306650433257508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490073)) (node (node (lf 1677910023) (lf 1080963977401778216) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 7748398197666958622728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6912794663) (lf 9002893906963499352106) (lf 6912794663) (lf 6912794663)) (lf 3178869)) (node (node (lf 270359) (lf 1135020368680943680) (lf 270359) (lf 270359)) (node (lf 5973270597) (lf 765688905688498188) (lf 5973270597) (lf 5973270597)) (node (lf 68727597867093) (lf 882808885621522488) (lf 68727597867093) (lf 68727597867093)) (lf 1134996726765027356))) (node (node (node (lf 1597587) (lf 864786795630952494) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 1062954526560845862) (lf 3959808043) (lf 3959808043)) (node (lf 64327135043605) (lf 9002902902068126203924) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513900345000124)) (node (node (lf 9731940491) (lf 138546787287064) (lf 9731940491) (lf 9731940491)) (node (lf 16443220147) (lf 1062970471157170268) (lf 16443220147) (lf 16443220147)) (node (lf 139103053766813) (lf 1098968476817358884) (lf 139103053766813) (lf 139103053766813)) (lf 3277107)) (node (node (lf 84628054252196339615170568) (lf 1135039058768003112) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115557187741) (lf 972852292208754696) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906726059) (lf 1062947375842476080) (lf 15906726059) (lf 15906726059)) (lf 3359103)) (node (node (lf 270365) (lf 136355549659256) (lf 270365) (lf 270365)) (node (lf 729097) (lf 1062926485121531916) (lf 729097) (lf 729097)) (node (lf 16712130791) (lf 972892974139195448) (lf 16712130791) (lf 16712130791)) (lf 1135007172595253302))) (node (node (node (lf 10000375941) (lf 1116998270368809024) (lf 10000375941) (lf 10000375941)) (node (lf 2885984269) (lf 105015977410608) (lf 2885984269) (lf 2885984269)) (node (lf 1777753) (lf 7231889378995314442276) (lf 1777753) (lf 1777753)) (lf 2023647)) (node (node (lf 79724190736521) (lf 1080959578549895196) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 9002641686692668473352) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876131) (lf 972868785957175334) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 1080983769014026286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 8117459179931387346952) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 891820483057057840) (lf 1957999) (lf 1957999)) (lf 13826023568)) (node (node (lf 10773348921001831055364) (lf 860277698176778252) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906611403) (lf 8707709956493916209164) (lf 15906611403) (lf 15906611403)) (node (lf 66527500640313) (lf 891816087292264508) (lf 66527500640313) (lf 66527500640313)) (lf 131954281570368))) (node (node (node (lf 11208351879) (lf 819747494782369816) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865974057336844) (lf 107764957872184) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 8120901657) (lf 1098968476816900132) (lf 8120901657) (lf 8120901657)) (lf 17249018049)) (node (node (lf 14161191059) (lf 9298023790048298139676) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 7305649318299359805448) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852630117) (lf 846770192461004842) (lf 7852630117) (lf 7852630117)) (lf 3490139)) (node (node (lf 103914386186381) (lf 1116992771199762486) (lf 103914386186381) (lf 103914386186381)) (node (lf 1614019) (lf 666609717644263436) (lf 1614019) (lf 1614019)) (node (lf 17181843692) (lf 1062968266563715120) (lf 17181843692) (lf 17181843692)) (lf 119859854393368)) (node (node (lf 8486322024707362447522) (lf 860278798225293332) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998050958) (lf 990868890815528972) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599019) (lf 8117513256112264724548) (lf 16980599019) (lf 16980599019)) (lf 981902379597906006)))) (node (node (node (node (lf 1138821) (lf 783712106733486108) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 972882533879054372) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045651) (lf 990873288056438804) (lf 64327672045651) (lf 64327672045651)) (node (lf 139105067049149) (lf 1099008059235991656) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 9597722763) (lf 113262583087128) (lf 9597722763) (lf 9597722763)) (node (lf 12550856883) (lf 122608834904134) (lf 12550856883) (lf 12550856883)) (node (lf 6241869909) (lf 8707745998485074772004) (lf 6241869909) (lf 6241869909)) (lf 3490079)) (node (node (lf 12282159251) (lf 9297996775047603634216) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 74770549178376) (lf 1548349) (lf 1548349)) (node (lf 16577781927) (lf 9002902914162754109482) (lf 16577781927) (lf 16577781927)) (lf 3252619)) (node (node (lf 1319063) (lf 1080981571198697536) (lf 1319063) (lf 1319063)) (node (lf 860231) (lf 7305676342096147333132) (lf 860231) (lf 860231)) (node (lf 16712114419) (lf 1062952873400696888) (lf 16712114419) (lf 16712114419)) (lf 837761900606865448))) (node (node (node (lf 1409359877) (lf 1135002773273673774) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 105014769418282) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311441748167) (lf 8707836061681529323540) (lf 119311441748167) (lf 119311441748167)) (lf 1007735)) (node (node (lf 10537279629) (lf 1135026961187029016) (lf 10537279629) (lf 10537279629)) (node (lf 12684927125) (lf 5460866824533992112136) (lf 12684927125) (lf 12684927125)) (node (lf 1827031) (lf 7969759143044550311974) (lf 1827031) (lf 1827031)) (lf 3309881)) (node (node (lf 3959660571) (lf 9150404811357684154414) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 7231970428395444469768) (lf 12953559197) (lf 12953559197)) (node (lf 15772246187) (lf 111055640920112) (lf 15772246187) (lf 15772246187)) (lf 3539327)) (node (node (lf 10805813393) (lf 1135026961187029076) (lf 10805813393) (lf 10805813393)) (node (lf 1486237360089219082) (lf 882782497342423052) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 16577880247) (lf 1062968266563715128) (lf 16577880247) (lf 16577880247)) (lf 113262181244986))) (node (node (node (lf 13221666949) (lf 136353267449976) (lf 13221666949) (lf 13221666949)) (node (lf 7315218445) (lf 115461539381296) (lf 7315218445) (lf 7315218445)) (node (lf 729175) (lf 8707628904894762926116) (lf 729175) (lf 729175)) (lf 9445859000902036996286)) (node (node (lf 79724123619464) (lf 819740899725983772) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 7231790284410349322248) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 801734195516145706) (lf 1892515) (lf 1892515)) (lf 3342661)) (node (node (lf 33537050976269) (lf 1080966177364590646) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 8117477194329896861704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194287) (lf 107759119401008) (lf 16175194287) (lf 16175194287)) (lf 16107724944)) (node (node (lf 1368103) (lf 860285394758287372) (lf 1368103) (lf 1368103)) (node (lf 14832672909) (lf 8117450174931155845132) (lf 14832672909) (lf 14832672909)) (node (lf 141303956283609) (lf 972880880585080892) (lf 141303956283609) (lf 141303956283609)) (lf 1135014321366990912))) (node (node (node (lf 13356032135) (lf 1116985074618007576) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 120959097602104) (lf 96218744414351) (lf 96218744414351)) (node (lf 16644776150) (lf 882795691481956388) (lf 16644776150) (lf 16644776150)) (lf 3219847)) (node (node (lf 14161240211) (lf 131951865004060) (lf 14161240211) (lf 14161240211)) (node (lf 11511056563710617518104) (lf 738665112659066888) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7852564517) (lf 93465468141610) (lf 7852564517) (lf 7852564517)) (lf 3440993)) (node (node (lf 103914654638221) (lf 1117024661198012470) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 738667307924226060) (lf 1613893) (lf 1613893)) (node (lf 8255332435) (lf 1098999263142838320) (lf 8255332435) (lf 8255332435)) (lf 138551552344088)) (node (node (lf 1384489) (lf 105013293023252) (lf 1384489) (lf 1384489)) (node (lf 50033618231379) (lf 738671705970737172) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315707) (lf 9002983993249698086980) (lf 16846315707) (lf 16846315707)) (lf 131956026663002)))) (node (node (node (node (lf 1138823) (lf 1134992877669023772) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 1098983323445657636) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158293) (lf 7969840197942238478356) (lf 64327135158293) (lf 64327135158293)) (lf 141304224653501)) (node (node (lf 11476787339) (lf 1116998268757737496) (lf 11476787339) (lf 11476787339)) (node (lf 16308986035) (lf 115461539561554) (lf 16308986035) (lf 16308986035)) (node (lf 51133398294557) (lf 8707755005684329529380) (lf 51133398294557) (lf 51133398294557)) (lf 3309861)) (node (node (lf 14429905047) (lf 9150449844055423057960) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 945830694041813000) (lf 4094124061) (lf 4094124061)) (node (lf 13282196222757368004648) (lf 8707836073776157229098) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506553)) (node (node (lf 1269903) (lf 1135039060378615872) (lf 1269903) (lf 1269903)) (node (lf 7047012361) (lf 9002776796880513089548) (lf 7047012361) (lf 7047012361)) (node (lf 16712114405) (lf 990899676335603768) (lf 16712114405) (lf 16712114405)) (lf 878301994572759086))) (node (node (node (lf 4630618117) (lf 1116992772810670134) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 945860936517435434) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311441649815) (lf 747687701855387684) (lf 119311441649815) (lf 119311441649815)) (lf 2105583)) (node (node (lf 9731956871) (lf 6420223628153316507676) (lf 9731956871) (lf 9731956871)) (node (lf 103366039732372) (lf 630578718380752904) (lf 103366039732372) (lf 103366039732372)) (node (lf 942181) (lf 972868784883171366) (lf 942181) (lf 942181)) (lf 3522875)) (node (node (lf 10537361547) (lf 1080969475362652206) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 8707709954294892953608) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139104396091627) (lf 129749620293680) (lf 139104396091627) (lf 139104396091627)) (lf 92369916657704)) (node (node (lf 303139) (lf 1135043461646352504) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 76972793724940) (lf 15772278987) (lf 15772278987)) (node (lf 9150697582724241866934) (lf 129749620686904) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981891933633462330))) (node (node (node (lf 4764803079) (lf 138554572406908) (lf 4764803079) (lf 4764803079)) (node (lf 4094042125) (lf 129755190755376) (lf 4094042125) (lf 4094042125)) (node (lf 729173) (lf 846766893926055972) (lf 729173) (lf 729173)) (lf 8658067521)) (node (node (lf 1204243) (lf 1080966175619760156) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 8707529810309797806088) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990851) (lf 891806189405732906) (lf 1990851) (lf 1990851)) (lf 3227987)) (node (node (lf 85837127537679366701088780) (lf 864791189650931766) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140750441922748) (lf 8707836055084459556872) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911023) (lf 108858631045168) (lf 16040911023) (lf 16040911023)) (lf 92369915805720)) (node (node (lf 100617059377319) (lf 891817738975625228) (lf 100617059377319) (lf 100617059377319)) (node (lf 120959836651660) (lf 7969885229540465754124) (lf 120959836651660) (lf 120959836651660)) (node (lf 136905708437720) (lf 1062952873401057340) (lf 136905708437720) (lf 136905708437720)) (lf 16107815075))) (node (node (node (lf 92918464454791) (lf 131953072652312) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664260774) (lf 882810542942093372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 7231970443788607258660) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 46731190542357) (lf 1117024659453181980) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 747672311913824264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676901) (lf 7969840210036866383914) (lf 15906676901) (lf 15906676901)) (lf 3228003)) (node (node (lf 121508719730829) (lf 9150449853951027707962) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 7305649320498383061004) (lf 1630279) (lf 1630279)) (node (lf 16443662547) (lf 972875381952938034) (lf 16443662547) (lf 16443662547)) (lf 878307490923020316)) (node (node (lf 57727112241189) (lf 105013293416468) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953375891) (lf 81367618945044) (lf 120410953375891) (lf 120410953375891)) (node (lf 2072701) (lf 9002920943954426413126) (lf 2072701) (lf 2072701)) (lf 1135043456478969976)))) (node (node (node (node (lf 1204363) (lf 131952670801960) (lf 1204363) (lf 1204363)) (node (lf 92919873962120) (lf 105014500982822) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327403610133) (lf 7969876226739257507860) (lf 64327403610133) (lf 64327403610133)) (lf 139104664395965)) (node (node (lf 7453250302387237781643) (lf 136353267253272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 122610042863704) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369885) (lf 8707836070477622345764) (lf 8389369885) (lf 8389369885)) (lf 3457325)) (node (node (lf 48932092846101) (lf 131952670310440) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389140541) (lf 1062924286098276360) (lf 8389140541) (lf 8389140541)) (node (lf 7181262891) (lf 1098971775352242218) (lf 7181262891) (lf 7181262891)) (lf 3375485)) (node (node (lf 1564815) (lf 136353267253332) (lf 1564815) (lf 1564815)) (node (lf 7047159877) (lf 882782497342357516) (lf 7047159877) (lf 7047159877)) (node (lf 8121147479) (lf 972886377069330488) (lf 8121147479) (lf 8121147479)) (lf 131954482987054))) (node (node (node (lf 9463472261) (lf 131953878761530) (lf 9463472261) (lf 9463472261)) (node (lf 4094042155) (lf 1062954526829281322) (lf 4094042155) (lf 4094042155)) (node (lf 8191327264458147414166) (lf 8707610890496253411364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056431)) (node (node (lf 13892706443) (lf 8043537106642709839900) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675118133396) (lf 7748263089678137262088) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1892581) (lf 8117414160427787976742) (lf 1892581) (lf 1892581)) (lf 3440961)) (node (node (lf 14698111123) (lf 131955221184558) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 882780300735184904) (lf 516143) (lf 516143)) (node (lf 16175177957) (lf 972880879511109680) (lf 16175177957) (lf 16175177957)) (lf 102265521307706)) (node (node (lf 1368227) (lf 1004421473286946824) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 7305757406889440149516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926621122617) (lf 7969876248729490063420) (lf 70926621122617) (lf 70926621122617)) (lf 113262583898176))) (node (node (node (lf 9597689991) (lf 981870486713761816) (lf 9597689991) (lf 9597689991)) (node (lf 7315365925) (lf 972882534818578482) (lf 7315365925) (lf 7315365925)) (node (lf 5973385241) (lf 972867685371478052) (lf 5973385241) (lf 5973385241)) (lf 17249050873)) (node (node (lf 5570453523) (lf 864776895999770652) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 738665108900970504) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 1062942977795948586) (lf 1876069) (lf 1876069)) (lf 3408215)) (node (node (lf 85837127663781805736230924) (lf 9298023804341949300790) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 666609713886167052) (lf 565315) (lf 565315)) (node (lf 140753663541484) (lf 990907372917112880) (lf 140753663541484) (lf 140753663541484)) (lf 13826023448)) (node (node (lf 127005875314855) (lf 990896930777956364) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137633420) (lf 945832894541742092) (lf 129757137633420) (lf 129757137633420)) (node (lf 8389615707) (lf 891820485338775620) (lf 8389615707) (lf 8389615707)) (lf 117660831105108))) (node (node (node (lf 756683911430455428) (lf 100061195714584) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288719401) (lf 1062954528037240892) (lf 3288719401) (lf 3288719401)) (node (lf 12765696388745191309338) (lf 846766896878944292) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3293461)) (node (node (lf 10537312389) (lf 1080959579355201576) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 6936741458422261956616) (lf 138001394393259) (lf 138001394393259)) (node (lf 1099008066820014244) (lf 7305793452179133595690) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3260777)) (node (node (lf 8117414157133615939724) (lf 1117024661466447930) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 8707601870102859120652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846315731) (lf 972875383026942002) (lf 16846315731) (lf 16846315731)) (lf 981874339434151964)) (node (node (lf 31338833174537) (lf 105014366699556) (lf 31338833174537) (lf 31338833174537)) (node (lf 981902380672499858) (lf 972858889278455828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68726792364093) (lf 972892975212986450) (lf 68726792364093) (lf 68726792364093)) (lf 100065222246424))))))
set_option maxRecDepth 524288 in
private def p25323 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdea1bec36906f9100e1b68402887b12bc21e443f895e10fa1abc34106ad0d561a083549da31534715448b895a122a243c4ad090d12162568484891312b42444ebd86d23af2758c4f71cdd3a560e08e9489b7136c758433383620cca721c4af1c8539461a28e509d9f153c2b24ecd81a6019c0f44ecb8e0e1622764c1251d8f1bbc342c7150d093b1605c807a9d8706c41ac4ec18cfe1c2a75fc50f0ba514de29b853d09b93af6037851107053aee06080bd00513ae600a84c503993ad632e84b2985330046a0814f174521f643e8409083e106c60e487d90fa105c2098c1e90fb30a42138de488030db420046e5863a127448246e3868e02e471c46df8cb221f41f786e30dca1ca439186eb0dbe39f40c3842a82b3196422c849d0eba069c37a81590d1b1b1c3464905835a3ad243ec1330bc60fbc23e48698bd60c1a1bac04506e91e4e2a5854909b91c4e37787150e251d760d3849d09650b8e171875d10d20b7c433475d85d60b9448242e385da0b8c174887c8eb31d743ac82eb0f251d7617682e90eb93ade4c4898f07de264273fc4fd1cfd102e6118def081637a2757cc331be210547024bc18c6a18f431144018b021002442ceaf1109236675288e506222362445cd53180a10546b0440181e210023e5c8970622222a3cac7950f960b9c3b54b6397822d8c20a8bbc9d6b19742598e5306a13ace1b5852f09b93ac6266801d03d50c261a183089d5f3abc17382dd12113abe48b82e112b92216442886f05b6225a756c0e708053aae7538ea980c607aa753c50f0a16193a145c1bb05153a9618b831d12ed3a8e12c826316dd3a862f583089d3f0db420046778dd219da74ec04101013a6e16b811301010c2e1a1830a9d330d0c2f5830a9d2f04e40bf4e958a5e027411c427b868e09ea749c34103620d52747ce8f1d222e2c1218bc69d23385411f8b949d1f2e1c5ce824d174d386612b8e189d1b09dc745c5570aa61372744ce891bd60e5c6ee4e8987460e2c6fd4b6596ca048408e8b6096cb2ecc08d8b649d0f06f416a81ec9d0b2fdc587811d1a613a0e31e86330bb100de01b8e8189d20dc2366c6e90d9919fe374867e964f0d7c0a88e47164e1b3c340c6b90d0139fe02881cc9c5b14447164e7d88b212ca73dc0b901a10cce1998e798cc60d6273bc657069d39d60d983588d43179c32f864e81ab1c6c35040cf81aa06440674e7381760332164c33d0591392e19c8e4a9ce30da403480c5070539be02481cc9cdb12bc08a8029026a0682731c6ed0d131c8c34445e78bce179426e4e5d8366396e05c80d2839b06f40e641e9837e07a2716c1bf1c590d6e1a0866706b539661a0835a9caf04c423f43e7896203141f34e538d861bc637986f09c9706b41a94c71808e03840144183817206cc0654181830206340c14b27884e036c07d46dd89ca071a33ac54f0ac519ce6d68e5918e219cc27a8e5c8ce719cc33a8b268bb717ac32745d78bb618d42eb46838dba1ca4341467587463652339c6730cea36ba6d3c621066d19d627a8e548ce719cc63884fd1ca919ce7258e5b1b62398c26384c51cb231c433a8d95008a00a46d38e530ce5369e2b5856d1b4e03c46bb46739cb231c47368c0d0072396c6d881b709be071c34a86730e1219d46ca84f51b5e395c2fc84250b1539b672c8c711cc619d46ca84f51b5e131c2628045005229ac53682611766097c7368d8a9caf36ac1e78261176519d672c8c71007a0d7c0db8e5b1b62137c72b8041181a19d47234e579cb231c401e81b71cc6396c6d884df098e13140148e6f0ceb1b3433a86971cad39be1af8e4706e2303420980e71b4d396627e8e589cdb39940b980e1018e02ca735c0b302c205a40d04e6987123652733c06100be003473282fd03411c0638787009ccb05bc06480b29cc70194730c38f1b3d397e2fd858a9cbb36bc12a8d309cb713e472cc39b1b29395e72981c69cab393c6ca4e53841234c2728c5b5022e0b52727c39b1b5939361c28d9e9c9709241308ced01262eca724c017001e01f2723c4ed0076109c1b84e45882e037407d4e438b6a045c2204e4181f61a5433ec7030cf938fe085859f0252172c71ec6870de61c5a71dc191031e09ec32282d69c73153c13d4e35867a04242d082cb0b961aac39487108acf159c12a82531589159e558825b15e1021604980b28107021400680828ac3158431b8566980f301c1588c12800b00140018e3481c3038c07081a09c6f13d465243e78ab20f9a13cc34704f118b6258855907d518ae31586330c5938d62b6828a8dfb12c41f346d18e361b4236cc6730db119be33786fc8d4f19cc35346d78da61c3c36b469d8d3a1c743514e338e3a1a7213ac34704e91a6e38d869a9c630d9c1ba4115822204540144e2f8226043c014435986820d62716c06f03d538ae25683b507cd38a635887290e3d0d4619c83509c4f01dc03c80289c4b388c5c3826119bd388e12a8253047a2e52710cb6f18ca093c6204e1f993e317c12d8b789c3b32a4633825b1701386e13082551751386612d824119f9112622d8459089222a270bc191032e05fa01ac38907460e7c5a24031837e132c14e81ec805f019c03581a0805b00bc01a802d00622d6a01ac02f159200d4557402f805e00cc01c8ab09c2b098c12c824d170d384e126825904be3102708c1ad069d) (q (ReplayFast.packedGroup 6 0x18cc31b827b09b6397401f80631d5200a42648239027a3df614a830898e325f4769809301720c9477c823909923df24bec97d1cb926d604981c118e125f60d98e590c6602e431b827b03b23b4c01f8355064a0d0431c80930472134c0e08e2701de39a47a2832f061e19a4333865101423dfc4d3822508c623a40d38e63136a127c25986eb0d623c244be4e63834e04c42498e6309650b2e17281090b420b2a7cacf9504c2096c6314f95974a09545be4f939f262e6c12a8b709f27098412d8c549f232ee41298c749f1f32946b8825317d1383e7c78db70b8a383a7c7c5c10b8e36e27c6c46508c6115c4524e699d2a07042458099027e08e42698028889f11942274e1f9c3e39a41308255174139a66b3825317c5367e6d68e691b3d3e2e08b844490cb124443248a9835604a2227c463089e22a2077c0ef01d606827c4c90d124e3c244604f87808a0202651c25b19453e16007801701013e0e0d98f818cd239627bfc3311cf13df67548e5c9ef706cc05c8f7984f218dc72c4f7786620d5a7bac13906150eee09d83bb09113dce24d845b12093cbe11b85511e5d3dc605780ce9edf156406283e89dc704dc05f8ee29ddb315c5ce824719a53b5618882271dd90be611383110bc604cc76a82f90d661af27b6c0931ed7149c11b4f69846e025c04980d09e3f0cb478f4f67835a3b527b2c4a90c51078606081e104f53d8e01f80b29e8f15647a34f618a5a08e27afc5df0c053d76020807c9eb7043c1684f5984ea08b47174f579cce01f27aac29b1d753d4624d81ab1ea13d4e08b84429ea3116c7a7c4b31cfa18027a6c1d91df13d2e75d827a9e930db41b584849e8f031413d4f4587ce3a547464f43877a050c2444f41808e02ca79fc19709113cee0eb827704ea191479d4f3d83ae09ec79dc19b05ad3ce6288806f07013a360628e8c9ce702bc739457d868615f279bc0411cce00a260bcdd3182e109c6df4f359cfa12ca799c19701a53cc634286bf06a53cbe29786fc9e5b14341c04ec7834e116c07b8ec70eb93cae11b82330a5e3bba794ce9507a93c9e1a8815b0d161b0a792c6691ce939b609a81371c4d041e05280ab815639b2082c107020a0a2c353800a9e0f04bc7834f23826a04dc0144f21827a0682783c31b1e0d39e60d98e789e3f04e474c4ec79d8e04aa78ec6350c7a18a278dc22719a53c662d6864e8afb17bc184857d0c9d3c5e0d88f158cd20d62789c63704f53c46032807c9e1f04bc189815a9e1b0c8432b83509e1718fc1854f09825e3c1e2f082f89e0b149c11a4f0389f238c2780c6571df93bfe33485649dfb0d4430187090d793bee11382f89df309d413d855304713bde1a78e9b02513bd671782d6885b17d4245410d821a10b2778c5ef1de13bce05b80d29de304f414f830c9ddf05142444eed8266178c17c4eeb80c607a2774c10b02513b9e09d8488819b065c0664ee5815e06bc76c4ee38772027a770c3b507cd3b7e05d8edd815e034276dc1450bea122276cc0bb01a13b5e05c827884cf0d44133869f0d813b5632e83509cc7398c0ad4ecb81723a42755c0bb1da13a8e097815a9d371a1c3614e918a9e09e2746c55904f13a0636a8eca9cfb1c243764e77815e05ea347c68f0dd539ae0d88e589ccf017c03081a08317062c37b4e658a9a0fa272bc01700f538fe1d685df1cad38ee32a8e35893e12ca708c41317f52c9e55a8b1f049e2bea442c085016602f413a47958a9e09da35bc6b70de91d6605080ce8e5f011c735472d802e399a36fc59f0dbd1cae1a28e9a8e530d1c7464727837e3aaa391c4551c7d102e43e840a8e43095c748471d8cb239f238dc2e51c691c5614288448e1f1d643ca470584be3a8a171c2e311090ce619c8e768de70d7c74046e980762c9a373c1931c751b760db86dc8d8f00fc732428983760a221a9c33906a50b2e19e82ca83ab06e40ea41d1837207420e9c1b903a50ec61b183b0838f06dc0e3428d83760a321f8c3391c210d3e19c834e869b0ce41a6437186be0dc21b2c36507e11b1636386c48d6f1b1c35b418b8de6062a345c6f30d151ae637986e68d0f1bcc34346998d721a6233cc6e90cf11b6e37486da8d3f1c1434f46e18e2a1b82384c7230e411ace39186b28d1f1ca434746b18e521ac2355c7290d551c0e38187088da71c3c36946ad8e3a1ab2336c71b0cd91b5638d86d48c631cbc31846f98e5618c237bc72d0c611a3e3938630897b1be425e46718dee12f20c5c68f0315002e338800a8cdb19b400542f786760bda17cc33b05f10ebe1b183ae87670d8c1d943f386ca0fca75ac1ad1d6921a61a1886886eb0d9c1ba4ea9837e3aa2759c1c11d653a861a18ea09d5b0db47564e4b8cba392a769c1b31cf5391e1af8e469c730d1c71c4e3789fa38da13bc34704ed09f61a3827c87d712c41f54233838208ca11bc1c1046d08d60e08234890712b424143bf86d60efa1f2c4b107c90f8e25883e287d312c41f442d3868a0b4a16bc34505ad0b661a282d887fb0db41fe430d86860c32183c343060d0c161a1830483d706fc0f541e7837e079a0f6c1bf03d908e60e08238880b0db420243ff86da0ffa0f2c1bf03c90e061b48380888b12bc2224443895e110a220c4af08810b461a282d085ab0d1416a42a183860a8211dc1c104750e0e1b4838286ff0da41bf437b86d2) (ReplayFast.packedGroup 6 0x1b2c7234a27944e299411f8a44944f3b04523800504d6161431d83450c920d1c1a085d314fa170c49c8a27125d3b062c283430c7619241a0823f13d6293c01d84270ad603742e98a550b863a942c48ec101f53fb611f8a48952f19bc54b84ed09ce281c7f5ca8905463f145248a77153708fc5194a978cde2a5c2748a9b1fcb285c55682a31f8a2a047edca59047e290254dc4e30556284a54bca0705562a2a337c66f09e213bc27589d515162a241538a091fb52a5601e8a95038d26f601e89bc952b2a540024a6988260dc24fdc07d043519be4fd866f13ee29a454d866f13923f9420a8a969fcb001401e8a349fc30d141a08fdf85ca0bac4ab4fc9833e064c0684a69953627ec7e48a689fbb1b347234a6993de00f44e48a69082a26f27e4c00503e2291254dca9b13a93f0e0f88a4895372a6c5244e5f882e15ac72f4a9b9f8e08f451949fb9fb2134415289fb13aa29dc5258245146527ee002803d13f61c3434c81c7152b07c40f98a4493f700f415689c9000a27ec4ed89e313a2104c51a49fb854a3f64268856901ca0ab44e4804713f6292c54a858b153628c42fe8fd714752a6e122823d148d21c616f82eb10e121ce002834b04d621ca54aca81048a2902525c343068e3f2251ac1f3137927ee02389fb008e104c2108fd7152927ee54d840d1fae2aa24dec693038d1b762e185888cdf0e6c337469393f61a5a337c9d5000a07dc33786dd007227cc7e382a51fb519be4ea86930cde28d4002850503ee07140e7864d0c760d0428b89bd15160a9c53b8a670abe292410e834b122928d65048a33047a2922512c26b149128261a183470a4e3f224dec5c314cd26ee0448479076500160028fdf137a289451a89bb047a28244de839b149128d61c78a3494130dbc4dd80051f8628245254fc3800a3f7c4dd8253048e28aa525c0051fbe26ec4e582491fc128261e883c51f863f824dec00514aa26ec11e89bc85f30a0417c49bd9fbe28f24ddc005137a3f945048fed14963f744dd8a849fbb00147ee864d033e18ec0c983d10aba034c7f54fed940e0f4450a4a4b94920f4452b4a09800a28945048fed1fba292c52a4fed93fe2826002819f032628247ee80d30c9a18ec299855f1fd70d1c1a08fe9908a0a044154a4b94960e5c4dc4a0994260014512838f14113f9e0318f5c9fcb0014512864d033e18ec0c983e90aca034442649bd800a28944de8fdd14260e2450449bd937a00127f0c0051fbe3f845248a5714560f4412389cc9fc300147ef8253047a3f844e583d1147d3f8e2bb8e9e937b28941ce838513793f8611e8fdf14652a0e06d80dd1402272450649bb944a2a0c7ee839713753f7e1a18345068e288611a8a2104653f7610c8fac9fb728cc1228a769fb30d0c1a280e505413f5e0ba81009fab10542138423141a285c50885771fa713cc30d859a9fa31c0c2c44fcf89020ff27e4c09304753f0e32183430c9a0d141a38fc3099214c40f6801704653f0e1a1834704aa092411a8a2a9f830d0c1a38fb78a5e027411d4a298a3e0ec23ffc7ff05be200a512c345068e288e288806f03d92886264801703d9287e2178a1d80ca0e0250dc621143305dc19b49fb8d9a0dc24afc17706860d04494c61f066d21ce1a28347068224a41728872800b00144fd895f000a27ec7e38fc51f6d279e0bc83cf02f927261a1834512ef03c42c082a092bf286411e8a1a8f97257c17288988e0f2654172895a800b27247e38a19143e0d0c31d83450c920d04512800513ce0ad415482af1452174c50e8a210b860bd44a8897705ba1f2a002ca1f1f9e00141588fc9144100167e78a25143e18ec3248a290ba613842e18a23039627240248a1f068e3f0450d834b14420a8c50e856d1f86162438380d5000a289e16e828110f1288e51489c91f8e286450f8e7f1d62288c513803b084e3f0c50e82a3049a28827e7ca2513923f1c50c8a1f0c9a18ec3248341143608fc51082b10aca28a42e98fcd8b8626527e3c343068e3ef24e4ca1f068618ec3248347068227247e382b114523f3451285d30b8625dc49c822714323f14513825b14353f3651289c91f8e0abc4f38033056228a41518a1d143e13847e1842714463f2e02884fd1c613f1e4e48fc714413f261a58a1a9f8f098c1258a2714323f161a183471e093f0e2b680db1f860a2c35480d50cfe1c1c07c82eb0b113f0e16f82dd01f23b042c44fc1884e38c45114fbf809e3c0a7dec09304653eee2b880df06c93ee638186949f6f289c13089c89f6b013c7184fb389f20dd27d8c56d0b113ebe2bb8eac9f5b0d141a3806303c93eae35586ba9f4f132c1bf8fa69f5307040df82769f4f0fe42224fa58cca157a301c5e10c053e8e14c80f31f4315dc15e4f9f83221bf20bfc0af035e05fa7cec1450bea121a7a7c6551e9d3de605a80b700510bde09785e105ed3c260d9835a8df30c8c1138f0889b706cc05c84db1ef1056e24f815a8d671acc37c4f9b9aae0e2c6a74f998b0a0afa7cbc20b18c5397672e8213040a329272ecc65041a35c24bec97d1cba31cc1038d349cbb08541078c5492fb2c3c595820915c11ade35b84b289b706cc05c8ed3012625f413881c109b6078472c83550c6a0c9411c84d3015a31c6717802905220b524bec27b0c6e0d641928ef889b725f47698093038202e40d98c7106b2))) (q (q (ReplayFast.packedGroup 6 0x115454384f912ba1154543840908923ecc4e1811b14e51156257889b12511026204892b153e191c31c85d1089212bc258899f08aa266a005c6d90015102655584af081227e420f892888132aac25784ad15321024494405980b219b24abc4af0962219244dc89b12ad25767da89f892af0e1c5474953813a14bc1df43fd80760ff47234951802e02ca224c449153e24ae257846c8893191c22386390bb2112244dc4af09620e841be80651385112644d84af08de2a7c2248451114922be16a82d705261b3e0ef84dc8d531aa4249849f115d0ff61fe86ce925311b454f48ed8a82157a44dc4b1095e226a433c06301011bfe38186fe895b12bc25680e707fd2196032837c8c0b1954302485f91e2124447647138bea051418546db8cae177c77e46d7837e06f410e45c98936161c38e87130b911ab61958ea08d53219442f46818cca17622edc6610bb503360c680cc8cdf01740e9455d89760fca28fc6db0d51053e0a78e44897311d425b86650c9d12de23a85a908d912d6044851907610ff634080f88137026c04e830a86e316d47c542f18d2e1b3401e84f106e108ae2788a9481af0d0c1a08a1a80a7035c001800500a629744ea89f31f8e00e406d8a3304560ff451282f087fb3f0c00242f185e21a440e384b7096a0a2c34e81d085e31a6c06a851e8457000c52e8005058a299a029c66f01ae000c0028345007a13c417889cf138a036c11589cb13a20b140f981c70d221a6c06a828b097215a42b881d513b6014c02e89d707fa277420e811f10fd0ff61a18347085e0e0474f84c9003e08ea115c22b13a20014144c2c510cd08ae06d84f1007a1054211841d084e276c4ef89dd13c615dc4e88005058a07cc0e386910d360354368828b051212ec25c81d103aa08ac02e89d7085e0ff423b848107662762178c34306820bc42ae89ed0846109c53086d714c5157617889290aba1ab421189f68d5b0bc4494855d154a257c15e455d8d5a001428281f709e200f44f782c5038e1a4434d855d03a11ab600281f709e200f42118427038e1a4434d892b02ee00142828a6f058a1ab40e8492b86860d0419b892b0c3e18741248aa6929b0694793492b86820d0c19b8aa90c42092455649299f8e0d0c1a089e90846109c51d8a410daf05dc49442f185e23f1c5168a2f000a0d141a38341058a24ac4ab828114550bc615e82f113da001443382c513dd0bc6278803d000a0d0c1a082490dae036c43382c514ea1874178486786860d141a3894d044e24aa36bc4f1007a001451a8a5a8cfb037c33e46ad84d6294a33ec57107e519be00182b68bff3f1c519455d84d627aa06bc003140e035c50142f1866e052407d867d0d960dc206bc9c701ae0bc42ae8a0d082a104c4f282b3142d1576178855d06860d042ff89e5084627822ffc04702e6252a178c5ff140200141628343068a0d0450282b705720bc450680e70aee100c356866f13f91ab6023864303323f047eb848885e30014162857101be0a2c35186ad13fe07e41a582f08abb17fc5008005058a0d0c1a283410dae281415b82b90aba1654506895112ba10341898a1102ea234a2aeca0514020d0c1a282b7057216544a8855d05ea28244fe46d78dae283419a8953056616544334953857a011c4a5c0e702011b5e209840d142e187c50845ff8b72219c02386d71402001416285ff142e104c2108a0d1422039c7eb45ff942a1574506840d142205d42ff82b3140a21cc17a89fd149623e626088cb89a2166a439c343068a0d044a589530642232a2ffc61f140a3f1c12689fc8abb2854321863b0332039c2bb84030aba28442448fc113fa17fc15986288bff0d0c1a282b3140a17fc17a89528abb15dc07384030686193431d834505662814251859b0982292c2ae89fd05ea253a433c9e5082a109c2118a0d142e2844433861f056d219e2bb8a01000a0b140e78345068e166c2608a13149608044fe89ff043a09ac47c46d78b721b5c7ea89e48daf28041a183410dae285c2108a1102ea369c15c46d7941227f400282c506860d141a082b3140a19be4ff82f50696252a06bc0d7138d17de08d88668a3f074425c828a81af27fc5008005058a193431d834501ae158c4b240d7940200141628345068e28244fe826b1255000e33789d3138e000c50b82a7140a3f1c4fe823f13fd000e33789d3140e2a5c4e380031fb2279401d8343068a0a8406b89c9141a104c2b58a3d0b12391c367868101f23f84501400393922834209856b09a2292c4fe85f7142a000c1e983cb1422282c046851f08f20fcc2fdc6d70765000e2688a4b13fa272450684130ad6000c54189e5054a280c50288730d961c0c2fd487394d228322fdc58910e627fa2fbc4d1149627f42fb89e5054a093450245f793922834209856b1fba1c2c2c585f706860d042fd85f9140a278650c8a1093a7289c15189e105522a5c4e489d313aa29dc7e38fed1465274e4e989c513e23f1c4f4823f13d5274e51b8a31147e274a518cfc714f228c412c8a2a94f328fc1218a46947f397c51ecfdd0e1528de4ed8a791f8e293c11f8a36944f0a8c15589e315023f1c7ed49e1855619bc7f28feb144e27841518a7f1f8e28fc11f8a56944f2a5c7e2858513920d0c31d864906820aa41518a2713d228dc5178a31007629f472285d3147a170c7524a7d8cfa) (ReplayFast.packedGroup 6 0x1cb64e78f55152e00fc26284c10e2a30fc064872d154e28f454f89d319823bf46d3c21303f230f2553ca251bb62a9c27c839b1cc92a9e6ed86370c8a174c27f8db7154e170c6d3472d807e19343258c750486310c3968080952f12fc31b86451f2e3964541832f152e361a7d3c63f0c9618dc322872700c631c27cbc7150192031c61f803f15561c543228637007e131431f864b0e4e018c0538c7085db0bb44034f5785460b525dccf57177209046784f8f9776096c6dc4f8b9f2631d2537ca6f04b63d6655b8bb707462eba7abc25b04862e227aace371e1e3d4e31b8a831ea3361c793c55910992a5e0c7804901662a5c151801705aa07aa71bce371e1f072c111499b91c6266c4c84f0d85da225210ac06b03d507ee0fd8b2b03fa2bd20fdc21503f632e277ec86d122a0b744834ed3801a006408082bc9c6f30fc6f0c5591c6d36de4928285132929be5378db69b37366c6f04a8f898212fc7698a8f01a13bde0d48ef6940b281464e4e659cca323a777cc490486325a556c09115593a967528c8e9d83392401f8aad1c921934325803f0d8e3d5a752c25b16e939ce1cd8b749ccb090c6234e5f872e2dda729c1450619376e6ed8ca4987f30fc48a828111fd390603781e89c6f246c14289829c1b327c1218c4a9bc3313c1208b7e9bb7090c6264da78486314254cc0bd1531366e12d824316d90b2e32d81a905952aa65548243189a0ea456e496b821604244b54b3d88b2228a01acb55006a2cf254fc197153e09d26c3c81f04fe20aa666c06d086e0e02660ccc103363d62660c64d0c9619140d08f5505b132a64c48991092a265a641c5870bbe1b7a61fc28504fe24da38ac715103d2d26233899a967f2a0c0414b399f0a08da4a8c00d12a12ab60b380b295570204326864b002e399c51e82fd1df12aa66528a3715e10b2e1658fab069d2a9e71b85c319512a9631b86450b2e174a54fc2fd01323be254cc09304e92a5e0c8816f010a09d254ac19b01952a3e05d855a950f0e5c1d18de087e33ad472983f0950706cc72c4a318b8638322f1c5e30d1d285e00f80b2939f28c450b825918fe090c12c825b0c6e0d5c260863f0c8a13ec2e98d8d178a33ec4e98093046e09c466081f91506072c49282df120e0a3c4e74a8383962452540c11703ae0b5a53fc5a10b9529f60a2848a94f30e745714a6982720c2250bca31098a13046eb8a69142e29e411f8a35189e024c11b827304e2088401f864d0c960b0415c80e51c4e00a4030872e94f328c46eb8a69142e31d41a5863706ae08fc6278a25187e07e448a4a17839636dc1a5863706ae18fc3128257047e2fa468e8a25199a07e450b8a2e94d313ec6524a3d817209d2518c4c1147a09641218a6909f628d46228093046e09c410e8a3094d328f41218259098218dc32285d314d228d46418c6d188a024c2e18213046e249453ac271043929a627e81cb0c8a18dc2e9835714d2084c539c915124a0bac4364a6984b2296e1cd8d86947b18dc1ab84c1147a13ec6408a3518ea08fc109834b189e024c11b8271043a245251ec63706ae19142e98a3d190231d4654834b1f9928f60e58a69047e18fc31b862506ae28f41098a5b144a33c2537cd9b07462cb2534c6450c6e174c6ed8d8f0b86084c0e5892494c72654140894894c309c42ad4a5b83fa084c65d4a4b835e034a520c06506fd28c62608a41146a0f3c1e28a3094830e6c63b4a3f87362ef251ec927063e245251dc55913c528de1cb8c96946b28d412c825716fd28d65b9825b1901289626084bf144928c631f86370c5231f46408243188a024c4e9823704e230e40fe8a17124e230424c8eef124528be48c8323117528b61d18bd2944f06bc06549c581b62712512c27103d2005c11b4a1b813208da50cc2710469285e057881e801706ec00546dd89c21b724f4c46513d1172632985c894273e547c7415b834e056a36fc6551ea1114622886de8e4f3eb43934765834e1d92508c039038d176e1a185da829f00cc0a749e18226278217bc31b05ed0eee25283ba86bf0694786403786be00da1f8c65d07e1283605d8e64941706340cb80d094130e3c1cd8c84940b0e941c78c92940709fc39b4a01802600543c949fd92fa08141098aee8e5b024c02f80630e5a27e677c823293ef0ee405f83e493e716d47a945c988b217224f8c093011e09e24f7c56107a2033a4f6c04500f927a603982e111510fd62f683f4890f01b41be43f582760fd42528486822300640888fa68a5314a41df49e5894a100a4f1c50906fd27860ee82d693b7084410b8f9693b3276c4f089d9071e2cfa4f0c9e113b70e744ed49e193b22ce24efc391192926ee06d89ba93b70ea41c88dde93b30e6c1c28b48896312c405d81a08ecb124c25947638ec61d9426e49d78aa213724e9c0930471274631b863f0c45273e184819505a1272e0d78e72938f069478749c58ada0a2a4e1c06300f926ee01c8e41038d267e17d82d493371964731455d88f215744dd495f80c60864021808092bb105c2c4492984f207b244dc04310cd1bfe7dc81c68d1b024c11b467d80c63e1a323c5890dfe145a318c68d0c61074e06f828c80ab141402a820303a518e6293823886a706b432e83530893394c75a400b86c6112406f800a809f013c256c4f51c6111562938544889311e433e44098812)) (q (ReplayFast.packedGroup 6 0x3d922e4c1ab0b913f3629085449f8704e4194828f06113f060df81c305a53ee6295868c9f5b18fc31b83350c493eae5418c3e93af15544eb4a7f852e0c2238dc64d0c960384080471983ae3eac169471182721ab2355c0a51cf50b260eb8fac830f168408482eb03521c6c53f81cf0e221c6477c86ab0d8a061c1644fad85260b4a21ec36d06d210f27d5c293051e3a2c0118ef89f4f070c1b6858109b93e5e23a84429f17075c3734f5585260b5253fc2df14fd3d4e01f80809ea318dc322858f0ba53cd614e83089d93116c0d580f71d921d7278bcc9507163232777c1c1037e28f24fec115088524ee4fe821112f9245e48b893a91fb23f413f828112253b3625184889c1b025c11b490392060a0413f8918920724ec142890293d33b347064939821227a248bc917127123f649a828511f90ce618f82eb0671245e2c3893492032404142827f127124064808281122d3b3611e82551a2d388e7758ecc9b37388c6cd462f835617242c3862f0dbd200e3fe82811005041e7608106894f129c7734edd8dd61ac437c4ec385f608d2760c53f0ac1206640c828504fe209a40cc8190502206a6fec28f1ca1314608b82d88d670cbc78b45bd8346194c24f84671e6a18120d8ca991df104ae62882411701041e6fe8107025613dc27984c30c6e3b0c0d8835704460874031807d0022010419282a1057906c609584f7020e37f476184f30ba2130431b854706ae088c10e8e591d8239240eb81b1046e0cc419288151d8e215432c882b10ae20fc19f82270df217842de86b29d8f3b1c5b8823d17113b1e129824118853b0e6fe8f509c6f09045ba4dfd8c6e2a0c0834a19835e3b72083c107187e156450c8285123528660838dfd187d27de23a89f2820f041c32d896f8ab22272083c12b020e13cc2e8c6450c6e174a083c465020d0e0617582dd12dd041e08385d10ab211d41c0472384a2095c5bc43818702269a2e8c1070502252423a838185d619ca083c12b09e618dc3228107088e11a42e88994820f211409584f30c6e19142e98dfd132a196471b8077035601c409584f5097e11d44fb8107131e0e04391839b071e3772083c4c1097e156c05d89950cb201dc0d580710c9a041a4fbc937098212fc2ad89951c6e01e403b812b09ea13dc26384c50c8a0b9410e895b18e228641c089f694331304728828f143225d468ac2271a020e6c68a41079d86256c08481290d0a041c37788e30a8612cc24f89969d87130425f855b017601dc326810711c6265432c81ab1ca20a1c2a18997093e12cc37586b105ee0a3c4ba45bd8b7a16ec68f4ea38d0604a2744c49f06420fc2083c1af020e0342732c1d70439395e14786ac9bfb15644c14db7832a0b6259fc1a7062e3a8a57cc0f7062e2cfa083c4c7098a041a01ace890069267e1d18397190918c627b8222825718c42ac812b113918c626386310256061432dc895050221da095c4c70cb608f412a81c5025612fc4cf855915f2290410e82711a3a0e3c6864af9843609c457c499f898e18c432d8253047a095412881c5025612fc2328dfd00ee08740f68db7178e388c5f1899f022e11b26dbc4c1019236dc3468d169bfb130457c868d019d37ce1cb8d0c9bb702b471745cb8b420b942e54db7818e01e403b84c7098a130425f864d0c9619142ad81ed17b6389c71782d5198303b40d04bdb8176024404a84b1199a0f9254fc4650cba3bda512c145027a100a318c65b144a13045ed85591c463fa43188a9e97b7196c0958a25038a130425f855b04aa388c1298271097e284c10f8a41071e2f6a65dc11705ad2ee65598b8f072e2e4a5c2c03d038d2d6600c807c95572fa4562839717b5289632d8a2509822aac12a823d1e4e1a3457ccb0d07523472555c6371d8239247618f62951f2d646f9838b1bf92896095865b038a3fa410381c5044519be68e8b0d074634121a7c5070cdd081e01f807d03b208720c3c287069e0c3c184412b9ea2081c0c3812a8c630c9411a418783662a3a095c2070cb604ac0c342079ea6196c11e82551ea2061c10281f1040e18c4053803f197613147d34631961a289457c4187955630fa0c2c637150505760ae818502bd056e318815a825707c412a8e2304a628945c241278256061c0934b3f825e0562555c55912352a7e1288a7584aa094c5e34a3b86fe030413a49cf9c8201bc51d465b898218dc4e78f550cb629d454181cb153e366c72483250471267e26084bf0c8a018c1388a19133e07b254fc63715063b0253ac65b1eaa273c54f81cb14ea01dc6cd84c1097e191410e82711432156c0f682fb01760b540c780d094eb2a7c32d81cb1b3629d47f44a9f9eaa2aac06480c70cb601dc0e5803f098a130425f864d0c96191410e8a9f0d1a07b46ed83a5071e38347778ccd034202446384a9f843a1564138837f153e376a555c9cf1d823d52553c24318852a7e1c78eee8e5b04f4713465b9eaa273c31b872d167e196a54bc2fb0579196e61f87150cb6366c5098f8b144a084c05c80d10dce3bf232dc6370c8a13ec02185d30546196c43382d305c5241e48a82df120d196e322863709f6174c6db804305461c5461f80b9061e2ee451282d315561c5403881af0cb60a1444a88e30cb23b1c4c4465b922a241c436865b0212119c77b472d9eaa273c31b872d007e39645418e570d8d) (ReplayFast.packedGroup 6 0x36fc1d18b328eb314ac11d473b8a120dea37ac18f15291b7e03789e28d8b19147cb468f887a27f2317c18f1fc9087e285821e8b7b13347ea41878c9a18fc3258637030d1526048808f034114a65f282411a3101a6034837e88ef14ac11b4339955208f412a8d1d1a1a0e5c58642f7813206820c3cea703d9056631182b10c51055e151830c8293142c1104103830e040c0a486370d1e2a0c32d41498292040c0c3854d10ea0a0444741498c6e2a0c34741038d1e061c31b81591f5605640a482810d1e18dc54187c70f92055c7fa868f02ae05640a48281030e18dc5418995132e194c0d7863f131211842c381ab09361acc25989750dde04e41948f751f861a14295900d0205057e0c68f3282af05640a482810c6e1a3c541899511c619144c48157201a057c4cb818915f225d20c4c28f0d5a06160ca82d482bf119c32c875d0dda1a2424e80f703460c8c2c385bd04b6057a0acc1590a9a0524140868f0c6e2a0c4c241599fe6056200fc01f0201056634786371506052414081590a9a261a0acc1850632095c11f830f02920a0423381590a921a3c0c38107031206bc0578f6908ea2e420c4c7750eee23547f68792830b0ce40ac854d02920a043478107030a06240d780af01a2033c05a83750a520f5a0c4c8df190623820c2c3390292119c34781870c7e3d0c795818505e6089c23a8cf7066e06bc057813b172205ec12982af1895061623b854d0502041c31f8189030a1e4c17b897286731a3c0ac85490a9a05241408187020e0ce425581af1fb202bc7b480cf08ea0dd42338d1512e50ce62a4863f0c8a129446f87750eee18bc2c3879305ca1acc46688d51eaa0bdc0c78f6885ef0a5c729418586da0dac3e28a7d0f590566083818702920a0417b818502b106260e081c30f86394c3d541858a92152c187831706461f3c3e689791fda13720acc68f05ee05242a682811302119c32c81a301ee1d7424e81590dde1bb40c486850d12048c19c815e82931a3c0c281870292231c0d78edf127d0ce603887588293061c0c2894902923c9c1758936830b1a3c0c28ff30a9a061c19c89408d6f063c7f043398a9a061c4a183390a9a061c08386b705d60c7c317893c8d6f18fc3cc879b122e24d446287930d663ffc49846b38bc20c6436f43398a9a061c4a181a30cb2119c24f84b30dea1b1419c86ed0d120c8c48b89350b7a03dc12d815c8d1f061c31b868f10063ddc3478807030e200c40586b30ff21a3c35b88090ca6201c083818710061ce47ee88008e73127c37c873b0d6a096c3458b3e8d6f061c3fe868f8e72061c35b868f10aa1534427473b86461be4301ce290c051ade35b873b020e0a043a18fe90e8a1e4c424863f0356119c3f8881112de210c24d85871e9e17847ec883a8fe3119c0d5865305020c8c24f84b30dda1a24384884301ee161c0ae825b0c091cee35b8827105e0c7c175862f10511ce63f8818716d21adc7f481070c7e18dc39d88270e721e4c17584670b223fdc41283111fad1fc60c38b690d6e041c14087431fd21d143c985911fee20ec3f889d110211fc6097831702b2210a35bc82d0502211a347cb6905ed178e2f1876485ef18dc17b868f1506153431b8e6b10251a3e7358a8310290bde0a481870c6e2a0c23386590356041c31b868f1fba1fc41728e59031e0bdc41c8831093e1adc37c42f78c8a3d5416a8fc10f260a1c3a9874105ee127c35b47f1820e3f742a6815710a6119c32c81ab093e12cc37586b10df220f2347c63710ae127c25983570dd60c9435886f9107d040e326864b046e024c05a81a10196040c0388128867b0db47ce87f0829318dc7bb86371506061c0a482e50c6e39640c781071056208c3228fc11eaa1cec3c94149830e18dc0a490010d66203a0a4c149020e151c4158fdd03461964233882f1046209424f85e1067a168434784b2829318dc0a490010d6628020a4c1491056280608386370c8a3f746f08e5906ae3f040c782d51eaa0a8c5008793004602cc76350019cd6231a793c94502af19640ab4ec984862e4a6f0c52b04692da631b8f7682af119c0d5849d200203dc3ae8ec904ae1bb40c4868902ad292e00b80c11df125be18c8fff10751c6612a825316d1061e0c3854f12dd061e2a78559134e153c2ac863f1e4e3bbc8058de10e3240344c189610fb204240c38071153e0c7c18e900f1351061e08480b908ce196406980cf1496063405388e9030e0c741d48ef6a01f3fd4474500d85ca0bac4ad47198e323786805854f1bc11c660838f271dde02e43228718a017136c793c54f1e4d402602480849e9b136426b8299052e3d3401450078b2240127c9c2431889386670c8e8e8dcf09c43734f919f263e42802c63f0c6e18941e986269fff0ca47ff50038546088a7fac3351fe94006764818902b13ffe14b8a689ffb16442c1415981ee05627fdc01b06fd3fe60df81bd04353f5e1f8848d1fad3fde1958fed8a9218fc14b8fec9feb02bc254817f026e04d471380cc9fe715042b049d1895227427f8ce6f039a010c06749d18a8227427f7c2d505a6044c0f44a1b860e286c1844fd982720ca47ec4fed9fb20c1c7f5c141046d3f960cd80d29fc3066c0684fdd8c6e0c947ec8fdb831a0d627ecc5490c7e0c2418581c3052e08dc01187929faf15043114fd589a6156a7b2c63f0c6e)))) (q (q (ReplayFast.packedGroup 6 0x4400c80809ab7010c66f47fd9a321ff26aace2116a638941238ba69a8f051c7334c0598b6106c20e8c049a333464131824d04be2db268ccb4316e609245c54b4384c22d0a68ac01300360202686c0651f0d33de03289e2880f102c43e841d080e30b2610ce9507ad25be1c2839b1b8d0d360948e9b0699028e0a880fb0012028a445cc2112de222a66fc4f7039930f661e8c0508422fea61ec4250846354a609c3311e49302e05c80ca83cf142c0f342e192b60b8444a4a618a162982101cb0f1a6a080c6584b539c4209247124b43849e098c6224777885e03ca3aec7770eb92bd669a8d2b07462c3a570c07302512b6e55e8389158528a62ca8474811b023451448bf891e22fa49ecc091826104c605420f858224f415c420b8416083c5778adb04022b82107c20f041a07cc57b420f95ea2caa105c20f042e07fc1058c3c841f083c61b820318e5083e10781f519712cee28581e895eb07dc57a4ad995b2109c20a8da895b3367420b8d92959f2cec5678ad308262b6259dcb3b084e10545a94b3b9686105c59d4cd799b209246b34c839ad2109c5ff4c5b9aa6352c20f8bfa98572c741068ade9843222c20b84271a91162e2b5858a91f7244414088fa983f2c7c56f824915f52c4e49a8475167d24d61d383991625241e6aa8b19072e3592437c86f07360ea4589486f963a0e746a7480b8c5e057c06984b100d11c6e38d8b1d162a0e24589471b9f360e5c1d18d46825f0c4c09746f3920e2492366c46308ca21ba275c4eb16020e6c58544eb875224d20acc159166a0e6c597415987520e746e0400b80162be42ea810309d63e340ac8e1f03960dd43e244eb819e05660058af90baa040c0f7863f0c6e02bc0568b69018e03247c6871b1ace2ffc60f862302b2358c2cc8c5f06ea202c2758d4b0d2e108c36686f2983f040c7c683cf0f892da657c85d502063e345aacb19075235925a2c27108ed2cfe58c839d1a95175631b86450ba920de0e188369667093c5cd4af9922e11d2418c581106113ae27581c69403375c1d18dc2829305245008d57070e353a500c393073e351a498ca0112612aa66318cdd049235c254accd50492316253ecc5b0492335a4a1c9431a9e0e146ab4a019c26337c1228c6493fb334c1278d449387092c70a8cde9263334c6a2824918ad056631f863702b104be097894c91af06f40e4802890eb403444a483987360e3c6c845bd8b7a21d23fecbc719fa091c64047f981de0ffa36fc31d0622235a2dec2eb104d156e16f82eb110504de61584131841002e0058559026e245c081855b0aae29047c6836708ea05222adc137122e040c00585590aae290477785430a82191474585910ab61adc7cb8f8d08e625044d3455b80f202e4777864d0c7e192c32280a70192389c7a680ef0b0504de00580b91dde150c06783d1014e04dc224c36913b104de2ac8e8b200e0cac77c86df13b1002e0058541035e0cd405784a902fe3b7c09b8135019a16f43fe8e26829335946aa83891a95002e2a084490292245c08185210ab618dc326864b0c7e3a9c00585430c8a033c35b881308ea3e345d08d311966269c4a0861d0c360aac15a8d3f1ac60dd46928bff02aa352c1628423119d11260a481bd0016150c2a086371506148432285550ff2033c35b84dd1262204c2c88917020611d47c68541174234c44a088d9132a34fc2248875055e358c0a88bfe90473e3410fcd65071e35520a4c00b0d6e14842a087f90a861914457883880772e8462f824719b1002e2a185410c9a192c7b683d107960f4c05387f9043e06f40a48077019208640638e27122e208c07080ef02061b144eb89e31f1a11d46aa8d4b1ab632cc6b18bff19b234946ae805d011a00ec211800a8d8b18fc3228ffc8293150429081490d8a156a4b9c28105ba24b2362c9170c8a14842a087f90a8618bc45783cb01760f943628220843f087c03b85410ff202b405386450dae31c441c47c59aca0e6c6a5421f8a8202b405383cb0a42087c2ad80bb07ca086c0df87c492df38445fe4943871e0e6c6a341238352048a4a0cd311aca170c6b4493d81ca040249bc38b17b124d61ce8d0292630cac46989310386275a498c32b052e234a48bc6370c8a1f3e2ca85d28bab16542ea46c58f9e1b1479c487b9296160a224c6370c8a123430d85d3089221ea470c0a71bb522be7e088ae8d9f3f0408b8cbb1eaa1b3a469c8691fd63a82362c18700de1b1243dc79b10f6234c0c488d91ecd234e43a831d1ecd21ee1a6831d11ed21d646982dd10c511662c3845909363d3a42cc05d03a9214e32984671c69180e3018f06908f06a40d1881090871244470483d82020ada41cc223043a018c0c34837904600a2419c03f138520c60788402830b0a3c0c28308905f0a5c15b482d9f4e3e82414c03f00f91ffe41487ff05d60b944194829908e202416e883683a715b40e9482790b60b7c42c4825910e0b7c43d48238c9a192c0748cc08e5b0504396481384320b5a407c4750ce5202e01e8039183d20060e180ed1c4d1ff626784d50ab51fe61b4836b0b7a1fc605d83e48e0f220c16f889487030e0438347cf80d6061a3e2c3690c8a086c3cc806f030d1eb63d683a9071e2d123d6cb55072237ea3cdc1ad034e06ac42d479993c231c23bbc777073e0eac59747779b820e8459a475d9b9e) (q (ReplayFast.packedGroup 6 0x16d4628419d9aea2ea41278ce082eb17cc18640d789f60732029c1d704f500f611980bf1bc1000e00185ff007a27747e38a3910c60f44550403d807a28e47e28aa104b62942001c17515423f1451c8003007b0904528400382ea2a847e28a39000624d453d400386de000c52f803d02ea2a847e28a39000a06740cf819303320ac41578aa313ea1a0c2138288807b0dbc01e80d704560acc029422b82ea2a847e28a39048e283a06bca0f14f609745078a7b02ea2a841a3858513b900f65078aa3096a283c01e84f102ea2a844ee864314f6035c54e822b08421a4a321c17515420d1c2c2cf6d048a28e225ac17515423f141238a3882eb12d451c817515461614507824d056229ea2c2c4b5049228e225ac4b514f63f1c13189dc896b05d45518fc713ba09841588a0e82eb05d450784b514723f1c13089dc896b05d41248a0e82eb12d42098a931392297c21389f508422a742c28533000a0674321819f0c76064c0cc82af0c4a29ec45689dd1f8e05d451c82f50d060b1443948ad896a109c4fa82af04c629ea25ac343068e218c51c8fb715223f1c4ee80370d921b4425a486384862942392c725116112be2578f188e4b1c94404c6610a8219d2392c8090e4a218c44fc0b914311c9645888b51c16225c19080b90ac214cc39288ad1da2227a392c49f0caa3d7c392889f0d7238fc1f34e0b89b620224e3c0a1138d33061c088b09907010476f4a8b832a0c22149c5af05260b62402ca8b10092e56333835696ff040c2b24ad98cd20d5a53fc5ef14fd2a6e306864e95173e0c45141e783ce1592544c32f1d252a162548e2885ef08cc04b82f6927b2b6449e428b90620dc2093c12703523cc206fc0df051529de6e0838f1b75299e5bf824517290efe1eb83bf07bd297627184ed1c150ba61748f0c949322c41738994946707046414a07868a043c66089d58b560b5237fc29105a117fe37f8a891492096c12185ff13a91bfe52486ff1f8a2a6a37fca07149229dc7e286ff1466090400281cf043a000c52e8a85000a18ec1a28649068e0ac453385d315160b142e1892e940f29247e28a331fae2754758823d140d3f5e5248fc5048228ca37fc00504d628ca0aac15516be054c5ce458b89de1bfc2c54fd581ba105c7e1c56b07e53eb6334855e9e9f127c0d38f4e9f57063c72c4fa7868e155c3274fa38f2615927bbc2a71ca1050e0a18f769e4f00fc7934fa185620aac18449598cca19842cd489383660d52440c89305d60b7c440489391260b944ac4f9b8aaa0de41f44f3386d613cc7994f77827e00a27b4c3e307ca19140cd84449e7f0f8c1f2863f1e7d10b60a2842c8be3128c24145ed8bda17c426e4f678a9a1bf27b0c0bb07d1007e007801e8ac719842b14f55809202ca7a6c04b1c613cce29284dc9e5700640804f27812a00a278bc0191d3d3bbe04780950df908361068a109dbf039c014428b8ae20a2a74dc66306ad0ece28c83b29bc337847db86fc9cd70d142d5864e9c83153c48c4e3588d2172a712c06f1c4938a619a862a9c4316a42e94cff820e1592095c12b04a608f45cb402f805e07b2580ccff1a060e5c5804bcd979a2f5c1c48be0933f38844cf8f169c4b14441bf4e2195de2b941c48ae69c2b0bfc7b04e138a9e38e4708ce1104ed15fe13b8279018207aa2bdc57f0af6193a708c0bd047115d62ba85730c9d29b618f835094d703f407f8eba8d0729b453581a0889b03dc22681250d0610aa6edc5a70b4a137261ac6671cd52cfe33285370b4a16342e94935847e2942245c3fb091507de49a8b3e83e707dc0f9820d040230d21dfc525077d36a6286864e9b430f6c25683d68bf334cc69b85f91a711cee79c827b0ab21cea6b3cfa900523aec031827a997307c41028cb8990706fc13e44d989ae13647d18028919713cc465854498b70dac1b384d3098a15141ea4c05980a320c62d4d55899e3fea61ec4cb00d1300661e8d4d1ade109c6004d478846352265dc4bf099215120fbcd3503ee3152658cd4d1abe10546004c3b8a46151248ec6330c7a1f3a48cc6650ac922e618a88b882ab05440aa8bf8921722ec48c831b121522fe45f892109222472479c49d091e23ca45fc49d117d2da65d2824719b920e641c8d99070a368217cc1ad05f11146247845095f3366c6aa4a618a562982540c6631eed1cae2d78f54859316bc16445ad8b562a02088c5ad02211c3e2f78ffe894f17a425346f38b6a32ea325c5111c810eee2f883ba820b042408245d59a6a36a4695400b80162da47c2864b15f21754081870f1efe19147c68d671a622e84171824f031230ec66c464b95f22da43878561007e17540818f7f0016191432580810b32018c0e68f8d0e561bcc6584c3b8a5608e24e7cf911a6e31541308b9a8c9718fc31b870f0c4a0cac3118fad00162da46b18f850c9a192c01f80c90102128c6a341f3996a07cc63149178a16273a379cc3b0de51c3e5b4870f00163dfc48b81030c8a32c4171872b00c602040228dda8e571cac16b803f0d6d376e28589cf029132c67c68d308e1f002c6588b691efe245c29086451a2a0b8c387847319763944149850b0a8613726d4c3891a5932c65b48cb11b2713d41ba4cb1922e040c6c841f783ee32c26c8cd35073634aa61dcd91041a080461d4d91993a07cc6634d65928217142e38d729ac7) (ReplayFast.packedGroup 6 0x1f9c099831908b218040d6871f0e8a1ac477d844a88a31dac22885470ed6161c3598766877f0efc2a3c33b0a0d0efe1df843f8fa2140c3a443bf86361dac2f0843d0b0e3d3a19dc5f106760efc71f87d4877f0cec71f87d10a820efc25483350c510efe71f877b091e10f43b5859f0dda1a2471f854106ce0dac3cb8c130e8d0cee3b5836906d60db475187e30fde11443f4833b0a8e1f641f5819b08ea10fa19dc36906da11443f483710f4a168419d843d06d6178c3c28f69077e1d3a3cbc9c707b11dae3f98e3f0fb51d9632a831f1d6a39f47af476180161a4a2cfc6590ec911761b4836d0b3e1172351cec70d451a9e6688c55049234da283c5070fe91a8e6688c55048e2e6a34ec0b900a515c61b383691285141e71f87dc8a070da41b587f089e30da41b687a306e21f4a22fc36906da042c08487a888bb16843d4444b86d20db43cb83710f39017621e805d06b910f6225844709ae131426984cd08ba10f428187de88bb13c422e845f0fd5138e1d28dde8897114c225876088bf138c22f876089c7111c21e84e308bf117c223843d08ba1daa281c45f0ec513c63f284690ec1138e23487e486bb27a466b8c5e845308a45c8825319b108a611e8247174107561308c7a83a313c45c240df8b560b4a045c08b1911017606f85d706ba140c02e81d10b863b7c157822909c607520e8c05d0a060d7406f8f191d7208641b68e0309c6332a02ec50306ba017478c80df14ba3ae410c836906da37fc6fd8cc70a0e0742281c35d01be175c28182af05463b7c6c185c31afd140e2b885030d3915c606f85d7128215c4692469d86ba037c2eb8dcf1ba635e42e1857185523b7a281c35d098a008c2698259047e0d2c3a287c1046e2b6474d85451a2d0d761b383691b3d037e02e83691c9a0ac475c81ef06d208a41ae81d5058a138c06f8dfb0d4638cc42c41d59e323ae410c8023196632f412c823f069633240ea8cae89c70174271850503a10d7615882ab004634946bc8259047e0d2c6c081d519c9074616281d08453008c1b68d5d1b96096411f834b1c0234440eac7451ed507460dc8eb903de008c269835d06d215c406f86a30d4e38cc25e885903a208a413482371a11017678c8eb9043207bc1b3836906da37746f28deb1b2a3314281805d1bde0aac6be82c501be1a740ea4def86ce36546f58d4b1bde175c2e18edf055e3c343f94edf9dbe1f92798c1390609324e1c2839b1bf5022e64983891939016604580589e4301f478c4e758cce39d2786c3671e1a36fa78cc36706d200d2786cad906961f02545c28f05a60b4431e8a8a8d0316ac34049c7938e1f0242cc50710b13b7e1b3836d10fa37bc618cc31082a380a5a9c2b1056a06023e4c63d0c491ea63d483710fd907f62998b5283e707f40f943bf8be2008c1b384a9015e0efa203c447080d1f063e487c11c7f0da41b58de08e8b1d1426d8e3f0f8139660058ed68e8b39643a24ed18a9e3bfa72cc74f0cd2008c2698ed104723a440c88e589da31d3c1928ad89d4719643f94e739502151221ec5a9087917c61b5836d0bd217c271fc55906d20dac06283ea9c1706540c7817c9c0f19942e946298cc218a431f855e9bc315341f14da782763d2265cc77d0e9202bc1b3836b07ad32de2d582d5031e0d6a09ac13501fa05f2632ce7316f9101654b82c085270a4c62884051c4a38b46fe8f44862b0c5422c4c519e723d1c43249e39e8e278c13d4c378bae19aa60dc6150c16193a5b5c3c70df92a6e2798aa294eb0a3c4ea48bf835606b444a48ad8b2e175a202c29300ca3d1c4f1827b0172020a149c0831836192c53a8ba90ac22dac7c28f6b0c96306c53a8ba9115a040c0328081008601140208d151ac63d4c1b480bb0c863b6429286b70aca06bc2028a9b052630da202c6610d9a12fc2658f9b08e63b441e3840512b222fc47e887d1c0d2dae7c28f6b0c96306c53a80650102010c7a988650de62a6e1718ec694eb306c08180651ea60d040d98a75153614345b54a7583660d0460d88ad0d9a019404080431f0a3d4c57c82891c3e08dc1198473086e132452084b105fa29d451a4c379d8213725c1c50d0b6a287254dc1b312ae2e0c54d84bf16d52e0e0d984c916d73b645204a9b95363bfc2a24a9b8cc62a6c73c48ad80ca0204021864b03f921ce28685a9143907f64398da7115907c65b581f103f92dae5c1820916d5306e60d8f09187d306e3328565182f153467b4c158a42148c3274ba9975230fa454c46702120b94454480d9d1220325d4c71502061a4a5d3c26f1e4218e240bc31d102d2a8e74584dd0a4e09e2550cf23035e068406880a51c5d2a7624084aa952714842938ed68b4731ec1298bc2821b168c0858ea3021908ae11580f11c852a4632286370bb1164e2c6859309b929ee0c88278946328c47044a5f93e23d8a20fcc17083e305420d8c1a883f107420f8dc494a308dc119852d061128e612d8be0941f16ac16c49f58cca3e8a4eec27b1c72270e0838fcc8e0b149c38241fd83fa2df249accb704d633b245ac219039922b64398c3703fa31ca448c6610ac921ce1048cb890c7201444847218c6a19142b247058c7208d404b827a8d2702e413d468380fa010c10e464381763d9a2c2c52713a512d61878e8f0e42270a144c30f0512094451a42898e0a319412e8ba68457))) (q (q (ReplayFast.packedGroup 6 0xd7c35d86bd0d621be409887090d861a2c0ad84510a0606f463e824709a5056e17a8281037a0704498845102670f4c21e4131825e04b422884c709aa070467c87af026233f42a28eab0e7d04c609681bd004207040098d190f7202cc1e48642825f04b4228850300fe0bd40de81c1026604bc03f850308a204b409982f5038204c43d58227092e33e428383d304d504ce17a87750efe1dcc14085df1daa04cc35a86b10f061ae435d847f09e20eb43218778825f1f0c3da86570502089c301812f04c23112098c13108a2140c17a81bd0382195c14081a5129a2d0c36d412d838607041828139028a140c096849f04d904b60e181c1060a04e428380a105ea056c14085030cae04b418385dd08a206f44a682c7067f14cc49842c79e0206a43aa426d89221dfa0adc1c108a206f40df850702b61284135c451037a07041358c4519fa0954498426b85ea06f40e0826b1261056e0e181c1060a04e4050807f0eea140c0a287c3093213143d0812d060e177422882f5067e06fc1e98d7b19f232fc163826d0caa056a283c43d08a3140c03f81c303820c7c19184511e621dd2281c07f038607043e6850306220c743dd8f310f0d140e0e181c105ea140c11387bb060a04e401281bd002620f2281c07f0f9a070c0df81c1195a338c67382c50f4e13343fb82eb0ed913c61af873489af0bd40de81bf0382315c622826b1871134e0e181bd02ba134c30241f583ea01ec57d44d381ea3e62141c283034a3c02266c1c3037e037a262c1c3037e070418383050c7a36da250ccad18720924661449785ea06fc0e08227063232b203fc89300fd1256057843c80ff06f403f801b08bf06fc00989fa88b3063c1ac407f85ea06f426384d50382280c03f8545126101fe03f84590e6d01fe3a88013003601fc0e181c108be1cfc182818d1e29117e17a81c10632089c57f42f585ea112e22581bf03821e543eb445d86220c743b9445980e61cc2228c7cd06321eaa225c0c50ab228ca224cf93190110f60de81c1087a10fc5b98241188910fe11e8253171510f60de81c11dd90bd60de81bf05ea08743c5442b85a60b4431a8faa85eb06f40df81f2828b051417a440b838607041958868880f005405d8345022e16d416a84b11002024406843ef8c7a18d41928fdb06110efe2178f38874f0c24182852d0d190da62e685cf0c9d0d9e43e840b080e30c218ac3a7071a2d1a0aac15518510bd60e181c10bea0c32092c8bd12263a2449040278236047c58c402380462cbc1cb8dc080470e2c1c48b34802b0da400a8367107100562b88015004e008c3e0866715061cca011c027002a0a043b48e410eb500761b8846c802b0bd418a80271e121f0416e8125077e005400e80810046134c11c80271e121f042b882810f4a3cec3cf43bf804e0c54092802309a608e47658f090f820b7448c8a910f820d9c1b4846d0852250c140844a86db197c3e7436b8cce0d5c1518cb6867b18fc313433b8746342a18ac01d002a01f417ac367089106ae19481af015e3a5a092c12505ba009c0d5836906da0dc417a846d0d010bd63a785030fb106ae39e85030f4505ce2d582d6824b1f041928b95004d01760af8e56804f0494281802700ba1f62013c0270a821f6202ec02309a605cc2a78475046e01720b9c563004d049621e801d002a11d47904027887e135c262859b05ea04940b981ab070a1054013801506d2040461341ab85ea0da40b984d7098a166c19e4173824a0bd4013801506d20db42098427070a04046124125824a06ac0b98da709ae13142cd876b06da126c7028451062a0fbc3ea41ab86ce0dac1eb80af0ea505ce09281730ed6161c1df87bc824b0bd43b5848d0676161c20984270ede117421e836906da06ac22f871d0dde1a14370812508560b943d4433d86da0cf219dc2f506d2135c262859b06da0cec19ec3851bf10cee252845885eb0cf417a84a50ed60cec26b84c50b360d9c1b68de908b3167c1f7876b08b238fc18ac7dd09e20c543af44598fb20da41b5836d0a063da43a542f5867a0bd426b84c50b360d9c1b68da7092a0efc6f88de908f21f54228ce3f18b50efe09c876b0b0e0ca40bf8752867b0bd426b84c50b361dac1b3836906d60db42288459092a12842c38789067a125c1df8de689430d9c1b68df11bd211e43c084a10679125626b84c50b3605cc3b583670f7a1edc2c384951be111660b9836906d60db42168f3f0f6111460b9836b06da12ac21687b10a061d021dfc3ef0fda3da43ee42f589ae13142cd876b06ce0dac17a8de30677161c28343158b42133217ac36906d60db417a8413070a37d217ac4d7098a166c1b4836b070a37da11dc63d0c4d05ce0b983bf0ed6151c3be83150e8a008c17984d30476161c26b84c50676166c0138367002a0db417a8d131a0e10540808bf485eb0efc3b585470efa0c543a282270ee105ce22883bf1972369c3b5854709ae131419d859b05e6009c01184d306ce0dac1b6858709360c5475784590e8a0a8411d8d851a360bd46ea817307ad133617285c888a310fc25284510ed613342a3459f8faa38fc3f744cd86d20dac1b684cd1ed21f62266c3150f8238fc3348a830e8d0c562f081ad062911462a3876b087e161c26b84c509a6133422886b30ec5116621f85470ed6161c1b4836d06e20b0c32985e108a2) (ReplayFast.packedGroup 6 0x328c6304749822a11122adc55b134d1d1e00c88288e8b02642b8470787021c1c6604743930a0b744b1455b8ab621d23a0ca7d1ab11c662778a108db3029c24a46d38e322fc412d8b5a8cf703a40d0467198062fbc1308b5e897b3e341ae43fd850a09fc49941b9864226a2004c0050372295c5268a5314b2002452740fb81ba054401983fd0cf603ea004c4e70a320d8c23c856b0ce212f436986d900111cfe12f873d84ba2f8a1dec143077a027a39cc0d1141603cc29b4737827a00a221dc43b1e591cd64a18cf710dd1cce405871a8bc3199c2f04731903e3d8448d45e1996e0a9c2f043ef851e0c941f74659845a0504785827880d701ac03381a0803715ac00d45cb8086035a09bc1370b9630b42108c1c8b9710342078c22826f04dc619446788ce19642e58e3d115117862d585d28637178418d8f4e8e5f09c43ac42f18c8a14340ae837e825b0bc4096450985e214221b4c2f106d11cb61788ba68e530bc460a472785e2306a350c2f10d410bde17882f68e3f0bc47d3471d85e2281a37fc2f10ff1152617885488af70bc42bd457585e215d2017c2f1005d1be61788e6a8bb70bc42ed44b985e212e2281c2f10a0503be17880ee89bb0bc426e457d85e215f2370c2f11ccd1b6e178872e8d9f0bc475346bd85e21c9a262c2f10989038617880e08c9f0bc432741a185e20682341c9db127630aa2efc90504b61d922aec3e71e5d102617881bf0c0e184429d8ea70915052e17d828f1251036606c814b01f50bc6495855d05e210222aec3a5081113b653f848a876713cc1d943fd8da21b542ae40d59c8e1b2406a80db0ada27142768e4707fa1b2c1728fd088b302bc7f442f187520e3c17889be8767149c30e854480130ecc0048fc285e3255c54641d185e20742205c00d1e550b2673281d7059207240e5810f09e21a221f7c3ef030a0b54319845886cb14e429f848a850714ec2a1860084db165c2c7848a844f24647a884d483fb3e0c171415b82de02120a2c683010504b601f8829005203242a440219d023eea00dc0dd082a0d92009c01b08161d440ad81ef04da01fc18782f5037a00840e08013044e1cfc0a28329064a1d3439a80b30e86177c24c81fd0505006e0ad81ef04da006c0de81bf0382004c096440b82b607bc17a801b037a06fc0e08013081609b439f82270259056e0ad87368c830e1c5ec413b894a04ec32046bb8c0a05ea35ac09d0a5e08da320c1af1ced03e60618028800f0f9c71240018002001c07c43f381ba0fca15bc07f068616f424a80c9018e0a5415b83090c820382216cf9d079210b2284c5091b51005600a89f48d67005455146a1802a2a82345c0151535164e00a85928d1300547a54681802a320a32ac0151e4d17b600a85ec828700540a14653802a3e8a314c0151acd02ae00a80aa8c0b00547914603802a2cfa300c0151bb517c600a8a6a8bcf005477a45e3802a20da2eec01511c1173e00a88ae8b9b005436745c9802a235a2dec0150e59168600a8e6c8b3f00543cc4571802a20022a3c01513ad14de00a8f788a0f00546384503802a26d2278c0151d15137600a8f3689af005429b44d5802a1e4a269c0150e51131600a86a0894300542f34497802a38ba08ac0150229125600a8e2680530054014448b802a137222ec45d1c3911fe1388d9a88bf094c12a8bd288bb094c12a8bec88a3277c577443d85ea09a40e181bf099e070421e434d83520d3221ec2d11fde065431e830c875b0b8c351435f8c7e159219fc1c3037e283a165c0bb16d5014e2a78052858f17a4766420d89ca0832087c10f0dfd04fe09f848a84db280c17a426b812638520ddc01504d20bd475d40a38066028a082c1bb020907d61a485bc834b195439c41338346214a097c2dd059504b662081f5195501fe097807f092a04b203fc12d00fe0ccc0d2812f05ea07040998f1a834b070c0e0807f10d21cfc09680af087a04be096812f015e04bc096807f02ff12a4505817e82bb02ec37e4131970e09145b7412f825a01fc1998131025e056e00d81bd08bd04be09787908263006c0de81bf002627ec0e181c100fe21a409783110f1d04be00d81bd037e004c03d820a825b04bc09682f5044e07040de8931038601fc43485410f7104be096823f047a135a096c1c3038201fc434812d026204bc3d541318386070403f886902b61cfa096c07f026239e40e081bd025a0c5c622807f05ea057414082550f8e150467e415d838204b418b8cd282b739e403f412d82621e0c0e181c100fe21a417a8f25025a1dd2098c021002602cc39a8317087904be0e181c100fe21a417a812d85021174669407f826204bc096850300fe0bd40ae81a5044e056a0d2c49f0ee5057624f877482b7114417a81c10502334a098c451092a0bd409882270382114403f8cd302670bd41408742826304b4281812f09361eca097c12d00fe0bd40de81c102621eac140833f05ea01fc09681310f560a0409784510a06350425287b5035a1b6a098c45105ea07041138cf9026204cc67e4131838206f422882f5044e311412a833e825f04b4228807f05ea070409787750ee60a0478d412f825e01fc09887430f8e3aac3df4131825a114428182f5037a0704140835f0d861aec34586b10df204c40ad824f1a3209240ae8c7d079e1ecc63b841d1209056e17a82810a06)) (q (ReplayFast.packedGroup 6 0x15602a834f166e33dc6e4458d84a2039412a8253178e375c1c783a91b9204ac59b43a184a2039412a8dd7047a33f41298bc7000209bc138839b1b860e3c6e48e25078a1bf2003c3c5000d04be0978834841f371c1d18b3081cb0004107854f0aca18cc1d0858d0b0a1abc71c81970612064404986e307a209441e9815900fe00fc7b180e50d111abe10780010a9e159431983a10b1a094429f83d102b2024c2c28527068e01fc01f8063005204f4184829f01d2122c39681db019201ea2c6c25104a62f141288253041e14fc1cd8bbd07520dd455c436f8786001a107c00106de02e4107858d0c0701fc357441f88ea107a2c6c25107420dbc107858d07a205642c28093056d16361e8815900c63d4a107c00106de02e4129825100fe2f1410789dd04f618dc31f8107020613c42c68627079a28fa107c25104a62f14000836f01720e84293860303ae076c107472387462ef2107c07f0062034406781af00f22eb4383826d041d180e1d0800104e208241b780cf05261cc21b7c25100020dbc1e8860302b21b6e03f86770d5f277413d8543020613c42c690048cef030441444c58c021312301c36f10660f44128815886df00041b785a39e8e21321b7c25304a22f14129825100020dbc5de83c307ce38941c78bbe86df000430181db06de1394104825304a20e241d1839f177e2ae42d18fe7143e2d8c4de460384a609441c483a3177e0a4c55c45db8c2215d2072c0e502f90e86128823d074115f67e6850b0b2640122b1c5611fd114f611f8259189d0ff61fe88fa89af0ea4571441598fe095c5be438587360e3c63b8c79040b0114788403183660342000c38500623db4000857c806314f4000c3850d6a000420a8893040a135c0188a35000231fc2b1821d070a149c11a8001006201fc1cd838f18ee31e427a85111e72288c245829d1ca1158e1c28031146a3e147b54031870a158c0188f6d0afb105444982230ac230fa2b1c0310a7b033c20a4031882a224c1c286b50002081401884d79f7205743a788fa806309540008253178e00041c28f6b001e005c5e28081043a149c11a807f07360e3c5de8bbf09ea144479c8a23091600c47284415882a088c2b14415870a105426b8562882b10541c283a7146910562b18385082a135e10e843f807e018c14d441580020e1412a8253178e0e9e7248f6a85371a3404984c9053608ca1c2c001074e3114121824119022dcc1e88c7714f20e9c0008c4504822dcc1c280c9082a31fc10e843f080e3ce221fc38f18f1101e712840714450e161d38001188a09045b9824319020f4463b8a79074e0004622824116e6090c64083d118ee04ac1c28c78882b000420a8c45048609046408b7307a231dc1ce838515c60a4c63c4415800208f412a843f19fa0f44679839d070a2bfc1498cf4874f0954000823d19fa0e8621f8cfb07a20e6c67942c399fe089a000c23f04a2000412b8b6d04b2313c62683d10736311a10dc26d0ba107c636781ec82570194414402b8dfa2132000c723069601fc0008f6b1f8a149c00b8097013208d40958893005607c417782c3043a086c48c42ef8cca17ac29e86010c9e152c30141f18d6a04ac01586431126000429382351ed6026404b825104ae3db439181f1043a2df4712838f16ed07c60818257069601fc16186610bb615f426b850f03e22442161c90306462864462827f0ec900ae09588930002149c11a8f6b002e3f147b6807f187e00ac16185eb0cbe0bbc300800b0c9d0bbe25f8107043a1be40f642c384ae09442a284f518c900ae095889300023db47b58c3f0a4e08d400b8fc504ae1c8c1a58251132a00ac2a288d3005608745be80310b8610245c0421b80fe18fc08384d51e6a061a095c563000201d67b580579c92088a015c4f316fa170c5c0400185123ee40958289012608cc34684c91f721c8c12882591cba1ad41a5875b0db6224c3a7821b15e20e9c006802b008e012c0f68bf1191e0b0c08d82ef0d5e19fc33b807500ae00041d08c97082a327c1df8c9a874f0a241a5829b016e077403783eb130a2554172888e853701fc01481ed027a0a6c1d3474f812608cc03f803f00ee16f43a783a68db70a247dc809304661d6c12c8251142a1c8c03f87670db63d8c01f8139074e1da40b4880317e2047c64f874f00c611cc37987fe8ed308cc09c807f0dc21d3e14a80288db71d9c144809304661a34264825904a22854391807f04362bc436d880302362fc47a0804702c20e9c035874f005d1b6e144809304b2094450a818f03221b6c5f8811b10051d9e144809304661a342648e9306aa02147b1818d001a086c1d3828f03d91d6e7d2875b172a3fa23adc289056e088a095c72304b239742b18893187e3e94095456390322b646c3412b8e460d2c449812b187e158c51747238eb6094411f825904ae310c63a8f6d16e104ae44982e302561d9a2d1c7230b451d9e03f88930ece18d40818565187d04ae0d788931202040c61f8e23097e13242658891015e28644818e0d11fa166c2c3812a8ecf0d1416b819b022618bc35b803f0d411d9645d8281116d1d8e7608ff0840b1d6c102821318fd1d7e29f80148eb731b411e825504a6339c6c78f6d17591d667c183368eab392405947538ea2398c44089a48ea307d446e474f853608c4014474d98ce386c6ba474b96f6) (ReplayFast.packedGroup 6 0x3240ae88650de6029c22c458d92de29da22cc07f02060574383883914ca0adc0d0438b87a2056414dc29b041213947f48561053608fc1048001039601fc1e88f6d09ca3fa422c82270696040c2b286330cc216347ba878e85370a6c12c823f041200041c587651a3a0e6c7e58d048ecb01dc03f80930d1a08cc29685bd0f150ade08a8486853708247b683d1112608fc00081c9039601fc14d82270206159431a86330cc213ac22c834b0702029c057859f056d0e0603f85bd06150ade46c87cb056e0c8c466429b847e0f441048f6d00020e2c22c834b1126196c03b829b039601fc05383cb092a043c1c0857d0fe2260a2bec2f106da32ec7e6815d14811166674839b19dd0e2e110829b84120e2c14d84e50ac50a6e1c58561053511265478a8716820e245a5429b8002224c1c582190412057c14880a708b20a6c0ee82590eca13b41a58778853700040e4829b0b92112414a87688523072c5118f391c4a01bc72885b50b9a154477782910b910e2e0e780050002086411f8209039201fc1e88f6d07160f2c2728fe90676288c79c8e2500de1d3c2a681910ef913965448a8115b21e121c5c0010432072c03f853d09c90cee580838b06762c0a1c5c38907162c2a29ec20f044e040a272c001043215f4107c3d10796057429e4209841201fc00081cb082a09ec0608693039201f4110420980023f2c10782090002086427287238efe280412d872317891d6e5628a2d17d108260ec800100fe072c20a89f10b9208640e484e504123b5c7468279016638940c88135079e008a301c6030f4a2cd2301c7a50722371a272c0010432083c11f8259041234747468b0d1c4a37ca107c60300fe00040e5841504f609dc0cb870503921a2414a830909ca083a345c5390f45180e000820f0412180c3ad868b15b2075c72087fe841300047e582088f4b0e3c1d48b308f471994136876d8c02174a104c07f0002072c0ed826f03b2082410c84151d2a1df2345c2190c06033a107c07f0002072c20a81c90ee2000403f836f041e118654083550cb229ea107c07f00020dbc0ec81d703b60864301834703961a2c76b8e8d0eb6118471287070ed63f2c29d876d0047008c1078dba8d1701fc000836f03b2076c301826f04123a54345802a8efb1bf429e468b800208640674603839201fc33b868b0c0609ec34487a30ef91a2e4f881c903b6076434585c91dae09e405987a383220f4c09a47a186aa0d5c0c88f128f3f01fc05c827b020e13c40e6800f00863be40668a7e8f3b090c67d4799921a23fc46081a5124d1e5e03f817904f638e41b7479398222cb408e8dae8f1f20ec18c8848846308c402a478b8b923df4119478999f6090c6eb4787902a20fc42b81a510551e1640a832310ad1e0e59b824315fd1e0667982431b851dfe59b825b15711df602488848ef720d416e88448d5f2474357477991c60c8c18b899712ea1dd62f586ae8ee70dbc3b8c27b0d12065c13b86590e0a0a54356436f8aae0dba3b7caff04822ae23b4c30508931b7c22445e58ba23e92230c07f000213dc0bc86b31d260dbc13c86590a4e176c2f284a9098a06043138855055203f440387070c6a1a2c42885831e8611841ff876904ae2c8c6c68d8b085e0e5c6c44769976e2adc5d9842f072e2ec20bcc07f032e06442f881788cb313dc22a42098cb208242e4468b8ed217222c6c68b0b191db61a5858c8ed713142a2475b8eb608fc12b8b888ed318e4104c13d04111d9e090811b185d04de09b811b159d1d966d1839116591d6e5d6824119cd1d3e2da81170a92141a224c44911c51b6e0e780050342125c01746af8b2a197c3124677820e1052276c5610e0d135e6dc8db3084a3042224c323062e265c74c8974882b040c7a884f0856f0b94413831710490826117805580fe072c276400783d6181424b81a08003082400084d7000e3d1c02a884d0cee38e2072c0190c51015615b8007000202e413d86e30412112404981b109ae03947a38414800f0adc000820900aa001c12c8c7f07360e3c3574007994a0e6c1c78c8f000e325a357cc77000e31e226bc2b700aa1abc12c84d718fd1abe57883a919490ade1048001056e180c36d820907a2015437d417d832e06440be42b78412000435782b700c620a476580c90a2d0ade3578063041200042be82b710511cb631e86330ba50ade4f880631dae161415b8f528df71bec57283a919191bee1cd839d15dd1abe10483d100020f2c1f3853d9c4a27621c2c385050a1632224c0550a7a11222f1c5e3063e0c74478469b832204d2345c31f102d180e05c86028bc7263419188de8b1b204419188488afb01fc08381030a4215f228bc54f13e200fc31483470b0a1cb409e80e9061213963198564882b246c14284db13050dbe3228637020e040c2908fcd0b26174a104c209000202e40678055146a1054272839b071e2dd45bb806506de278a272c055082a095c10480010172033c51a839b18ee0f0c1f3838f18f20e860328e2513c50e16517831d063e230a128c34704a10d3e02082c084130154104825716fa0e6c1c783a916ea2ddc1028ab084a313cc34585db0a89082602a8c7f070a135a072c63f00fe00fc06480770b7a178c184405584aa0944072800104d2375c10484e507423d1c66185050b1a02e413d81030b72015434d86fb0a2d))))) (q (q (q (ReplayFast.packedGroup 6 0x41ea852f0e0e107a19cce8d1c4a0ce221dc99f04aa11221c5c4c113a504762e0811d0e490a464d888ef11462d244d6402391e60fc2010c26905ea088c010821d06de07640ed800100460a42010c4db044608740ec802113da008410e81d903b609a417a836f044600040118e8d1c4a20a41c2c385047a094c5c9839b17190e165048256804709a417a852704de0944724807d0c72010454b402184d20bd41b78021043a076c1a380231526150c3b54021804609a417a836f043a076c05c8a9304a2175c1a3876b09ea137c00082230b720e1405c8001068e08740ed81d91dae052c03c81ef04d20bd411682fb096e11b415e8429022a1a042228e2505960084129838b137a0e6c5f3842117d50e2e5d58bcf17960e2c5ea402188760e6c6508ca718d63264210856d004110ee6488c8b18d2321c1c5c56d081e008212cc25904a60e2c5db425998de0e6c6394023843a075c0e78023025f21540978806804708740ed826905ea0dbc0008a93004613d41e885450786183430b83e704b238947c682f1940a094c5f0838f17ad008e10e81db0446076401182f0883f3b5c05c80c913e220e40ac8c50804709a417a836f00020d1c3108ed701722a4c128814b00450bc613482f506de3b5c22a847505e10e1644f833681172f34129808a85e308740eb8f8d0e0e19ca177ce8d1c4a267c11e833a825f04bc42242b78e0a09da14dc52709150a46746884c84b302e413482f5068e150c35984af08e5052e06485850a06052c15e4257989a09045be423f84522de41208c4a841332241cd8c9c82f309a417a83470a4e09c43b5412f80020c3c097415984d20bd41a38239022a056204cc2fd013218e20acc2fd034104ae2bd848a8197065c0cd81bb0eee39c2011c3d706563a5200dc60d0c2e193a000c0230196000400d8e7f0256010c0e684c11f0a08dc148412b8046032c000801b1cfe05e409581590e4505e601180cb0002006c73f820905e2056634684c11cdd008e03f80010036056412b8179019639fc391807f0002006c0ac82571e8e05e473f8e6f097e041c13d806900450566000801b113605e4000801b1cfe05620bcc001003601fc0bc823f04af010c0e681070d1209ec00c8ec4847f05e47a382590196000400d8e7f05e2112473784bf020e01a413d41798002006c44d82590196000400d8e7f05e2112473782911c5a3ce42608dfd13a5032e000801b19be003c6ad8eb11cfe032c7b582b7047e095c14d40cb8196153c77f80010036356c73f81590196153c1a380010036356c7588e7f00fe095c7ac81790f2e09dc3cf87050a4e0e1454582ef05c505e60658001003615043b180cb0a9e000400d8cdf009a356c7588e7f070a05e40c083c70ef9032e000801b19be003c6ad8eb11cfe107c7b58d87187e1bd406681b31cf20d0406584b1197601a4011823f0675107e000801b09ee01fc1b784611fe21c52178c25904ae1d6a148c2910f120e6c3c04291847e096468e839b1a09082611f82590cdd067e2a984f10e1e08e20a9c00b1f9901b6036843a8123064c0cf80d28037006c048820900023f2c70c86b507b1038e0ca85bd05ed006e048801b02a600047e580e2813f125429b809e81c7038c1cd82908463238c18b897482a7024411f801b04ae2e4c000839b1f962e3200dc23104123dac7248153046200041048f6b0132149c11a80550a02086453f80170d6a02440e581ef00fe0bc4321854b044e194c31a86330a263e84184837d05523f2c00d434b850221c449782dd10f1006e214841f069637046ec8c190732391c6e786c9085e1b5400d8dcc8697296c1cd8dc5074a170c2708dbf0c8e10bc2b58dbc85e3000435a8fc50cb2002c7e583d70b1a14343934153800208247b580990a4e08d402a81cb012208c410c889305e2152c04b86b50c862a2c53f801700fe089c0688653035e150431a86330a263e84184837d055213541e68153069611643e583230ea1054e12b8b61176a2eec0a985fd11920a0447344d58852095c26a8beb17a22d9c1cc8e4717c21b2421786d500362f7a26ac25707160d2c1cd8bd50b8611663a1889687170e6c5d742f18a4e08d400086b51f8a196400585eb0cb6095c0008fcb07ae18543938509096e11945e6423184120bc41188563012208c4178800109ca3f2c3914231812208241c584591ed60264118445980021dbc07183a31f960a42118c00104123dac293823504620e2c301851104410e2e0488209047e095c22c8f6b01320e2a22ccab307522e4a1c5c2f1041213947f480010392072c35a8f6b0a4e025c11a8a7f1c62072c03f84d50efa0882178c091019d0ade3b780e307460a4214dcab3171a0e8c5c94291977a090467940e3978a090467d4091841200040e480910522038c2b18a890ea90a46048829b0412000407187650f120e6c7e5878082571e0c3c08a0107461e72071c29b0412000430182910441024614d809107160f44095858c81230f4414d80010392072c03f838b0192031c2c68091182e159431d80a70796051c24a86430342038c0768a410576132c4ac4147814e0f2c32182b681230a6c1e8858d0716031c06480770002086444981c9039601fc1e5857d05e211640818195033216842de80910286051c0ae80e101de15c4520886508820aec5148cba88b3040c1e8858d018e) (q (ReplayFast.packedGroup 6 0x5e60bc8c85072632320bcc39f070e32520a3c001019604bc724863906523994010854f14be14fc1ba87ff04b104be000802100a6032a075c4e508e9014e05c80530dc6076c03c80770a9e09a417a8a191d8239042b0833701321acc17d822d0c52153c2b286330c6a194405c8a19066e1584760826905ea0d1c1878e3109723e3409784d90d6e051c07580a11ede10b43a98d9e825f0acc43d411d8f962662065c0211da200842b080010446032c13482f509ee088413781db0d66076415882a30042153c2b286350c66160c08e8e951f961df208ec347065208b40da80ef0b91032e13482f5044613dc11080210a7a033a01ac3f908dd0086010803502ee04740bc826905ea000415782a303960724544841505620b2476b827704f2073c0ed812f0bae032c71883d58676090c224417784d20bd410c867704ed04fe13482f50206154c2c985d0823b00d40bc802104d20bd400082af0546072c0e4841505620b2476b827704f2076c0c880bd037602cc0bb835b08ea04fc1ea825b04862e445ae8b97156604745c9417784d20bd413c819702e2066c0798277039e3b5c1a38001025e0cdc0bb836d098a2f04250857b1c423f3c29841719de20c342f9848a806b000401a832f02e10fc674a83dc87ab175c15087250ece2b5c08f8b568543383c518417182e23f2c01041718042000401a83251d2a136c0e4808502f20f62095c48112a500d6010826905ea00040e581c9082a04ac195803504321a4c525807c806b04ac13482f500420b240e58415039205e411081cf03b6076413784a1006a000419a808506560ac4157834702e20f520bbc65f025d05c6042800110a205dc30c81710c9e167415084310af603bc74f43d58bae1c1c09f42a18002021442881770c3212344038847061e39a40978e210ef6116c1f8896b131e3adc22688e282ef188c0bb865f0e0d04fe09b8725027e096c3c9413f96ca2ada09bcf8f026e096c26b4137976617045db4035825600840e5826905ea000411081db09420b241588415068e04dc30c864f1f9604fc2bd84b70bae3e342db8439006904fe01081cb04d20bd40008221082a076415182af019e27c42e4815f07ed04de095802100020cac74a81791f960f52095c02104d20bd40e58415039204ac10c86890d2600640a2412b8002008413482f50396105411081db03b209bc095813705920ac41578fcb10a2073c09788070bae0a8409f417182e206d209fc77b127904de0e582a3055e09a417a8137019a1bd45138337045e08b424585c901e60fec2554137839627c409f85c88257000401082b104d20bd4164812b0442073c09785d7100e3f2c09b82a1877e276209bc00105620abc1878fcb026e2142095c0010042088413781d903b60ac413482f50396105415182af068e04ac06686f5144e0cdc117822d0916172407983f90af611b461b412b804208840ec81db04d20bd40e58415039205e44f885c9054204aa1fbc62f01e50a8600085af0562175c15182af1f960fdc2364137826e0a821fbc26905ea0454079842f07ee0f547b789528b5f0bf42d7412b80020a8c157866b025516be0b383368ac72a741ec44d79c1e36ba0bbc4d704b62eec5b08425176904fe135826905ea05dc1e484ab066e04fc2b1442393120dbe45182dd12c90a86150836f084610946ce436f9b2e109c6da42a1980e30242108c0e825709a417a8347015e057c317833701e608bc0954179804209a417a82a102f216bc746836f044209e471285b383220d6c7c684750f5916be54086588a972ebc1208ce88a5f33bc1208bb68a0733b41208bb289ab14241bf417980420a8427b826905ea072420a877102f23a347128e3113b1122629d833682f309a417a8021039213dc20a877103b6073c1648179025e008415080010cb211fe19584618b0a033a150c26905ea010c10c8772831f0c341958c3a81cf16cc2d7848a804309a417a834700020084073818f043a088c0ed81d908c220a45098d9b08fe213415086671c9201f470a80410c9e21cc26a862c85433e4403e80410da611d470f85c7023e1c92103c5ed028612220c7c0e70042088c0c782071426366c10e81db03ae076423f82a11c3e175c1cf8fb308bd0a861a380011c9201f470a801100820da426f82bd0472134415042078446039c1034461818a213220fc6c70dc220a20c7c021031e08747c881d70e0d063e111810313e200fc314801900fa039e26d85030042088c03c841f043a076c0eb84611cf6366c5098001031e06bc1d28e1f1f6614bc07381008a5f137c19b84b706d9039e5098f91074a387c6cd827100020c3c073846d096e1114710836d1c4a19440ae8ee1078214bc2dc82dd0d522184459854b115516e6468897112ca25b424d854b8bbe398a297c001061e26444718ca91cc6094c3a54503883e088c03b8079017209a417a8347019214bc2818093092a152c78182bc8ac708bc245441f89b6008420f845f0736284a2a5c7450cf5117e22f8ea4883f107c297c26905ea140633b8ed6883f088c20f889f00ee0d1c05c80c90a06000410e81db09be0cdc32f85950bae1396710846c89bf09a417a82fb045e09b415e44d58a5e3a541368a96883f0084081869303ae107c230c7071f21107e081822300f2008434981d7083e0f241f38e250ab620e220fc1031dae) (ReplayFast.packedGroup 6 0x9e428585530435007600b80e4800f008400e800709b6020a003c01d00f6000402585e102063eb4000801d009617840038183044a2154198832f10ae205440381330dd61ac41f78f07107d012e00e8007030601ec0108001009602f473f8125029604fe1fc8adb074624da092ce2d064a292c1ad819113c502f600e8183004201ec3338675017a38b42d1404b844a040c7d68855024a39fc53782ed042a012a092ca130a2a207a025c00110aa0cc43fd885700020c3c40a81330dd61ac41928f88800f0074000826b027e08e40a1807b02063eb42d1813f003a000413582390206078404981430042049413482f5068e09bc0f18251009602140ad800684a3000400e8239020601ec7d6884d08763d1479c82fb1ca108e6333835b0dce1be210ac32f000104fe0a1813f003a01ec10a82731f5a168a10ac13f0002007419281b0827f000400e807b00420d1c1378e2d0286049409f804b087504fe042815b027d050e26d801c827f0c9c0b389d30342132410a40bd942602f42b3401d803a01ec2b04125a01239bc194838a817b052c1cb8aab04aa2dda00ec01d00421c5405c807b000202f419680af09523a5451383dd1f0e018c52540bd80421c5400e80b900f609a417a813f1d2a002c13d80bd03c204940a141eb8b560db20a5c25304b6112473f8a13146e159a0a1c0cf0cfa0f62092c7150002002c74a80a104d602b4092814b02860b1a0a5c001061e0fec142899111c626545a48894817b008438a80b9003a000409f800b04f63a5403d83470296033c1ed80630c1e186405e414b9c5a000474a871504d6274c05684c909823aa40e680a10e2a057c4ec82c7079e052c32f85950c45052e000830f12760e1a09fc01d06560002092c65f0df1008e2ab813e803b008438a80b900f600040118e95066e02bc51382931f0a358c11c89f90e5e18a426484d111360114754808b07ba279400e402380020ca401087150172052c31b827b0c6a000411682fb04d20bd401181e103c60b5428385dd0dea010444d84df0cd5008e03d800105f6052c31b80210e2a19ac0f58ff100463e4450982131df9008e010800105f6052c31b87150cd607ac7f880b904f602b443380210e2a02e413d8e2d00020c3c4ec825112760f3c1e284471db63bf409280231229094638a80cf13b20f3c1e287ad062a3b6c23286a883d7008438a80b904f638b425f85971d5207ac12c8ed282970004194800105fe0bf411782fb00f609a417a834704a2052c073864f04e20b4a0a5c07b00020bec11782fd05fe094413482f50296180438f817784da174a0a5c0210e2a02e413482f5068e0004187810317520b8c0bb86cf0d7a38b4006848b039a27642bd814b1f2202841e783c5090a0e1a128c0210e2a02e41a381070c9e09ec12886f90b6a0b3c0d0844f08720dcc23784f9085a387a21cc5b500421c541a380b9020e09ec16781a1004239fc38a842d1136033a216c0210e2a113c000830f014203244ec8ebd1dc20fec1428415933626521fdc001061e0e1e436892311822d2449243738042113c38a80b9020e09ec27f846f06e61cec43387ac84a3008438a80b9020e09ec25f81eb0d7a38b412842599cfe2762128c9d909fa13e4769417784d20bd41a3864f04f6039c28781ea829707cc35e893a817b1b3c0f5407b80f600040108cdf001e18e419586590ec60c9405e8f47103a0a1442040bd80f600040108cdf001e18e419586590a9e356c73f817680f700040a58331064a18e405e89dd04e2005c0078e9509b6008477f845509ea01ec3be414b8a4e008413482f5068e00040a5832b0c2e150430685430c721c540a980170e0a193c36780e703d5052e0a589dd01720e1c0108082829700841c3808304a209c41c3806304de00840a5800114320cdc17d8f870d6e1594332863500420b540fe825884a30e1c031827104de00840a5852704d20bd40008cbb0e2a094406881af066e0bec74e82bc87f32f245e8839715750e1e49d814b0042033c1c383c307ce20721c3c0210296033c38a854f0aca19942938001070e2774709819b05f60b441718258870f008438a854f02ef09bc4ec877d1c5a3ce46fe8e948297008404981770a9e052c0728f52829705dc1e883cb07ce052c000858505f6008415e893b13b20e1c371881c870f38b47bb8ebc82ef0f440a580010b0a0bec22a84f30579052e000858506520bec0498099004209a417a83471e8202e44ee82710296159431a81770d8e038426e41778c5e0b5471689d88297024c000858506523d0405c89dd056632ec0bb82710172024c1a380e5029505de05c89dd04e2083a065ce37188d019e5bb82411891008601085610042032c3ca838702ee3a440338ecb1d1a01f47128829008a0e121fbcbb9047a095c72f8ab0870f000401080cb0f2a076c11184f705620e1c0658e8d00421e5471285d7073f3e343d6438784d20bd43458474825f0c3415e84f3025d05e614a830c825f148c2f7848a8197008440480cb0042153c0978fad02f218e47c18e4882f304bc192800081cb00340724147895e16c4245412f819604bc10c802104d20bd42a780430d120064371807c825f04bc2b080208117022c0bc8253070e2f241c98bd0825f04bc06580210a9e0d1c0008e490c7238540a386650c9e08742d381d91eba137a1c3c39f0c81))) (q (q (ReplayFast.packedGroup 6 0x47c88a130e0e298c23485c31c3e11747bb8470805f14b410d40218dae02f4017804b00ee022c000807b04320a8c0e5800700020cac7de83310cb60cd402580a10206119401085e9021e13b423a8118821f043c16986550a62039a08ccced048636ba03dc07b0179038e2328b3d116102f6025803f000e00047f48aad1c9220a41a086c70dc100be025807b017a2a0c3198635068200bc00082b1043206f406380c900ee022c08180070546072c157842b01c605c41e4815d0a622194289848b0b0603bc08c812c82e311cc7c6842b150618cc31a8341018e032408181710caa0f140778367128a26c44b2880505ca24d20b8c0c7019200fc0ae853110ca144c24582070dfe160a071c04b00ee01ec0de80bd06822a0c31a80c7019200fc23a80e304721102071c0ef014e172205ec02f000201ec15180a1015e000419b80bd004100be025807b037a031c064803f000e00041358fc701c61a3404981a1099213441198497022a16dc192802e80f7012c064808b000e1b5c10e807b02e204fc203804b007e2a0c31a8475027e029c3474239814e04520b8c08b000e012c36b821d00f608e40e78005019201dc01f84ed0e9e04fa03dc1cf000a031c064803f01c61a34049807a828716f408a81a0825f0bd414087c68043001c01040bd8bea394a045c0070002022c7f48331000e022c7f48001013f0cbc0a1408b809601e425680070002027c30b8a830c1a02f402580771f921adc0458219054611d419582d11e0a1c1c128408b8206193c0258007043a1b3c0f682cd1ca22e0c045409f809604bc27b8375025e13dc04f86590a8a149465d80bd02e1095612a825707122fac1208d1e84af341c1208bd484ab2f741208d0e831f152c2978389176209046754171820600c40ae806908ea3e345e68c930482340204fc001025e012c03b807909ee196461d81410a8a1494157821919761b5c05e83370b4206bc772817b013e29041e6810f0e0e20e2097c0071976012c03b821d03da1b5c05e8079025e2a0c31a8507016a00c2097c04b00ee087405e8079095a001c65d81ed000204bc19b8dfd1e72022e239808a80cf019c11e8253171d04be0258ee5148211d404540e588aa063a010c001061e03941408020817b012c03c80770142032406383d1025e0d0436b8a830c66198c1e983cb015e029c01480e101de120c4658001061e11d405e412f8002012c0038f6d0dae04bc30b860d07a201dc08183cb02ba05c410e82a304aa1c1c2ee82d084ab20e426a8a71073617fa0b8c0010c1a185c1e88103039e389400288390c9e05e4383412f818e032403c8077197602bc053833700520d0c2de80e1052a05c427b812e847308e4678823d18e908e612a8aa682830a8c1868141027a17220f3c4f308a9060e00381f30f3105e62a1853b01cd049605380af00520cdc09e81788097012c2b0800104ae0ac40928183000e095c27982390096206433480130ca615942bc854d196e079c105881c84af001c0c18125103208e40258669002614fc29c876c84a33e342814239824a040c025800703063bfc40c42359ca23ce2065c0cb047a094c5c6421b85fe08d210ac57b1d3d079612b823d04a62e4a092c0070306088c27b80130096089c08185650c6a07240008221200604940e7800500de144451185071d0e39440cd8ebd03c70ee437e4183819e02bc0258561019e012c0c181b303c30d6c0818efe8307060c0038eb100960f2c321893b11f5060e00080070096056e2b080cf02be3db42a0806b0eb2400c186406b8c660d7a025c04b00020cbc0258001066201aa0a5cbe10b862f92035c06b0002012c0038143864a1e1a05bc3eb109901ae03580ce812b084c3cc408f811e3b245f4408f8482096c68e406b809600041978007016e361c1118f55011e0254025806b000e02dc6c3822306d6040c01540b780d6012c54186351f8206cc05380ad1de6141a035c0b7000201ac0038d8700960cbc1118f55078a088400b808f030e00aa035c0b71f96012c1118001065e0c9419881b30682001c0af806b04161e62072c8c7128e25245a48876816f012c0008331000e02dc6c3800101ca0124025832f010a3d541108017144607b465d83d4817b0d9c14840b78096000407280a7000e0c9411981b3068218bc0af80d3096202dc05e82211d623fc425f837f07a9039600380e50446361a035c06b03c9039602581b30682039400386fb101608f4264868d09d504fe23984bc826706bc0bd4021932a118c01040e5800e267c21d823d1eda0cea025c007187e00040259003044203947288f39024b3f2c4ec40e5800e30fc02582211f9602f60038a2313b101ee26486da8097001c1118c3e805f040c335864e80471b3c017402180020c3c20a40078042001c011804b1d96020a025c0210046001c0258f7b0105012e010800704d20bd428087148047012c000833100f6012c00380210e2a008c76b404b809601ee0038e8d0f2a389401080bd00f639fc758833b048204fa03dc0070f2a02f47468e2505de0f441fb82530482095c033839715b9012e00380e500f602f413b804b020502f60038e8d0042389405e407b804203940038e8d00f6270c65d81e104f20dfc2d940e5800e008438a8ed7147a270c48b80bd867239fc1ea407b9976270c2bf404b84d20bd41ad819104ea) (ReplayFast.packedGroup 6 0x3522029c3a51a9d00be0678f83005e1b8c10c880900a500be03b8f830ac2149c7e28533044a0c3c0008f05005e1ad4761864301ca08740e282b104ca0ca434f86c10d6e037c08184d50169040e3cd865106a23e3423a8d3112821162072c6b50c86032a06fc72105a9032e71280bd800202d623a8822814b314c62e802118cd021e0648086813f0cac31c409581ce0b52047c157066d021e06380e1092901ee147833680cf029c24a80c701920d142ee8f5b0ae20682025c5b50b3d00860e9851f1f75001e2f7830c8003012c01080830096019c010800700f6158461f80c9010e0004192833106823d4c3708167007e219c0c140878002019c02580c90042001c03d8561187e0d047a986e102ce018401f8867052601c473f8f7f10723c24151832505a21e6413f8213025a043c233892c80f700840258067000e031c149807b07960f9404381030e6209fc49f40878096019c01080c9000e01ec1ad8c3e80f7019c025802101920a4c50681e10042001c1fe40678096008404180670042012c00380011f0a01ec6cd8233010e0c9461f408780ce158203dc04b00423e140338293000e00042e580431cfe07342608107046e023c03d8c3f1efe0cbc1928095031d01ee033808f0096008414980071f06157c332809f1201019e010804b1ab60a4c0038f851ed6019a010c07b0096021c0008021014a040c2b2863b007e2ab4724841e814b004c33282c2810f00840438560813f063c2e18254810f01ec0258007010e0e9c02581e500ce0e6c03289ed0195021e02584f706ea01ec010804b09ee004c11381031dfe000415182190096001c72481451ed60184032818f05a21ffa03dc07b1f1a0004025802101ca021c2b0807b0206159431d8661016a027c1e880071eda029205ac0c7019201e41e580af014e190c3ac88651aaa050a052ca05192608f4680409f804201ec081804b010e15943308eff00d615840038f6d00f201dc00081bd0249021e010807b02062244010856100f63e3404380e5021a18d401086b7017a110c003823f0d6a190c08c408780f63e3408686350c66008400080a50eb21adc072804b000e01dc33481410d6a190c7b5808710260a8c15782b10f361944299807b00e20c3c05a8edb013e36946d58bb31b6230346bb836301be1aa4019856d020a3bda05ac0e500f612341e68e55009601c400380b4817b0084072807b0096001c7c680bd047e1ad4321886505e102f603d804b004203947c68001014a0434334879b0c661d6431a86b70ca214cc03b80071026050435a864310ca02f476d809f01a339846d640bd891a0f340258071000e367c05ac34b0179029601080e500f6012c03c8077000e06bc76c810d0c6a19a435b80d1016a3dac0978443088235547128a410d0214dc26580a504563f4c7c685290a060d2c22c811d0b0e2602097c007000206bc06880b51ed63b64072807b00963e34432823f037a0ac415788130a0614a4052834b079a2f3422c8c930482170c68141199c4a0872086c02100f62dfa072c07b08e9037e06f8987093e237204fc79b0696027c08e849f1085037e3cd804b00e202f625986ef111e26144aa86851151027e000830f0696047425986ed0e123d7c440899280cf07941c7806680f7008436b8007009601dc332807b043a027c045c597044d01ee0108001037a0ac42f28e070b4a1d7a010c07b011600840258007000201dc784865b017a11942eb82b1043a387c11f811903cd02f605e80070042012c03c80770116000435b80df043a366c509839b08be38c425f84c103da3b0c4ea40df8042000415880df0cbe03aa06fcfcb00420004158872d1e12001c05e808b0d6e012c10c8173055e072c151807900ee037c0d7833707b21ad40a040df800e1adc5058fc9025e012c258873906ea11b421780e5107102f60108f09009601dc04580bd043a1adc5058001000e046406f810c8233185c30e809e821b32ec0f689d514ea0a94099833681bf012c0038001079a188465d89c3059607b45208a751e0a0e1205ec0211e12001c02580770116000410c84f70562174415180df017a0f3431083c70cb215f40ae818f01cb196c4b98982817b282c0108001054613dc1578f09026602f41b680e5066d02f602584f700423c240978077000218f4300852702821222055c141066d02962d0817a813f3afc2e985ab03d9022e01080010116175c158809e811700840008007009602f404f82b10ba2086422386d71e12196c06380770546037c04580a512e602ac4c1836d10e60fa2055c5d1000e012c063803f0002260c7778f2f07d221cc2e9863302490296003865b12d6012c03880a512b6263c45f810d06ee3d844c140a5809601c4000830f153d022e1588f09018e032403b85a91c420db4319863b014a022c19b40a5818e032403b803f0282024c0a1409f8dae001c01080bd1e12012c06380c900ee087405384950e3a061c5118f6113060a0449f408b814a02aa03dc0071fd20004198809e8043012c010808b000e000403d8331065e0c9423a814b04320ac4151842b021e04b423281370542046451c414b9f1a387a096c8f712fe26dc0d289488233170c172897111a20c6c4a7410f90c2222443b81a5116501ee000807b0562001c32d8021011611d45318465026e0a8412d814a80f7001c32d80210116)) (q (ReplayFast.packedGroup 6 0x92a01dc4750002020401d88ad06e900ee1428f8d0102020c1a0889309b606cc35b832505ee39fc01d428584ee3e3469881e994e60ba45244081850a02d40f48043010201940f3407b858201ec15e42cd871e3562163ca13073609020f4ce1f07320902095c3d902560f7a0e6c49f10b9070e1138a25060905de021808100ca250a05ac0011f0a345404181c302ee16540f5865f06da1cb42d386bd039a02d427a853b0ed905de04181c30d6e3f247c28d1504ee32ec0bb81cd1b2602d20e6c5271ed609b42e88692816b020c35b81c31a2a3e147e481771ab607cc13b81cd128601940408041016a07a4279858f1e6615f20f4c5d7143e222a0bbc0631d5207a40bb8a750c6e18e476b42c3898615120e1c2770386020c7bf8d5b09b632ec77581f3150618dc0d9834114161adc2588a410e610afe47b851511810a866b289411a6a170469c429f9e660f5a149c54707d10a26278827a838711d414481c305c639fc686867d03e61b3406841c3851239fc14480831f1a1adc27a82770cfa0b4416b81c301ce149c5d4803a852307cc36642899f1a1f14142c29303cd0a060bc827f8016006a13bc015010509be22e874c84d700043a042658a86102202cc36100b1097622586b282a7000455440d9802a054a019c03301b1096e7d4868884b316d42e64257800224c212ac0010dc9094622584d2844f17bc11341a7834e38ea126c365002a004a018c1cf0061092e7e08506848b2fbc5f9824716bd090e14f8308848331646a88261173d080e0008670812b02540df82d081db03b40d041fb83f6080a11fc23f12160c84189890e847f230c45c88ba847b057c185422b852a0c12113c297060d051e0a3864e843715dc15f413781fa03fc0144133879214c2018c0050d9d005600a87630ac2150410d856107a2019c10d80311e4a01fc2b08001007e01ac09983d1026e02bc053809b12860c2c03287368267086c06480310ac23db409986e28437033c7f981370ac200c406585271e4a00540008a0b00d6086c04d830916721b8c433828f008a38b44a14137806200046a18137000200c46a180150736343469d421b913e383450c40fb882203ea0fec4f30b3507861a284970052068407682d882ef16ac3948176806300c43328a83006208ac11e85610a820c3c00a8001044e06fc0fe820b0eae1e443c6846505ba086c0ce83a907a20782113c561006214e4332853f044d08f601886650ac214fc29c80151a2a089a115c6650ac214fc29c81c1044f1db42c7875e844b228424888a6843704241a6420f87562c52070c0e10201081e341897c83fb06fc0e1843d05a20cdc05786f483e316d408b8fc10e56122a018c031000227bc43741e783ce324c6ee838f1bd5079e1cc838d09c507866778bb7048e31ca0a5c3991c9d00c6018856107a200fc3908015000234547a9814b00ca07f42ea403183ce011435b87210ac200547c28d631a2a219c29b86e300623dac0f041e783ce005468a80150d6e1c8416b806b0ac214e47608001128614443258f391c4a122c7658f4505f63ddc2c183bf1f1a1f120f3c01503fa07960008d9083c30b5c1d641d3800207365cf8c59048e33520d2c48f11e906760ce83a9073a36620cecb2507362caa0c7cfb30ba5060e3fe8a6704960974627417396f21cfc5e1414b90ce052a0b8c4bf0996166a0adc3a915cd05661c7839115dd052e7c285e68137052c04d88d50632239a0abc52d0c9d050e6e8873d193d04b66948c5504be34da08cccd11a6e093469440df973634dc1318d28817b12d400089fd1d1d00be0008c1e802b00540de8119005d026e188831f11b500be05e856107a200bc033c00110dd00be05e802f1e4a00540de809b000208642b0806b0dc60f447b6812d0702052c1e580af00ce190c0ab87511a6902f60178f250136005400080cf14163f2410c856100d61b8c09680bd182e14e40a1838106123e8435a8e0d0552190c50c80df079a0554475831f11b9037e035800101be178a0a1c015019e158427b837501360054067856104321b8c782814300020e6c5cf824b19a9055e000839b0ea234aa0a5c31d06460c5c4bc414380022e941258cdc828300045d282631ae1026e0178001002a3f2c0984015844600bc03f809b002a2464326806b0cca032476780c700ee08740f8871d0db104de1c78d3c802b00bc092809b00ee01fc10e89191c821adc2e8818713aa13cc2bc80148137026c2b083d1000208741e586431c4a250a099c517087d04c66a1839b1a75043e0008a2b048a27fa065c0010266032c12e824b1881032e0008130816b0e6c0e88c62813701ac0178a0b00fe032c37181db016a190c7a2809b06120a5424a40b58002290405a40cb821e1ad432180cb043904ce0008eec824b00041448c57173a09846a241198ac213dc113402f805e246436b808b81161742017c119005e3b2c09280af02b5049608c802f00d6158403c80770dae3e0c2a08124825f0004353411982320a8c15882af00023f2c7c684751a622ffc6a58d691a4a301406a412d8cc2002c2b24119805e043e23a8f8d021b000401d410799aa2e7c1278d50820b0004593410380020672072c00119a22ccc69b402f805e15847b686e301ca153c10740e59eda076c05c80930a4e000403c80c907a2056450e894281bf12e460240218042) (ReplayFast.packedGroup 6 0xd2417583f7134e07ac4d4800105860c7c35f8685024603d409d89050922268a068c0151342227403880d1130606a42298ee90d0a1afc0008e4a81a306cc432835b08e63e340684145828a0882169cf470a223dba15fc2bd080a25da0cbc0011a5505ee0cb819102f50aee75e82d2833f007c7a0411382260b42087c96905ba2632001c10f05da043c31d80eb1f1a000a087c2b51f8e0acc000810e8043067c010426180021d2c5d182611ad90ade414827d80c60652139c3e304e60f9212dc56b12b9003e0078da084a30d3c03e41bb8c6a1f220d2cf8d101d067e1a883870709065610e803a826b0c2c1b840f9880a18e2028c2230521001e00382b70a9e13dc09a844b09e2164431f863700a2189c25483cd0c8a3d1c07c804d055221ea07cc591057616041c4899c80a313dc00382b7026a112c27880011e8e00d402880f9044239fa07cc2af09ee112c1518621066213c42c880f909ee112c29082fd0ba2088417140f99a662fdc5cd8d2b1a421ba469c40518b2213dc31082af00020dd4600884a800f13dc07c804300a20654151832b01161964003419581f20144026804309ee112c045819504fa0aec22a859109e20d920cac0f903920144021808b0f421c5401a804d09ee0a440ca815503022a2c155829704a21154180817705c60afc69a419588960d1c0ca829709e2094429384550e4e0a0c182846e832b09f415d861b08a903e627b844b068e06ec07c86370c7e13c409a82730b220a5c19586270d5a06940ca8165057503e612d8cdf06be088201ac4f708963ac4024803501f2161429380930bd60cac1ab87611eaa0f4c0cf840a86af07640ed8357091500d60248eb109ee112c09a89f1081200541e88f5507a63904205821903b2076c3028029049a03f414c870f0b0a09e40cd80f3006a0c22205c2b704b609ec194869a881313dc758817308aa0f44128821900cd04d62a78fcc81f339641e883d31d6213dc22580f9000213c42c8823b066a3d5454c821910dd03e602489f104f203e47aa8191066a04d2203c03b0521100e085845315c10ff601d80ce87f700ec06943f986820d1417143f7802a22744c182dd12c10fd62d4874887e7139c35287010a690f6e28e847b0bf60fca1c9c4a903010e2e0cb838a8467354c59083a31ae5029611b82330a5a29a2010c0a503a2348c0108d52871b024c797420f871a0e4c10743d98c6e18fc31243d5897e39ba1d6cfcb05790eae20082bc85170a2c72843a78796401437e439d837e01bc0144399893e233a1cbcf51154a151a1cac36108a90ba631e863305d10e3658e83951aad0e2e0cd80f3017d0e065b48c62821f043c52340b3802600a41c080b2871300044454387884210346b043859abe104c6b743818c0a03ca122c001048909060008240833f07040cf428988960a22164c44b05910dfe0548ee28587195c16142738a5609ca14dc1c105350dde00980150fc10246048873286e70d14350419f833e11da1b5c1bf0db5099e00082668307060c42f4357852e069208ec11d03e90d561ab83550c6e3e7a1b3c23b1f990d9613d82b7032e3a821b0c52711a63c12139c2731c190cb631a832c867b039c2e7432f865e09e2061c3e70c96030a0b5ce2507ce0cf2003c25104ea065c003416382d6058c370435f80222d620f1c029017e078a19cca231d1a0ce2060c73b018203141be41bb84a23bc40dd43398672389425f8a3a837706ec13a43519a92354c2078d4c869b32c42088d46869707040ed8271098905960b2840a867b3ce47218a2281870f941f180c316750cee217840086733a347128251187a09d207cc1bb04f102fe05f80f8847718dc19e416d8c6a08ea0b2c16d02ca0682197c6c509e10c1631a832e83871c4c41881c284fb01fc113830509e209f2197c63d0c8a051a196c63d0c8a19240a3421b9062086c2014327856a0abc315432387760fd4245431b8022285a18ac96705ba262a045c315002a004c045891886330de42364317863e3dca189c00106250c560008b128627300c5f9824f16bd0c4640d880d1041055e7e3815713a507d60fa88cd10b60b94472411d86460c7408e42ff857603a42e4412185fe226418c8886804f3a1409080268617389418540df8002037a186cf391515009e698802717fd0c2e379837b090e143416b4291852200045aa4309800207da17fc31f06222232148c001052239fc0fb42fd81ce0b4a17dc32509b63ef2178c0011aa234ec1318b9e8243048408f8acc85df2c7c56f8261156909f60cb827c8523081c14842c3800229b2148c46508ae21aa10fc0011a6107ce05c8e0c825b000409641d58a8e0f8a0d2c307061208b439b4183893a126c0d2417389a20b0a0a1c14302e6098c0ea416f9a32060a01dc16f1cfe00ec041821f02de3d4c0328015007e219c0f98fb30ba21cc210fc47500763d4c0008065007e219c0b78e7f0522087a0b7c03b1ea601940b3c001128503b60b78167034103a607480ec84631b7c11842ed8c9218ec2e942e989e61ca4303854485b32fec2068bfc859f197c2e942c78c8a18dc0c7405380a61f12142c5471ec109de4328a1d0aaa0572029c39900a5092e32f876c82ef197c31340b580161c9a01dc001016a39fc05a804510ce00ec6868fb30ba209dc0f9873081ab109c06a40b582ee02d416340818b56)))) (q (q (q (ReplayFast.packedGroup 6 0x1561a4830f026a1a4c0f085570aa6178c10a813900aa065a10ac3490bc606bc05c81b11cf504d618780b903b208540d786ab035e04dc09a4215863a005447741e181721a4c13a802107b1065e05c8693032e09d20e6c07700f20782087c349039a0b741cc810e839b07344534213802a2512108c211002a136c4a24211802a26220f3c1db03cd01ee5e0836c800b001403d40e1800a03820b1c00502c5083e002828082cb00140b24135800a04d2106c005042903a600280e88403001417440ed800a03b205ac0050169006e002801a83ff001413f4147800a051a011c005004507ee00284c483f3001428441f3800a0da20f6c0050e510686002854882e300142ba4121800a2f6a077c00501dd029600286e0810b00143274049800a0682013c223000a0aac0498171056a0ac41108b95168a070429683690092029411783bb06120f3c0008027024202446a08d3f08320892024c09305620aac024808503da057c52841ed800a05c40498221168a0704296836905622e54117809b1f961d720e0c1c1046e076c1364171812607040b888f913a608dc11181cb03920ac402a830306ae08820c1c1830926127424f89ae83cf384414441e5800a0992003c219000d073e2788ed6834b0004631825f1ae1000e001803a833302ec1fd4197802a1564530821c832716442cc848a831f3acc16986b4829f07bc01d818f029e064c57b81f903f5064e0a7821303f5063e0a7821103f5053e0a781fb042e07fc65a414f95e62c7410081fa82033dbc35a8272812300045fc4083810621ba017c0bb005e3894048406980d23f7c43f82df10c501a618a88a4805f00bc06380bb012201a411083d4812300bc04884fd1e99024600080c70e3500be01781f30982132400080c703223d34048402f818e00bc1d4815280131a54381825a800b00045228a55020200140e78343032606641a08201032e290c0c7800905560a9c10e8a4713ce08fc2ca83f88013065c521818f13d6272452780050a0a040452c84e10b86096c20b870b0e1a19fc34c820d13fe0a8c523814f139a0f3c1e283d10011063e00281cf05520ab410e818e832f04040cb8fbf000a0b141008101039e0d1452c82ed0b8624247e5821c832f001416282870202065c0d283ac832f27ac0028201032d06967d98100832f073c1a282210bee26e2080c5ff07360402012c0410049063e17683f88203000452a402586be040200cc025003203f435d417787a206020adc01510d905660008b2081870004588408781862132001c003010d04fe0008316827b04f41154021802a008209ac2ff058104ae225832e825302bc4e58f611a1a0f7a08bc3b502b9027e1078906806311440ac815a801f161474a800f0c71008608b812b08aa008404f800b013a057400f4021822e00ec09584550042045c03b80310c1618541e6812900160b2a094cfc509aa079a018c117006204ac22a807900ee0d9c0b6801f0a4e07cc0e083a702ba078c50586b502523a52095c021024713d40854117822e048c2938021052207cc069818d025611543b081db053629fc230412b822e11fc22a4117804213d4184411185d62272085c00100a50086000802081e310d406040218042150c085802101e20f441e983cb07ce044439a86928223070429381170b0a17ac0858347006209c400d817708e903c608580cf01e208b47a2801e81e3042c010854307fa070406784950c72282c05c83470a4e045c0948475069603c4088846c825317ac1a3855905a6006c121825c8043042c22a84f5004202e409483d3078e033c1f383a1128504a66b5839b1a99008622a84f5091a00842c28c208043115427a8cbb0cb2042c01881c1045a0bcc246886f128600ec24a80c1143e07bc21482950041042e0858f6d019e149c35b8237002e3c1465d8659032a07b453a8474821711d4782810b006217ac195817682473db40674117865a1804239410b88da3f1405a86150a4e070432285b100f500c6279845509e6149c0e080310b22122a018c4f309961844303803101e2042c1d9839505560652085c4f308aa165406c86110c0e3f1427985270382176c0a3826508e60426110829081e302e414440d18a8e057203dc5430942051a00fc01f00f60344784810881a300ec068830b00f6045c14586f300c604d42d482d501e20cfc00f80790b5a125429b80a7077a04ac6fe8f0480f7034403d830b13ed01ee00f807b02130fdc0f2407b9506194400a89a7003e2274038846912c20b940848a8911d2068c09486870e2e38d41cd8196803f03441ba84bf148204fc00f84751f2e06944f986350245007e09f8375097e29042638fb31f96011406885a9031e0b3c222866702160b5437980f100c6219c29b849506e6007c03d410b81a216a47d9813f06ea12fc52084450ba23f2c022803b032a01dc0f6889f02163b5a09fc375098e011406882390d6d048e54183f68217252c15f40d181a2048c1fb8015113a260c17589a70b5613340f5810b11d2219401d80790b3e029c35b8a75066e04fc4d483210b1904fe23688ad1c61048e0688865002a224c78489a708e6048c15880011ac9048e00a8f0908e6079c44e88931342114c502812305f60f4409f412391260c9426d81b306821adc17b82288217005444e8a89130606a400a89a1113a114c068810b00e2) (ReplayFast.packedGroup 6 0x5264d68989029205840d5897a82c30be4013414980022624451848d095226cc18f812d88ca2412091caaf157e2b1c01c8ab0821310bc0b6404180820e6c0e940b988e20e7a05bc983037223a2015c407005604b405b81231f9a151429280b902ba0424414807d008a0f5a096c4cf099612fc65d86690ca502de203802b016e000409683d102c2007c4278ad90cd23b3c1508e491f1a3dac158810c825b00040158a41029104261e6810a816f02dc27985d6816f0d6c0c88f090026199c015812d0a4a148429c81ed10e602da015c30907a2033c1e1802b02120d5442641098056065c0cc402b878600ac7c081091f1a06447b38e250f5906663188e72832f0f440678ff90a72149c02881090546049c0cb884c805718c47fc8f0906b604b40c885250a4214e4015412d8cce04b20adcfcb02cd04fe40f813f122a06cc0cc891a827f247c0ad845b027e0954460413f834a04fc0ad41a5801e249a02fc05f1eb9065e26084d10a4a07520c4cfe30755060635a8477017105f627b8c3b011d05b61bd837d09963c5a05ac16d016a06ea071c01501c5058e239821e825b18042ec40b38166319a073c61101cd00e620780388033004400c4063837e0d5a002c53b000901060008380804b15bc1ed4007800e058c01240078082001c0be4041804a3d740318041056a0652020c03b00c6019400b800f0026010423a846d096e0fd470381c3025a0ae40e58cbb02e60c8c75640079c923dac0038b45032905f67ae8e49003a3daa0bcc17319760a7a0bbc6fd0c7e3b9a039c073019d011e0238b3a82e307240218290810b197c141808482d309f44f641159ec2007a024c5bd022a01220b2c001034a350a0b0c01f109904e60008d4281ef23a407b88068013002438c40b980ca02e2075c54300263dbc0758fe90b2207541e1894281d71874308801306b2064402683e881cf05c40f24087810e053a05ac6150c3603ac30d85d70a76150c09c86211cf201fc05a80e702970054383413982720f3410f814b074a366209cc4750c4201fc30d8283059d04de02188b4825b10043798976825700045fb411986561dd2089c1ef011639fc105410f9ca20e0c28682ba81fb11c47c68d3e81971824309808480c30774089405f80be01840b240b980be0faa03ac01500ea0512059c0011aea092467040a583a2090201cc039014902c60008b16814b1c6434b867f0d221b542c58fd509323912048c1b50091015e00082ee8053004c01f8e49155a1b1c05287470051011e13482f509e100d67a2803c80472fbc601825f0121003e011803b001e28a41484023801e04e419980350c36187401182b50302382c2c885950002011c30383d10026043c3ff85d4808f13cc0594023801e00d430e861b0046060406582ad006a003c279861d0c0e184409c80130e220d8402380850b2213c2023c52709e619142b981e70535008e00780350c0e184402b80b102d2058402380230439011e05880350272011c00981790152167a059c0130a7605e42e740b18162003c01a861d0c3605f409c83cb0056004c026884c8163150401a405780ae3c7c00780350c3a186c09c80b100ae02e401a40b189e6004c705817d04f206c427881d9015202c42bb8579016502e61e584a7001e13cc09c8013055a3ebc2f8812a80af003c01a84f31eda161438885790536076c10e40358172015c25483351e3a003c2ca803502720ccc07e82ab04ae04b43ff8f3d03123ef207ec4a91e3a00d4007813906661c4407e87ff1e7a0b547de8e0b056a095a07ec0011e52046205cc057001e16647a6405789520cd40078b53024901362c885990a8d00d619a8f64801f12a47148035001e0cd40bb400f866a00d40078c01030205f42a083a71339003e0078139066615047f440359c520cd411d800f00ae3c1401a80b9027203f41bf804c81fb0fa41f183cb1c2d0136009804d043a088c0378f5c809b013407e8137073a01d6032822080af003c05c81390e223c7c1548074806b04e4426866113a223b2007c4a9066a38a411d8057006a385c0c0827905521c440074057817212a419a823b0272004c16085f104f6076402b813682c7058c7ae40b980760a4409c8013150a02e423a4139815e04e20bfc34d05b232c209cc33502fd04d61ee8e9515f104a64458c0508660ffa003c0071ab503b60768336824f08d419c410f89e6184429d81f9091503d630d81f303f902e6141836c80ab0054170801505ce0b6c4414027804e015400a891e80e700bc0694055802a08440138001035a228c4a282e70cba392c23280730d7e0d4c0938685091a03d449c8403133a25944d58559022e16d44d68491092626cc47780af0252006c1c9402784220bd410980550002009a034c52d03e5009e034802704463f2c57a4069804e3ecc6c84027821e009c05c8c0a804f0b241a480690b1e165c2ca8027039d043e05c80151cf604d41b740b9802a3e2c1b74055842608441a482f500aa227c05c800102720b2403485d7088e12dc482836d021d04e606780e1019e086400f8e8d01d300844e740b98422084c05c80010442075c0748e2502722c3c1c88d2c82730d241fb40e98692005421183e7078a2bd205cc2f5042602e4070cf47003d02e606480b9113e01e40708219014e03a424a41358172075c3498a990c8a0732074c0e90579)) (q (ReplayFast.packedGroup 6 0x140178003019e0ac400f8f7f00160cac0de81cb044200ec7a283f6807700545118a211ec2156c396807b0266092a017c01f000a000c067862f05620a8c00589d51eae39441688bc10792057475e80b8803f000c00f80ce8043005402a8efc803f00040028021003e0ac401780030c5e03b415180d302be06f401d81cb007a3e2c030833d13aa05d41c6810f08ea027a022cd7107522c7a01ec0150e0e174401e83c502ba0fda01ec00310dd00ee0018e7f10dd007e0108005000600ac00f82b1005e000415782a3025618bc69b8d391a4203b406d856d05e60f141468d2f0a320f3c2fc83f28057000c0ce4021800a000c0d98072800b000c002802b019d001600a84f7000a3f342a2852502ba26a401880210cae260a018c0031ee100167bf84f7037a00ec7bf86170c1a13dc0de82a301b207fc7b0815d00da07e429281fb000a02540a580308077185c30680150a7603641078147010a156c018402b800600aa010c01509ee3f342a2852502ba227447481a3004214cc001830f038a05f44c180cd0142099a012c595016a0b3a00fc003019d004600a81e88007007c01d80110dae0e5c00f80bb1432000c35b8a0b00761b5c03b80790022005408a815d03c60edc012803d032a3f2c15a82ab00b20ac407983df0d5e158a01ec15d076e004401d86d70a2209b2012c01f02ba004408a8873017638ac50c800300021cb41678025030612ac5d18c61048e336c0108260804b007c1dc83b7017628640018a0b00223c2400a804f00b23cbc04780bc8007004401d8f0900ee01e400080c9018e029c05786d70006125400f871d01de00f443980251e5e288c0ca8fcb072e38ac0ae83cb079205fc022872d059e178c0c1806a808b0ac43578131027a026a01ec01f007a0042012c0bb1e8a012406040118022000423a8052802311d40088fcb1b26038c70f4011804a00ec36b8fcb032a0f440458045002a023438381531cca077c008408d804a0e941c7808c804b2a0c012801e811b005401d86d71f96065406483d1011601143838e6503be0f14008826b06ba09dc71281210095004606380c90076024c0088fbc81173f2c000808b07a2031c69a8195071e04bc6968093078a1574712408b9f9603a43514089875204e202dc00900b5021e0008d271732093c66740758002041a038c2b30405018e187809b030a0472016c561001300240318de10786059a004c0710a7e0004004806302ce0dd40164071880e0026031816700c60f0c6f08009002a01c47e5822280e339fc103881c80d702ac6a040099f960022031c0631c4a01ac00a811304422072035c0630076019400a8e250289018e2a6807500c600ec77f806b0a22333479c895f002a01947ae853f0a72093412c8a23067203147a2882f065202640484009807607bc038800880d7018c01d801500ca0512031c0870442021c04484f71e7201bc288854d002a004c045806b039214e412681e304b20a6451180631e89022e04484f700ea3ce421a83bf0a2214e4126806b03e2288c19c82a31e8a02647d085828113088c043c54d0a8201d42238015010e192c045814f09ea0f441e68fb5078624643908eff1ece066c0bd82d70ffe0c42043c07501e203047a3843706f238b416a8f45053a093203ac40700ea0224043816b0786042a044c21d00eb022427b813700e902261118fcb0611021e043806f002a3d7411140878a2214fc29c882d0499018e0318a1a80b70f0c27a8fcb06ea088c043881e80b306f427b860106da1512027c0cf12be038201ecf61058e059a004cfb3001100ae0d980d31e123dfc00a802f08ea00aa01cc63508620832019c5590d3900c67c68162805b0884712809e804b18dc1e2815c802316f41b5400989ea0dd41e683c307a202fc027801100120564012802d048e2c12016c02d09de071c34886d10062091c5848151084a03ec4dd8b0706762bf2018c08d159500960278011017e00240ac83cd07860094084803900022c6c56680fb162d00961e183e7080a00f2004c011017e03fc008804f017e0f340048117084a094c58d400987a2013c016801109de071c34886d1017e0f341e18031007202240048ad515a611e41d7400981120d8c27781c70d2e19fc34886d1036e00cc0518b2913822d1c5a880dd1c8a002401283b10cda01640a685bb0b7e146c02d818a814703ec0584039969e2b4401c8b4c80630f44027802d002213bc0e386970cf219fc05f83cd078600c45a780a315a100c604483ed005a13bc0e386950e061a5c33f86910da200c459489c115aa00cc1d883af0976146c28e847d0b121ae42dd85bf0ded00c6018811784a62b32018c02d09de071c34b86790cfe028a008c04f017e0f341e18ae915922bb407d8aeb006212b42178011031103fe1298b20817f13d47da84ad07a22b1c5588ab7005a0f345608123155e10940088ac309de071c34a87030dba15a474f838f085e2af2013c38b0525006642880191efe26cc00c8027029202fc61a8e7511de0c940d38edd12f502fe00c81491146009c4d88475043e0b944b283ef151225ec4778edd034d006608b81af015e04b4252813b06ee006407f899d017e0ed40bb4117914626240d488ef022e26cc16186c30de205240d34117825a2674005811682931194451412d8002262445189ad029223bc18e84930259) (ReplayFast.packedGroup 5 0x12016c07703f2059a00dc02d003501ce016807a80df00b4383406b805a2672032c02d14c101867e5807d00c1004e0168012802b00b400a404f84c62ad200cc02d003101160228d7100ca013c16640659aa20e6c6b8404180b60102030c223040e007a02cc5950e5a174403986ae802f005c0c040398c8a00e2004c0091f990156004817280a70024100404b801201e2011c001004500c601d8054805f01a4018401b8222269a005c001003601fc032802f00fe00ec02580090016014c2798fcd040207cc22a805907a6043412286a3023e004a02cc01b00fe0194004800b00a6016c015807880a701fc02585d70016016c004801b1976001c50f888b0031012e23a80278002016c029401b80b6059a005c00100b6059c29d854300c2002c79c804b00d6002400a8027003601bc03f803b00b101fe02d886e804f002c0378f3904b2009a035c543001218740f280e70af200542ac806b072a049a030c00100b60182013c559030d002e10e803b0441001600280268007000c005405b8006016a03ec00302d101ee00180f680bf000c02f4079800a05e203bc0050325001e001800680e70014042406d800a0e5a035c00301d5018e001819e8053000c014404d800a0132030c00301050176001884080b3000c128405580060ada027c0030409012e002832c8093000c18d40438006254201ec005028d00ce0018f5480630014136402b800620a2012c0031c910056001884c8027000c4034011800601f2002c0130007000c0088015000a088a00ac031004a00cc4498003002a00ac02e8230805700f4012c033112600ac012814a8067000c0198089018500f60088003019e010c2d589e1015a00f2021c003019e004403f80ad014e000402580fc807b029c04040339126005405b80111126026c015803d0086018c322815d023a00cc14786b5060d010e008889300fe000c31e863f019e3bbc056859f023900f6015803d1126026c03f80430c7a18cc2f98e830ba60c6413640438022000c787889301360124015803d00860574001818f0479012600184d114fe0a5c0c68e5b1435010e03f863f07c215442ac8aa514360a5c068403d9126026c03f803d1ec20404322863f044e018c5528284807b224c00a80b6805700ac7e5800304460042010c9d30a56055a008c011002a04fa008c031007a000c0088021000a1a0a010c139042e030a008c03d061e004473a8021000607ac04d862f14e90046187803d1126004201ec003040e000c73f819c8077000c021807d00ca056a017c0031eb9007e016813e801702a40da81a0800b000c00280011a6a0ea458740058006001473f8066800b))) (q (q (ReplayFast.packedGroup 4 0xacc13785c51f620a94629400b80c2002c12040059c3e018412080050017106c20e807104dd001620381ef0149000e030800300160084002801b02490016001800b064e002c0018021000a0fc40058a810006003c000832b0bd63c7408c815501be06140fa4005817a0ac415180048043003c021802b00cd006e1958134800b0c4c043807501ca0354081400380360f3c00780630092128c000800500662a0400180151dde01340948018800b006c1e7800f00c60124000800b008a0014035807317de008c124861f0c320cac5f9888b180a00e401040058032006c1e7800f00c60124251800b000200d410d8005111500d602c8001008a187c1958035152a109c0594059800201145f7802304920cac01a8bf2803701dc00580bd00b22a0406f806f00f2006c02e4079806a04046fe830c80ef01e400582af00260cac03b80e50626046c01d810480f3002c57c8125065601de01a8014807b0004016c06110dd00162ca802d08d6013400283e3086a032a016c02d0c3e186c1d28164805b00b41e7861f0c36082401e839b0272097c704403d9b7e097c6f6402d8c3e186c2ca8f8d028500163048613078200141db802c800b186c30f83c9000a128c4a9816e800b005415a82ab0b22166430486130b2a0edc0268077007a07e47e7846b02e2) (ReplayFast.packedGroup 3 0x4c73f80d7001a00640a7801e8033163c0028001008e00bc288871a8027001400780bd039208840098097013a006403680648033003c781877c80272d1403481c0801f00040228061001e0062002c0050076000403081f6801f14cc009800f00360902007c013001e14cc210802b0046017c02b82af004100ae299800104c22e8c15782631a81008e00985330746284c0a082af0271004e299800f0016004a010c001009e030a00dc2af05e1004e10184270481003e000853304de00ec119400b807600f2002c027024a387c4e780050406047c0094005800200145b780610482011470f800b006e1b2c38189cf09d2)) (q (ReplayFast.packedGroup 2 0xf4003802501f20102001c0030002015402d84f300a6002400280f5009600c401e400580160014018805080030034005800104ae00f401f8011002a005c2ac801c800300040168029001b003423a8004801b00344e7800f0d06088c00f400f801e00040228f951f660e6c120400d8076003c15880bd09f6) (ReplayFast.packedGroup 0 0x3d0062000400180270016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25323 : (runProg 6 (evenMask 217) (s25323,get4 s25323 0) p25323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h40 h48 h76 h86 h88 h90 h92 h100 h102 h104 h106 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u48 (R u40 (R u36 Z2035 36) 40) 48)
  have u56 := (R u48 (R u40 (R u36 Z2047 36) 40) 48)
  have u8 := (R u48 (R u40 (R u36 Z2048 36) 40) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4739 u8 8) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z6182,Z979,Z979⟩,⟨(R Z2133 u106 106),(R Z7091 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3200,Z7835,Z3200,Z3200⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4986 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1184 22),Z6530,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2326,Z7246,Z2326,Z2326⟩,Z3420⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5220,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1491,Z6783,Z1491,Z1491⟩,⟨Z2594,Z7448,Z2594,Z2594⟩,Z3813⟩,⟨⟨Z722,(R (R Z5725 u39 39) u106 106),Z722,Z722⟩,⟨(R Z1815 u100 100),Z6916,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2958 113),Z7625,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4783 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z6250,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2153,Z7133,Z2153,Z2153⟩,Z3223⟩,⟨⟨Z247,(R (R Z5037 u76 76) u106 106),Z247,Z247⟩,⟨Z1287,Z6682,Z1287,Z1287⟩,⟨Z2367,(R Z7287 u116 116),Z2367,Z2367⟩,Z3553⟩,⟨⟨Z585,(R Z5297 u106 106),Z585,Z585⟩,⟨Z1516,(R Z6805 u88 88),Z1516,Z1516⟩,⟨(R u113 Z2727 113),(R (R Z7489 u88 88) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3874⟩,⟨⟨(R u79 Z757 79),(R (R Z5825 u39 39) u56 56),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1833 36),(R Z6954 u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z3025 63),(R (R Z7657 u92 92) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4851 u8 8) u39 39),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1079 22),Z6346,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2238,(R Z7188 u88 88),Z2238,Z2238⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z343 79),(R Z5070 u56 56),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 Z1340 90) u92 92),Z6727,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u113 Z2526 113),(R Z7350 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3617⟩,⟨⟨(R u79 Z658 79),(R Z5486 u39 39),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6846,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2793 102),(R Z7518 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,(R Z4004 u8 8)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6013,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1955 102),Z6986,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3085,(R Z7694 u116 116),Z3085,Z3085⟩,(R Z4524 u39 39)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4918 u56 56) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1095 22),Z6434,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2258,(R Z7211 u88 88),Z2258,Z2258⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z434 65),Z5143,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R Z6752 u92 92),Z1402,Z1402⟩,⟨(R u49 Z2543 49),(R Z7410 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3719⟩,⟨⟨Z702,(R (R Z5629 u39 39) u56 56),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6889 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7556 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨Z960,Z6094,Z960,Z960⟩,⟨Z2015,(R Z7028 u116 116),Z2015,Z2015⟩,⟨(R u63 Z3128 63),Z7739,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4662 u56 56) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4749 u8 8) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,Z6198,Z983,Z983⟩,⟨Z2139,(R Z7108 u92 92),Z2139,Z2139⟩,⟨Z3209,(R Z7846 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4999 u56 56) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1256 u26 26),Z6562,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2345,Z7252,Z2345,Z2345⟩,Z3452⟩,⟨⟨(R u15 Z518 15),Z5245,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,Z6789,Z1496,Z1496⟩,⟨(R u113 Z2632 113),Z7456,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3847⟩,⟨⟨(R u15 Z731 15),(R (R Z5735 u56 56) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1821 36),(R Z6934 u92 92),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2989 u26 26),(R Z7634 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4806 u8 8) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1027 22),Z6290,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2189,Z7158,Z2189,Z2189⟩,Z3227⟩,⟨⟨(R u102 Z282 102),(R Z5045 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1322 90),Z6698,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u102 Z2394 102),Z7292,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3560⟩,⟨⟨Z590,Z5432,Z590,Z590⟩,⟨(R u90 Z1532 90),(R Z6825 u92 92),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2738 113),(R (R Z7501 u88 88) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3881⟩,⟨⟨(R u15 Z764 15),(R (R Z5836 u39 39) u56 56),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6958 u88 88),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u127 Z3050 127),(R Z7677 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4858 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1083 22),(R Z6362 u88 88),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u48 Z2243 48),Z7193,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u127 Z3259 127)⟩,⟨⟨Z390,Z5101,Z390,Z390⟩,⟨Z1364,Z6731,Z1364,Z1364⟩,⟨(R u113 Z2530 113),Z7390,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3632⟩,⟨⟨Z671,(R Z5506 u56 56),Z671,Z671⟩,⟨Z1606,(R Z6853 u116 116),Z1606,Z1606⟩,⟨(R u127 Z2834 127),(R Z7525 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z4024 u8 8) u106 106)⟩,⟨⟨(R u90 Z904 90),Z6038,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1959 102),Z6992,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3094,Z7703,Z3094,Z3094⟩,(R Z4544 u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4926 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R Z6470 u92 92),Z1129,Z1129⟩,⟨(R u36 Z2262 36),Z7217,(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5169 u39 39) u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z6756,Z1412,Z1412⟩,⟨(R u49 Z2547 49),(R Z7424 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3756⟩,⟨⟨Z708,(R Z5637 u106 106),Z708,Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6899,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2912,(R Z7560 u88 88),Z2912,Z2912⟩,(R (R Z4112 u56 56) u76 76)⟩,⟨⟨Z966,Z6110,Z966,Z966⟩,⟨(R Z2028 u104 104),(R Z7034 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3153 127),Z7758,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4684 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4757 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z987,Z6218,Z987,Z987⟩,⟨Z2143,(R Z7116 u92 92),Z2143,Z2143⟩,Z3214⟩,⟨⟨(R u65 Z225 65),(R (R Z5005 u76 76) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1264 90),Z6610,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u48 Z2351 48),Z7256,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3488⟩,⟨⟨(R u79 Z551 79),(R Z5260 u39 39),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1502 22),(R Z6795 u88 88),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2636 113),Z7474,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3858⟩,⟨⟨(R u79 Z744 79),(R Z5744 u56 56),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6941,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u90 Z2998 90),(R Z7643 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4826 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1069,Z6306,Z1069,Z1069⟩,⟨Z2218,Z7166,Z2218,Z2218⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u102 Z291 102),(R (R Z5054 u56 56) u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1332 90),Z6714,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7308 u88 88) u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3589⟩,⟨⟨(R u15 Z622 15),Z5443,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1539 90),Z6830,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2750,(R (R Z7507 u88 88) u92 92),Z2750,Z2750⟩,(R (R Z3974 u8 8) u76 76)⟩,⟨⟨(R u79 Z787 79),(R (R Z5850 u56 56) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z6973 u92 92),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u127 Z3061 127),(R Z7681 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4484 u39 39)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4886 u8 8) u56 56) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1087 22),(R Z6382 u88 88),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u48 Z2248 48),Z7201,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3264⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5124 u56 56),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1388 u92 92),Z6740,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2534 113),(R (R Z7399 u88 88) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3661⟩,⟨⟨Z689,Z5596,Z689,Z689⟩,⟨Z1630,Z6870,Z1630,Z1630⟩,⟨(R u127 Z2846 127),(R Z7529 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4046 u8 8)⟩,⟨⟨Z939,(R Z6054 u92 92),Z939,Z939⟩,⟨(R u102 Z1969 102),(R Z6998 u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z3118 u116 116),Z7725,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4624 u39 39) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4953 u76 76),Z141,Z141⟩,⟨Z1168,(R (R Z6482 u92 92) u116 116),Z1168,Z1168⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z7233 u92 92),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,Z3323⟩,⟨⟨(R u65 Z452 65),(R Z5177 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1416 u26 26),Z6762,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2551 49),(R Z7432 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3762⟩,⟨⟨Z713,(R Z5651 u56 56),Z713,Z713⟩,⟨(R Z1737 u38 38),(R Z6905 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2932 49),(R (R Z7564 u88 88) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4132⟩,⟨⟨Z971,Z6126,Z971,Z971⟩,⟨Z2107,Z7051,Z2107,Z2107⟩,⟨(R u127 Z3164 127),Z7765,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4769 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z6234,Z999,Z999⟩,⟨Z2149,(R Z7125 u116 116),Z2149,Z2149⟩,Z3219⟩,⟨⟨(R u65 Z237 65),(R Z5011 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1271 90),(R Z6664 u116 116),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2358,(R Z7280 u116 116),Z2358,Z2358⟩,Z3496⟩,⟨⟨(R Z562 u76 76),Z5267,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u22 Z1509 22),(R Z6801 u88 88),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2706 49),Z7482,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3864⟩,⟨⟨(R u79 Z749 79),Z5752,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6946 u88 88),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u90 Z3009 90),(R (R Z7649 u92 92) u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4837 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),Z6330,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2229,Z7177,Z2229,Z2229⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z334 79),Z5061,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u90 Z1336 90) u92 92),Z6720,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u49 Z2515 49),(R (R Z7340 u92 92) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3613⟩,⟨⟨(R u79 Z647 79),Z5462,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6839,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2782 102),(R (R Z7511 u88 88) u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,(R Z3990 u8 8)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5974 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),(R Z6980 u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3071,(R Z7687 u92 92),Z3071,Z3071⟩,(R Z4502 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4908 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1091 22),(R Z6398 u88 88),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u48 Z2254 48),(R Z7205 u88 88),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u1 Z411 1),Z5136,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1393,Z6747,Z1393,Z1393⟩,⟨(R u113 Z2538 113),(R Z7406 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3703⟩,⟨⟨Z694,Z5603,Z694,Z694⟩,⟨(R Z1656 u88 88),(R Z6881 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2852 127),(R Z7537 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4056 u76 76)⟩,⟨⟨Z949,Z6070,Z949,Z949⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z7006 u116 116),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7731 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,(R (R Z4640 u39 39) u56 56)⟩⟩,⟨⟨⟨Z179,(R Z4964 u76 76),Z179,Z179⟩,⟨(R Z1179 u88 88),Z6510,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,Z7239,Z2300,Z2300⟩,Z3378⟩,⟨⟨(R Z483 u26 26),Z5209,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1471,Z6777,Z1471,Z1471⟩,⟨(R u113 Z2575 113),Z7440,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3771⟩,⟨⟨Z718,Z5662,Z718,Z718⟩,⟨Z1808,Z6912,Z1808,Z1808⟩,⟨(R u113 Z2947 113),Z7583,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4158 u39 39)⟩,⟨⟨Z975,(R Z6160 u116 116),Z975,Z975⟩,⟨Z2125,(R Z7084 u88 88),Z2125,Z2125⟩,⟨Z3194,Z7786,Z3194,Z3194⟩,(R (R Z4733 u8 8) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4740 u8 8) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R Z6186 u92 92),Z980,Z980⟩,⟨(R Z2134 u106 106),(R Z7093 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3201,Z7836,Z3201,Z3201⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4988 u56 56) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1187,Z6534,Z1187,Z1187⟩,⟨Z2342,Z7247,Z2342,Z2342⟩,Z3432⟩,⟨⟨Z512,Z5221,Z512,Z512⟩,⟨Z1493,Z6784,Z1493,Z1493⟩,⟨(R u49 Z2597 49),(R Z7450 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3823⟩,⟨⟨Z723,(R (R Z5729 u39 39) u56 56),Z723,Z723⟩,⟨Z1817,(R Z6929 u116 116),Z1817,Z1817⟩,⟨Z2961,Z7626,Z2961,Z2961⟩,(R Z4178 u56 56)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4800 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z6254,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2154,Z7136,Z2154,Z2154⟩,Z3224⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z5039 u56 56) u76 76) u106 106),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u90 Z1319 90),Z6686,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u102 Z2382 102),Z7288,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3555⟩,⟨⟨Z587,(R Z5304 u56 56),Z587,Z587⟩,⟨(R u22 Z1520 22),(R Z6818 u92 92),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2731 113),(R Z7491 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3875⟩,⟨⟨(R u15 Z759 15),(R (R Z5829 u39 39) u56 56),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1834 36),(R Z6955 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z3037 63),(R Z7658 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4440 u39 39)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4852 u8 8) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1080 22),(R Z6350 u88 88),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2240,(R Z7190 u92 92),Z2240,Z2240⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z344 79),Z5072,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R Z6728 u116 116),Z1341,Z1341⟩,⟨(R u113 Z2527 113),Z7351,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3618⟩,⟨⟨(R u79 Z659 79),(R Z5487 u39 39),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6847,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2796 102),(R (R Z7519 u88 88) u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,(R Z4006 u8 8)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6020 u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1956 102),Z6987,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3086,Z7695,Z3086,Z3086⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4919 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1096 22),Z6446,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u48 (R u36 Z2259 36) 48),(R (R Z7212 u88 88) u116 116),(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z437 65),(R Z5145 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z6753,Z1403,Z1403⟩,⟨(R u49 Z2544 49),Z7412,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3733⟩,⟨⟨Z703,(R Z5630 u39 39),Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6890,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7557 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,(R Z4098 u76 76)⟩,⟨⟨Z961,Z6098,Z961,Z961⟩,⟨(R Z2024 u104 104),Z7029,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3140 63),Z7747,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4664 u56 56) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4750 u8 8) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,Z6202,Z984,Z984⟩,⟨Z2140,(R Z7112 u92 92),Z2140,Z2140⟩,⟨Z3211,(R Z7847 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z207 1),(R Z5000 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1259 u26 26),Z6566,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,Z7253,Z2347,Z2347⟩,Z3456⟩,⟨⟨(R u15 Z519 15),Z5247,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,(R Z6790 u116 116),Z1497,Z1497⟩,⟨(R u113 Z2633 113),(R Z7458 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3848⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5736 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u36 Z1822 36),Z6935,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2990 u26 26),(R Z7638 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4194⟩⟩,⟨⟨⟨Z35,(R (R Z4810 u8 8) u56 56),Z35,Z35⟩,⟨Z1037,(R Z6294 u88 88),Z1037,Z1037⟩,⟨(R Z2212 u47 47),Z7159,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3228⟩,⟨⟨Z284,(R (R Z5048 u56 56) u76 76),Z284,Z284⟩,⟨(R u90 Z1323 90),(R Z6708 u116 116),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7293 u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3572⟩,⟨⟨Z591,(R Z5436 u106 106),Z591,Z591⟩,⟨(R u90 Z1533 90),(R (R Z6826 u92 92) u116 116),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2739 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3882⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z5840 u56 56) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u36 Z1838 36),Z6961,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z3051 127),(R Z7678 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4876 u8 8) u39 39) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1084 22),(R Z6366 u88 88),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u36 Z2244 36),Z7197,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z400 u88 88),Z5115,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1366,Z6733,Z1366,Z1366⟩,⟨(R u113 Z2531 113),Z7391,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3637⟩,⟨⟨Z676,Z5587,Z676,Z676⟩,⟨Z1617,Z6854,Z1617,Z1617⟩,⟨(R u127 Z2837 127),(R Z7526 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4028 u8 8)⟩,⟨⟨(R u90 Z905 90),Z6042,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1960 102),Z6995,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3096,Z7718,Z3096,Z3096⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4930 u76 76) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,(R Z6474 u92 92),Z1130,Z1130⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z7224 u116 116),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u65 Z447 65),(R Z5171 u39 39),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z6758,Z1413,Z1413⟩,⟨(R u49 Z2548 49),(R Z7425 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3758⟩,⟨⟨Z709,(R Z5640 u56 56),Z709,Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6901,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2920 49),(R (R Z7561 u88 88) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4116 u76 76)⟩,⟨⟨Z967,(R Z6114 u88 88),Z967,Z967⟩,⟨Z2029,(R Z7035 u116 116),Z2029,Z2029⟩,⟨(R u127 Z3154 127),(R Z7760 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4760 u8 8) u39 39),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,(R Z6222 u116 116),Z988,Z988⟩,⟨Z2144,(R Z7117 u92 92),Z2144,Z2144⟩,Z3215⟩,⟨⟨(R u65 Z226 65),(R Z5007 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1265 90),Z6654,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 Z2352 48),Z7260,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3489⟩,⟨⟨(R u79 Z555 79),(R Z5261 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R Z6796 u88 88),Z1503,Z1503⟩,⟨(R Z2645 u116 116),Z7478,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3860⟩,⟨⟨(R u79 Z745 79),Z5745,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1826 36),(R Z6943 u116 116),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z3002,(R Z7646 u92 92),Z3002,Z3002⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4827 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),Z6310,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2219,Z7169,Z2219,Z2219⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z294 u86 86),(R (R Z5055 u56 56) u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1333 90),Z6716,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7315 u88 88),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3591⟩,⟨⟨(R u15 Z634 15),(R Z5456 u39 39),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,Z6834,Z1542,Z1542⟩,⟨Z2753,(R (R Z7508 u88 88) u92 92),Z2753,Z2753⟩,(R (R Z3976 u8 8) u76 76)⟩,⟨⟨(R u79 Z792 79),(R (R Z5851 u56 56) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),(R Z6977 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3062 127),(R Z7683 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4486 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z4888 u8 8) u106 106),Z88,Z88⟩,⟨(R u22 Z1088 22),(R Z6386 u88 88),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u36 Z2251 36),(R Z7202 u88 88),(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5125,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1389 u92 92),Z6742,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2535 113),(R Z7400 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3665⟩,⟨⟨Z690,Z5597,Z690,Z690⟩,⟨Z1631,Z6873,Z1631,Z1631⟩,⟨(R u127 Z2847 127),(R Z7530 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4048 u8 8)⟩,⟨⟨Z940,Z6058,Z940,Z940⟩,⟨(R u102 Z1970 102),Z6999,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7726,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R Z4628 u39 39)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4955 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1171,(R (R Z6484 u92 92) u116 116),Z1171,Z1171⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z7235 u92 92) u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3324⟩,⟨⟨Z455,(R Z5184 u56 56),Z455,Z455⟩,⟨Z1447,(R Z6765 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2572 113),Z7434,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3763⟩,⟨⟨Z714,(R Z5655 u39 39),Z714,Z714⟩,⟨(R u102 Z1757 102),Z6906,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2940 113),(R (R Z7565 u88 88) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4142⟩,⟨⟨Z972,Z6130,Z972,Z972⟩,⟨Z2108,(R Z7068 u88 88),Z2108,Z2108⟩,⟨(R u127 Z3165 127),(R Z7766 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4724 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4773 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z6238 u88 88),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2150,Z7127,Z2150,Z2150⟩,Z3220⟩,⟨⟨(R u65 Z238 65),(R (R Z5030 u39 39) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,Z6670,Z1273,Z1273⟩,⟨(R u48 Z2360 48),Z7281,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3498⟩,⟨⟨Z579,(R (R Z5289 u39 39) u56 56),Z579,Z579⟩,⟨Z1510,(R Z6802 u88 88),Z1510,Z1510⟩,⟨(R u49 Z2712 49),Z7485,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3866⟩,⟨⟨(R u79 Z751 79),(R (R Z5817 u39 39) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R (R Z6947 u88 88) u92 92),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R Z3012 u106 106),(R Z7650 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4838 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,Z6334,Z1075,Z1075⟩,⟨Z2235,Z7183,Z2235,Z2235⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z335 79),Z5062,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6721,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u49 Z2518 49),(R Z7341 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3614⟩,⟨⟨(R u79 Z648 79),Z5463,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6842,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2787 102),(R Z7512 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,(R Z3992 u8 8)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5990,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),(R Z6981 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3075,Z7688,Z3075,Z3075⟩,Z4510⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4910 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1092 22),(R Z6402 u92 92),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u48 Z2255 48),(R Z7206 u88 88),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z414 1),Z5137,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,Z6748,Z1399,Z1399⟩,⟨(R u113 Z2539 113),(R Z7407 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3704⟩,⟨⟨Z695,(R Z5605 u56 56),Z695,Z695⟩,⟨(R (R Z1657 u88 88) u92 92),Z6884,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2855,(R Z7541 u88 88),Z2855,Z2855⟩,(R Z4064 u76 76)⟩,⟨⟨Z950,Z6078,Z950,Z950⟩,⟨(R (R u102 Z1974 102) u104 104),Z7007,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7732,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,(R Z4644 u39 39)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4979 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1180 u88 88),Z6514,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2312,Z7243,Z2312,Z2312⟩,Z3412⟩,⟨⟨(R Z484 u26 26),(R Z5214 u39 39),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1478,(R Z6779 u88 88),Z1478,Z1478⟩,⟨(R u113 Z2576 113),(R Z7441 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3793⟩,⟨⟨Z719,(R (R Z5690 u56 56) u106 106),Z719,Z719⟩,⟨(R Z1812 u100 100),Z6913,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2952 113),Z7584,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4160 u39 39)⟩,⟨⟨Z976,Z6170,Z976,Z976⟩,⟨Z2128,(R Z7085 u88 88),Z2128,Z2128⟩,⟨Z3195,(R Z7788 u116 116),Z3195,Z3195⟩,(R (R Z4734 u8 8) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4744 u8 8) u76 76) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z981,Z6190,Z981,Z981⟩,⟨Z2135,(R Z7094 u88 88),Z2135,Z2135⟩,⟨Z3203,Z7839,Z3203,Z3203⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4989 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1193 22),(R Z6558 u116 116),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2343,Z7248,Z2343,Z2343⟩,Z3434⟩,⟨⟨(R u15 Z513 15),Z5236,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1494,Z6785,Z1494,Z1494⟩,⟨(R u49 Z2598 49),Z7451,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3830⟩,⟨⟨(R u15 Z726 15),(R Z5730 u39 39),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6930,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2965,Z7629,Z2965,Z2965⟩,(R Z4180 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4801 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z6282 u116 116),Z1023,Z1023⟩,⟨Z2155,Z7139,Z2155,Z2155⟩,Z3225⟩,⟨⟨Z275,(R (R Z5040 u76 76) u106 106),Z275,Z275⟩,⟨(R u90 Z1320 90),(R Z6690 u116 116),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u102 Z2383 102),(R Z7290 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3557⟩,⟨⟨Z588,(R Z5310 u56 56),Z588,Z588⟩,⟨(R u90 Z1527 90),(R Z6819 u92 92),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2732 113),(R Z7496 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3878⟩,⟨⟨(R u15 Z761 15),(R Z5830 u39 39),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R (R Z6956 u88 88) u116 116),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u127 Z3045 127),(R Z7662 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4460 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4856 u8 8) u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1081 22),(R (R Z6354 u88 88) u92 92),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2241,Z7191,Z2241,Z2241⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z346 79),Z5091,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z6729,Z1343,Z1343⟩,⟨(R u113 Z2528 113),Z7357,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3619⟩,⟨⟨(R u79 Z660 79),(R (R Z5491 u56 56) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6851,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2801 u86 86),(R Z7520 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,(R Z4008 u8 8)⟩,⟨⟨Z864,Z6030,Z864,Z864⟩,⟨(R u102 Z1957 102),(R Z6989 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3087,Z7696,Z3087,Z3087⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4920 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1098 22),(R Z6450 u92 92),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u48 (R u36 Z2260 36) 48),(R Z7213 u88 88),(R u48 (R u36 Z2260 36) 48),(R u48 (R u36 Z2260 36) 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z440 65),Z5146,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z6754,Z1404,Z1404⟩,⟨(R u49 Z2545 49),Z7418,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3735⟩,⟨⟨Z704,(R (R Z5635 u56 56) u106 106),Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6896,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7558 u88 88) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,(R Z4100 u76 76)⟩,⟨⟨Z964,Z6102,Z964,Z964⟩,⟨(R Z2025 u104 104),Z7030,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3151 127),Z7754,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4751 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z6210,Z985,Z985⟩,⟨Z2141,(R Z7113 u92 92),Z2141,Z2141⟩,⟨Z3212,Z7848,Z3212,Z3212⟩⟩,⟨⟨(R u1 Z213 1),(R Z5001 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),Z6584,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,(R Z7254 u116 116),Z2348,Z2348⟩,Z3458⟩,⟨⟨(R u15 Z531 15),(R Z5255 u56 56),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,Z6791,Z1499,Z1499⟩,⟨(R u113 Z2634 113),Z7459,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3849⟩,⟨⟨(R u79 Z742 79),(R Z5737 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6936,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2992,(R (R Z7640 u92 92) u116 116),Z2992,Z2992⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4811 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,Z6298,Z1063,Z1063⟩,⟨(R Z2214 u47 47),Z7162,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3229⟩,⟨⟨(R u102 Z286 102),(R Z5049 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1324 90),Z6710,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7296,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3582⟩,⟨⟨Z618,(R Z5440 u56 56),Z618,Z618⟩,⟨Z1536,(R Z6827 u92 92),Z1536,Z1536⟩,⟨(R u113 Z2744 113),(R (R Z7503 u88 88) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3885⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5844 u56 56) u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1871,(R Z6971 u92 92),Z1871,Z1871⟩,⟨(R u127 Z3056 127),(R (R Z7679 u92 92) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4880 u8 8) u39 39) u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1085 22),(R Z6370 u88 88),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2246,(R Z7199 u116 116),Z2246,Z2246⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z401 u104 104),Z5116,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,(R Z6734 u88 88),Z1382,Z1382⟩,⟨(R u113 Z2532 113),(R Z7395 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3639⟩,⟨⟨Z682,(R Z5591 u106 106),Z682,Z682⟩,⟨Z1627,Z6857,Z1627,Z1627⟩,⟨(R u127 Z2840 127),(R Z7527 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4030 u8 8)⟩,⟨⟨(R Z913 u86 86),(R Z6046 u88 88),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1967 102),Z6996,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3100,(R Z7720 u116 116),Z3100,Z3100⟩,Z4550⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4934 u56 56) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R Z6476 u92 92),Z1142,Z1142⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R Z7227 u92 92),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,Z3317⟩,⟨⟨(R u65 Z449 65),(R Z5173 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,Z6760,Z1414,Z1414⟩,⟨(R u49 Z2549 49),(R Z7429 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3759⟩,⟨⟨Z710,(R Z5644 u56 56),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6902,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2921 49),(R Z7562 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4118 u76 76)⟩,⟨⟨Z969,Z6118,Z969,Z969⟩,⟨Z2083,Z7036,Z2083,Z2083⟩,⟨(R u127 Z3162 127),Z7761,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4765 u8 8) u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z6226,Z989,Z989⟩,⟨Z2145,Z7118,Z2145,Z2145⟩,Z3217⟩,⟨⟨(R u65 Z227 65),(R (R Z5009 u56 56) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1267 90),Z6658,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2354,(R Z7262 u116 116),Z2354,Z2354⟩,Z3493⟩,⟨⟨(R u79 Z556 79),(R Z5265 u56 56),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,(R Z6797 u88 88),Z1504,Z1504⟩,⟨(R u36 Z2667 36),(R Z7480 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3861⟩,⟨⟨(R u79 Z747 79),(R Z5750 u56 56),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1827 36),Z6944,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u90 Z3004 90),(R Z7647 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4835 u8 8) u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),Z6314,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2223,(R Z7174 u88 88),Z2223,Z2223⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z328 79),(R Z5056 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1334 90),(R Z6717 u88 88),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2509 49),(R (R Z7317 u88 88) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3595⟩,⟨⟨(R u79 Z645 79),(R Z5457 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1545 90),(R Z6836 u116 116),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7509 u88 88) u92 92) u116 116),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,(R Z3978 u8 8)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5867 u56 56),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1899 102),(R Z6978 u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3063 127),(R Z7684 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4901 u8 8) u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1089 22),(R (R Z6390 u88 88) u116 116),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2252,(R (R Z7203 u88 88) u92 92),Z2252,Z2252⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5127,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1390 u92 92),Z6744,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2536 113),(R Z7401 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3697⟩,⟨⟨Z691,(R Z5600 u39 39),Z691,Z691⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6875 u116 116),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u127 Z2849 127),(R Z7534 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4050 u76 76)⟩,⟨⟨Z941,Z6062,Z941,Z941⟩,⟨(R (R u102 Z1971 102) u104 104),Z7000,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z3120 u92 92),Z7729,(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R Z4632 u39 39)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4958 u39 39) u76 76),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1176 u88 88),(R Z6486 u92 92),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z7236 u92 92),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,Z3326⟩,⟨⟨Z459,Z5186,Z459,Z459⟩,⟨Z1452,(R Z6767 u92 92),Z1452,Z1452⟩,⟨(R u113 Z2573 113),Z7435,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3764⟩,⟨⟨Z715,(R Z5660 u56 56),Z715,Z715⟩,⟨(R (R Z1762 u100 100) u106 106),Z6907,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2943 113),(R Z7566 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4146⟩,⟨⟨Z973,Z6150,Z973,Z973⟩,⟨Z2121,Z7081,Z2121,Z2121⟩,⟨(R u127 Z3166 127),Z7770,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4728 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4776 u8 8) u39 39),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z6242,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2151,Z7131,Z2151,Z2151⟩,Z3221⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5033 u39 39) u56 56) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,Z6674,Z1274,Z1274⟩,⟨(R u48 Z2361 48),(R Z7284 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3500⟩,⟨⟨Z580,(R Z5293 u106 106),Z580,Z580⟩,⟨(R u22 Z1514 22),(R (R Z6803 u88 88) u116 116),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2717 49),(R Z7486 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3868⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5820 u39 39) u56 56) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6948 u88 88),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z3018,(R Z7651 u92 92),Z3018,Z3018⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4841 u8 8) u39 39),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1077 22),(R Z6338 u116 116),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2236,(R Z7185 u116 116),Z2236,Z2236⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z340 79),(R Z5066 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z6722,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u49 Z2524 49),Z7348,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨(R u79 Z656 79),(R (R Z5481 u39 39) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6843,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2790,(R Z7513 u88 88),Z2790,Z2790⟩,(R Z4000 u8 8)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5994,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1906 102),Z6982,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3080,Z7691,Z3080,Z3080⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4914 u76 76) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1093 22),Z6410,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u36 Z2256 36),(R Z7209 u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u1 Z415 1),(R Z5140 u39 39),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,Z6749,Z1400,Z1400⟩,⟨(R u113 Z2540 113),(R (R Z7408 u88 88) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3716⟩,⟨⟨Z696,Z5606,Z696,Z696⟩,⟨Z1659,Z6886,Z1659,Z1659⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7552 u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R Z4080 u76 76)⟩,⟨⟨Z951,Z6082,Z951,Z951⟩,⟨(R u102 Z1975 102),Z7008,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3124,Z7736,Z3124,Z3124⟩,(R Z4648 u39 39)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4980 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1181,(R Z6522 u116 116),Z1181,Z1181⟩,⟨(R Z2318 u47 47),Z7244,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3417⟩,⟨⟨(R u90 Z491 90),(R Z5215 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1481,Z6780,Z1481,Z1481⟩,⟨(R u113 Z2577 113),Z7442,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3794⟩,⟨⟨Z720,(R Z5699 u56 56),Z720,Z720⟩,⟨(R Z1813 u100 100),(R Z6914 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2953 113),Z7592,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4164 u106 106)⟩,⟨⟨Z977,Z6174,Z977,Z977⟩,⟨(R Z2130 u106 106),(R Z7089 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3196,(R Z7794 u116 116),Z3196,Z3196⟩,(R (R Z4736 u8 8) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4748 u8 8) u56 56) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z982,Z6194,Z982,Z982⟩,⟨Z2138,(R Z7107 u92 92),Z2138,Z2138⟩,⟨Z3208,Z7845,Z3208,Z3208⟩⟩,⟨⟨Z194,(R Z4991 u76 76),Z194,Z194⟩,⟨Z1235,(R Z6560 u116 116),Z1235,Z1235⟩,⟨Z2344,Z7251,Z2344,Z2344⟩,Z3437⟩,⟨⟨(R u15 Z517 15),(R Z5244 u56 56),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1495,Z6787,Z1495,Z1495⟩,⟨(R u49 Z2610 49),Z7452,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3842⟩,⟨⟨(R u15 Z727 15),(R Z5731 u39 39),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1820 36),(R Z6932 u88 88),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2977,(R Z7633 u92 92),Z2977,Z2977⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4802 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1025 22),Z6286,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2156,Z7144,Z2156,Z2156⟩,Z3226⟩,⟨⟨(R u102 Z277 102),(R (R Z5041 u76 76) u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1321 90),Z6694,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2384,(R Z7291 u116 116),Z2384,Z2384⟩,Z3559⟩,⟨⟨Z589,(R Z5311 u56 56),Z589,Z589⟩,⟨Z1529,(R Z6824 u92 92),Z1529,Z1529⟩,⟨(R u113 Z2733 113),(R Z7499 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3880⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5835 u39 39) u56 56),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6957 u88 88),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u127 Z3049 127),(R Z7673 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4857 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1082 22),(R Z6358 u88 88),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2242,Z7192,Z2242,Z2242⟩,(R u127 Z3258 127)⟩,⟨⟨Z380,(R Z5099 u56 56),Z380,Z380⟩,⟨Z1356,Z6730,Z1356,Z1356⟩,⟨(R u113 Z2529 113),(R Z7389 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3620⟩,⟨⟨Z669,(R Z5500 u56 56),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6852,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,(R Z7522 u88 88),Z2806,Z2806⟩,(R (R Z4020 u8 8) u39 39)⟩,⟨⟨(R Z888 u26 26),Z6034,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1958 102),Z6990,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3091,(R Z7702 u116 116),Z3091,Z3091⟩,(R Z4542 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4924 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1102 22),(R Z6454 u92 92),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u48 Z2261 48),(R Z7214 u88 88),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z441 65),Z5147,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z6755,Z1411,Z1411⟩,⟨(R u49 Z2546 49),(R Z7423 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3739⟩,⟨⟨Z705,(R Z5636 u106 106),Z705,Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6898 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7559 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,(R Z4104 u76 76)⟩,⟨⟨Z965,Z6106,Z965,Z965⟩,⟨(R Z2027 u104 104),(R Z7031 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3152 127),Z7755,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4753 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,Z6214,Z986,Z986⟩,⟨Z2142,(R Z7114 u92 92),Z2142,Z2142⟩,⟨Z3213,(R Z7852 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5004 u39 39) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1262 90),(R Z6592 u116 116),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u48 Z2349 48),Z7255,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465⟩,⟨⟨(R u79 Z550 79),Z5257,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R (R Z6794 u88 88) u92 92),Z1500,Z1500⟩,⟨(R u113 Z2635 113),Z7460,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3854⟩,⟨⟨(R u79 Z743 79),(R Z5740 u56 56),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6937,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u90 Z2995 90),(R Z7641 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4812 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R Z6302 u92 92),Z1064,Z1064⟩,⟨Z2217,Z7165,Z2217,Z2217⟩,(R u63 Z3237 63)⟩,⟨⟨(R u102 Z288 102),(R Z5050 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1331 90),Z6713,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7302,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3586⟩,⟨⟨(R u15 Z621 15),Z5441,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1538 90),Z6829,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2745 113),(R (R Z7504 u88 88) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3886⟩,⟨⟨(R u79 Z786 79),(R Z5846 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1893 u38 38) u39 39),(R Z6972 u92 92),(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R u127 Z3057 127),(R Z7680 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4482 u39 39)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4881 u8 8) u39 39),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1086 22),(R Z6378 u88 88),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u48 (R u36 Z2247 36) 48),Z7200,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5120 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1387,Z6738,Z1387,Z1387⟩,⟨(R u113 Z2533 113),(R Z7398 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3641⟩,⟨⟨Z688,(R Z5595 u56 56),Z688,Z688⟩,⟨Z1629,Z6859,Z1629,Z1629⟩,⟨(R u127 Z2841 127),(R (R Z7528 u88 88) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R (R Z4040 u8 8) u56 56)⟩,⟨⟨Z917,Z6050,Z917,Z917⟩,⟨(R u102 Z1968 102),Z6997,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3109,(R Z7724 u116 116),Z3109,Z3109⟩,Z4552⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4935 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R Z6478 u92 92),Z1167,Z1167⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z7228 u92 92),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3320⟩,⟨⟨(R u65 Z450 65),(R (R Z5175 u56 56) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1415 u26 26),(R Z6761 u116 116),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2550 49),(R (R Z7431 u92 92) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3760⟩,⟨⟨Z711,(R Z5650 u56 56),Z711,Z711⟩,⟨Z1712,(R Z6903 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2929 49),(R Z7563 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4120 u76 76)⟩,⟨⟨Z970,(R Z6122 u92 92),Z970,Z970⟩,⟨Z2084,(R Z7039 u88 88),Z2084,Z2084⟩,⟨(R u127 Z3163 127),Z7762,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4700 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4767 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z6230,Z990,Z990⟩,⟨Z2146,Z7123,Z2146,Z2146⟩,Z3218⟩,⟨⟨(R u65 Z232 65),(R Z5010 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1268 90),(R Z6662 u116 116),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2355,Z7263,Z2355,Z2355⟩,Z3495⟩,⟨⟨(R u79 Z557 79),Z5266,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1508 22),(R Z6800 u88 88),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2669 u56 56),Z7481,(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3863⟩,⟨⟨(R u79 Z748 79),(R Z5751 u56 56),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1828 36),Z6945,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u90 Z3006 90),(R Z7648 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4836 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),Z6326,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2224,(R Z7176 u92 92),Z2224,Z2224⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z331 79),Z5058,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z6719 u92 92),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u49 Z2511 49),(R Z7338 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3596⟩,⟨⟨(R u79 Z646 79),(R Z5461 u56 56),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1550 u86 86),Z6837,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2781,(R (R Z7510 u88 88) u92 92),Z2781,Z2781⟩,(R Z3982 u8 8)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5872 u56 56),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),(R (R Z6979 u92 92) u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3068,(R (R Z7685 u92 92) u116 116),Z3068,Z3068⟩,Z4496⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4902 u8 8) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1090 22),(R Z6394 u88 88),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u48 (R u36 Z2253 36) 48),(R Z7204 u88 88),(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,(R u63 Z3268 63)⟩,⟨⟨Z406,(R Z5135 u56 56),Z406,Z406⟩,⟨(R Z1392 u92 92),Z6746,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2537 113),(R Z7402 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3701⟩,⟨⟨Z693,(R Z5601 u106 106),Z693,Z693⟩,⟨(R (R Z1654 u88 88) u92 92),Z6876,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u127 Z2850 127),(R (R Z7536 u88 88) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4054 u76 76)⟩,⟨⟨Z948,Z6066,Z948,Z948⟩,⟨(R (R u102 Z1972 102) u104 104),Z7004,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7730 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,(R (R Z4638 u39 39) u56 56)⟩⟩,⟨⟨⟨Z173,(R (R Z4963 u56 56) u76 76),Z173,Z173⟩,⟨(R Z1177 u88 88),Z6494,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,Z7238,Z2295,Z2295⟩,Z3357⟩,⟨⟨Z472,(R Z5190 u56 56),Z472,Z472⟩,⟨Z1470,(R Z6776 u116 116),Z1470,Z1470⟩,⟨(R u113 Z2574 113),Z7439,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3769⟩,⟨⟨Z717,Z5661,Z717,Z717⟩,⟨Z1765,Z6908,Z1765,Z1765⟩,⟨(R u113 Z2946 113),(R Z7573 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4148⟩,⟨⟨Z974,(R Z6158 u116 116),Z974,Z974⟩,⟨Z2122,(R (R Z7083 u88 88) u92 92),Z2122,Z2122⟩,⟨Z3177,Z7775,Z3177,Z3177⟩,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4781 u8 8) u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z6246 u92 92),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2152,Z7132,Z2152,Z2152⟩,Z3222⟩,⟨⟨Z244,(R (R Z5034 u39 39) u76 76),Z244,Z244⟩,⟨Z1280,(R Z6680 u116 116),Z1280,Z1280⟩,⟨(R u48 Z2364 48),Z7285,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3531⟩,⟨⟨Z581,(R (R Z5295 u56 56) u106 106),Z581,Z581⟩,⟨(R u22 Z1515 22),(R Z6804 u88 88),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2719 49),(R Z7487 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3873⟩,⟨⟨(R u79 Z754 79),(R (R Z5821 u39 39) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1832 36),(R Z6949 u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z3024 63),(R Z7655 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4360 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4846 u8 8) u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1078 22),Z6342,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2237,Z7186,Z2237,Z2237⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z341 79),Z5068,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1339 90),Z6725,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2525 113),Z7349,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3616⟩,⟨⟨(R u79 Z657 79),(R (R Z5485 u39 39) u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6845 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2791 102),(R Z7517 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,(R Z4002 u8 8)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6012,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,Z6983,Z1923,Z1923⟩,⟨Z3084,Z7692,Z3084,Z3084⟩,(R Z4522 u39 39)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4916 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1094 22),Z6430,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u36 Z2257 36),(R Z7210 u88 88),(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z426 1),(R Z5141 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R Z6750 u88 88),Z1401,Z1401⟩,⟨Z2541,(R Z7409 u88 88),Z2541,Z2541⟩,Z3718⟩,⟨⟨Z697,Z5607,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6887 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7553 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,(R (R Z4092 u39 39) u76 76)⟩,⟨⟨Z952,Z6086,Z952,Z952⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7024 u116 116),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z3127 63),(R Z7738 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4984 u76 76) u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1183 22),Z6526,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2319 u47 47),(R Z7245 u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3418⟩,⟨⟨(R u90 Z502 90),(R Z5219 u56 56),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1482,Z6782,Z1482,Z1482⟩,⟨(R Z2593 u116 116),Z7444,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3797⟩,⟨⟨Z721,(R Z5705 u56 56),Z721,Z721⟩,⟨(R Z1814 u100 100),Z6915,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2955 113),(R Z7624 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4170⟩,⟨⟨Z978,(R Z6178 u88 88),Z978,Z978⟩,⟨(R Z2131 u106 106),(R Z7090 u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3197,(R Z7834 u116 116),Z3197,Z3197⟩,(R (R Z4738 u8 8) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25323 ok25323)
