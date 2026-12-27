import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877532305375248) (lf 129757136912476) (lf 57349)) (node (lf 417827) (lf 837761896110571560) (lf 417827) (lf 417827)) (node (lf 12322920488879339945998) (lf 1004396185324437524) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 801715507442368520) (lf 16577880275) (lf 16577880275))) (node (node (lf 92918464454791) (lf 107214866743354) (lf 945863681672626244) (lf 92918464454791)) (node (lf 1053944579064422562) (lf 1117005969499996214) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 103367511432038389123694614) (lf 1062972118746890278) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056863) (lf 7231952416195958210572) (lf 1056863) (lf 1056863))) (node (node (lf 1204243) (lf 1117009265484791824) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 136353669611596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297895580) (lf 1004411580903374904) (lf 138553297895580) (lf 138553297895580)) (node (lf 3490077) (lf 1062930883168141332) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025429) (lf 136354072313880) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 9127583752) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 122610311397468) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277139) (lf 828753597881057318) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1204363) (lf 117660831105048) (lf 909824988243640370) (lf 1204363)) (node (lf 56628540153895) (lf 1080956277062467624) (lf 56628540153895) (lf 56628540153895)) (node (lf 102157552558725185994768402) (lf 945860935041040404) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 882780301540491272) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624270987) (lf 1135014321366990912) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 954865382027067450) (lf 1433647) (lf 1433647)) (node (lf 1549291054145634328) (lf 122606955954218) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023615) (lf 882782499758440460) (lf 2023615) (lf 2023615))) (node (node (lf 1220629) (lf 837761893560287256) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 954876377143345230) (lf 16711688377) (lf 16711688377)) (node (lf 942187) (lf 6980100156) (lf 942187) (lf 942187)) (node (lf 3359023) (lf 11006345252) (lf 3359023) (lf 3359023))) (node (node (lf 121506840682645) (lf 7822203199355556839452) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630151012359) (lf 1004418174752014344) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040943787) (lf 8117197971152999383048) (lf 16040943787) (lf 16040943787)) (node (lf 3293533) (lf 93466273480746) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9463472261) (lf 136352529350684) (lf 8707746009480191049784) (lf 9463472261)) (node (lf 1384489) (lf 981877084186689576) (lf 1384489) (lf 1384489)) (node (lf 7852433491) (lf 14966620196) (lf 7852433491) (lf 7852433491)) (node (lf 8389615707) (lf 6272631652368769122316) (lf 8389615707) (lf 8389615707))) (node (node (lf 79174300680324) (lf 1080981571400237142) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550856883) (lf 1135012667535753280) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 14966997074) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952513) (lf 6567779561946705330196) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 136351656099864) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 136353669709908) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 909835982755938374) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 828752498369429540) (lf 3408193) (lf 3408193))) (node (node (lf 1319067) (lf 1116998271173656604) (lf 1319067) (lf 1319067)) (node (lf 1613961) (lf 765688908842614796) (lf 1613961) (lf 1613961)) (node (lf 131957302051044) (lf 6567779555349635563528) (lf 131957302051044) (lf 131957302051044)) (node (lf 3309929) (lf 120958627840056) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10134560903) (lf 981880387217866798) (lf 945864778902454332) (lf 10134560903)) (node (lf 828755251310133384) (lf 136351119409198) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327135043605) (lf 1004423674189283364) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329235005) (lf 7305676342096147333132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745222791) (lf 7822122127965194256400) (lf 11745222791) (lf 11745222791)) (node (lf 12349374612) (lf 1080969471202164800) (lf 12349374612) (lf 12349374612)) (node (lf 68725987057741) (lf 1004411580500721714) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293449) (lf 129752305074196) (lf 3293449) (lf 3293449))) (node (node (lf 1946378259) (lf 117653516156952) (lf 1946378259) (lf 1946378259)) (node (lf 1564847) (lf 1135043460169957466) (lf 1564847) (lf 1564847)) (node (lf 15906676901) (lf 1004423676739420234) (lf 15906676901) (lf 15906676901)) (node (lf 3293511) (lf 8707773020082839044132) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 981870487116922908) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 945860934504169484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 765686711228645384) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 13154189380) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155655) (lf 92361661374488) (lf 15838642284) (lf 155655)) (node (lf 1466531) (lf 864783492532666408) (lf 1466531) (lf 1466531)) (node (lf 13893197967) (lf 860285395295158292) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 828737105206640648) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731907717) (lf 107215269232704) (lf 107759925002308) (lf 9731907717)) (node (lf 4093992997) (lf 9298239977124063477814) (lf 4093992997) (lf 4093992997)) (node (lf 135804116066455) (lf 860285396771553322) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138689183988937637950) (lf 8707691942095406694412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570256915) (lf 136349106307088) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558569) (lf 136353803845708) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 990896933730746424) (lf 778327) (lf 778327)) (node (lf 3473695) (lf 8707745989688981749780) (lf 3473695) (lf 3473695))) (node (node (lf 51129237020685) (lf 136355548889112) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 860288693024784392) (lf 1728707) (lf 1728707)) (node (lf 1621357445551783976) (lf 129757338304620) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3178841) (lf 101166478721066) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 16644595736) (lf 8707809056576439468082) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 927833888658145320) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092925651) (lf 1004423673115541524) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781975) (lf 945830696323792904) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 131954482479180) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 981886979791339578) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 14966784056) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 891789699013197836) (lf 2105473) (lf 2105473))) (node (node (lf 10182981046451145187346) (lf 963862685005709336) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1531963) (lf 963883576398102606) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 891820484734795844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 115459727441956) (lf 3326259) (lf 3326259))) (node (node (lf 8117288054694580748428) (lf 837755297698627612) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 105012488110088) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444023324234301610) (lf 6051198663690790535176) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440993) (lf 93466273841194) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 107213658783784) (lf 8707773031077955321912) (lf 10000375941)) (node (lf 31338833174537) (lf 1080956277062631464) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135158341) (lf 1004403882979688484) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 7305649320498383061004) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171471) (lf 136354073174106) (lf 1171471) (lf 1171471)) (node (lf 16308986035) (lf 1117005970171084864) (lf 16308986035) (lf 16308986035)) (node (lf 53332555817037) (lf 852063) (lf 53332555817037) (lf 53332555817037)) (node (lf 3195139) (lf 7231871355800711905300) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 136351924568088) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 1135043459767304276) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1004418178912763974) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 1062939679261163556) (lf 3522881) (lf 3522881))) (node (node (lf 1826977) (lf 963856087936237596) (lf 1826977) (lf 1826977)) (node (lf 58829979623499) (lf 860285394758287372) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 738665112659066888) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 13153894460) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208417415) (lf 136352529498158) (lf 111057654333500) (lf 11208417415)) (node (lf 101166412497032) (lf 954858784957300782) (lf 101166412497032) (lf 101166412497032)) (node (lf 121510330671253) (lf 1062972118612672548) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852565098911132447113276) (lf 9395732492) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1187857) (lf 8855193839290336739344) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 9298239982621621616704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995575837) (lf 1004418177570586674) (lf 51132995575837) (lf 51132995575837)) (node (lf 3490065) (lf 7748434233061047418900) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 16643620888) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 1135043461646352496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 122609103437898) (lf 7449944167) (lf 7449944167)) (node (lf 3375437) (lf 1062939679798427684) (lf 3375437) (lf 3375437))) (node (node (lf 4362346521) (lf 136349911613468) (lf 4362346521) (lf 4362346521)) (node (lf 59929625469003) (lf 1004423672578670604) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 107761266884616) (lf 1974385) (lf 1974385)) (node (lf 3391869) (lf 13288407110) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 107214061027352) (lf 97863514685490) (lf 1138821)) (node (lf 10773348921001831055364) (lf 864783493874843688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1974479) (lf 122605479100436) (lf 1974479) (lf 1974479)) (node (lf 1675407238955417684) (lf 990866690986704904) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 2885787659) (lf 963877535526600768) (lf 108859436630086) (lf 2885787659)) (node (lf 7315365931) (lf 7822284280641524072506) (lf 7315365931) (lf 7315365931)) (node (lf 1108007568553853078) (lf 891817740988891178) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105567) (lf 945832893065166860) (lf 2105567) (lf 2105567))) (node (node (lf 10403094675) (lf 85767007469592) (lf 10403094675) (lf 10403094675)) (node (lf 1405154423445192728) (lf 1135026961187029068) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1827023) (lf 107758515421244) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 945837292588253204) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663781805736280084) (lf 7084306414808068325404) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940561512599404548) (lf 1004410478170505224) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960523) (lf 6272523563778688778248) (lf 7449960523) (lf 7449960523)) (node (lf 3342681) (lf 11409358890) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483101701) (lf 837759151358033948) (lf 1062947375842918450) (lf 2483101701)) (node (lf 127004935774343) (lf 954855486422417448) (lf 127004935774343) (lf 127004935774343)) (node (lf 8929206034056162730178) (lf 1062972117538930708) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17181909238) (lf 1062924286635638792) (lf 17181909238) (lf 17181909238))) (node (node (lf 1946296333) (lf 113262784675918) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260750) (lf 1135043458022473786) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139091) (lf 13154902084) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969249) (lf 8707773006888699510796) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537312403) (lf 1134999473395925016) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 1135020364117311566) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1004418178778546244) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 11006804004) (lf 3522871) (lf 3522871))) (node (node (lf 990879889489035404) (lf 8855274910680699322396) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893165191) (lf 105012488208392) (lf 13893165191) (lf 13893165191)) (node (lf 8389533805) (lf 7231790284410349322248) (lf 8389533805) (lf 8389533805)) (node (lf 3539297) (lf 120958225186866) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 136352529449000) (lf 1062950674914705464) (lf 13221666949)) (node (lf 57728185999397) (lf 9298239969427482083368) (lf 57728185999397) (lf 57728185999397)) (node (lf 7852499029) (lf 891817740586237988) (lf 7852499029) (lf 7852499029)) (node (lf 16846315707) (lf 738667311682322444) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723143) (lf 138555109695612) (lf 5301723143) (lf 5301723143)) (node (lf 12416606357) (lf 8855392024062220468288) (lf 12416606357) (lf 12416606357)) (node (lf 68725718605909) (lf 1564788) (lf 68725718605909) (lf 68725718605909)) (node (lf 3318163) (lf 101165002326036) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 954868679756480536) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 1080981565830070358) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 108858631249990) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 7748515306650433257508) (lf 3227973) (lf 3227973))) (node (node (lf 1826971) (lf 1134992876326453276) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 122604942229516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 747672311913824264) (lf 7584210991) (lf 7584210991)) (node (lf 3506545) (lf 14764703804) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1122313) (lf 963877534855512118) (lf 1062970465587003452) (lf 1122313)) (node (lf 3959775243) (lf 1117010367009701934) (lf 3959775243) (lf 3959775243)) (node (lf 990909030104334484) (lf 14966636582) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153060609606910172) (lf 115458116829196) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1224996691971784712) (lf 864770298393133072) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107859607) (lf 981897974504865868) (lf 101717107859607) (lf 101717107859607)) (node (lf 105181121531399715726983196) (lf 1062954527366152242) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3195157) (lf 801722105317441556) (lf 3195157) (lf 3195157))) (node (node (lf 14698127515) (lf 963886874261880856) (lf 14698127515) (lf 14698127515)) (node (lf 140750441922744) (lf 860268901815189512) (lf 140750441922744) (lf 140750441922744)) (node (lf 6912794663) (lf 1062964968028889170) (lf 6912794663) (lf 6912794663)) (node (lf 3539277) (lf 11140562982) (lf 3539277) (lf 3539277))) (node (node (lf 6510092321) (lf 1135043456009207836) (lf 6510092321) (lf 6510092321)) (node (lf 51132458639373) (lf 1062972117002059788) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194349) (lf 120955406614536) (lf 16175194349) (lf 16175194349)) (node (lf 3383707) (lf 13556842570) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 13086851096) (lf 8117459203021131530290) (lf 1138823)) (node (lf 1026913085091496068) (lf 954855485617045544) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16107815056) (lf 891794096455729172) (lf 16107815056) (lf 16107815056)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 10403029131) (lf 1080969474624847936) (lf 990907374527807570) (lf 10403029131)) (node (lf 7315169293) (lf 9298023806540972556346) (lf 7315169293) (lf 7315169293)) (node (lf 6510272537) (lf 1004418177033715754) (lf 6510272537) (lf 6510272537)) (node (lf 2056415) (lf 7305793435686459179020) (lf 2056415) (lf 2056415))) (node (node (lf 14161207443) (lf 85768349646872) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719529) (lf 136355548889164) (lf 106115288719529) (lf 106115288719529)) (node (lf 942181) (lf 122608834625596) (lf 942181) (lf 942181)) (node (lf 3424553) (lf 747687705076613156) (lf 3424553) (lf 3424553))) (node (node (lf 86322065875085) (lf 756690505747988508) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295801989) (lf 909801897895477256) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 7231754255613330292744) (lf 16846266603) (lf 16846266603)) (node (lf 3490139) (lf 828755793951522858) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 107212853313564) (lf 101162854875192) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 963862685677174824) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8929206034056095482002) (lf 1004393987374891044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200477880) (lf 666609714691473420) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 86321394720907) (lf 116561319559252) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284424723) (lf 981890277923455040) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407790235) (lf 14966898758) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050865) (lf 8707854071681992327180) (lf 17249050865) (lf 17249050865))) (node (node (lf 117108525670533) (lf 136351119163416) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998078618) (lf 981901273442500692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 107759119622212) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 8117369123332002562084) (lf 3506491) (lf 3506491))) (node (node (lf 221199) (lf 7600923335263932383260) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 860277698176778252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 666607519426314248) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342691) (lf 12348522552) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617319431) (lf 878307492130979886) (lf 107759119401020) (lf 2617319431)) (node (lf 101716168335525) (lf 864786791067549742) (lf 101716168335525) (lf 101716168335525)) (node (lf 7852433429) (lf 909817291058266148) (lf 7852433429) (lf 7852433429)) (node (lf 9298289549712696230074) (lf 747674507984289804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745239183) (lf 79171279847440) (lf 11745239183) (lf 11745239183)) (node (lf 12349489316) (lf 8855401031261475225664) (lf 12349489316) (lf 12349489316)) (node (lf 68725718605853) (lf 1004403883919212594) (lf 68725718605853) (lf 68725718605853)) (node (lf 3383707) (lf 111060607123476) (lf 3383707) (lf 3383707))) (node (node (lf 3825410069) (lf 136352327270424) (lf 3825410069) (lf 3825410069)) (node (lf 516143) (lf 1135043459901522006) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 122608835002438) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 7748524313849688014884) (lf 3162439) (lf 3162439))) (node (node (lf 1564815) (lf 8855392004271011168284) (lf 1564815) (lf 1564815)) (node (lf 1053962173398212802) (lf 891789698409218060) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 765686707470549000) (lf 16175194319) (lf 16175194319)) (node (lf 3277173) (lf 108864805060676) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9740061023700435124228) (lf 102265520750650) (lf 8707755023276515573828) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 864791190456238134) (lf 129205167055019) (lf 129205167055019)) (node (lf 7986667603) (lf 1004411579695415334) (lf 7986667603) (lf 7986667603)) (node (lf 139105000063196) (lf 9396191244) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 9731940489) (lf 136349106143248) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 963886874261880908) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053717661) (lf 882806688410271800) (lf 139103053717661) (lf 139103053717661)) (node (lf 3424537) (lf 8707691946493453205524) (lf 3424537) (lf 3424537))) (node (node (lf 14698111115) (lf 136353669611544) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1004392885984198664) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 122609640308818) (lf 16577781927) (lf 16577781927)) (node (lf 3490127) (lf 11140923430) (lf 3490127) (lf 3490127))) (node (node (lf 105563922071696) (lf 819747497601056808) (lf 105563922071696) (lf 105563922071696)) (node (lf 12249124504285601103884) (lf 1004392886789505044) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8255348851) (lf 801715504489578504) (lf 8255348851) (lf 8255348851)) (node (lf 783715955024183312) (lf 14093713490) (lf 783715955024183312) (lf 783715955024183312)))))) (node (node (node (node (node (lf 155653) (lf 107212048171024) (lf 14764900444) (lf 155653)) (node (lf 1351843) (lf 8855274917277769089064) (lf 1351843) (lf 1351843)) (node (lf 12322920488879339913230) (lf 12819005460) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 8707664918298619166728) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731907719) (lf 1080966176089964602) (lf 990899677141106756) (lf 9731907719)) (node (lf 1053937981793255562) (lf 1117009268034928694) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804116164807) (lf 122606687518758) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 7453313345080875483148) (lf 1007727) (lf 1007727))) (node (node (lf 1812111379) (lf 9298113855443775946768) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1135023662652096588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 909832140437930040) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 81371645575188) (lf 3522845) (lf 3522845))) (node (node (lf 33537051025421) (lf 1135026961187029016) (lf 33537051025421) (lf 33537051025421)) (node (lf 1614019) (lf 14966390792) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 129749620686943) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293523) (lf 891803990382575654) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1335435) (lf 119859854393368) (lf 909824989048946738) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 136350716756008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438002440724053245970) (lf 1004418175557320724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 891787500795248648) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476885643) (lf 113262784528460) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 8855392020763685584954) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 189121772027928) (lf 12819251250) (lf 189121772027928) (lf 189121772027928)) (node (lf 1958111) (lf 8707745985290935238668) (lf 1958111) (lf 1958111))) (node (node (lf 46731190542357) (lf 864783491727163416) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 8855392031758801862734) (lf 16711622825) (lf 16711622825)) (node (lf 876579) (lf 129749620613180) (lf 876579) (lf 876579)) (node (lf 3506479) (lf 107763145932836) (lf 3506479) (lf 3506479))) (node (node (lf 121506840682637) (lf 7822239228152575868956) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511682) (lf 990896930509520904) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 630578721601978376) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 891806192492920874) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 783718705078321192) (lf 882806689819557944) (lf 10000343173)) (node (lf 31338833174565) (lf 8855419032465845207080) (lf 31338833174565) (lf 31338833174565)) (node (lf 5704933397) (lf 860285396368900132) (lf 5704933397) (lf 5704933397)) (node (lf 8389615675) (lf 90169349013516) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771571798154) (lf 136353804738646) (lf 85771571798154) (lf 85771571798154)) (node (lf 12282388627) (lf 7822347334334842257472) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 14764728412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1157563659344281792) (lf 738671706776043540) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3691192343) (lf 864793387331960856) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 1135023662652194900) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 1004413780866187334) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 8707691955289546227748) (lf 3440961) (lf 3440961))) (node (node (lf 1319063) (lf 9298023790048298139676) (lf 1319063) (lf 1319063)) (node (lf 13289160840) (lf 12818939916) (lf 13289160840) (lf 13289160840)) (node (lf 138554573168874) (lf 6789140484234552836104) (lf 138554573168874) (lf 138554573168874)) (node (lf 3342697) (lf 12348883000) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208302727) (lf 95668451147822) (lf 108858631045180) (lf 11208302727)) (node (lf 101166412513444) (lf 7822347324439237607470) (lf 101166412513444) (lf 101166412513444)) (node (lf 121510330785989) (lf 105014367158308) (lf 121510330785989) (lf 121510330785989)) (node (lf 68726792364093) (lf 7748398199865981878284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892706439) (lf 1116978479158755344) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 136352327532608) (lf 1499191) (lf 1499191)) (node (lf 53332555702301) (lf 945853783786119218) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326217) (lf 9933062164) (lf 3326217) (lf 3326217))) (node (node (lf 1946378251) (lf 119852807847960) (lf 1946378251) (lf 1946378251)) (node (lf 1581121) (lf 136355548889184) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 111057654505546) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 945846088681275428) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 1117012564825030684) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688581) (lf 945832893937762316) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 97865662087176) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 129755526299716) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 92369915805720) (lf 828760191998033970) (lf 286739)) (node (lf 1351717) (lf 7600923341861002149928) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 1004400583371014164) (lf 16040714439) (lf 16040714439)) (node (lf 1126035163082014898) (lf 8707691939896383438856) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11342520453) (lf 927848738507571264) (lf 8707773038774536716358) (lf 11342520453)) (node (lf 2885984269) (lf 1135043457754038326) (lf 2885984269) (lf 2885984269)) (node (lf 1108007568553951430) (lf 860288695306485802) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105595) (lf 828739305035202572) (lf 2105595) (lf 2105595))) (node (node (lf 5570453523) (lf 1134986279256850448) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 1135024762163740748) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 105015709335608) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 891794097059708948) (lf 3522847) (lf 3522847))) (node (node (lf 51131384569877) (lf 1135039055815114776) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 1004403881100640264) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227)) (node (lf 3211609) (lf 11408998442) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1089541) (lf 878294296783290396) (lf 945853786067976242) (lf 1089541)) (node (lf 127005338443943) (lf 1117005968560472104) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211795902611) (lf 105013293416468) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781943) (lf 990866691792273416) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 16644595788) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 9298140900131284402234) (lf 131403384938639) (lf 131403384938639)) (node (lf 104575551798932480008470554) (lf 1564732) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067569) (lf 8707754992490189996044) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182981044251920580612) (lf 92365419511832) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064487979) (lf 1117010369157185614) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1004411581708681284) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 120957285662756) (lf 3408183) (lf 3408183))) (node (node (lf 990879889489084564) (lf 7600896313666168111132) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 74773770788872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 6272559592575707807752) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 11945869362) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074117765) (lf 1080971124227833896) (lf 8707809059874974351416) (lf 11074117765)) (node (lf 57728185999399) (lf 136350716919848) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734814781461) (lf 882810541331480612) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 7453223273088327909388) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 16644595808) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 9298086860234290741312) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 1826920) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 93468420816916) (lf 3219847) (lf 3219847))) (node (node (lf 14429642899) (lf 1135009369000722456) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 981902372954128470) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 990900776048754758) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 90167738597412) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 981870486714155036) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 801717705861644300) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211051) (lf 8707601867903835865096) (lf 7584211051) (lf 7584211051)) (node (lf 3408241) (lf 13288128572) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13355901063) (lf 1135002774548742190) (lf 115455700910140) (lf 13355901063)) (node (lf 1400875) (lf 8855392014166615818286) (lf 1400875) (lf 1400875)) (node (lf 120960574963908) (lf 105014367256612) (lf 120960574963908) (lf 120960574963908)) (node (lf 114852675792886373586534460) (lf 107761535320076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10035172900632860393480) (lf 1116985076228620304) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 1135043458425126976) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 990896933328093234) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522833) (lf 8117369114535909539860) (lf 3522833) (lf 3522833))) (node (node (lf 10537361555) (lf 138546787221528) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 122609640030271) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 1004423677276291154) (lf 7986815079) (lf 7986815079)) (node (lf 3391821) (lf 93469628776486) (lf 3391821) (lf 3391821))) (node (node (lf 6509830169) (lf 1134992876326617116) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688525) (lf 105012756545548) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 108860778528776) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3416479) (lf 129755660517446) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 105564055535640) (lf 8707746006181656166450) (lf 1204357)) (node (lf 11342749829) (lf 8855301938875533361192) (lf 11342749829) (lf 11342749829)) (node (lf 1695889) (lf 882786897200971796) (lf 1695889) (lf 1695889)) (node (lf 1675403390463279188) (lf 74773770502152) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 5033271307) (lf 981891934036115520) (lf 8707809069770579001418) (lf 5033271307)) (node (lf 7315218445) (lf 864793389479493690) (lf 7315218445) (lf 7315218445)) (node (lf 9076798001593970114710) (lf 891806191083634730) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105535) (lf 990868890009960460) (lf 2105535) (lf 2105535))) (node (node (lf 12013707411) (lf 927827290380009496) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 131948912312396) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695200) (lf 122608700391484) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309861) (lf 990873288862040084) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280076) (lf 756690504405811228) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940565910645915652) (lf 891817738707189768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255266891) (lf 76974940848136) (lf 8255266891) (lf 8255266891)) (node (lf 3359067) (lf 129753781469226) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 864780749122306076) (lf 882806686598266936) (lf 4630585349)) (node (lf 100617059360903) (lf 8855392010868080934952) (lf 100617059360903) (lf 100617059360903)) (node (lf 8043744303020015894674) (lf 105013293514772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 6051198665889813790732) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 42333143965709) (lf 136353267867726) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 927847081589702720) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439131) (lf 13154115652) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657969217) (lf 945832894541742092) (lf 8657969217) (lf 8657969217))) (node (node (lf 117108525670547) (lf 95662612267032) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109995) (lf 1135043459364651086) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 990899676537126980) (lf 1876131) (lf 1876131)) (node (lf 3326265) (lf 7305712384087305895972) (lf 3326265) (lf 3326265))) (node (node (lf 270363) (lf 1116994972638724124) (lf 270363) (lf 270363)) (node (lf 15503909063) (lf 122604674252808) (lf 15503909063) (lf 15503909063)) (node (lf 7584194637) (lf 7748299118475156291592) (lf 7584194637) (lf 7584194637)) (node (lf 3162467) (lf 11946229810) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221798021) (lf 819750800632234030) (lf 891820483057057852) (lf 13221798021)) (node (lf 57727112224777) (lf 1135043456814514216) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241820693) (lf 891802892548751396) (lf 6241820693) (lf 6241820693)) (node (lf 16846250203) (lf 8707601870102859120652) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 702640708586242064) (lf 5301985295) (lf 5301985295)) (node (lf 12013838485) (lf 1117009268706017344) (lf 12013838485) (lf 12013838485)) (node (lf 51133398294557) (lf 950367) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326211) (lf 9932603412) (lf 3326211) (lf 3326211))) (node (node (lf 963870385950048390) (lf 963875879145439256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 136353803927638) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1062958370959122502) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 8117450188125295378468) (lf 3260741) (lf 3260741))) (node (node (lf 1237135) (lf 927827291588378652) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 882782499154460684) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 8707610875103090622472) (lf 7449731119) (lf 7449731119)) (node (lf 3539313) (lf 852028) (lf 3539313) (lf 3539313)))) (node (node (node (lf 22541666164741) (lf 136352529563702) (lf 120954064437308) (lf 22541666164741)) (node (lf 7181131819) (lf 136351119573038) (lf 7181131819) (lf 7181131819)) (node (lf 120960574849172) (lf 1004400584578973734) (lf 120960574849172) (lf 120960574849172)) (node (lf 140754468946156) (lf 120955675049996) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1224996691971768328) (lf 864770299735310352) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669479) (lf 113256140750924) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 1062972119552196658) (lf 139103053766869) (lf 139103053766869)) (node (lf 3277077) (lf 7231952420594004721684) (lf 3277077) (lf 3277077))) (node (node (lf 12550627475) (lf 981901273039798296) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 666607518017028104) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 1062972121699680338) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 107763280150566) (lf 3359055) (lf 3359055))) (node (node (lf 10805813393) (lf 7822203205952626606120) (lf 10805813393) (lf 10805813393)) (node (lf 59928551661581) (lf 122604942688268) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952557) (lf 9127657480) (lf 17248952557) (lf 17248952557)) (node (lf 3506559) (lf 129755928952906) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 113262784528408) (lf 891810589734125618) (lf 1204359)) (node (lf 1368103) (lf 963862685006004264) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1004411578487455764) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7748515291257270468616) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 1080971125838446656) (lf 120954064535644) (lf 11476770955)) (node (lf 7315365901) (lf 136351924715578) (lf 7315365901) (lf 7315365901)) (node (lf 6510256153) (lf 1004423674591936554) (lf 6510256153) (lf 6510256153)) (node (lf 2056383) (lf 7453367388276404027404) (lf 2056383) (lf 2056383))) (node (node (lf 12013756563) (lf 1080949679992307736) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 1135039055815114828) (lf 136902151184567) (lf 136902151184567)) (node (lf 827459) (lf 122609103093820) (lf 827459) (lf 827459)) (node (lf 3375405) (lf 93469494558756) (lf 3375405) (lf 3375405))) (node (node (lf 121506572230805) (lf 8855193845887406506012) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 1004413776705437704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 7305541231908302716936) (lf 15906726091) (lf 15906726091)) (node (lf 3178845) (lf 7231952432688632627242) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483200005) (lf 963877533110681628) (lf 7453367412465659838520) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 8855401018067335692328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 860280998322323492) (lf 1744981) (lf 1744981)) (node (lf 17181909176) (lf 666609717644263436) (lf 17181909176) (lf 17181909176))) (node (node (lf 86321394720901) (lf 136353670520916) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878470707) (lf 105559559340096) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 13556768842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050817) (lf 1062926485121990668) (lf 17249050817) (lf 17249050817))) (node (node (lf 14295474325) (lf 100060658843672) (lf 14295474325) (lf 14295474325)) (node (lf 1126004372998013082) (lf 1117012568583127124) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 1062957271447494724) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 801730900605157412) (lf 3522875) (lf 3522875))) (node (node (lf 516111) (lf 7822284264148849655836) (lf 516111) (lf 516111)) (node (lf 1630405) (lf 738667311078342668) (lf 1630405) (lf 1630405)) (node (lf 139104396091621) (lf 6125057697579801018376) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178857) (lf 107764488110136) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764803079) (lf 95668450983982) (lf 1062957271447273532) (lf 4764803079)) (node (lf 92919941079177) (lf 1116998272381616174) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327672045637) (lf 945846088077295652) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 747674510937079820) (lf 2072701) (lf 2072701))) (node (node (lf 13892722831) (lf 136349105717264) (lf 13892722831) (lf 13892722831)) (node (lf 12349489300) (lf 1117010368217661504) (lf 12349489300) (lf 12349489300)) (node (lf 53332555767885) (lf 122607492366386) (lf 53332555767885) (lf 53332555767885)) (node (lf 3178761) (lf 115458653700116) (lf 3178761) (lf 3178761))) (node (node (lf 3825410057) (lf 1135012667535654936) (lf 3825410057) (lf 3825410057)) (node (lf 1581247) (lf 1080983764853325914) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 945866978798223434) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 891802893152731172) (lf 3211591) (lf 3211591))) (node (node (lf 1826959) (lf 1117009266290098204) (lf 1826959) (lf 1826959)) (node (lf 981897982089117834) (lf 1004411577950584844) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 7231889363602151653384) (lf 16175194287) (lf 16175194287)) (node (lf 3309941) (lf 111063828348996) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9740061028098481635332) (lf 963877535123947578) (lf 7748542345840383574084) (lf 9740061028098481635332)) (node (lf 129204361715851) (lf 1116998272918487094) (lf 129204361715851) (lf 129204361715851)) (node (lf 5839151127) (lf 1004413778718703654) (lf 5839151127) (lf 5839151127)) (node (lf 140754468831452) (lf 6789203536828359393292) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 10805715085) (lf 927820694518611984) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418967) (lf 981901273039798348) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553297944788) (lf 1004410481391730744) (lf 138553297944788) (lf 138553297944788)) (node (lf 3375389) (lf 828743703081713684) (lf 3375389) (lf 3375389))) (node (node (lf 14698373275) (lf 1135023662652096536) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 1004393985495842824) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 120953259155548) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 129753513033766) (lf 3539279) (lf 3539279))) (node (node (lf 303139) (lf 1116992774420742184) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 1004393986301149204) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 7305712368694143107080) (lf 7852679251) (lf 7852679251)) (node (lf 837759150552727568) (lf 129756465823826) (lf 837759150552727568) (lf 837759150552727568)))))) (node (node (node (node (node (lf 286725) (lf 136352529252368) (lf 15838576744) (lf 286725)) (node (lf 1368227) (lf 1116994973444030504) (lf 1368227) (lf 1368227)) (node (lf 13893198023) (lf 9932890132) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 801715508247674888) (lf 16846315731) (lf 16846315731))) (node (node (lf 11342520455) (lf 136352529596474) (lf 990899677946413124) (lf 11342520455)) (node (lf 1053944578863022218) (lf 136351656443958) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 118211661586583) (lf 12819185706) (lf 118211661586583) (lf 118211661586583)) (node (lf 974959) (lf 8117396131735627300876) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 1117010364996435984) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 117654187327564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 945860937456959544) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 7748515297854340235284) (lf 3359007) (lf 3359007))) (node (node (lf 33537319477269) (lf 131948912312344) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630403) (lf 860285394489851912) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 12818743400) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3342675) (lf 1062940778772791334) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1597579) (lf 13087014936) (lf 8117513246216660074546) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1134999473396219944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020455122562727954) (lf 990896931314827284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 8707773004689676255240) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624369291) (lf 117660831105100) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 1117009268303364154) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 189122443116568) (lf 14966734898) (lf 189122443116568) (lf 189122443116568)) (node (lf 1958079) (lf 882782500563746828) (lf 1958079) (lf 1958079))) (node (node (lf 10182728842672787832836) (lf 92364077334552) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184553) (lf 1117009269645541454) (lf 136902151184553) (lf 136902151184553)) (node (lf 942147) (lf 129757338239036) (lf 942147) (lf 942147)) (node (lf 3162419) (lf 108862657576996) (lf 3162419) (lf 3162419))) (node (node (lf 121506572181645) (lf 1116992773615435804) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 990866691188293640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 8707493781512778776584) (lf 16846250155) (lf 16846250155)) (node (lf 3375457) (lf 945849388021465130) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074084997) (lf 819747502097350696) (lf 8707755016679445807160) (lf 11074084997)) (node (lf 22542605918217) (lf 1117012565630337064) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995625029) (lf 1004400584444756004) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255135803) (lf 738667308729532428) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771370446980) (lf 1135024766928781398) (lf 85771370446980) (lf 85771370446980)) (node (lf 16308953267) (lf 7896134310629814681664) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 14967079004) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 738671709728833556) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 102259682131992) (lf 5838675991) (lf 5838675991)) (node (lf 4094124061) (lf 1117024663211212884) (lf 4094124061) (lf 4094124061)) (node (lf 1597603) (lf 945864786217418822) (lf 1597603) (lf 1597603)) (node (lf 3473729) (lf 945846087204700196) (lf 3473729) (lf 3473729))) (node (node (lf 1319055) (lf 927827290380402716) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 9396019212) (lf 1663051) (lf 1663051)) (node (lf 138554371817700) (lf 738665109706276872) (lf 138554371817700) (lf 138554371817700)) (node (lf 3244397) (lf 129754720993336) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208351879) (lf 107214061436974) (lf 108859436351548) (lf 11208351879)) (node (lf 92919873962120) (lf 927837187193028654) (lf 92919873962120) (lf 92919873962120)) (node (lf 121510330785941) (lf 90166933577764) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658419804) (lf 97865930522636) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892968591) (lf 756683907336044560) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 1135012667535917120) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 945860937054306354) (lf 68725987057693) (lf 68725987057693)) (node (lf 3375377) (lf 7305712375291212873748) (lf 3375377) (lf 3375377))) (node (node (lf 3959660571) (lf 6443073560) (lf 3959660571) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 1135039055815114848) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 129757741613220) (lf 1062960575552520266) (lf 129757741613220) (lf 129757741613220)) (node (lf 3162443) (lf 990882084955062308) (lf 3162443) (lf 3162443))) (node (node (lf 6509830173) (lf 9298140883638609985564) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710789) (lf 1004418175020449804) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 101164197019656) (lf 16040714415) (lf 16040714415)) (node (lf 3219847) (lf 13154287684) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92363473354776) (lf 8707691962986127622194) (lf 77978150488493595035746308)) (node (lf 2751766533) (lf 7822284270745919422504) (lf 2751766533) (lf 2751766533)) (node (lf 13893165199) (lf 860288693830090772) (lf 13893165199) (lf 13893165199)) (node (lf 13724936101522781798484) (lf 882780298319200264) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11342585993) (lf 954870336271843392) (lf 945864780378947654) (lf 11342585993)) (node (lf 7315218469) (lf 864793388137316410) (lf 7315218469) (lf 7315218469)) (node (lf 999917328870719638) (lf 122606955495466) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105591) (lf 891789696731414540) (lf 2105591) (lf 2105591))) (node (node (lf 82814444134824463330082835) (lf 756690501989793816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772715033) (lf 119853210615884) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827035) (lf 105015709433912) (lf 1827035) (lf 1827035)) (node (lf 3178789) (lf 8707754996888236507156) (lf 3178789) (lf 3178789))) (node (node (lf 51131384569869) (lf 138555109113880) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565911115702338) (lf 105012487749640) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315742795) (lf 6051162634893771505672) (lf 7315742795) (lf 7315742795)) (node (lf 3277145) (lf 107763548586026) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 783715955829489692) (lf 990889781536456754) (lf 872488965)) (node (lf 100616656707719) (lf 7896161319033439420456) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361361107) (lf 81370840555540) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577650871) (lf 8707854069482969071624) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559947) (lf 138551552344140) (lf 15944059559947) (lf 15944059559947)) (node (lf 855780147877691534) (lf 136351924879418) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357895706) (lf 778300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067553) (lf 7748542315054057996300) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182981046450943836164) (lf 1080956277062172696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 981897974907617358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 11006705700) (lf 3424567) (lf 3424567))) (node (node (lf 990879889489084556) (lf 7822257242551085383708) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430101703) (lf 1062954524547579912) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930667) (lf 81372987424776) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490145) (lf 107764085456946) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 136350716461091) (lf 945857084602859576) (lf 13221601413)) (node (lf 57727112241161) (lf 1134999473396383784) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158293) (lf 882795693293994020) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 7748371178268217606156) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 138551552344160) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 7896161332227578953792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 15839256684) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 8707628896098669903892) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 105558217064472) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 1117012568717344854) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 1004423676470984774) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 7305793448880598712356) (lf 3178821) (lf 3178821))) (node (node (lf 1269903) (lf 85768350040092) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385855918146) (lf 1004400582834143244) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211047) (lf 91268592222216) (lf 7584211047) (lf 7584211047)) (node (lf 3457393) (lf 13556596796) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13356032135) (lf 864791194952532022) (lf 115456506216508) (lf 13356032135)) (node (lf 3959808043) (lf 1117009267498057774) (lf 3959808043) (lf 3959808043)) (node (lf 120960574963860) (lf 122606553301028) (lf 120960574963860) (lf 120960574963860)) (node (lf 139105067180253) (lf 108861046964236) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1224988445433233416) (lf 1116992772810129424) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 954876376337989708) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718491165) (lf 1004423675128807474) (lf 68725718491165) (lf 68725718491165)) (node (lf 3391763) (lf 801722104512135188) (lf 3391763) (lf 3391763))) (node (node (lf 10537361547) (lf 954876376337989656) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 860264503768612872) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 115461539561554) (lf 7047274567) (lf 7047274567)) (node (lf 3457357) (lf 97867675353126) (lf 3457357) (lf 3457357))) (node (node (lf 4362346513) (lf 1117024659453116444) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 76972794044428) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 111059801817096) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506557) (lf 13288505414) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 107215269134360) (lf 7453376416366379712562) (lf 1335429)) (node (lf 15369314469) (lf 1116998271978962984) (lf 15369314469) (lf 15369314469)) (node (lf 16174932113) (lf 1004410478975811604) (lf 16174932113) (lf 16174932113)) (node (lf 13724936101522781798484) (lf 1062924286098374664) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5033517067) (lf 105564055797824) (lf 1062960569982451786) (lf 5033517067)) (node (lf 4093943821) (lf 8855301948771138011194) (lf 4093943821) (lf 4093943821)) (node (lf 6510272597) (lf 909832139498405930) (lf 6510272597) (lf 6510272597)) (node (lf 2056439) (lf 76972793757708) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 954848888546885656) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 16643784780) (lf 12416639145) (lf 12416639145)) (node (lf 843877) (lf 108856349286460) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 91270471270436) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663780156267462668) (lf 7822176177757792567324) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115943859833552900) (lf 891787499385962504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181262891) (lf 6789032397843495747592) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 11409457194) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 878307490923020316) (lf 909828284765143096) (lf 1409392645)) (node (lf 127005875298439) (lf 1117009267095404584) (lf 127005875298439) (lf 127005875298439)) (node (lf 8929188018558074372242) (lf 122605479559188) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140754200477880) (lf 81373255860236) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5167521805) (lf 1135020368882270286) (lf 5167521805) (lf 5167521805)) (node (lf 8781505959233624260750) (lf 954868679756578880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139083) (lf 14966882372) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657838145) (lf 8707809035685718540300) (lf 8657838145) (lf 8657838145))) (node (node (lf 14295408787) (lf 954858784151683096) (lf 14295408787) (lf 14295408787)) (node (lf 855786745484361882) (lf 8855401042256591503444) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 1004423676336767044) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 7453286336677250744356) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 9297996768450533867548) (lf 270351) (lf 270351)) (node (lf 14430036103) (lf 860268902083624972) (lf 14430036103) (lf 14430036103)) (node (lf 8389501005) (lf 8117233999950018412552) (lf 8389501005) (lf 8389501005)) (node (lf 3195235) (lf 129754318340146) (lf 3195235) (lf 3195235)))) (node (node (node (lf 7231862348606289805445) (lf 837765199141748782) (lf 945863679390810172) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 1116992774823395374) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852433477) (lf 1004411579561197604) (lf 7852433477) (lf 7852433477)) (node (lf 16846250171) (lf 91268860657676) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 864770297587499024) (lf 9731956875) (lf 9731956875)) (node (lf 12416491669) (lf 9298113881832055013440) (lf 12416491669) (lf 12416491669)) (node (lf 68725718605901) (lf 1826932) (lf 68725718605901) (lf 68725718605901)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935))) (node (node (lf 31337759285257) (lf 105559559241752) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 1117024663345430614) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1062972120894373958) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 8707745998485074772004) (lf 3293509) (lf 3293509))) (node (node (lf 1564823) (lf 8043735265026314502172) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 1004410478438940684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 93467615510536) (lf 16175194347) (lf 16175194347)) (node (lf 3178869) (lf 15838576700) (lf 3178869) (lf 3178869)))) (node (node (node (lf 22541666230281) (lf 864793393975787578) (lf 129749620686908) (lf 22541666230281)) (node (lf 32438747488267) (lf 1135043457217167406) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 1004403883113906214) (lf 1761367) (lf 1761367)) (node (lf 140754468946140) (lf 9396092940) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 9731956877) (lf 1116998270368350224) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 136353266909260) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733455517) (lf 105015306780722) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293461) (lf 7748461254658811691028) (lf 3293461) (lf 3293461))) (node (node (lf 14698111123) (lf 116554675683352) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922720) (lf 1004384089891045384) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040911015) (lf 115456506216511) (lf 16040911015) (lf 16040911015)) (node (lf 3408207) (lf 108862791794726) (lf 3408207) (lf 3408207))) (node (node (lf 12953329821) (lf 783718700582027304) (lf 12953329821) (lf 12953329821)) (node (lf 59929625468941) (lf 860277698713649172) (lf 59929625468941) (lf 59929625468941)) (node (lf 140753663541484) (lf 129751499767816) (lf 140753663541484) (lf 140753663541484)) (node (lf 95668450910254) (lf 13556940874) (lf 95668450910254) (lf 95668450910254))))) (node (node (node (node (lf 1335431) (lf 116561319460888) (lf 891810590539431986) (lf 1335431)) (node (lf 30239724216359) (lf 981877083783921704) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618214931) (lf 909808494965243924) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 8117450172732132589576) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624254603) (lf 136352328081472) (lf 129750157590632) (lf 13624254603)) (node (lf 1351139265865924620) (lf 1135009369000869946) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 189122443133012) (lf 1062972119015325738) (lf 189122443133012) (lf 189122443133012)) (node (lf 2023663) (lf 7748515293456293724172) (lf 2023663) (lf 2023663))) (node (node (lf 14161240211) (lf 136349911056408) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297257) (lf 138555109113932) (lf 136901614297257) (lf 136901614297257)) (node (lf 876647) (lf 122609640030268) (lf 876647) (lf 876647)) (node (lf 3391789) (lf 97867541135396) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 1116985077033926684) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 945860934235734024) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 7453115184498247565320) (lf 15906726059) (lf 15906726059)) (node (lf 3244381) (lf 828755797709619242) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4630683653) (lf 107212853477404) (lf 7748515317645549535288) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 1117010366607048744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241820755) (lf 12819136548) (lf 6241820755) (lf 6241820755)) (node (lf 8389615731) (lf 8707529812508821061644) (lf 8389615731) (lf 8389615731))) (node (node (lf 702640716170477700) (lf 981902379597906006) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 1080969471202000960) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191345281055680184474) (lf 14966931530) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018097) (lf 76973599424524) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295408773) (lf 954863182198259736) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 9298140914424935563348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1062972120760156228) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 801730901410463780) (lf 3350935) (lf 3350935))) (node (node (lf 778255) (lf 864776896805077020) (lf 778255) (lf 778255)) (node (lf 13356277897) (lf 1004393985764278284) (lf 13356277897) (lf 13356277897)) (node (lf 1135039063399416036) (lf 6272631650169745866760) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211625) (lf 108863999754296) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4765048839) (lf 927837191689322542) (lf 107759924707388) (lf 4765048839)) (node (lf 101716168335497) (lf 927837185985052718) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995510293) (lf 1004418176631062564) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366109) (lf 93467883945996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222795) (lf 6198808649475800924176) (lf 11745222795) (lf 11745222795)) (node (lf 101167016476820) (lf 1117012567240949824) (lf 101167016476820) (lf 101167016476820)) (node (lf 68725987057749) (lf 1004410480989077554) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211529) (lf 120956211920916) (lf 3211529) (lf 3211529))) (node (node (lf 84626873552489231146975240) (lf 113254932774936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 136354072363098) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 1004418179181199434) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 891802893958037540) (lf 3227975) (lf 3227975))) (node (node (lf 8191210140627507527822) (lf 9298113862040845713436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 909832137485139980) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 8117333079141820743688) (lf 16040943823) (lf 16040943823)) (node (lf 3342709) (lf 115461874925636) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9740061028098951421958) (lf 981886984287633466) (lf 8117513256112264724548) (lf 9740061028098951421958)) (node (lf 129205167022219) (lf 136351656280118) (lf 129205167022219) (lf 129205167022219)) (node (lf 7986667591) (lf 1004418176765280294) (lf 7986667591) (lf 7986667591)) (node (lf 1056891) (lf 801717703512834060) (lf 1056891) (lf 1056891))) (node (node (lf 10805715081) (lf 7896161305839299887120) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 116554675683404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510666338460) (lf 891817741928415288) (lf 121510666338460) (lf 121510666338460)) (node (lf 3391773) (lf 882786895388966932) (lf 3391773) (lf 3391773))) (node (node (lf 8043618171440365453450) (lf 1080981565829988376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 860280996443275272) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 1062970465587028060) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162451) (lf 11141021734) (lf 3162451) (lf 3162451))) (node (node (lf 319523) (lf 7084387486198430908456) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 860280997248581652) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 7748434226463977652232) (lf 7852679219) (lf 7852679219)) (node (lf 878307490117713936) (lf 14093811794) (lf 878307490117713936) (lf 878307490117713936)))))) (node (node (node (node (node (lf 548869) (lf 107212852920344) (lf 950376) (lf 548869)) (node (lf 1400995) (lf 9297996775047603634216) (lf 1400995) (lf 1400995)) (node (lf 16040714443) (lf 14966489108) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 828737102253850632) (lf 16846315699) (lf 16846315699))) (node (node (lf 92918464454789) (lf 105564055633984) (lf 1062957271447568452) (lf 92918464454789)) (node (lf 8633913991695749628042) (lf 1117024661197946934) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116164759) (lf 14966669354) (lf 135804116164759) (lf 135804116164759)) (node (lf 909407) (lf 828739304229896204) (lf 909407) (lf 909407))) (node (node (lf 5570207763) (lf 981863890047156240) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1080981565829988428) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1004418177973239864) (lf 778331) (lf 778331)) (node (lf 3408159) (lf 8117450179329202356244) (lf 3408159) (lf 3408159))) (node (node (lf 33537050976269) (lf 16643784728) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 1004400582565707784) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800360) (lf 129755190820972) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3539287) (lf 1062940778773151782) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597587) (lf 131954482479128) (lf 945853785262669874) (lf 1597587)) (node (lf 100617059377319) (lf 7822347321140702724136) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953392339) (lf 990873288258060308) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880247) (lf 8707809033486695284744) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 13087014988) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 9298113878533520130106) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 12819300408) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 7453376395475658784780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 83418980732527781374738436) (lf 954855485616750616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1116998273120780456) (lf 9298113889528636407886) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942115) (lf 14966227004) (lf 942115) (lf 942115)) (node (lf 3309875) (lf 111061680865316) (lf 3309875) (lf 3309875))) (node (node (lf 720662262378037388) (lf 7084387479601361141788) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 1004423672310235144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 630578722407284744) (lf 15772246187) (lf 15772246187)) (node (lf 3408225) (lf 990885384295252010) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 864783498371137576) (lf 8117477220718175928376) (lf 13221568645)) (node (lf 57727112241189) (lf 9298140890235679752232) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995624981) (lf 828752497765449764) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 7231862344203410636812) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771571798148) (lf 119859854442586) (lf 85771571798148) (lf 85771571798148)) (node (lf 12550824083) (lf 927847082797678656) (lf 12550824083) (lf 12550824083)) (node (lf 53332555817045) (lf 1564776) (lf 53332555817045) (lf 53332555817045)) (node (lf 3187075) (lf 91269397528596) (lf 3187075) (lf 3187075))) (node (node (lf 5838921751) (lf 963872580610506776) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 9298239993616737894484) (lf 8389107771) (lf 8389107771)) (node (lf 8929278100447367282850) (lf 945864779774967878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 90166933291044) (lf 3506497) (lf 3506497))) (node (node (lf 1564833) (lf 954848888547278876) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 14966423564) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168868) (lf 7231862342004387381256) (lf 138554573168868) (lf 138554573168868)) (node (lf 3285391) (lf 12348981304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 136351120121902) (lf 945866977925742652) (lf 13355835527)) (node (lf 101166412513416) (lf 1117005968963125294) (lf 101166412513416) (lf 101166412513416)) (node (lf 117112149942421) (lf 1062939679261450276) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672121417788) (lf 101164465455116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7600842263877932630150) (lf 756683908678221840) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 1117024661869035584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556749) (lf 945853784658690098) (lf 68725718556749) (lf 68725718556749)) (node (lf 3457297) (lf 7453286327881157722132) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 131948912148504) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 138555109113952) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 1062960569982378058) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 90167738957860) (lf 3244363) (lf 3244363))) (node (node (lf 2214797329) (lf 1080949679992864796) (lf 2214797329) (lf 2214797329)) (node (lf 42336231399437) (lf 990868890211549196) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 9127297032) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375485) (lf 120959567364166) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 95668450738200) (lf 990889780730888242) (lf 1106053)) (node (lf 6778331173) (lf 7896071247040891846696) (lf 6778331173) (lf 6778331173)) (node (lf 8781650092016033906830) (lf 1004403881905946644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675407238955417700) (lf 945830694041911304) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 756683911430455428) (lf 963875884313002048) (lf 990900776652734534) (lf 756683911430455428)) (node (lf 4093992973) (lf 7600923351756606799930) (lf 4093992973) (lf 4093992973)) (node (lf 1108007568553951382) (lf 1004410480452206634) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105583) (lf 909804095509331980) (lf 2105583) (lf 2105583))) (node (node (lf 10134659219) (lf 864776894657298456) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 136354072313932) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827031) (lf 122607895478328) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 8117513229723985657876) (lf 3195173) (lf 3195173))) (node (node (lf 85837127537679366701088780) (lf 6862945485923151052828) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953868503918561476612) (lf 882780300131205128) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315742763) (lf 6124949611188743929864) (lf 7315742763) (lf 7315742763)) (node (lf 3293529) (lf 120957688315946) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1409359877) (lf 878301993364799516) (lf 990889782341763122) (lf 1409359877)) (node (lf 127005875314855) (lf 8043735271623384268840) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410819158163) (lf 1062930883168428052) (lf 120410819158163) (lf 120410819158163)) (node (lf 9150697582724241866934) (lf 1062924286098735112) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 42332338626571) (lf 963883583041880142) (lf 42332338626571) (lf 42332338626571)) (node (lf 1071961176664260774) (lf 1135009369001033786) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733439179) (lf 1826876) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 8117477196528920117260) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182981046451145187332) (lf 136350716461080) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550600218) (lf 136353267056718) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 129753378816036) (lf 3506487) (lf 3506487))) (node (node (lf 990878240020267148) (lf 837755299040804892) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843527) (lf 1062924286098661384) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930637) (lf 666607515668217864) (lf 68727060930637) (lf 68727060930637)) (node (lf 3514795) (lf 115460666966066) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 136350716682280) (lf 1062950674377801784) (lf 11074183301)) (node (lf 31338833158153) (lf 1117024660258422824) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241820741) (lf 1004410480049553444) (lf 6241820741) (lf 6241820741)) (node (lf 16846315739) (lf 8117306059743079727116) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723147) (lf 136355549569136) (lf 5301723147) (lf 5301723147)) (node (lf 12416606373) (lf 954868680561950784) (lf 12416606373) (lf 12416606373)) (node (lf 51133398294605) (lf 15839518828) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293443) (lf 97866467393556) (lf 3293443) (lf 3293443))) (node (node (lf 14429642887) (lf 927847081589604376) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 9298140915524447191126) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 108864469794886) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 7453367401470543560740) (lf 3195205) (lf 3195205))) (node (node (lf 1564827) (lf 136349911449628) (lf 1564827) (lf 1564827)) (node (lf 99739700883462732043010058) (lf 76972189777932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 6789149491433807593480) (lf 7584211023) (lf 7584211023)) (node (lf 3482023) (lf 14093533244) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 878307492667850806) (lf 120953259130940) (lf 7305658333200028598407)) (node (lf 3154468875) (lf 9298113871936450363438) (lf 3154468875) (lf 3154468875)) (node (lf 117112082825364) (lf 12819152934) (lf 117112082825364) (lf 117112082825364)) (node (lf 141304224653533) (lf 111060070252556) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1224996691971784716) (lf 837748701971038224) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669491) (lf 963883575726948428) (lf 135802102669491) (lf 135802102669491)) (node (lf 105181121531399715726983244) (lf 105015306682418) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3178773) (lf 8707664924895688933396) (lf 3178773) (lf 3178773))) (node (node (lf 12550643867) (lf 136353266909208) (lf 12550643867) (lf 12550643867)) (node (lf 106115624272032) (lf 630578720997998600) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047274535) (lf 115455701016658) (lf 7047274535) (lf 7047274535)) (node (lf 3490125) (lf 101166210285606) (lf 3490125) (lf 3490125))) (node (node (lf 6509830161) (lf 9298239962830412316700) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468997) (lf 1062926485121916940) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200706664) (lf 115457848393736) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359103) (lf 120959835799626) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 10939367448) (lf 7748524321546269409330) (lf 1597573)) (node (lf 15369281669) (lf 9298023796645367906344) (lf 15369281669) (lf 15369281669)) (node (lf 1974417) (lf 891817739512496148) (lf 1974417) (lf 1974417)) (node (lf 1675407238955302996) (lf 74774575808520) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 9597722763) (lf 107215269396544) (lf 990907373722501202) (lf 9597722763)) (node (lf 7315365925) (lf 1116998273186922554) (lf 7315365925) (lf 7315365925)) (node (lf 5839167513) (lf 945860936517435434) (lf 5839167513) (lf 5839167513)) (node (lf 2056431) (lf 76973599064076) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 981870486713761816) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 138546787385420) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 108864469516348) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 6789149506826970382372) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736230924) (lf 8043537106642709839900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369674949) (lf 1004411577682149384) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 630578718649188360) (lf 16040960235) (lf 16040960235)) (node (lf 3473755) (lf 6789203553321033809962) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 89620667269148) (lf 101162049568824) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 9298113868637915480104) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929206032956583854226) (lf 747687704472633380) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712122552) (lf 6789068428839538032652) (lf 16712122552) (lf 16712122552))) (node (node (lf 5167620109) (lf 963886881576763476) (lf 5167620109) (lf 5167620109)) (node (lf 1466419) (lf 963875879145537600) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 13289119814) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050873) (lf 945832895347048460) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537312389) (lf 963865983540641816) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078634) (lf 1117010369559838804) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 107764958167108) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 7748434241857140441124) (lf 3391803) (lf 3391803))) (node (node (lf 778273) (lf 864776895462899740) (lf 778273) (lf 778273)) (node (lf 15503777927) (lf 666609717040283660) (lf 15503777927) (lf 15503777927)) (node (lf 110016824881924623630630988) (lf 8707529810309797806088) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3309923) (lf 11946328114) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1105927) (lf 864786796906020910) (lf 990899676335603772) (lf 1105927)) (node (lf 10920724715757726105608) (lf 7822257252446690033710) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5704818709) (lf 909832139095752740) (lf 5704818709) (lf 5704818709)) (node (lf 16846119099) (lf 6789149493632830849036) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 79169937670160) (lf 9731956871) (lf 9731956871)) (node (lf 101167016476820) (lf 963875879816708160) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133398229021) (lf 860288695843356722) (lf 51133398229021) (lf 51133398229021)) (node (lf 3482023) (lf 108861583835156) (lf 3482023) (lf 3482023))) (node (node (lf 1677893641) (lf 1080969471201902616) (lf 1677893641) (lf 1677893641)) (node (lf 516151) (lf 9298239994716249522262) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 108864469893190) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 7453376408669798318116) (lf 3342661) (lf 3342661))) (node (node (lf 1826967) (lf 954848889352650780) (lf 1826967) (lf 1826967)) (node (lf 129207314768011) (lf 891817738975625228) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194343) (lf 6789167505832317108232) (lf 16175194343) (lf 16175194343)) (node (lf 3195253) (lf 950332) (lf 3195253) (lf 3195253)))) (node (node (node (lf 9739988966106397196292) (lf 878307492936286266) (lf 7453376426261984362564) (lf 9739988966106397196292)) (node (lf 102816082649227) (lf 864791189114060854) (lf 102816082649227) (lf 102816082649227)) (node (lf 5839151175) (lf 1004410480183771174) (lf 5839151175) (lf 5839151175)) (node (lf 1153060609606910172) (lf 129751768203276) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 9731956873) (lf 954842291477512208) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 1135020364117164108) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 122607492825138) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326229) (lf 828743702276407316) (lf 3326229) (lf 3326229))) (node (node (lf 12550627467) (lf 1080980466318344216) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 860277697908342792) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 115461539659858) (lf 16577781959) (lf 16577781959)) (node (lf 3457359) (lf 115459861659686) (lf 3457359) (lf 3457359))) (node (node (lf 12953329809) (lf 1116988376374165544) (lf 12953329809) (lf 12953329809)) (node (lf 12249124504285601153036) (lf 738671709124853780) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1990771) (lf 9127755784) (lf 1990771) (lf 1990771)) (node (lf 107212047581200) (lf 120960372670546) (lf 107212047581200) (lf 107212047581200))))) (node (node (node (node (lf 1597575) (lf 117658683621400) (lf 8117477217419641045042) (lf 1597575)) (node (lf 30239321546759) (lf 92365419806760) (lf 30239321546759) (lf 30239321546759)) (node (lf 102158438020456222141603906) (lf 1004413777510744084) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 8707745983091911983112) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476787339) (lf 136352529645632) (lf 11476787339) (lf 11476787339)) (node (lf 1351139265865875468) (lf 9298086856935755857978) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 1549291054145634328) (lf 105014769909802) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023647) (lf 8117450174931155845132) (lf 2023647) (lf 2023647))) (node (node (lf 14161436819) (lf 1134992876326060056) (lf 14161436819) (lf 14161436819)) (node (lf 12953526441) (lf 7896161339924160348238) (lf 12953526441) (lf 12953526441)) (node (lf 942183) (lf 122610311200828) (lf 942183) (lf 942183)) (node (lf 3457325) (lf 101166076067876) (lf 3457325) (lf 3457325))) (node (node (lf 88521223348365) (lf 9297915703657241051164) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834057990151) (lf 945830694914506760) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 7748263089678137262088) (lf 16040943819) (lf 16040943819)) (node (lf 3277149) (lf 93465468174378) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630814725) (lf 136350381867036) (lf 8117450199120411656248) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 9298122875837170237480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933445) (lf 11006631972) (lf 5704933445) (lf 5704933445)) (node (lf 8389615723) (lf 6125057699778824273932) (lf 8389615723) (lf 8389615723))) (node (node (lf 702640716170477700) (lf 117660831187030) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357025861650) (lf 136352327368768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 14094426194) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018049) (lf 90169885884436) (lf 17249018049) (lf 17249018049))) (node (node (lf 954848892909928580) (lf 100062001020952) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575931) (lf 1080980466318442580) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 122608700784708) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 828752495416639524) (lf 3375425) (lf 3375425))) (node (node (lf 86441664369572614215221262) (lf 8855301932278463594524) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630345) (lf 860280996711710732) (lf 1630345) (lf 1630345)) (node (lf 1135039063399416036) (lf 90169080578056) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260777) (lf 111063023042616) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9597689991) (lf 963877534318641198) (lf 909835981346619452) (lf 9597689991)) (node (lf 101716168319113) (lf 954858784151928878) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327672045589) (lf 990882084351082532) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366077) (lf 765688906493804556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892706443) (lf 702640711807500304) (lf 13892706443) (lf 13892706443)) (node (lf 11946721428) (lf 9298140903429819285568) (lf 11946721428) (lf 11946721428)) (node (lf 53332555767837) (lf 891817741525762098) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260681) (lf 9932963860) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 116553870311448) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 1135026961187078234) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 990902975072010314) (lf 15906676933) (lf 15906676933)) (node (lf 3260743) (lf 7748542328248197529636) (lf 3260743) (lf 3260743))) (node (node (lf 2214830105) (lf 9298122869240100470812) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 909804096918732812) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 8707628889501600137224) (lf 16040943791) (lf 16040943791)) (node (lf 3252619) (lf 120959433146436) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098951421956) (lf 102265520914490) (lf 8707809066472044118084) (lf 9740061028098951421956)) (node (lf 837765199679471754) (lf 1135007169977614390) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5839052823) (lf 1004423674323501094) (lf 5839052823) (lf 5839052823)) (node (lf 1056879) (lf 828739301277106188) (lf 1056879) (lf 1056879))) (node (node (lf 720655664502898824) (lf 8855391997673941401616) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 1080980466318344268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 891813887665029176) (lf 138553297944732) (lf 138553297944732)) (node (lf 3473693) (lf 81370840268820) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 136353803845656) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 12818907144) (lf 614467) (lf 614467)) (node (lf 1621357445551800420) (lf 1062972122370768988) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195219) (lf 828753594928267302) (lf 3195219) (lf 3195219))) (node (node (lf 352291) (lf 7822257249148155150376) (lf 352291) (lf 352291)) (node (lf 12322920488879339946054) (lf 765693306889125908) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7718199347) (lf 8117369107938839773192) (lf 7718199347) (lf 7718199347)) (node (lf 954870333050617872) (lf 14764802140) (lf 954870333050617872) (lf 954870333050617872)))))))
set_option maxRecDepth 524288 in
private def p30621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15848925163840e458a2a2c5452325477e0fa9146a1db143c87650f386be43ca8eecf3108c23c8a3f0c7d50c251be63d487e10df1476e85d83c28e0f1c1c0df51d9807a0e4a8ebc12d0e33453c1c942578e86095c3f087188e5b1f8439651d5a1ae0af28e6d1cd0c25474e2ed85f4a3a3184c8e7c393239b1d543ed51cb820a468a8e4c1f506e9471e37a87daa38b157c1cd51c38b7216ec2a351c180c601b41e142ab8d4e0aac0ee51bf80da15ec1dc51bd8412193432382cca377038406e802887270dec1c951b9802e14c406351b79dba3f440c38e72a36b110422c84551e0910d61c484349d93116422a8ec8a367080c022917f236314ac06351af83c60d040b28190a35b05e406a81dc8e0707943d881910e961c0a8d5c64d066d38462eb85d50a8d36d67088db5031606346c54db59b6a061c6d04e119b5e365c0c48e10a353018c021808ea34f24741a28948a29b158c8a651a58d1a1a5433851a386f600f4095914f0725463650a833f140910d6304843494f729ec8c651a187120e0c237519fa2f6270419f89b2a33b143c31483b309213ff67f28ee308963ff221ac11f0869466e26f84e9162946664ac833f1291465e44f8341110946561c385a70a8d464e29c801f04790ce61ae8338a3230114031808e94f729ec187830b13f529ee50a830d14f5463e029839aa31b2504497830912b1462e08a8436a313005c00f808ea30f45f48bf5185808604fc8c1c01b011d4606166802904ee05dc19d517f80c608f28bec5790aea1a9a15ec201057945ee1a2834b152d45e64ed8aa506822b4a8bbc29b1c8545d61c48115086945ce3268338a2e32afc4e783411535441635c910486e71aec1b9516f871210d28b6c561018d45ae2b6805b0b0a01ec86dc7c10dc31e8c3704721a1b61c828b4c0cb05490cee1ae833aa2cf0d74326833aa2cb05bc0d651638b4e029c14242b386c20aca8b0c35b03ea0dba8afce5d1cd20a4473b515d8a9e16128adc2af22b3178c2ef8546a2af11dc251438f86f60e3a75cc3c308160ee271bc15b02ae38da751d1571d463a7c1f28eb89d47455c8ac83e31d4545661f491579d623abc1f78e9aa2ab3b440ab8de4a2a71a543458638a2a315541ca47558f461d5237ac7a30de9453e3ab86f78e7a1bda8a6c053018d452e296852f0cb142ee2bd90baa29317441ac80cb0545451e35d837486d71ab41a981f1069a0daa8a2c5d10b6217b28a1c6af06d1450628286b10a2544fe0fb8374a27b086435b86a6a2770e14288850f077144e60ab8459025544de2fe8459020a185486b82be8e4b1f8c39251358b6216cc58b513382ae3b52898c11f08710b9e1ab82e6a25f1b743a7512d892a12644af510986a64422895c033072144a61c2806701ca0ee2893c2eb2175449602580c6a24702741ed51218a1e171c014816b03b9447e3f88720831f1414289818f223b1e9c37ec7eb0df9446e86d8772843319243238546818f080c10c40c381860044063423b840a08ea88cc09d07b942ee10290ba86ef0d6c35f831b06ed445e1ad8376a22b059c25651138ba208741525111813a0f7a887c64f085a12fa886c50503e24424289910b8e8e1eb63d787aca21307c41b651078092438401451058baa1a9a881c50d06ba195c35341b181b207dc07f41af835e07040d8457188c2041409642118aa2084202ec57100ba0ea2880c07921ff1c3c36ec7e50db943f620d846a8c77193435346378c761a3431b50fb83f6084287cc6c70e9943de32e845f0c291f163ef87c4a1eb197c30a46cd8d9a1f6430a50f38c5a054418047658eca1f8c3a650f18a8614bc1cd50ef889a041c09650ed8c5a054424750eb8e221bce3e386f2a1d307140e182b30d3a0c0a873c59d0a8e009414250e58bb60aca871c09b01791b461c385a7014e0f72365c54d0dba1b8436586d10fae1f04309851f0b09437632a8336800b001400190dca1c3044408781dca1af1c943f187d48e2f435c38b42b186c20ac233dc5110bca103a33cc6790d1619ea86fc06b005143762fe82bc8ec31e8c3b050db8fe21f223acc7e30ec91b1e3638758a197001400190caa1b31d6486bc7e30f751db63e7876ca1ab1d842c286d10f811cce1f48fde8dab1b5439950d38f761f5486647818d9a1e02003c007000243462b683a6a19f16143dec6cb0f7943362c2851f0c19432e19585fd057d1d6e365875a855b0d841564ea19d423942864c7e30e2d431e2b785849d43158c75050c583d6141403a8513218703cc860c7ab0dcf1f3c37345c78296053c01445c38b8e14b42e150bf829a0524014437586b60dd285ec64b02e212fa85dc06d047942e60fa8374837706ec0dc8643065e199c85bc7350fe21f9a36cc35306d51b5e2e886b10a0e032c0f785130f4a1eac36c86d70f261b9c3e684ad01de0fb42f640878102021c01450b59cba0a647c950b39c863cbc858c2931e3542be14c8e78a08f126c24a897ea07f070c0e581aca07740ec81f83e7208d40ee1f583f1207542b64b48b1509322c22824d0ad20920fcc81d50ad87da0f9c82050ab8a9a1832854c1c5039a06b2853c15b12d14296349868b02de0ce2851c6930d223c3e032806903b938ce21f844f1e1d36a68518da9005a00c47194da9a14636a401b8d8aa14700bc01a803b1b19428614d82911cb9427e14882971e35) (ReplayFast.packedGroup 6 0x49e68bb808ea3fb07c48fe5277822e00a21d0c28304fe169c1d052758a5a0a0a939c7950f4d49c63808746a4df0334077526da4520e4a935c5af247949a63d68512a4cf1b0489f526582d605b4043512181764482919c1652465498e0b5816d0051498610d8266a4670d24919514783ee451a0dfc6e7037d497e3ca8774a4bb05bc8b3525b8d5e0d3490b52598b863f5292bce731cd60f8c737525584da3e2a929c3e71fc5494631286a6a49f0f1c926c5d30801492e32883390c07180c353524983ea491e3608374a48b174c15152438b0a1ef43875241a4820fc41f58fdaa4833f7c1f38feea47f195419d523d819617448ad523b819603ba91cc4e50d5a144a91bc697067548d60b292338c860cba918c59d050148be35786d90cce1edc3a0521783da02d490b45ef819206e42f7522d801a1d8c1d451e58d6247948f0522b855a0acc2ef8284a4531c543ab5227a23e1b92912c645078e12b2911d0bf060548860698402a43f13948f8521d8cae130a8f8c1e5016247848f887ab03721b9c077521b898613042138500a433012405f52178db2481407742cb8ca205cc165833c8dff174490491f30bd90e860bd84c082c7064c37f80ee82c31ab40f284e50a261e9c3db876b0dfa1e943b980b70b6a484c1fc8193032e0fdc33586830c7e190431e81b902c2058c23086130faa1d6438586c507aa0e84201521580c608ea909c6ad09c216d4908d1e50a25483e90286d8a3ff05c426051f183ca47fa3f3c6430fe2174413687c9223e1cd48f882a28377190c33381bb0fce447c151520d82f6195c26045ef865e09ac15845eb8bde19fc2f5520b83ca144a904c1e3240f1acc36c52058dd21d1a901c0d90561480635a86d8a3ff478488e8192a3fb1ad436c910ba216144a8fdc165032547e604e80c4a3ef064c88e8512a3eb192c26051f38e921f4a8f8c1b9065d47be28987ad0fa147b62ed82b0a3d7179415851b58ba60a927fed1b51ff947a66f484551bed1bfe37386fea3cf1e043a951e58cce1edc3d351ada3c243040785187849a3cb28c0c1f5222d430e0f780b52186144a8bbc05f00c207728b4c6cf0e09456e07785ed0dd61f4a8a8c019011d45162ac91d0a2870eb424851399e4644de2ac8f30a25739d480282931f21445601e91d0a21b1ee42f651058bb60aba39dc73b0f6143de104918085570d8415550cd8a9a433236bc4c90dad43a61b0915aa1cf08148c350d3840244da0c7c1e5031d43462a690d28fe700bc89c47f18d5645123f7c20721cd1fae2a990f68fd30d4c88647e58a1a46b2324c64922091f8e14b91768fbf0d648b447d986a6450a3e7c37b22a11f361bd912a8f8f141c88a47af838e43a23d1c37d21a108460fd82108ae300f42b847998c3e18c23a5c6b70ce90db61a9836c85470d6415143d586fe0f52289c5050a250e8e1be83a287530df41d442e986ae0ba2112c1fd0449088e0fe8222854b0d6415243d186fe0f4215fc201057d0da61a9836886cf0d4c1b3436586a60d921c8c37b07210e361bd838c872b0dec1ca44238702108a1d2c37d07490e9e1be83a687570df41d5441f8702107a210c381084112ae28384aa895b141c25644018a161002376c74b0dd91d263a587488e771d2c39d47318e961cc2375c74b0dd51c063d787008edf1ebc3b747798f5e1de239ec7af0f311ba63d786e8801b1cf400647158e7a1c52371c73d0dc51ca639e87288d9f1e8c36747a18f461e823c7c7a30f1d1e0e3d187828f731f3c3e647778f9e1dda38fc7cf0e3d04363f5810c8f6f1fac3f447958fd61e523b5c7eb0ed51cde3f587368e3b1fac38e47b38fe21eca369c7f10da51e4e3f887928ee71fc43b947358fe21cd23dac7c70fb11e7e3e3879e8f1b1f1c3c6479d8fbe1e723b3c7df0ecd1e2e3f2878a8e171f8c38546c58fc61b123bec7e30ef91a263f986888f671fbc34445298f6a14a2385c7b30a511c263dc85288e0b1edc29441bf8e1206fa376c70b037d1b4e38281be821b1bb4086400d8da60032367c6cf00191b26364800c8d8b1b1400651e380a211a41cd432d86aa0cb2197c355065d1206284848087ff142c1ff44038a16100a1e7c37f079d0f4e1bf83d2879b0dfc1e6442587021092719c4571c6547161c191c4a367096c8d951ab86ba46aa8c8c25b23210dce1ad8372a2ff08148bf518f8706463a8cac207232945ce1ae9172a3170e248c551278af6449a8f0c1ef2281442635a9108a2470e1c89151318c1244c2888c387222144661c3911880bb0df402e50f1809a43c2887c50d221d43961b090e4a1bb0d7486e50bd89ee42f2157c361055d0ad61b082b4881f1444207427f840e09fa141c20705050a0610382808977143425d439b87060e6a1f0c38707c10f6e1c383da87b30e1c1ec42ff86be0bfa181c35f06050c161af830488630e24218433d86ba0cf219bc35d066d0cd61ae8334847b081411e4239840a08e211fc205047d0a16103828488730e2421c4433871210ca11bc205046d124e28784928923143c248448f8a1e123a17ec35f05f90c061af8300a1730d7485c42cd84120b32143c207050d0ee61c283b887bb0e1c1ee43df870e0f7a21bc389086d122e287848a891b143c246437186b60dc21b7c35b06dd130e28684c2897f143425f44bd8a1a12f2260c50d098146fe1c291bea327)) (q (ReplayFast.packedGroup 6 0x49a43f650a38062093c2ad907180f643fc87d505b83ba047486f4f498d6e18d206ac0d501ae00a24c5d20506d90cb60b2864306592486315830492371ab42658512921b1a3c85182b2901b07bc93742e98c36051c174480983ee18fe19292c882c30acc915868f2171057e1a8826d246905760fb80d902ba4b9c158415d82ba057c20b91472269057631f92f70626057c0fb80d902ba026c97492d725c20d6c1ba92c1253a27a40b08aac8c7f057c0fb92e1228e2d9a0b0c0bb02de49da0afc1f725c2105c06c815d01364ba496b80ab228e058497b8313121a079448d8931125a203440486ad09ca24841a8815f001e00ac025804d047a24942e1905b0ace484c83a8f490a9e18f431f82110e2a1c22490c5af1249246e0fb92e102c2451c48d89210b624b42490c1f725c2105c0b09147259e262a48dc90d02fe105c0ae809b228e4bca486d2f7062607dc9708161082e03640ae92e925ae451c4868375013603640fb835b1236247c4c580bb12d6170c93b8171033a16cc4c184c92001246e04d81f706b6248448d907125e54a761948347253a0a12838c5af1221248604d80d90176170c93b816f2595243697b831303ee4b840b0841701b2057404d92e925ae451c1ad8931125a243405d89250b860dd427085af24ee05bc0ce8921068e41c297bc1f706dd4bd61278f2ca5e315741c952e186424b2635f911682c34b24978841725c207ac0fb80d902ba4ba496b914706de0c4c951809b02c22674979c0c50b86010402591f79e5e37d4129900482c31ab404d80ab06a2057c0158041009601342e18f4920b641d470a81fb0aba0dec12981611445057e0fb837501b20d6c93b815f23ed4b26978841725c207dc06c815d01364ba496b914706b602ec8b085c306ea0c4c93b817102de067497992c909962c3a979c4e120014bc620b92e10b6216d458c52e39e5e094480252c79bca3f0c1298f1ea4ef1514348868b2146077411e9277258d4b860fb914725e24b8c8b08375248e0c8434585c303d62c745b485b308262ccc97086d10fa23fcc3d683c70a262d8426291fea5e3451c0fb86a90d62445c19092ef882e2da2971c1f725c64bb6189836e96b312645ac52eba17e00a41618300a5d30acc973c68f06e94b8e96b80d903ee0dd434782b302ba026c97152e58b8e1242971c0f9018a01348ed52e196d22ccc58e85b325bf173c2f651078136081c88352dd8136031296dce0b02ae3be296bc1f7063e0dba96ac04b04d105760d8808d03ee05741b752c39cea0a64796513f9cce0a6478f5135a26a2d942da8b128df302dc73b415d82ba06c489f86bf0d82036434782b300c61a4434581f72586451c1ad83130a8a45fc2958535011216f496a81dd24ee2ab45b18b67226a1be293bc20704ee49dc19c52d5840e028c96a8284a5a7458c10384c3014605d4142853f0051124e0a88492a15f3cc48579008a58f14d414252a182d6069a08ec11d023207728b2c42f09fd279627084e3099227923f2d2cf0b66262a0aec15d0362036489f868f0566018c36086bf0d221a2c34681f72586451c1ad836f062645fc85d85350fca45948cd92d3258d459627f91648fcb1f940bd81dd0672045c0a99297884e122a3f2d163050a008405187e5252e130a8b2d16501b20acc8bf85370a8a170c03192d722c60f0475192c8a2cb0364159917f0a6e14d42a285c300c613148b292d722c60f0475192a116394b6696c84e109ca244296cc96b09c6247a96bc20701b209dc96a81dd0672045c16890f7008e11ca96ac173011200a2969c16f233704ec0d3415da27e1b048a385c303621afc06c868f05661a4434586a903ee4b0c038835b23364584183831322fe14d48b284c509f605c40d381dd02420b440a0833902ba4b2a968c5b312d54b3e2da92cd8b62259a965c989131a25242d886f9868e3f520aec1eb0a261be40ae52c996322a6c4b48b1d0b62190c1a381eb242145960d69165258f05b4142519b836207dc06c92c32336104c368519b83620f0489f86c10d7e451c28085c31d462c6458089cf163a16c48cd9000a58b138427184db13b93a8e9208ea2a5870ac4156868f0bc6445c18f831322fd4b060fb865b06a2491c5b185b124b14afe007801901894af60b781a6a5770d740b781dca57305bc19d52b78d6216c432084cb0ccd48061458c3c8e6f3c84734828b1f150cbe136833f0c8a05a4900832f0e6e1d0295ac09b0e3d4a0694083908e3f1674141471b8ba20cfc136829d0e361c7c88f8745054606d4903523983e24802886c4ed0b5e1aac0f29239221a4842935c1e10d5602cc93552b181664ac2959c0cd25630784957d239255b430407752ab81c208cc15941bf837e03ba954c427091d4a4e2f29292a54f079491c52a58c82199a39cc73903214a8e95089e909da2c52950c4e509c2273a94fc1510921299e06680cb14cd4a762ce8fd4837709b40dd52118d5a484294dd1bb05654a661c4838709794a5e2138152a52b12645a6529381ca0aca948c16f03554a3e35581e10b6202c48ad528d8dda1dea945c319222e4a26346868f25091ce63808738a3cb16c435691e123ca44363d586832219438e02490e2a50f1ef42945285844e0acc0e98302a507109c87651eb81ca47aa940c58524ff1ef43a7527d809a4712925c35d249549ee02191770051) (ReplayFast.packedGroup 6 0x3c1af8361236208e2606c5350b89302600780c697fb0d741af836105024c2c13f4bf58dc22e4a5f5c25b24990a1e023828717d615442a78c4a97d734dc2ae8c62850f0a1c6634be18a6a16f2387c7bd22b90a1e6378c3d17c200fc14390fb0e1e1ef48ae93110ada32da143c35f06c2090412982370472493400c853506ba0d841438b7d05122e325f0c04719612f762b68584977f17a42e14bb98a5614d42e04bb582260b32390d2350e421f7a5d6c59b22312e7623091ca9727016c03d4b8980760554127907096e349b487d47a3807e1e8c87d49718eaa0e4a3d1c70f0f7a4b2a2c7c3fb0f45024638987550721011e637931106ba0d7c1b080470a561524296852f0ac6157c11c823f0482015c00c801b00c60a1c1668b71072e02446358d87051a327a048c35d06be0b341b082870122310c644828d19e102461ae835f059a075435082010bfa12448b78b890b1e02442208d448b1f0d741b082870ada25c42c28c3b0b1e1eea5c4c5fd1a9e318c6b6803108ee110408590fb1772108a2c7c56d06fa1b1c38587a30b2a163c1fd83dd1ac92dc65d88bad17262ea45bb8b7d170a163c1be856d03f62db62fe8a7da50e16124b8c56d0b0a1f0c38a8bd68123353c6288cdf1aae00c42fe861324ee0842023c04712e2024213ac96904ea29f24b8c6930d4218c44a3494980260e6a4a3c475215909d61858abe8123011c3508c6f2622075424880910a4a0c8c58440918d261a8431c8b08808f31bc98881d506ba1a4c1af86a106c20d6c02383c10922024411b82390a4a015c00c801b0a6a14dc2b38639050e0b3453d8c8b19ae33f46858b89128e34145b685ff04e9251e2338c0d1a1a24de08286cf0903471c3f9427586fa10ec1d487630ebe1e0413a8c0d08ce4b04682427583fe0d741b0802f020a055c006894704ea24da048cc6f008e0f04048843b048225c4240894916e22ea45d8856d0a9a16143dd87bf0efa1ed43678b8525fa2e7423b81070bf6108a367c54d0d9d25261be804712e2090421d869b039e016c934894918562ed4619856d0a9a16143dd86c70f460ea41fd847718424bf42318c09184a08042fe8bdd0e1613042c591189293016c120843b005e055c03d86df0de61e344a48d8502ae455c6b687f325fa04146774949848200bc02d815700f61b7c379851b177e4bf467a8105025525061d484230f0f1e043af47318aa2490c1084481848231bc98884811725186e4c084c9130d12066379311182e055c0178d4f0d420754248843b0d260d7c1ad86311aae15344bf894112b2186c0a3894908364bf42408cdf0f0e1cc497482e89293305c0ab835b1aae25641ae894906c224e42a6802f0876351408385fb17c2183486887db0fae1df437087bd130e01fc2c484250daf05a432286d697c30d0c68b4971808e0f044b84bdd8a9a16143df87b50c1a138426a8b5c97af00c41084bc989322d725dfc05b00f61b6c363856d0a360ea423b8d7697470064060409198de02441e0804708ce073c34d91e3097e1a4c1af86a106c20d6c3188ba3046e08e400c853507be29ec1938d0907d6340a5d1c04712e3119c8f186930d4218c40e7869b097e4c440ea849112e22e4c5d18b9d08ee2d4c2648b4c92e309044b84b6d99fa11dc6824971a62232dc6638cbf19a2016c2b684770a9a43541d44905920a236c24c8908812331bc023809118051496349835f0d420d6c4b8451b8a9a45aa048c3c116fe00d4637843b02ae0244120851b00b601ec36f86f3016e04ba28dd311196d0246988835d06be0d8411b823900ae006400d85350a6e0a1c1668157006a10ec5b68c9119be07fc048810502561bbc37a86c50fb6146c29292ff1aad2db60ab803508760df45b68201020a04ac37786f10d8a1b74057807696db0df42b38035191207fc0488b6d19ca11dc083922c96db02ac34981c7039e118c0d48ceb0f32062448e49718c620c9a47ec15700f51b3e2fe92fe808f4c440ea835d06be1a841b0918f0736003c008801300560144023804d046e08fc12085350a6e159c14386cf07ba104c248916f11fa2ed45f08bd716da055c23b844312e123f635081d509222fac5e4837d11fa02445df828b16ed23f61be916f16fa325c5df8477088602bc47e4bb98f061c4a367c35d06be0b343678bb906fe024c5e48bdd177e2fae648828b18a12f765bb828b16f92f265fa828b17f92efe02d835d06be0b345df8c3b188607fc08286c502ae1b6c03d4bbf80b60d741af82cd03f62efc36386c50752041c082847522de33925dfc6db016a01e25dccc950516315a367cbeb176a2f5c5e48bdd16da2ee45df837d0402041402d809504221b3c389531186be0d84987c57b00da08fa875c03b02aa43aa986c3d907b64c2e29a9309803208fa983c019017d4c160ad807aa60715b41d15111895e4442980c15902554bfe22c8612a5fb0d741af92fb823e182416652f986ba0d8496852f386ba0d8491852e98bfa041497482bd0e4a1f82974c30b25cf04ac8e38612a5a3026c13f50eb825643ac10852cf8ada016c1d452cb8ada4572964c5ff2583042c211529d8c2649de3da8710a4df17f430952698d261a84318524d86be0d840318236a46b17442f65213840e081415746038c0e180a902c6430ccd437e2ce85bca173034c92647ed8d1a1a742fa46658cca))) (q (q (ReplayFast.packedGroup 6 0x34f2640cccb079630c43f78c69264a35cc1f08c9d190202ac286851107b2162c3948d3d007232bc3a6839308923622657c1ff195d1ca6286851107b214b41f091e31afe327434c8691039207442868d890ce20b4c19d8d25035a33cc19586610e51320628785110ade15b46404caf87021c2c2fd8d888fdf0f2c1f087ef05320a2c64e47efa45a0f2e1e58295195d0f2e1e58c070fde34ac01c8cb49a5711a46208c878ac6463a3f7c3cb180e30cc6658d2b19aa1fbc6b98c690bf6013c2208c871a7a11a46a14c878a9a47423f7c3cb180e30cc620869903a21a7c0278561018e0b4c19c860b0fde32bc1478c868fdf1a8c0ed859d05021fbc11582b29a9b49fc1c94d438ac60e6a695c29b195d320e99a874e844715bc02c824d044532066aa91bf190131de2a7854d1a7d30e62ce82849867119492b4c298ade15b460dcc39237e315253ecbfb186a17ec53e49818d22143c34f850d0c6226021e5c0ab039207441e58c29183e06a46194bfb8a1e14442b7856d17f646fc60d4c3387d61a4434f863118ee0f464e784cd16290f2e1e883cb18660fac63fc6910d3e18c463dc50f215931de2868b0e986730cc630c6910d3e18c2619d3271aba143c28683bb1a8611dc5a68b5309922c225e4c50f0a2215bc2b68c7b237e350a3f0d28d0801107628785110ade15b463b91bf1a550f2e1e88ccb0d221a7c318841d1a5e34fc6198c77179215bc0fe84510a9a0dfc2548d31174e0f2c2fb87e0986734fc228854d06fe143c2868511237e34ac2b68bc9095234c41c49131174e33741e585f704021f8638587e09793143c2868981969a2d7424c89808d9b46fc1e1441d8d3e1a4431883d11996107401c854f0a1a147c2b7856d12822f2422d846b262e2cec5a0875309961b325e4c03924ae10ec8e693169283143c2888c83237e356220ec3f10072153c1bd850f0a1a10746b4844f262e1d343ac894117920e248988cf704021c2c58783cb8a1e14441e58b2f1656126498e4bc98a1a11ac6bc84a916752e9e287850d24ed2506287850d0a4217dc61992771af1107601c854f0a1a116c98b87530f6a10742358b3b1682132c30b441d88b6153c287850d022a10e42fb861287a3332c287850d1ac23604049854d07a210ec4a0841d1a6a2e9c6b58389226233b42fe91d0974f358404983d1199636044a090fd083b332c6c0854d0d221a7c9938d6b0c624ccc1bf850f0a1a144463084771a9a46fc1de8c7f174e07f402c824d0b0a1eec3e086c50dc210745e4807a98c3143c2868511169a2cac1e38b08928310ec9998001000600e40168d35174e4c9c1de8d6b1a9a17ec23b894087a30f4401c802d1a6a0f045d343d19b02495c6b585fb199615346b0809318c207ec99d8d3508920f9c287850d0a222be457d8aed072a10741e583d10e994cee02891c498c3495c6b58d7f07da3604348869f0c62110458041fb83f6080463082d319d94cce28785110ade15b463f91bf1a990f463ac837f07a21b143858057073e4cca99cc0ff08314cde1288210a66b1ef42bf53338ace44ec6a644218a1a144489143a38d8e1df421184210a3e0f1c1d153318a1e2cdc24c8b40a65f17ec98990eea64305fc990532d87ca0e324a4c52f12914cae3668752981b14ac60653298abe478a993c46724ad4c96287850d0a220f6c1ec80210a7a10e2991c46909f90f862868511014e169c1f053218cb613fa98fc50d263a0f1c4c0531d8a2225ba98dc50d0a220f6c1ec80110a5a0e6a48bc67f0a25244e28685111222245c1e38912a633143c2869240a62f0fc41ca531582564c4e8e38614a61707240e8850d13021334263891d12f24c0609d81aaa5ff0c0418182c525e308bc2a352e98d321a4433a524581a64912965d14f024d4b060d280c2a4ef045421c526d8f6a1efa92bc50f0a1a490e08a8432a4830e24898523585c60af25decbdb237e2ef2916c50d0a22472e2cd83d8a363195c0bd833a800b15643ea87db0e4a1d540028392a2f7490492b51699c6a3b641f38ed4a25f08141018262a2331af431c463b8d7218ea87ac38d21ab49fc2c150d18a9e361e12585849b0b153497f4c3381260fac6194d778efa1bba6b6c7830e4d35960c390ee9aaf192c25d4d4f89522bea6a2c59d0b8934de2ce85c09a2f166c1ee4d0d8c1a16bc2bf4d0b8b4e0f7a684c4fb02e21402682c4fb0a0205c42614bd784a62f5a677c0930b1a33ba681c56d00b60e9a67ecc51030e1f6c37a90ee99eb0bac11e4cf18c9a19ca677c3ed07a133ae1f9839099cb1a543468672892718b42494cdf806e00c46cc4cd78042031265bc4af2315327e01f92f0992f31bc16f42218f6a1b3a10fc1fd043e08848b44aab8b361712394caab155e13344da4709857e1ca43844c95a39e18524b8c2bd12e21c9a637cc6f187a33446588c9525fa0b4c1678cab06ba1a4c350835b180632fc01e84610bf6041c319917b0c26471c0964c9599a215646584c9188864c02645c02100260302644c013004202fa637cbc325f232141448caa98af17ec226929c98a31134625c5fb21e9310e93682109877115c1c94c3389520f4a612c56d0b053086083812a8123024487d4beba25e0e4a5b8c1a501891d860198393225e01e2143c03f16e1011e0238c6f17d60a1a382c7610e092fae5f593110785305e1af8361046e) (ReplayFast.packedGroup 6 0x34d61a8921e9a570d648894d258d82445a63cc14d18f1347e1a5920899bf00fc66f432d86920cb2385c1210e15347628690bc9a33153c3e64ced809a47e2657c5590725328625783de993b48ac13f4c9b8c5a4a7a648c4f51921326604d8097056132462138c8f82e212fa646c69d0d2e182c7084c7d8d4a1a74287814f092231ee03381dc98f308b41814c7784aa4bd263ac2d1035531ce023824516fd31c628880db03b9208610283850af6086240fc81f1042151a469c1e303da07a44694b53a08e261c823849716a531a62d380a709ee0f7a2eec5dd0a8d310e06592ad23c11fa635a87e8986316c435585ec880703342e78402896f029425b83de9853026c1424c238d1e1a5c3384c1f8d6e18c260dc45908ae34fa4a4c30b130d10ce4a48432981717f415e4bc9899625aa5dec77d08452e5e23b92c8971349fc8ae491382ae244a599c1050bfa475436749418a1e144460d47ef8a1e144465c91bf18e11f76129855121d600245c4441d820e32421dec56d0ade2e5c4a083bd083a307c60081fb0fdd0ef61de869f0d2218c45cb87dd180e25e42348b328fbb0ef434f86910c622e5c3ee8b3308c625e2599c98726164cca3eec3bd0ada15bc4a08b970a2a147c30987db0dea1f745f481070fe6302c0958b7b0fde00d42b1825f224a2ef21dec69f0d2218c45cb87dd0ada15bc2b3933118462f240908157166611bc5bd83bd18f209740318cf4979315bc2b68c2317d21a7c3488631172e4cc44a086990a1a0f2c0fd8c07177a1fbc09d8c01083a11a421093330cea2f242548c7b13c613b45b04c018a2a147c6004c238ada15bc4a08b970a2a147c287850d071244c459981fb180e1fbc9938c0108392cce2b6856f12822e5c28a851f0c261f5439287dd0ace055c5bd8c1f083a0ef463c8ce11666041491a4c1f8a2a147c88a4c0b807604aa5fdc7510f8a16da5cbc56d0ade25042b6856f0882114422c8be9266630cc60347dd8ada15bc6058be90fba11044a047dd8ade15b46058be917a22fec0fd87ef04a2301c1e58bbd0a2a147c2868c11083a10845e48941172e1f543ee877d0e2a43ec001842509524ccc0d29322982300fc6214c0b97f607ec3f78c070ade15b428a851f264e495c4a0841d0876300601f91d097f715bc2b68bd10d3e1a4431c850f0a1a14440ac882917f6041c0828be9226233848df8c7297f715b42b78bd102b21a7c3488639130e143c4bf84950a1a145428f8511128e4c7c5e49123177a250401a92e697d3143c2888c7d237e35225cbc5150a3e184a5bdc50f0a222e5c8df8b7a97a3143c2888d01237e31d25dec50f0a222ef2599c25d22fd1b6e86486da9537091c1298b7a930314f429785c48fdf143c2888c288e53026c141470f84a62e0a307c6e30ec5111622283e31a9d160602c9070879311dc5a641fb8e161ca402581fb19961a640e8850d0a2230d42a685812246307c1bf870f1862464c18f82cf04be0c8c6088c0b06722dd4100860f182a47143f78981079231fa307c241186a00cc54d854d0a1a47448cf843b0c1e13ea387c5ab0e161444394850d2246307c348869f0c621c3a54dc50f0a1a17ec2fe8a7d98464904605458199961c2c39481fb0d221a7c319850d0a22448c60f85810e1d1fbe231914d1846090453e470f986230d434c86910a1a144460886730cbe2ccc5b083c71639160661a854d17f6012c286919304821fbc16d9319184617ec30784fb0b8610ec2f4861324da1602307c54d17f6196c27c860f24fa1f5c3878c148fdf1a6434881c903a2031404d8c11222e0cec8cf470b8e52012c0fd8ccb0d2207240e8869f0a1a30cc0d287ef245a4ca416982d509fa13fc0628c770c6645cc88b843b0cb6006404d919f1a4e34746468d1b0bf6185c1c081ff0b2a1f5438585670ada44ec68c47ef83f61ca40d286990d22143433984fe8e530f2c5e346778f761b1c02e41fb8d321a440fd867703f61ca43f78d891b02198c69347ef8fde19743308d248fdf35fc32f8d1e8e53301c348869f0a1a0b543198cc516ce2d842648b1c83f70f2c60381fb0d321a440e481d10d3e0b4c16a8339222e18cc3948bd1035a45c2394c6910d3e0b5431986990cea1fbc0fd872919aa116c2868b0f07a204ec58047ef83f61a6434881d10d3e347c16982d50cea0ce43198a9b068e2c720fdc56119961a6434887ef06fe30045f4933303f6464c16982410cea360467685c30b8a15342fe85e90b164a1c2c04c018d321a4433a87ef07c61a7c28682d50c661ca45ea8bd117e64c9c3308be509522d82394c5610b8617142ce872924fa105c5d3c13b01851fbe91686990d221a7c2868d611a360b5433a8d690c6619845b384c916c11ca60e8869906761a4434f8c8f1a6a344c16982d51a7e18cc33a8cdd0cc20cac55843cb879648b43f7872907960f841498c008fdf1ca41e583e10fde2e9c1498c8e974f332c1e58729174e31a461983e11936327421f8c98993b0f8464e8ca08b5b16b42bf4c9d8a9600e41f983910ea61ed41f0860d0cbe323264dc2930e5131a66198c6907c20a4c64c4ba78fde332c1f08293191e00e464d83f50a96113c1c887530f6a2e9c6508c818cba18325d3c5f7174e3264634c5fb19a91fbe05586910d4617d40ed81c90a220f0499c47298fde0f2c0558ccb186231a4640854f0e52)) (q (ReplayFast.packedGroup 6 0x19ca850d15f21423e2c1498fd4a1430a3c8508f92a7874fc49e153ffa57e47429fecf8b1faa0a347904a93868a2a4a9fac4cd15f54f16101821300514f0e9e293c2a7a70d1454649b186960cfc4d8536f802a008c06253658b2e4fd42ed93fb01b24dbc34b868f26ca07cc04680ff017602e42e085310cea09940d2822927a600a29fdc2150b814fe6359836ca6cb4fd42ed868f269616ac9b2808d04d20c1c34b868f27f11cae3b5872aa7f34fe42628674a7f317249fc8ae315ce4f148f7c6b123de17b29fcc5c90d3a0d943f4874516c61ee49fbc6b30bd94fd62f893f4a6af1a5c3479356a7eb165c98385c0a6ef044c09f49af86960cfc4d74b37966e12644bc52ff862a4e4c97f52f1862a4e4c0a8909526ee4bc29ced1ab273a45ca1b2d3f106ca0c1c9fa93af233e48e49038b62a7eb48cc4a4834b24710d961b2836d0d660d2c4f653f3870a0e0c1e153f1a78a07a40f18918a7df047c2375233934a0c2c48e473ba54e1cec91953eda55213fa4a4c94915094f2e0ba93caa7ab4f5441449b3a7da0d0c1a789b2a7db27c41a08ab0a7d7321c1e1442d885a14029f4c4e10a254f9e2798670a18300b486053e5827606ba9f1c0cd019629929f0c26905e20992824d049005103ae0758512a7bf0eb464d53dd823e10da9d6c2c1275a0ce2476c8f511b60c2c47645e18d3a17842ee53db893229c29ecc11508d54f5e162860aa7ab227c1858872a7a7412416f53d1858a0b62824c6a50d46045c82453cf822a04fa9e6c57307714f2e26184c1085e14029e4c0d700dd4d669ac8ae6a78f10ec28053c583e207940f5890e98f331e4975526d838649b29e0c52b2781007600e8019001e08b485f806ea5cb4a2c97253c392aa077c4de4eb99d7215cc1e1533d83ca4cf29e0c52d0bcd4efe27684d916194ece35286970d461a3c9d953bd8b3e0f729ddc6a50d464ee604c809703b94de604c93788b43168414153b789c628629dac0a303b94ece8be823ea763066406253af858245cc9d6c1cb06014eae1c4838308d54ea63d7846ea65f0e2499753a78092031485bc021027d057e0af90b724094e9600c80e124554e8e2ed938ea44b0b24912538989ea4e229d0c20906094e7e102820304c141c68388338a73b05dc141539b83820dd29ccc3ad09154e5e2cb85bea72b05bc1608338a727081410482fea7231a5c34793908e731a94351819b026e03540ee432d865a0d240b28738a72319cc9c7c5970b8117861d6936c8bbb17842ee538d85920ce29c5c6a50d46438409f5389885a323a9c3c3bf04d14e160b79172a6fb0c54113937ca7071a5c34e84290c154e06113831d21294dfe024813ea6fb0b1417f528b87120e1424547af84120e24304854686330c6494582270f5d4dee18f8370a6f306740625377858a0c029bac3170c654dce1dc806b06094dc61dc83c2a6df081c102921ea6db10a4245536b8a8e10a4876536981ce07729aac49126aa122a9b3c09f0505497e6a1925f1a91065609d84728247048c0ca536586464a1a9b1c4f723fd4d8616090f2a3f70544182511da23a47ea38bc71724551c0e3818512a6bf089c1314a3d893228f2307c05b259e183c03c535da28e170a9add1df0b854d661858a86a6af13e433a5355829610da9a9c227062a098a9a8c2c122e54d3e160917303960c12364c0790dba1b228fdc1e5068a47ea9a6c4c1097605d48b741978d6a065a9a5c31f24ad4c1e296852b260d2cd624c8b34a69300fc1ca50db80b6436c6125347a1c2054a9a2c33103b94d0e1cb8564a093046c0ee4e89a0923a2474083e51d054d061f287cea21705ec0b98436a1831b8403c509582a20c0a75dc03f21f51f6601880371b4903ae86080ea86d3425475d83e7210d06ce0f1834f0fb1065e8858368832b06540d98196a67f1a5c3478672a67b1394953911d032d4ce68df912905592d565b1898909322d527b0c06904793d5604e80c09ca73d5472983e71ec14cd657f85b116054cce2d88ac0a65f10ac014532d93122d1424d8b62a64f2564571849b15a54c8e0bd833ca63f01b411d529f80d24a7a98ec04d018949de2d885b314491c5e06e9276844715bc11187170b054c5e1df8490a617018c0308304a60f104c2f352f5801e4c1a961d1c104794a7e178823ca51b016c3b052878d1e1a743195281a5023b124b8c5fd020a25c2940c1571b9149de04d82ac98e331c4936c1d301fd436e86d8078a4af07dc88b524f8bca1062926c11d087148d6347869d0c6131c6296852b0d4a474407f8c7101b2179a912c16f0671487e06c82aca41348247a783ed1c8d48261f983e51c95475604d80c0a3a307040e680fea39b0cec95c817701891b6e019805904461b6c03c51c581f2463e02080c0a2e307cc0d3515d944216d45285131807a118488ac5fd2289444e39282bea1fb29441a68a12a1d717f408282bea1ab43541c850e7942e0d444c850d1859e0ce285ec1f301fd41c60518282a08f0dd40e083389b1311349974d818a9e4a02640c553190130462a78c1099d700e46754cfd8aa633f2390c5d10e411e8e2a787a29aff4b0c80246ff8d661bfa3f3c3470fcd35ae92690e69ad311546574d658aaa4cb2621c1ef1885358601d90fa9abb153c8ec463b86ba18ea6aac56f21a1353e01a8d64921b03844864d4981a6493a6a1c1692449) (q (ReplayFast.packedGroup 6 0x400c2308edc97c314ac5f0515f9f86457c78f54339fbe3fdc2258edca853168c1ec53bb8b3216fa9d7cdf107d237b29c5c6970d1617d29c4c68b0d2a18c2391d245217204be3bc8722825304bc00181289a130714872498f8686263a0c6cd0922e214020c4c189031a3b4a49fc30f061224fa4fec991142e0d244fe53818d621ab4574537d9fc239d41f38ff0987700bc61d4ceb8aaa33aa628c55318a133f601a8cfc865f07c41974efb8be23bea983c1a5260d4db635d937aa6c7189c9be53578c464e02312c62526d948862e992209ad300cc6b4531f8c9e4e22912c65124494a1e3259362a12b18b484a518d8af64c7a82dc38520b51f8628587e08e1308043844eb9a7e63ae2121cf7904863cb28afc2471edd44fe187897886cb0d9499f50b39f8a3eec1f98e669c1344fc7e2473994464eec55f46dba2f642b21b2c4170db64a1ca19915f06ca42d42cb85ab1df6170439c83650db64ddc8af869d161e29ec9d783bf216646648c6919f061e4d5c9934b0f9e3e3ee414a8e668e731b6c16c820905c21a5c347867506ca020c9bb915f0d461a746b5942905ee4ebc2f2873926ae11949c5848f237e467c7e58fc91fa6382479043d187a22c3aa19c0f906c94eee1878968a16b01148b64b37966e2d0236dc4170db542ce7e98fc91e42502c3d18fca9b9f42cc6e790b5051639da858d3bb08aa115c77146db8db64cfa722cee1200a3ed459990089c8339047224e5f8b3e0f62720c29b05220a5c7204e45a16239141468e5ea1630a6485846dba28e1b6aa18c34513d12cd659a8b3e8db750bc183915f0d3a307c19385ab0db53a567a38e9505163e7a608c24718211b6e1b284c50d3a307c1df8c9b0db550be34786970ce94e2e262869d08ca123c36dc6db16a91ce629880d906ca1a9435180fd2716438439c542da31613dc9e7538b80864e2a25fc1cb097d1e763ce8750a857135c2718b388123157401f8090a39f156401e8461239e185aa12ce75048e3952a05d40b1fa5506ea0d8ee308b63b52a0dc45f08ba3f92a05cf21048e3dc21b2c41706c94f061678304a40f036407f45758aea08e256cc49915b12ade4a68499156d2cd659a897712fb12544be4b3589362cd28f9ca79061a255236dc5c90db64d5c9e1912723d347bc571518788c6321a51eca3d125d449e8f993f8a2030b048d54a3b893228ea51cc497147141266f28fc3049a3dba7c3c55100b644026c7cda30496363a6e9cdd11c5e092c6e94dd184aa09247c34dcfa1660a3485a436586ca4cfa549c5730816179a4d7c9af1525370e508834b133131c68f992068db74c9c5a987e916810d969c7855f07861a7460f8413278205742b085490d1e16ac6e8915f01d21a5c9368c7103e6412433a86db05c20d9418146db8d2e1a3c9c786750d3a307c9e082a10ac2157c2a485ab0db60b44a058365a37e123c23283648db70b7c893918728361b6c6df91e91b9e304236dc6db1b863c52824d0bb20910d962e4869d265a4c9c1b291f3a3e64fdaa0ac2891b21503672882451cb54dde0fb83729b7b0a3c6de4efb8abe4e3a77acd8f048e368a71fce51049a38fa764cec9064d286e50d849912493bce7798efb08923bd28c3d4251bd1374620b8dd0a0930c9c53d8de51ede502478f4f81820e112c8d14f418066445278cc2e126ee0b6278bc2e11d930bac16f4e0984a21e8a6e8c6970d1e41243394dcfa30e50546f94dc98ab6154484e4dc3a272509401894091efa3b1c764940c9b773c5c6e78dc91b76092c6e14dcf9b9e09441218dd09b9f373c7044f179e2e0954124824f1e313c5e7c08f17049a3d027c0c253048a3e02a14c5750475509e80484611dc14126824938ea84b3c8ca048f729b9f091c6e754238ade50861238730a83f00cc8a2541b9be63cb4a048f78a27344e42ad855d1fc91b6e12686da9b7336e4230844b209936e6821844d207936ce2fd85fd1bf936c6a0d8db11b6611246dc541ba83611842258e28a83738842268e1aa8130914a045049a0924cfaa06c3930eae1b8c0ab80770012468a9ddcfe508b23b52983c04908ca4f3a824c5310a92457c07486a50d2e1a8c34791930abe4c1c15080d901f64eec05d80b90cea50340d2819d05520b7c0ee904900ae01aca0d941da30e37cca0a8dbea30f50748c38f14a83b094c1228f78a837506c6f98dbf1bd21e8c6f5541ba2023c5479686db1e454eee2af8531257e4eec75c54179be609446df528d9e4a4a3479153bb8abe0f0c66b92bf22be464c2af930701f603648a385310d4a1a8c34e8c1f282e506c242842703ba4eec062817d00920b8416f82c1064d506e06c86a50d4643b423791db220e487aa0bc69d22be464c9838c1f19ae03ec06c852f0d4a1a5c351868f282e121421b81dd096619d2a0cc1571db9505e8a390ed064e4e9c17044459db23b7476a84451db5335e0098cd6a82b094c1238dcca82717ec30a54119bea36fc1468dd4a81f3e447e982891e59503634b868f0cea14cc298852f0d4a1a8c92e80bb017206940ce82df03ba045c85f82cca8170b641828326a8130164880540785521682a02c557220300c488090faa09308248245403807a11848a2540180b601647ba53dd8c124f72549ca9313794ff684f93fca7e308542b253659e5a3e441469004a13f427c7c982891e5d457e34793650d2e) (ReplayFast.packedGroup 6 0x4c1225acd0b23d60f6a1c0d4750ebd049e25a9428815b02b41f683f5024e407c77391e30ac60a6479a4127824e02b41c08eed0a96149c774800b1de1149e05683f51dd6118c64382991d810436086870687030f04093839d07da0fd40288381205e37fc8168553001640942338115190e0e6c29790148703478c23485490a5e158c65b83811e760a5480843818782049ca4e800b1e7a38141299469295d002e23b856d06fa11042fd8763001600241d4875f0d8e1d6c3da87bb0a5216b43064127815a0fd41dd8ee52032478c2b182991e6502b605681270776406a093c3f51b8202b4093843b006a152c1e083bb1bf63cdc80e4127824e118ca7340ad9b8210ec1c084630a4e02b47d781070ec717ec2b6855308ee108c3bf877d0f7a1f5468640ada04e02b41e08e008a4f37041c08463087640ac05683c11c090e061fa902f07ea3ce41fa81210b5602ac0ab8679201e06bc0c3865f123d049e1dd9016815b055c0838381006a016c23b90210a4e147c1d487630dee1b8c0068127015a01da810c157020e00d402d84770846408c3c24f39878237fa79bc15725cd37061f683f5190e40840098021073614b46e082991e72328479a4dc1990e37041dd8f370886538a810d4e52042370464383bb1e6f3cdc14c8f3a9e6f00d40ab82991e663cdc02d8477259e041c3b190238dee1b8c09380b300ed4086a7490231b82321c1f6916f29c211d481054e9a04637041fa94eb204a45bc23a94e8a9d753a423b94e78776406280ac54b22de11d480a94e129ce3ce280ac54b202a3cd2a72d0231b82321c1f683f50886538c8b7847529d25384810cf350aae0eec8109015a9ca4052a74cc871e72155c1dd902d29cf4064a72c25328d24b3aa71cc87293b0a6479b4bf597ea1c4a811cdc1190e0fb41fa853d0a5e0e6c008949d08b2110c1dd902307be538c81684af204d538e29e83dd07be0feca7184af205d538e2a58f37202e094ca348d02a93b14bc1cd80110a7a17dc6e083ed07ea538c1dd902d2042406c65083dd07be016c81383fb094e041c23b949d0849538e6e0852f0736004429e85f7190e0fb41fa82991e723cd41ef83bb094e3ccca718ca11e6d538e08384250f0e52ba6e0cc8707820a646e054e1895e10da907c1ed069602c490754df8616449a0c9c1650692064a928c50f24a1537630182cca9b716cc4b454d98b6626229acc473194211ba973c5fb020e4b9a244c489077106d60f981aa81e74d644c440ed81da06d407946ed86ae050c37654d788a6114477154d583960ce2939c4c9078e12b6289927309591cce1f28732a9a725e4a68c6bf06420dc2a67c6c106e14e36328938ca99b07dc970429f816e16d414f54cb80b253262a78760a98f036490f82b103ba178c7b053b5a2363522779c27f013e4ed231cc31b0c4618e26dccdb91de5221e44488870051206640c8817005153162cd83dea68f4d1c0ee54c38a8214cc2e24a9d869a0cfc54e54c1a7ba0b62a5fc555213b153c2ac909c9d6f10fc22a8eb695cf26241878ae6a97b16cc2da8b4696d316cc2da8b68a97714fc29885bca87b081ca1e54b9a1da42eaa5bcc9b231a425218ec6bd063a18e2a5ac2c305f952ce34b8338a19338442fa48d983d207b446c4189831238d40c58e68857b271c58184e515f908962b782e5049616143dd90c90e4a089400482bca963144407c8418a95f11dc96754ad81364712a55c6c10be952a606581bea94f070c88b549f8c42122a0bcc179293d51f6020947ca94b43cc9ee90ec9a4b0714692417b82f6195c19c54a388b230b2a50c0510735527e0ba802887af109c3129297091a1a5431481cb0b8e151c1eb84c2a43b192c261465382f64872327c64f0ca6151aa4ec7870749479e2ac91e6a93702941ef50b7802242daa4cc4511a65525e9818b94a8ef4c0ca3b9486a8f351e4a3f549597ae316aa49c7150f21524622c8b72a8e700e4a3987650721523e309878b0fad02562858507012a16541ea5471879a51c4a3d548d8e2a2f5aa45c6bd289d522600d813e9ae335c49838c2ea90f1424282849c9a230a5c68854738a16141ca3954858ea61e3424f548388ca462aa40c465196d51ee283850528f5479e224839323ce51fe28385090bf6107aa3ec09d005151ee32e84eea8f31df43c454778f1a1d7a1e6c50b0a0e16341e6449f82ae127a981c50b0a124c0aa3ac78d093d51ce04983cea8e31d643cd546f80b60e92a36c6bb06e151ae2c683d2a8d31b1c3dd85b318490a9606982a4832f07c40cb546786be188c3534d0b814e342aa32c01500460302787cf0f047d518e3148490a8b3176c8729459055d5186368945b07b9517e8008fef07da39ca300c6050c021a9aa2ecd170da2516e06e82b0a8b303741424d6d83c20d440588192981717f40858c0b1ada108aa2bc34d0db151560988137237546d606991b4a8a7187c30e8546a8a31afc1909180931707b44c5544f8c4218c2a26c1ed00ea262e4c580f0a8971a5460f54498d6e19c2a23c1a90156325a03fc621092101f603f800100f951162ac85710bfa4c4a8afd003089e3f92121d15f048609441258f14a88715dc35354419f823f1432e8fc6a87f484c01491bb00c60acaa1ec205056950ee0f68c70a87307b436c543784da1c8a152c5d3217204bc152520fa41e03caa1ad41b1fbe))))) (q (q (q (ReplayFast.packedGroup 6 0x226c18cc1ef082e1ff20ddc3470375064e44488970326131406488590ba248240f58814832717a444b80bf106a196c9228893099652ec8004165819221642e887fd03de47ba0b0c3870712190ca7340bf8cb602fca5d841102c902fe05f816502c2105444d4165912e0794356888909da032442c83870712222c28987a50f4e1dcc37e87b71a9242e4449865310ee064c1f694ec817f225c0f286ad111213b40bf865b004a0e0c00b838707121ff405f8ea30a2613fc3d386530dfa059443b41619112032442c926b08261ff2064c0c902ba058441a94e31116032444b81e51112138c20b889b0b9e16cc8f741618192105c064815d29c6222c298853f1136058444485c10b660e1c943889311120f1c7f94161a9c603240ae888b1136009c00f8531004a14fc00b8387071222842df85b11faa3fcc1a388770ca653a4449414787060e1c75188888193051c0b0835506320324924863f06ee20aa31fc6c126f50dde1c18385048246241e140c9905e0324424831f10821afc1b840c98c7e1314a2881e705c6007c29c916123920ddc18f868f047a0acc06488cb0a261eac373885101e3079c03a80f0905f201ca28882886330d540a3882f063221268c493f2905f20bca2888728fff173c8f7454585e608f21aac14706aa15123f1c49911665274457454582fe009400b80bd0c7e538c05885450fc623322a2c0b102fe009400b80bd0a8a22d43f1c3511cd1151605885310a7e0e0c1c38e6f1cd64acc45685c507ca39da1aac17f028e058431f8025002e02f4058936d23120d54412884900ea364a1aac63f02fe0d540128017017a1314a36936d23721aec0f0801f0a72462418983750a8a08f40e287e3056650742e491ef10951db671f82532819151605891f11b2e209c03a884a86ab533c9b686bb06ea176c1b081c503920d5487286a705e6151231fd4d110090aae0e0911682c3058440187f709364eac3ff4161828e0584155437791961ac446741f583ea0dca0b0d1df0c7e07d400f853902c208f41bb876c82c307d41b7802502c207340fa853f239231d434790a5050a0aba31fc1f523be18fc3b6c531004a14fc1c18017070e03042e28ea311550aae0a38025002e02fc15547698d160dd239dcd97282a36321aac0250a7e1a5c326828505610aae3b483550a6214fc41c886f0b821aec00f85390eda0aac39d94cf248e33d468442ab804e007c012853f0a725164142817d047a47b40e281db03a6445c17982aa8edb009429f864d050a1db4923486f870e0e246ab48398a6214fc2e2476987060e1c7518355107246e43b180b11cd10d561c1838706aa1da4298853f26da17123b6c1c523d91da675188a908031b048e9435586aa17a4298853f0b82100239dc6bb273645ca200c383070e3a8c9b688ac86ab17a4a7185310a7e0e0c1c3865b0b7e3a8c4518839019a173c9474147828e176ca754147912e051c44f41658166064a0a3d4eb29c6222c39d84c50ffa07bc3b488a10d5a144c3d2840111260334285876d10de53bc1c483870ca621dc1aa81470da612540b2888d09ea20d23b6c6230d7a4dd23b4c4011126143439d94eb06c21ae432584f30d4e223444f8621092a2242200c73b098a1ff40f794e31116222406683c71d1e16ac20080b507ed10063b4876d0ee61eac48b84009d1f538c4458889078e1cec26287fd03de53ac1c38eaf2532144c3d586e7016a3ac4a798e8ea5331aa48e94eaf804a005c060473b8ffa2224a758025002e0304a71888b070e1cec44984c9078e02d4757473b870e0e243299245253212ec43b8835039a192c8f688a104d61ceaa7ac2c105b153ce14d880ca9e3123444854efa93a2242a76c349240953aea718418a9d30f1c44354e38bca538aa73c8770c8253963298892a9c70e141c380e5081d52e60e581c303555276310928aa48b05c494c5227901a489c92254758c9a19d2a34c49928d222ec31088b6a8d3126494588b68cf7039433d53eda14a472218dc31b0c460c040e18376a79b14ac29b90c8a6d705ac09881aaa6d307d40d552098b5e47ba729d2091ca513ae27589cca68b19bc33686a6a60b4fb428051fb880a345a7a7c601086d275626484e309b6275274dc4e503ca4842725ce9b1c9600e47a74e9b806e00fc74d516589c2136c51b45978b2e1664353504389ba289281ed3b926d13b967728374a05f45642a3859d056140ae17b9344a04b1a2c30550238cda11ca810c66f08e5407e3118f48a03b165c2ce9202a0374a4c9de901a95b3255c56c8ae0a0371b441574b5189362d42781c457050d18e635f86389dfb406c77e84551e05406e22b845920b9406694986d0a02b10ac2374a3d947a292a808c6bb19e1403e81e844120853cf6141827f1e73169419c4f378aee18841dc4f35895e13fa799c50109fe3bc6257846e9dd745942804ee9a79613fa700c59d1c012e762ac8b9c9dcf0e141d9936a9dcb07141594ec18a9e15bc86a418199320312081c181020604b24a8d4d312a1380661c8281013e0aca143c55d050d17662ec93cc9bff1adca2586729b8303641594d8783ca13342894d0d8b66138c8f74cb78b3a30a23bfc6b923a508962fe82248e331c6409447638fc63cbc14a8e768eb718b48fd4707895e4f722d6c56f1b0d149e02c85268a5352e48df40ad87e602b47d645278492) (ReplayFast.packedGroup 6 0x13e423d4141801a005c41c810881a31ac42e780d0802f005c006410987060e141c481090282057c1f681611d3904261c28389021210941f38eb508ee3aaa0b0c4771d31057e1c18385070e0e240c8414187e60f9406d410987060e141c4907f08ee41e206dc385070e0e2475384771d59003606d949d001a22aa068c6890f5a361a067d49d1155003601380db021205fc1c2928b0d3a0e1c1c4848d03a6103c0e5869509861cf41ab8141293a13141bc838309fa10ec41481df1196232445983c71c9600343cb87930eee1e9485c851310d21ad4064400d82ce08043e384ab0d06042c96487e10f0a033c068800c8213527441482b7070a4a2c34e8387071212340e9840f03961a54261949d098a232c42088c9116620543d287931a860ce444240db917e036c45b85430a6214fc29c818281b7230c1aa883b004e13141c28387021202fc0af88c509e622fc45e88a507fe1ad4457818f1002036c1b2840e82bf0adc1a78383071211bc16c8121060e078c93881b282130d5441d83630d7e0424462816102be0704190911682c31ab445f415f86aa20ec1b18109118a032442f8027056e1314012853f05060d4419a8e4102be21ea084c4c509e622fc45e83ff0ee9009e0b08109095a20ec1aa8318802f009c00f8025002e229c24c8818895b0cb40848479095a126440e810906aa11e2256c355117111ee45c8499103911e641e8499100d10961c283870712424c23b908a87fb12b43bd83e70da5063e27988bd02ce13140598795031d0f4e22a8fdc879f3adc74e84411d4904260b0810906320e7e19688b9071f51a440e432d892a125c41243198a8614c429f8539116e22fc0c1c49b103d04260b084c5070e0e2423d8109117e22f40f2865309e621ec46287950659042623d872f02121dec086c0250a7e0e2408684771c9a0d2c14480c90506398a086c0250a7e0e14724828906960c6473041098212043414a8182832341ec23b907683070e141c383891eae11dc7af410d821a11dc21d8383070a060c14a8f4c8307024c1c2803907ce0e3c3a6875907a614848a282951eb9043621d83850712043414a8f58821b061c0c181e508fe0d441c18389021a0a547a8410d812614241bc838900720f9c1c7874d0ea61d643da83d3079e145c2908523073e0ff430686c51aea0432084c1e5087613141c28389095a024c369803907ce0e3c3a687530eb21df43da83d328d6145c29085910b260424908860d20d904260f285090876131423b8479084a3454083810903221bec3d990650d5a1832369c383070a0e24369472f87060e141c38389118e194c2798881114e23341a484ad0ef60f9c369d05508ee414a23dc1610a0e059c23d872f117e22c40a2d4e310ca0d64412814503be104c40180cb0da6229c37280b301dd1cbe23d8161098a1cbc413c34b23f9204640d94e310211e5609091a08ef70e141c48e8d08ee3a42397c4c501921dd424c8027003e009400b88111036104c3fb841110321cbc41347758192217c45784131002104445288c10e5f02cc621447b82ce129c0bf8161098a13fc1ff88bf114e1c0c0648865104a077c23d4703878e0d2c256c385070e0e2482f847720cd0ffe0b381e50e06150c013801f0a62009429f8539002e207c40c83c708f6204406486b50a2612b43d286830ee61e4c1ff8477095511ee1e383591a92174c06987750fc21e5423d84aa8e0707940b3850707060e2424c88c3114a11bc0908703019202fc42f83211a92034c80f877b0dda21c2381c1e502ce1ad41a5870282c313141c283870712124c945848d293a186434686950d3a05040e581c303a6130c207831d0e7a0b9c39788c9116620ac42088ab11960f1c0b0482ba93a0e141c4848d070e4a2c0e5869509862324414861902821cf4173872f0f5a232c40ac49b03d651a427c891b11a11cf61c28389293a124c439431d860e0c720b0c7ad0e7a05820f1c387071246bc0f1887b0ca622f20f1c1e302ce06423fec1d10d4d1b5e2ae8eba8c87188c17f463fa6560e321bbc16f06690c7688b93d486330324141419386ca480a0b2c2c105fe0bf434a94d4828f188c18e40bf828e009c00f8025002e104c4438165112602fc4508193039621bc279888d112e0e141c4849529e105964458897017e22840648859004a14fc26483c71a92497c3ba877310ee1e543d28161106a0a0c92e41618f8e19f46c34147912e02fc450816510de224c0a380ab0192058444d88590ffa009c00f8025002e310c264888682cb051c055816111361ff40648859098a310c44b4147912e058444d87fd019221640a384c518861ff405f88a107120c644498d1d02c90c663fe8319094e032442c816111361ff426291e10f4a447c8a4826b017e228444484fd0dae497443b4319817e228427c8165911202cc41a414782c2226c05f88a107060e244378147112616ac0b284c708d622320b0c027003e009400b888702c20dda0c9c387071248720b0c8970ffa07bc0648859070e0e2405a923b244e1b94136877310ee3524a7240bf817e16d444440bf9112064c44d80bf106a032442c8161248a224c18c87a50ee635241bbc4111115058632d8161094e13ec05f883506ab04ec8d04319912e138435683190a25058644b888909c205841c383891126194c43b8355068e48421aac8970326)) (q (ReplayFast.packedGroup 6 0xbc47e45738ae6510a006c00d205d1fee00693cc8ff3003494d47f7801a51f2327c00d0c9d0f5e00683d68feb00348644179801a05e23f1c00d287d1f8600691208fbf003493147c7801a514a3cbc00d28a91e5600692228f27003497f477b801a4bc23bbc00d27891dd600692648bc300342f0401d801a00723b6c00d18f1177600685dc8ed3003464640d5801a035239ec00d25d51cbe00691068e0700348ac46fb801a49ea372c00d23851b4e0068e108d13003487b467f801a43a233ec00d2279086600682188cd7003485f45c7801a171a043c00d010d00a600680288a8f00342a344b58da212d472f945a8cd3181425884388c87082410283170c85199e08285fd0e1103261938a7b0191194e01c8e4e8c8b188488c461d839e1ff229cc52f0a710c6622883188c1b0f9ca3945ff8c964f9a244c577091117966398c3c8b6f07c446c4593829252d22c8c61d183d150e35a93808a7f00341508169237514e629b93a8895b1194a16442589d250aa1ffc2531f0d09c68f59338843b15542db40bd88ae1c6200ac169040e02f492a8015017a519413840158412081c29f91ab10fe05a410482070a7e46ac00a88830a8621d42e88879017a07c4011c5b318e1005610482070a7e46ac43c80bd002a008c2a0841524ce21fc1ee8875250e21f426491fc817b02f42f482030a66150410385c127f902f605e80150412081c29f91ab23be105c1ff40bd8b220cfc10e8425017a211a10ec4250b2205a42c984ad043a21b2256c209040a1d6c2c984250959087610e85388b7b07b437286e7223e1d143ef867f06d9164e19f85918412081c29f91ab0ff6080c43c9465016a148e72e82891c85145e05a85b322b5109629f91df0029063e358818e84e7188460f40bd8a4644ba00ac2730412081c29f91ab02d209b4418820300460054212834b05120a3c43a9147017a390a212d36f04e109ce10482070a7e46ac28b8273084a21d2139c209040e14fc8d58023002a150c05e82731cb9145e1038517068a3e2a2a1d1470a7d145e2a1833f0a2d150e1038f8a8a2f20cc28b883e884b0824103853f235610947c5453f8406081ca6193fc8a73082410282071ed60cac7b64531a55a144a139c83101621fea0b4c169040a081c90f82728a2f0824101832105b109ce0b482730a2e1062291c3231139145e1028207220912b644a88130932223a255c0cd1315124e2e7912688f713948fe4479887211b221ec1f123dd109619f834b10610ffe44c833f11050aee3b68ef51b190ae6187944c84e703942f2943c841b173c9fb4169841a080c103827102d24ff2138c203040e1cda0b4c5330a8205a42e0420d841a215c19f834d10aa0ffc4354169841a215c10480230a8209c4416885b298651949ce841510aa218c42e83dd0d6a07c4943886102d21914939427182fe4dba10fc4e323f90836433820d1086087c429843d0412008c10280150d7e0c9440487f9230220b405e80b11cb239fc1728e7c841b203c10f8853087a109442a87f5061a08341908866841b08241018205040e3cfc8058f99041a3dfa10fc3130412081417f82fd041f1a34a53420d84e609c415d82b9041e083410f443d884a21541a3834510d6477c41644258412081c19a81c10ed20cda1ffc209040e46aa1fec66b0cfa19a2155c6950d1a0aac19c439fa032487a1c7c5fd000a184a1c4c339066a16943944387863e45821c2c09d24310e0e28e8bfa86f315bc2a882470b090d562ae9136863b00f418e432da9ae3b7218ed2cb07250c6e6d98e050bfe38a218cc455088241f20f1c451089e10f48404189831246da0efc4e50ccd06ce26184bd0c9614020c8ce6f1fb60fcc7f9418f83de48f20c1c6bd0c6105862e893b527ed057e3118302828b40ec7424141a0021ccc7f7410d8d2a19d2084d0d917b903ae1b28dc081b713e423840cf8faa504a064cf891e3e0a2c73340278d824602012c2c105b5007e5de87d4801b0e0c1c4800d003e0094235838e804b007c012949d0191007e00f8025804a009c45f40cb9c663c1c21e8f04804f00349d5839e804b00349d58026801b003401291c527e5005e8078455087e4132006c0cb002e00344618499105102fe1a791fc801b02fc0068383071211bc16a863681974a2c34a838707120e1424681cb0986527400b80cb11921a740e9840f0fc6124c34681c3063a02fc00683832336210406783c708de0b541699117206a0ce48cb40cba93a20a205fc017017e0e3c064c49b105102fe00b949d004f150c298853f0a720e7c0c188b6802f005c0068383071211bc16a86371195005e00b88bf003f52744654017865a22e2006c00d073e007c465801f001a005c01382b7019213e427988c7107a059c284814505b222c41908703017d03261c1800d002e04241c294bb078618dc20b83232311007e0068495002e0424298853f003e16f4064815f08f1032600b800d021214c429f801f0b7a0ff424c8475098a0e7c27980c90fee02cc08640c98826206c1ff8822803f003424c8495002e009c15b84c507060e141e18411082e01c40a081e5003e22ec4598805019a02cc07580db0d5a0f1c46884f31191007e1c28383078601c400f85390fee032c06480bf0636462411f832504c5032e05981e50d6a03ac06680cb102105060068499100e003424a814102bf) (ReplayFast.packedGroup 6 0x218e43e94028f0b313c2a78f8118ba4c646368b9d188907460e88b828c6707245bc8b91007e2242122c1c916f210ec0eb8b91007e11bc20d888f0bfa22420ebc1c916f2156c21d83c9198a11a42318b75174200ec2fd810703ae108c23b8b7b19960ef443b873083af10ec1e48cc50a1a1e143be86f70faa43bc990941283a333540e88633048a31840e483c9198a143c5a9882508d2075c407d41f189d075e319850f18c220941e48cc508d20b444318879101e143c5a983270a1e144434f81d7060a46fc1718ca5197221d466048798a1e2d4c1208287196918ce431824518c207242878b5310f200c42ad863304824a7487d4633839209144318c610a1e2d4c43c8633147921e65fc802f02ae220437a87db1b0a332a43ac477181521a60ab8b9c90c7318443183c9198a30cc287882508c621a40ab8c0690d3301c5ce8cb490c74c64652424598c207241e48cc50a1e143428c85f710fa17f42fd886910ea2d4c4128157048a21e421c84630202468c431487990d221d40ab803117d2332c129851a90eb143c2868a7c90d30f246628c3305a233a2424c3c9198a306c4248d3f186a10fc6198d789093306c1e48cc508aa110460a8c331a611606018873083a307445c581c9189221e4018858119f6212436f86f309b2341c0838443025513661e48cc50d22143c34f846309b12126018888b17a22e4c319c253199516062ae8f811a0e4c646878b9d19b107460e88c0e848b00c41228580860322345eb41d18d22143c34f84d9079233146198d070392312428684691a1e33ec2fd88490cb604ec27f41c983a232a434f81d10d2218d45c1863303ae143c0e4850d02b625fc4978249222e1fbc53d847710ea0c02319c1fb0d3e0744348863310d2224c1e48cc5170605544ac889b1a4e0d2c1a6891d09f2263244dc1d103f62e0c0aa802f199609042a6916b24c21fba44cd0cf0fad21a60e88868912f143c412489597662e842248b9091270744348850f0d3e1362442c6e30ff907460e881fb048233546658b8310c21a44287869f0c622d4c36587fc8d334e342a341d183f60b540e481d10a1a14448a686992396464c5e381a7110a344c5c88d2f030e244a442c699232645345e385110a1a472c16a888503f6332c2a78c1b18fe0f9c68d8b9b030e055c38c46998d221a7c31886990d2219cc1e48cc50a1a13ec27f914d05aa143c2868893248211ba449d14d03ae1a44287869f0a220f0c8df830523920c9a448cb91228a2eca447c50f0a1a2e1c9208ba0911b43fc445c03100b2091403d4889a2ae2502443c02105092216442803d00662dd2442cc15005e2e42440cc5d18422fe23c3c47711021e1c964480f8d22203a441c3bd0afd220623b805c90fb17ec2fe887d18b921fe287850d19e649046b9487da632311243dcd2724de336a36bc6d70aba48a49a4487982ae05645c5487784362a6c1268b7890db00eca1044d98c6a20921e4c3c9098a07240e892e9260213621e4c86d079121d69208cc090e704ec9b448719572132c56044d1944a132c50e43c9879214342638b0d162e134457e486fa25a258424d8af890db131497444c790da13742638b1090db2c0c2658afa90d72f244b148698d22072488b44d9879214344338b17161a13644e6486790be274426589ca90bf13342728b108e1f07c463844a98952137c9fa44a99396131c4e343eb8a7a14bc2e043c990be32f41f18cb507920eec65c43c987920f045c143c990d2217c65e8ccb07d61a4434f851110d6301c0fd884710ce18c420c80e90e1e143c2868c5d09520f22387c05b00e21c3c018807980f21b8c3e18bdc90d71a4434f850d02ae18c430d486990be32f41f48cce90bf1434288922d10be0f622a0c55f0b810fae1f585110a1a15041ec8cbc90c3016402d87ee87d7105c1f183eb0bd213144348ccb178e2184435870f188121ae66583bd170631042a88583291a1f0a434c3c1196921860e481d10e1606ac061454190c2166c2a08cbc90cb003c5d1454187d62f1c43085350a7a1504372850f0a1a219420b8c8b077610e465c8cc1095211dc5a784e11695219e2a6855118d921961f18cb490c717ec2fe8d3126323372430c6910a5a150429e87f490bf14d42868511264a448c1ed885f00324c6c89d886107ea2f6c5f98be50aa6002c6654861898a2fc41e5812108d9217e42f8d3d07ea2f5242fc3ef07e22fc242ec4e10fd1164e9a9822726c6084c10a859310b71c0c3fc41df8d560d442d881de85570c4c15593ad06021a2ca5348598022454242bc04124f12156536849b1271214e5258a35093624ba428d18d1935212e4b78499165521262ae803f08923252423c4672675210e8d882cc90830e3441fc7530e9e1ed43de90cc907b0c8c31b483b81624aba41cc3f51fc520d627091fc9067513c3458c90906307bc077482f8b5e449a416c427091920ae37e8d6c9053073c0e39446904b2d4c59b482380d631ea40fc6b1241520762709140903741a41f4906e90331aec33a41a98fbe06a240ac0a70b4e0a0a409c16f0369008e2e7802281c7038c0144811898a19e2407c1c906e9202605d9170900f4afc07f470583de46b220ac09d009a03042af859b082a17021d3c705074d20163258672900702649d8480183ca34322c4c46522e9161e27092088a2b162428a85868ffb))) (q (q (ReplayFast.packedGroup 6 0x3d225dfc6b70c652ef620b85c2976711f411e4ba183f20c9c17881dc88bb11740654b9d8b3219442a348bd801e22f2566d2510c52151a1dec3bd12a22b3424c8ace95af0ecc2be43bd877a126c24b8ad697370f0c20891be972707ac46a4b9186c215cc8944b8b82b605646db4b879c6e05646c54b8388322dee1e18b79875a20925bac04b23a92dae08e916e969f38dc6ca4b4d8ac234da315c62b0c4e151a5a5c64f02f2130259bc2850a7a0b322d1c5a308292cae2968c28855f38041574b118b3a151a584c02102a52bee2fe856d03ad1086150816906c21674154842095f30eb420c4a9b814630e254ac7290a5a4492540c35112b529f62ef8703244a0a12538c365272d295604f80e6947326fc1a28a94945b2954185893893cb1a4c35285f48c1f00bc30749cba62604b24c5c5c50c8e151a4a9c6750d2a15f410c49418b2e1a9c2e2492989120f0a490c62f0d4d245e8e891708cab0cec32a86989227230c34a8f4891fb026c1c4827e91b346ac86e887486ff0df41bf905e91a32a5c1a38aea919f00540e681c50f2e069a466c56121bd15162bc854491971ae499f85f4884310842df48c98436011c2fc82f90b2e151a39ec62d02a218ec39e48c7a61e0f0a462c1b309f9230e35b8672914b158445248c180964b7234cc015042a1a6245fc23d0fbe19ac0ee48bd80361f8a45dc1cd038a06aa457c5db193222ba45cc1a3033a0772301c603220613ea379c6f3069a0d2c4ee48b381f622ca379cad506a226ea36fc6df0de604a2442c45702ae30ec18e87570012221245bd0e706960d344cf48b58bf20b7a459c0490e46200c42448b182a60772457c417114522b62af85c4915715b444e48a99ad221dc3a744218f8e1082453c40f083120fe22a883f1ad1229680e85c09147013406048a1809a475244fc23f0c6a05bc95f489d8a9e435244dc315261d051e35e9153028e11f411f48998c76030244bc2c70051225632e86631fad224e05281dc9123006c21c488f815200a2446c64f0975222e08b815291132b241858a809107156c6b048818b8e123243fc78d093921f632784c090f705dc43cc173005121de3de851490eb08542e242ab85820aaa433c27702ee48dc15848638abe0032430c53f0569215e20291be909301a403281dc9047094c143480f8a9a431a112c54d04491fbe19881dc829324840a484388fbb15648ec457188c215c48a78cae8f0b028c0ee476d9e62401c1298df68e5f0c543b6472381f6143a068c0d110451c6606892788e17034442b457381a215ca37dc0d12079165e06885968def03447a746a781a24d12351c0d120551a7e06893468d230344779467d81a25372324c0d1298d18ee06893b88c030344300463581a23c3a319c0d128cd180e068863a8bf30344301452781a2416a288c0d12575143e068872e823b034408e450d81a21bea281c0d1249513660689176892b0344324447d81a245f2221c0d11ad51086068867c883b0344870441581a21a9a0eec0d103b90f8663b941687970344300924c8793027420a8d16877b255424a895283f707ec1de8a31093228b21dec49b147107ee4938929092a24aa0edc7c70c69075e2a688990c2507464f288668393097c8b640d183ae0e2c1e48cc5199603440e48c3310920ef460341c981a2075c1c581c907923314348850f0d3e03e406181a50c6211bc41240d183b6074423b83c9198a034460383cb18662f92068c1d703b6074423b80d10886332c6ae87530f6a10740fd886318d907ee14c8cd503ae076c6ae874f0f7a1d4c3da854f03a211dc8e786cf1106196c5df887e81a3332c0ed81d108fa11dc0eb838b03f6306c6ae87570ea61d3c37b87b50f7a0f8420e81d7071607ec60d803d0e16332c2a786910d3e18c40688d79263233dc082842081a3075c1c58c1b007a153c281850d0a22500c44185f90bee13642378b6b26622c945a08b3b01a21c6226cc1d70716306c01e850f0a1a4c6421c8101084304b40c3887a883b2f9498c8bf30d9e2f321f0c1d7071607ec60d8ccb077b35743a787bd03ae153c1de81c9296217a42bf41db83ae0724665854f0fde076c20e844317b60f8462a94b103f617a401e83930e9e1ef4441441d877e07220edc1c9077e332c3f7844307c2076c62a43e19822075a0edcccb0fde075c2a7803908860e4c3a787bd1aaa34043a987b50796356436782cf19c107460e8841d197a143c6308421245a0f840e8841d0d46076c1588a710e46333c1498bc683a30f24348850f0d3e144459481d10c6a0c1c19087e915891076287841d18c242b20cbc34f032d110e0eb838b10911076287850d078e31845a641d783ae32d20e8c50f0a22074459442458a9a11dc0058b0883af0f040e441d18a1e144442541c9839207440eb8b9083a307240e8830707923314348850f0d3e0e2c5d98635104a1074619824483af07240e883070d22143c34f8bb30c6a075c412441d83922ecc5d088950bf618ca0e4c1d10392093c1e48cc5083a10ec0ad8287088634fc2348c350fba332a221c1d103922184851441d8d3e074418386910c6a225a0e4c1c9083a2fe45bc81d1060e0f2466286910a1e1a7c31a8c6d104a2d4c43e8469101d10760e48b7903a2056c20e8785199510760e48b79005e07440ad830709b23174221841d0de21b743c585271111) (ReplayFast.packedGroup 6 0x17a485a871f117a023c01580431d3a18dc74886d11d4e42c4752937c9d4f42c47528fe11e5a39d4048829528153a964b98c831ee63c8c4368ed492e7147c2b789729d3b105c2f888591d1a1c7c45e808f008642d417084170be22164746871f117a023c0218c3925e642d42f98e9d064e3b9416f833317653a7620b85f110b23a3438f88bd011e010c85a8f171d09320e2a78c830725344e2b68d129d3311bc16f811f108610e2748c6bd00c615143184e8f920a28f4856912b18c202d41258e549d1b148c85a90a09d0b105c1df8c9b1a12011485a808f0fda0b3c9854d09920a28f485680b51a1116567df8e6707ce3eea1d3c595074d39fe42c8043011e1e54168930a9cc3070c0d34863802a218a452c41711491c8e07a87228b03094c2c04593862a164a006c0150019384e0f48e609c0b138c7094bdb854e2f6a538c41714e115c601e857090bf138c42f47f9a4261fe214fc351053d24f623094448ef718b43bd45398a7a14e233fc0150cfd219e49e8ca68ca3194470240dd81ba219a244c06b091139f625784630a5a0f7c010852f086d39be04580851ccb00540144e638b7616e400a854688fb086c23e4649889a4b9a1b0c3610c9139862e894de80171534005443d8b9e10f2351c35f0d45088e12682228ccf0cac3334303864e216400a8045232233dc1814e5f9aea384c4eb40e781ce077272ecf231fc60a647354e599d7e3b8414c8e349c9f01045d1808e988700546214e4d88de11cc27a84389c972b9455d84e7159d392656084e5136d39063568aea9c6f38dc525445d898613042318500888f111c22e90809c7f11b41cd4e37930e0c3c5714e338a0213fc259846e8b13130c2c4887c8f2b4e4c3ca4e258986118c43e494992922b8a503ce1313d6139c4eb49fd947a214c972848f076a4cba08dc11b03b924f6023824916fd0c2618783091279264600a80d4931f3dc41258fd28683263c4fe834f0682281a4c7c99f131e2642709c4e909da2d0a708c2c706693816164833695432d0c5508343159d3766327860a9b9350740fd4db38b8e123a621c6d31885365e26e8ac09b1707ac4a64d879b0e36741f28da49b0f0fcc1f38e249aeb4b146ba46698cd211ca6bcc11d0ded336e35e8cda9aeb0af426e84df13a135ce27084e31385199635686649adb138426d8ad49ad7138426d8b268dcb16ec35c86e5043249426b0c6d30829357607e80f703b932a635c821b008e08146544acd959a10523fdc6bd0ff51f1e3e38c1e981308e460482369ab302e405d8028981f05c46074d55896213ea6a4c14f0fc13296160939c8b23164460f86950c3e1b946524d43826204dc0144c0f839e18740b78c0e9a7f34fc6a18f47049e384a6a1c25104aa371269fd0371e7e094c7034d3d82ee0b32698c62b0af911f6023847c90a321443ad4a9195220d144dd4d2f87660ed45a54d278516376268ec7df0d3d265e26484e3132d26a619f834b135134562708d14947f10d47fe4a0f86be19ac01481dd02360c124fcc179293525ce7638f7328063df2265c97312ea132c4bd49d59256284418589f89263283c50848b1947e24c424c8a4c89b3136445844d389522c3457e84d3139912a64ea84a89a37137c9db4d179482135c4cc43e187c24b1a68ac4ed1331344e2a78c830719343e314857c8857052c2154d0d8c4a151c56bc62915ad18fe1aa863e9a1350947214d079c2e38346d791311bf10c0e9e083029a03003c00c9275018d33ee20e811d08dd33a62a8803119d133de335832699eb326c8564cf3a0e23352674c25321b5312622a8f40953311cc85882bd1892257a4dac5a50501269e54c89b5134e0d1c4e14ce180b601647c14cdd9f723c7c14b8fc499b748d42fa427f84fe2c243484cd99786333414c8c3c981314ac6044ccf9f0a38541269074900b201428043db87b2333c1ed4cd5850209fc667c52d0022031a665c4e30fd133167e98de7049a3dc2660cf891f8a0a447dc4cbd9cce3f1414d8fb89973474c2d04a9d9e423f4c1298de6890f121c23746698cd211ba4dac33f069a26d2546ca9d151a0d1c5604a9986960d441a28a98996b13e42394ca9845e31fa652c6b90ce5323673a829b200921b62b7886c8e6f0a5473a8e6b0f4639b2291c7370a460a541478f1a8c0f181c16c4c75a5e631d263fc5b90b7608645ea4c7b8ec63c8473482991fa931e62dd8c1098ef2d745978aad24be29ca63acc8524022f0a639c54b1fc531b606a90bc98c33e247e282931ccd317601e8ebe98ab39dc1f28e6a989f155c6e44c49a83237c2056ce65015a3ed25c3c15902b636b25a7cb87169d31162418414988716a42a34a69947a214c215c42b0919283e4918499141d10b621684fe90ab21545344c4188de3ff4a694c3b813a103a61ac60108dd30ce5f288038092200a610cb8b25b50aa61548260983704d40144c15891a18ba608c7c70c61051e131806304c6446435081468b7f165c2df47e181721f8232bc6572645303e2cb86589817216438f4c078c760312584c01916112fee8e0823e97f318048b74bf3838e076407f45278a4e0f0a5f8c849046d05f65f2863b02f92fa623e863497b72ff40e28bda97cb03ec07a81dc97b74d9c29a863497ab18ac20a48bd803222f25e8c86f15f92f369498418817b00f405e4bc9a29a0f0a5e3c623062e)) (q (ReplayFast.packedGroup 6 0x2d4454b834915d523be8de86748687242c1a188ee8e33010c0d0819b0e31275e31083650d6e512c20a4425884a275a564cac914b62b7492f8a96892f2f444378b05092e25925e6cc0f034d2ece51b8a0d106a28c25a8c9b313812cd616282de95cf02dc14e4ac583963982121c2431f7512ce23984b308dd28e60bc84c2943732c46018cd10ae2328a4fcd0ad088f16cc5aa405d80ba03e4223411b807a475a08bc117023526c64d88a389377105c05685c293472b5c10c497da2862092121c243050e3c7a4a7ced31f923f5c2b88faa888f393c02e40cba866032c22f8446828b188c318408fa076051404783e31d05223e4be8b349073167c1ec453d994214f4a7044b3896610e21f8c3f11cd620e47ef43f1911e0fbc1f88e76911f40041f98e7285eb1b440c8c2f5032121b62e4912690b3156401c8c948b473bc4239459f8b3e168a416cead007a00e471a47e3860e18da319c63317651e8e4a784991589044e08993ee860710b423740a79436287a02ec3c100b9023e81d8e8081071a0c917406182b224ba02ec7a3014e020c02e82f52166064497b83030c6e0efc20c840719722164a36805d18f601143f18045011e01848c888590606031c680852d1d1e0f7c5b4882d200a3dec125885281fb0efc45340838f46020c053805d05ea42cc0c8886d0826017417a80fc90db0efc02288592322023c80d8d010c6e29ec64d8e8e8f4742d4041473786be2f52044c7df111d020e63d830300ba029c39b859b078a21b404180890b8617041b2852b0a6627e4209863728ba1b4490a9167048628144fb943714551cde2ca89a3077e4df412887371f961e8c7e449a39c863c8c1f38f2690db21644368972917b02d40c7486d90b2029c181886d203646a4170486d877e302a221d3551049029e053805d08860bd40c8886d082603da436c8592322406c2bac8152141110e85a80a7814e31ea17ac9bb24a639da053c0a706064d741df80a706420c0c189885906b60fac2e186bb06ea10640e181c505ea166ca6284070b82192c20a852b0cea18bc650848c85eb103c33d869d0aea124468440a780ba0bd405382d5059e2f3485a8cf5082626ec07ec19101ef1b4485040a798f60bd40538443002a0c0c0418089062e170c07e80f7183e1a84310841d0d3e3ad401444438606029c17a82df01060c5c1f585c30d6e0d9407b8631088621b4159862112e6222c0108d3d1ab90bd605382f5008a023c4d19235117a3ada4ddc3e516a1268e85a82f598f60c0c02e80a710b232e417a8972922b268c4dd891513b2384c4d049738e3e148a17ad2350fc6010c2e1865b0d6e48d422187e3203600ac9be91691d3a25cc8e78f231a261cc2056c3650d4d029e19382f505aa0b3c02282e300ba42d4063852d077e326c0568c55014e428217acc7b15ce020c044832706be017418180151d2203f407b8413083a00a417a86d10a450bd6193805d0606170c1af836522f61a9c17a8d5d1d6b028c2914e918b860d941af8f171b823ad4748917a9d6b20542914e9185be0bbc3534c55a6b22092056c0ad1d392b9e5738c7a96a30fb47354ae798aa148a1b8d3df1049095e1868a8282ef00fc748405f95ce293a02ec3c100be18dc02f805d25ee3ad4022805f00ba0c0c0478061083242b48a1868d06e1017602f817700e20efc31b873914463f147338fbb1c123ef401c89470aaa0e44105874d162a2afc363910900ba095a4becb5112fa26125a8c49716a1088611087be99eb402473b8fe31dc233d47da486d808e331c4368c3c80bf017c18b81771d6a011416780c7236648d49c4852d1d7637046794ebb808a216465c808f0fc63ade68090a09d57396422c90ae99eb061c2b8405f99ea0c4c0bb8eb5008a0b3c8d980c70a5a017c0ae80fd06ea1a2c679ccf32141017e42c8cb9011e017c75b8eab24553ade14190a09d6b05dc63d4eb1902a373a757c34314013a267e38ed108c23eea742c9ff141a0d0c51b4c0b8cf61062587cb0f22bd2f367e48fd71da644c47d54b0f88aa11447ef432da9ae0cb422c900290db15bc123886d0e6200dc71a4177961e18dc85a8b0f06060c5c5e680fd01ee170c35b8c1f06ca110c35086211b82148c38f9231004205dc26c4bcd961e42d41818e850d6e110c2918bcd1815110e18b80630a8a110c8bf8c1f0a564eea689cd131fc12c3e5878e89228e3a12744c303161e3a24a3685c29d5b39ac01a8ed49d571f8c3478697208d3a9e73a8f2d052a3f4a748c0391c853a3679080911f913a2658783131d122c3c18188590e3e30e42e1864d0d76110c5e64e89a16a148a742c3030b8539fe23e85469a273dcc1238f22961f33d439c90b5161d32e6009918284e346342bd827098ab216485a8327181630e416082df008639fc047869d25552cce1df8c9a947f10ec51f43038606533c20b84111d1a1b441e08e9119b6344c1818e89077e29ec64d8905016a31540c84303882e3a44746885919720c0a056d16926fa2ccc0564303882e3a4466d8d13077e0c9c64d89050fda39fc17183031d0a35fc72c80b505d602b45998e789a270f041df8ea70bd2533c39c8fc71f7a3eec7e184551a253a9e7488e8d082e216467a8cb98d8232e4a554cf5877e33d41934e7fa35239fa752c3a30ddd3a767f28ff507ce39e2748ce8d0be2105c20883c110b2) (q (ReplayFast.packedGroup 6 0x18691f854680bf01848a6863700be105c1e1820f182e2e6c85d90f326c20b4c85894cf04861ce45c3897911b6466417e80b51cd1090e8aa91991f71083e02f8061229a18dc20b85e906020fdc53d8739212a28f448280b504864494432852b041d0fde7b78de520923f0c7dd856f10a6153c019858308763532180d4cf00bd0bf68a68015224a012c2958ba3047a0bf439e8473034607e2121cb4f1b1e09541248e5a819311bc23984832609018631b805f07c228f44298a2301922f442138429048601841808467125e0c365c391548603086c0238bd1002a0f0c2f985f1076642ec2418597082a1b949b0865880c338246e780611a16396423381908487105c061813b05c103261f0863700be214c5118a3d082e005484a8301018631ec121839707320c342e2859d0b36032436091170382070c0e283bb015201bc5348028861b51b453d88eb016a399a121c05f0c6e0f844298a3d212a10ec186824286e70a1c6df4301a2c204ec53d8f6f1bca3c7c8aa83011f850c36a678a7a85fb005409d813d03f21cf2107c3c308220ee20fad2d923f9031e1a6833f129501ce245820f0919017e1fb8637018e0bf417082db229a0b0416282c300be42545aa88251c9a11bc23990ad248213cc2d985c3199e30848d3405f818e0bf416d82c105c2453431b807307ee0bdc02f882527be46741e191c103ea303c20c41f5a64e0c3c8cc8efd12f1017e02f9161061a017c17e82e1018e18dc03981f506e652dc0ae8b87131a262448e8d3511b50dce8a6847308de18dc2e183c323823cd4856857b181e030c0c8430da8da017e17e82e1229a11cc262846f05b6031c17c82c3058a0b0431b807303ea0fdc433805f061a1b0c2df87390b6630848cc91fd12b10c36262863709e613e421c93c30e7216cc8f785c90b9e1a9c61093df12dd0bf6063863700e60fdc1868dbb02ca4254169804f104a0bfc17e916d02761a3467281c3222e269c4c7430d818e18dc6d9914d05a6013c6ae90f322da04ec1e18857237e104c0618257832242b2063c63700e607d41fb8a7b150e2f246dd914d018e0b6c1b9830d04ae3104a698bd525f64f748d888cd18910c3616d8dbb229a18dc53d846f25f626948b0830c934b158446693bb067607041b743738c6e4ddc5c182db08de4bec8088b4d1971031e1fb8bc91b7607d40398637150e1ac453d804f018e45b41b9830d0276095c5ea8dd2861b2a1c650830d134a2a2c2d88351199d32865ea8ccf123a0d444c643738a5e18dc33c937706e6339426284ad0386123c4fc90ad1942241265cc3730382459a5e4d0bb179236ca650cdd1218516fe2b085be98933744a138e1e84af126c12b4c0b882a15cc3174bd58b622632543c989061a2a1a5b1c62b05fd1ca66fa8dbf0532364a047c03300ed01ce39483f700e607d404786371f8a536c4c4408f90ce0b848c98561229a18dc16d83c30b8617045b18825075a4cb42d5859b08324ddc99381f10fd2449c26285cf011e25725b1c47308de40842799241271e120c4a04b539816259a394c3f70c6e36cc8a682d3009e45b45a98b6317aa412402780c70a5a1ca404d82d3229a3574a03813b03012f566d9804f22da33025b1ce8b1b2a3a046248e7a96a72d4c65c829b207211548194b539c0e0a6c6504b4f9d0e36541268e5680e701cc8aa4aada6662af215ac1cd056901ce6d9914d040607d424d83f705a6013c8b686371c0e3284148829b1bae01cc04d8aad071f2da41c74aad8cf2339468089f880e736547458e8100e639ea542c11705990e3e58c85b1163909468d892b909f907d61fb8637169e2f5471b8251130e056c0ac830d18422d8c54285b105562d9c55681f5286236ba128ce3704a24534169804f018e15244c3815b061a2a1415590f3155a2d4c412813b13d20d1470b8e0d071e37e2128c98702b60c345b18a8505562ab469f8b670b6238bc1288dca97ab18dc4c391551b6645345a7863705a636ac7278bd519723282727c2d3087644d46504dd79bae3e6c7ce8f9700e701cc88a4e07a06640e47038f41201536ae6d9804f018e14bc169914d169e18dc1fb8679095a005c65089f917a24122650ce0b208232848284bd5a65a16c45b34b4f8c6e0fdc5ea8e371c9e261c8b6804f0022464c0ad8159061a2d3c54282ab187236ac1478dae9c9f261c1868a8505562ab42e18d3f83ea50c469f4bd597aa18dc4c34bd59b662f548b64db387c20fda6aec825078643cc85d4d3d90fe1d4a697cd2f2315344e20e937e9a13413c70582531e8534069838db299eb026c9724cb9a0a211548204ca1a83e17f48064617a5f611b2308c6170a32184264ac467293d0fde31b83f7125d207636f807c87ef325431b8a4f10a628f465c8a53103a16c451185c307ee32845c54cb990a628f451183f7133a13e409d93e505c2464c33c43f78b66138c40080b7103e173c2e887a7145627dc3b583ad0cf60f141fb481d992a07ac31b8a4f10a6294c2d88a230b8620742c38e0b0f4e1a0c0ab87b71df2077c650c13b1339325631b8a4a98ab4b7c88d8402983704f460d4c0f82ba104ca5b83b8981716c44b54bd5809e45525e8d0ed2176122c24685791ec10dae3a4836a96a352dc11b918d0472053ca314add81b24d9a4d9d27722b921e619b833904ee21e2485c9b312152a5e9fc8b629217) (ReplayFast.packedGroup 6 0x102c443428985be03f406d83eb0b861064144835b0d760c4c25b805d23d60f0c25483af099f50744294289864e017478b93df1ae507fe16f83271e2e0b049499230834f3e341448fc881fb036c18f83eb0b5603f42af85c1271e34dc2cd84cf04b20b3c109825f190e19fc46c88a70776106444681cd038a0fec645842b034e07fc4d78905215a2d5445e8a72899f03f406d831505be12de2af85c10b3634dc9c78bb907d6170c4538c15039a19bc8b38e3e81fb036c18f830707d6170c07e856104b2097c69b867f078610641d68825078610641d685ab08e613e426284b68967322c061925d059903f616f80db063e0c5418385c30cb60fac2d584190966167426783c304ba022c94991d526ce205407e869d0b9219549438cb50885195670b8e4f10ce238a267d2f308322ee41f585c308160eb4317840d20422092259c4b30186148a259c3eb0b8649741668c8b0a451036443841483b312a413240db85c2036c85a805e81b7170c9b682e101b6158469b85ab078210648f5826704360c344ac898711b624e4267898881b7170c9b682e10ac217042cd8d37271e0b6c5dc80db083242c407e8213002a07340e281d303b2037c32a889902264a8474040db8ac217042cd8d37271e0fac1e18419075a103451f80db03f20ac41338e8305ee4c4418682c303ba12cc4bc40db88320f0c1d685610b82166c2e192872482036c4124e8b8abe478c59343af87860ebc20c866d0c960eb45af4e879e623f5c14a8e789a9b0f0c20c840b075a302a624c6a708e52be680c8814875f35341e183af15f218ba5aec53f0e071c0c15849838992260a4f4c68d1891135e4f484d716b93a0e20c80fd081e4c3c1334e81a2f2276c5698b41043e2c024f1d16705990ede26291ee8463138c26489e280df0edc118806e8f2718ac3c94e7b859a037411f4e6191da02cc5c14c4588ca311272fc3c104c92c5e9df8b1693db0ecc24548679382219c4f6416d82da02a271fc2cd25f6004c71f4c158b320eec45381cd03a6076419d859725f6305272dc35f05de165a25bd3c316aa29cc2e884b723d139660eb85fb0bfa3eba72bc1570dbd345e1dd8c9a911b00541dd8d17083108d644684bd046a05e21bfd24302e20dfa453c3bb114d1e1e7e58f711f9e1e1c7d54e179632385c55f4c2182f230821e9c44107a5393e1f391691d3a061c8e78e6a9c93005464487f69c6f1154658408d811a01725afc46b1c6e10e2165c67f059637e258bcb1709ae2d7a539c93927b629ca71bd3d908e5385e2db91269c1304ec41246df8dbe01ea703d1db283937e629f82ac9be3294c52584e51339375e8bd8a689a3b04dc68e4cfb99f639326cbc9a3159935cea0e8a3c988b18046224ce1a2520aca1f3ce691f920f9c7e6489ba3d6342c33d41498a6e49040a44721a3a2365c8b844cf8d6a1c82254c89b2319109625484cf08490e9e6b98e4886ff45d4921853710f9039e42482f101cd07fe1bf8fd71fa6379c7c58fab1ee23f2c7e6854d19c207fc2fe856f074d25c67eb8ed31fa63f247d5854d12e1374e4168fd71f9244547d54dd19b5a37a46f185711bed372e0e681c5034d36ee10d80469b6710341e14a5d8b9e29726d5c75b1479365e099813918d9363e29f82b09abb3cac7ff82531be1353654983c29a7f42ec29484651e2d346e8e082369a2f037c20745e78fd22b22071c5e70829037e06f80e29527165c54984148a730b4429c4d01822e19f24cbc9971a2d234e347857c821b1a3408644b791a6449a204c4b70811333e0d0819b03b9179e23e85e6988b520c2588c450631181605485c6889f113c3024b27843219d24d1c69713450c66300917483c7078c18c44d38b9e2c9a212c4a9084a134a227c44f08a2417265cc32721da209221fca4d1d5e284219bd1b127ba0cda18cc319210a10fc84c4605a0e6115482b4337866e0cd4302910a89d3174489344cf89a6133c27489e09943136c6cb42b5802a194419a870305690af672f82bc991f003ca4443af87860ebc20c435986b252a2624c6950d3a1a845664c41a7ba0b7a61dc0c3026e067c44c46fb8346067437d48878b4a0ccc443867c9843193c2614c17943e410c50c4a8184ce464a4d4c9a927a626da41dc83b15ca0d444de483b869a0d2c4f5478583de20ea275cd7509d62c5a281c2190ce5027e04f878480c3140c030490f898e2bf2472ca8111ca243a540c34b150109b6537826d154d2a0e541830b15a5102620481dc94ff2b0453f830b12d52abe19f8aae91cb0d3448f420f841e264c05888e4981f3f5c7ea865d1fa1181e30388e097ab025c61d4343868623ca5e4ce671f120a3c7dc4bb58ea61ed46284ba381622e0e91989c08ccb13843324b4f86a20d2c5754a918bf20b6a4ccc99906a22932545d2b9236250a23bbc2db022e1dda3f7c88b0fdd2a1e1a3834d151d10be34a857c872310bc647438387220e0c44e494384ce017a063c0c712b60d1c4a14a699602269658a849b12d1032623784850191263e4ca8a0d1462346c3f444cd943e28244c98a1d099a1fa24a5ca35227e2b4a470c2d9176a0b8246ec5db0ff110a6214846e919b013c8b6486783da449a39ec427090620e239cc739016e02d44704739938e02c447b45bf87c63fca1fbc597060318b41dc42fd819a496a121c34b1521083e05b80b511b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0c1e58c0d0bd20054487826513d64c4403684b1034e1054241846b07ce11ba32cc355050e221475f43e7827a04ec51c84fe834f083c1e185e9079617cc2f88411121e0994254806d13d6260400a86950b32069c239846b090a19620d3c20f078617a41e585f30be210444878265181a0c542588241034e04ec168859309fe05ec48583e71d19069e21d83730d2a0f0c98882df081a503c49c81a71e4524e614388a91e61243e18a8981181a09042b082d510ea0b3c237886711b2166443c80c9090605fc2cb8cb11ba2331c464c8a919a121e64c08c0d181618bc1dc81c710ca2f344858caa8c57243c205c40b1fbd0dce1b98de88b27086c0238c3b009221940e991d514b514a626a8b38896351742cd930907b9102e1438f2a87970c7c107c3cb041e14a460f8621062e01741e190bb24d248d435b865b09621064202840b1c0e07ea205c05d05aa0b3c8c9916d105a004c0fd849717f229f21e5c4b1041e0c8402e83c3246a4e2493485290d6e15cc60f8621062e42ec670810d09e613e420c80c303f236cc1e5846f05aa102a294c5c30963083c35e8015096216e463c44b1841e0c5c02e84110be2522c35e8c0d07864b0c9c483b90962003c00c886522da25ca258cb910565053634e875b060a05342ec447190f20aba1fbc0a308e10c062c99002841f00ac18085bb0b7217c42f9820f002a017419383c306be1b3431587370a6e0ecc353864b16be2092180cc0d0be217cc208820f00ba0c9c1e1835f07ee0c0416884b1188a14a4a2e92ab0772054461d8091a2f6024232ccc1b2552037432c4529864e017425488511ae512c602e90ed0a5235ca180c20f082217cc2f8805d07860c9c1fb805d060211cc78b84ce87ef0d7c606916d0ac2003c1fb85c486030d7c4c08c0d06023c5c16f941d05de396c16084150cb212c47fe846f11910c061af916d0ac2003c1808940841f00ac02e83c32492030c2f885f30bd20d6c18990bb1dca24e416a941d041e3a9c743818f1152364a49cc05d078642ec2f885f3002a24e42dc85bb1b2e20944cccc352046302a49cc05d0186260449c8501133245b400891fb1bad24e60648473127211ba53ec3e726fa3a748b4854d14fa061c6e88d89049a3dda53ecd93049a39524cccc0d04725074291820f246220547348e73241a45ec268899894cb06bc0c4917b1352253a52dd1ed047d28fe28285090a162ca24c4d2a313122c72517c26904c60214516c47d047d28361e0826891a71a3446949f38af60f0a4f5cb9b04c9278643884c915bd24a668a8929133d217e0ab8de683a3217c0e889cd13d613544f049eda5f608bc3d74303860614024d6ca3d10a63b9c64d4989a54627c42718b66927f10542be864e927313fc2588c0a9253138c526442d89fe10b46ec44c7917a131a48ccdaf1dfe094c76148cd927e47ca464ca191d0a2eca09cc139091922fe96c8918811306bc8548131011122f626484e116791b361af86cc8b43081c2d048b3a5ea392242fc85f162d227e3688a8a8c5318a44f6439189ea0e4244bc6af28ad223663a8cd88ff707345ed453b8a761fea443c31500b9219e1038b109083081445f45898c9e16220bec0fb02f91fde5fe88b283c30d7444f416383c2058a36dc64f1c491b3635c8c7e8b4329f42d0467f829e24a2104c2091191164600a859085930b2443c428b85163a5a32ac48f104918fe06681be8c0b1b34133418f831e3c8a1bfc37f0a5e45d2145cfa105163d2a2c9cfdf1dba15c47d844b7969e2e0a02ac2df00aa225a21cca2d14b509c62e78a648273072c0e98604812304e404882711d4d0ec619f89ac86e30acc15781cd22e50aee6de8dc484e3094c6c982951bcd024609c8091031f3f2414a8e6a82733c847918f311e563c74330845b0bfa18fa072c139026600a2051c1ab02d605c421c401d8c5e073400e402b81ca030c00a85c3177200ac05186bb1d16063c466805d0832017c1e18313075a42ec0ffca3d120a42b405a82ba831f170c9b680a281cb170c8ef80a381ca017420c80a300be0dc419340a3805603f420c818f01ca01744668015027a04d406f805f078614941d683b1005235cc13880a31741063e20c802b02764cec072805d16f50396120802b0b86196c20c80fd01ca158416993fb271e34dc86e859b031e030c8cf8fd31f923f5c1f3854d08aa21020c7c213002a04ec09880df16f2103a07ec0512676150477d81350b362232072c41900562ee42e183eb01fa030c0fc818f03fe021407282632526102e16883af8a460a262ce939d24610396021821b04ba08fc02382d901ca10748de868883ff063c07e81f9083200ac00a83c31b660eb41d88265261e4c448f5869f0146306c412418f81fa030c00a831505b20b042c98161a462148a07ec41900562ee42e183eb002a04dc09880df01fa05841e180851cde063c131929305a24e1491885230fee0694a17840e831f097473d82d882c3106409d8b7881fb04ec1b840db93e628645178a33144e0584506402b81fa036c5dc83eb0b8616ac00a81ff0ac20b3c8b6914d216a464c2e08d370432437401583c30b3610641d6818f06b61aec1898d4c831f0c9c8f590b105c6209436d890516aa29cc856897109f202d40c789ae83ff0a2469b855f25e60b7c07e80db07d6170c20c81ff0d760c4c02e83c31a9a) (ReplayFast.packedGroup 6 0x4cfc33c84f31b8213142318413077637fc24683cb0d16232486889a90bce26ba464cfcf1faa3f2c7e982451fad130e27f84630db61174469869509850e7e0c6839f08e520564e8834d136d0e7e18f80e90482063421d82590ca2080c39091d1119206442d1839f102a13fc6ff9167233d2326101872123a226a416788bda2e605ec27f46c986fa016c36448a98aa6152c803489188264dc20d9c891077106368e89171190e096420b831506460c7c10a82cf031a170c53891d122e6474420b83c30b82166c53286a709fa187424181b2831b321c12088a9190e104c0c690a10da23a8c54c48a9a3a245cc20990a10da242c443c8191135121e6074865090e3008c59243cba67e0f2a402c80509f9216e4c88cce90a33574a19840a8c3b0fac5dc8920880f4d9c79c869087bf31ec54d852280b3016404741a79b0e069a052c407014a0f7c30e4821812651aa366cf9105224012360c04b180d1a3e8308e0f1e8a0ffc8354677a79219da261c4c30d2e24fa25cc0a507b90f7e25c83de8cef4e84507420f841e37d232cd4bf18e642242a990868ca3379c7b880591f92379ca648fd288534374214408f811e00cc5f5462ba5c63f12301c483152517562ac932a8b6f37cc80294051e5916be2a8854d0a963da22becc4f1e5e152c796450386b647440d88bf0885f170c5dc8b26885319442a343db8b860fac69b89e287a716d457343058ba22002118c23107a1079e2db83d2829316dc0a481e711e50c0e7f190091f6a15c4770427d9fc60a1c79742579492287c2d78a4c84473e341488fe2842f3dec1488f6a83b33f4480082911f1d05368008e7305263e3a073c0150cd6039c18241498b6e0f4c4aa4113885e10442f4843b02c2095c09d847308de13e427a811306be0c5444383c3029a1a34345868f272a052480a842902a20ecc1da81d9227204ec239843b1a7e507463d86fb0542164c1b9893904463dca0ecc315059e0f6c42881d916ea180c6e941d99b1e085c6214149878649045cd814926e5053608988870786095c09d846f02c20c541af938b0bea474c2b985d5231a053416785650f5d044e12b813b08de10bc0b083030d1a1a2c34786bd064e140c0ec83bf04ba097c2be82df02264bec3d78e6f04fa4ae20ecc161085e0c0c35e83270a061a4c3458257027611cc27a84f908de05fc20880150786196421483b3090a151c31590a5257209e416781d88c570c9c97d82df0426132c31546598d7a0c9c349841102c249044f590a504261964645886502a6132a32cc17f0c5742844a786d10c070644546430382c2095c09d847309ea13e4237817f085e104400a89e50fda17d40c188390baa175c19385030fea1ebc214922505be253c12f8a8d1d7221940c8425782c2232c061816106060c5c44383c304ae14a616a8c7a84af030c23980c91e66095a181c16106060b540618c7a860711bc23984ff084e3bac7198303085e07e42088161002a27943f68183064e140c294825d0116021426c825f10b6295474c4529864e05844f281f9018600544f583c317360b3c10980d110b605ec0a986912141140e10a9342885f1b040b0938b249252ac8e980c30baa31ec18f82cf19e50bd617a8dce879719cc217850286ab27ac5cd8d72841f37541488de6834f387c70c83ed1b3105861078161091d06562eb8ad682c317a40b0820f034e097c12e807104820efc2f8841129160f2c0ca830706aa2c3c85884aba5823a1c22a818e86ab343c2f48475002a164c9938355164a32c44808b4109561b943568b48832b058410781a704be01c4120830703290d561aa82871e4a14a478a41958876164c23a85390a2a1f043df878f0f6a127430886ad0c0613140ca92a28c071fa455f90c311e9164e79682871fc114e67f282871e6114a633b8c248997030c0d1889882c3083c191816086e316ec2dc8d310d990586412802b034e05841df820f04be097400a85e90be617c42dd84cb1cc6086429c82df0cea0dc496083ae8997159c2be843b021a13e40618ea7031e05dc6414161841e0c8c2e188251302303410783150c5e17c42f981a704be022c12e84cb05a204ec09a88dd02c2030c5af817b1c02148a0b0d2c109fe05ec0b044cb88de0b7c74c92fd081912ee906918a834f069c107848f864600aa1f3ce4b1ada0f9c55a447190e213844f043e79942392a1e9c1ef1725069e1078323041e00540d386b90b7216ec2f883e707a6099416a801508e619d44d1882487a70f0c35c882107a50f9e1078015034e1ae42dc85bb0be219b41e9826505aa1cdc1e185e9048211c41f38d9688e3209427c8999018611168568905016a2f0a1e9c3c317364c4456643018566038423841a7841e10442f885f3078630341208315034e0f4c180826513d64c4425884150906341425d81e3081618ac45e852916cd0c061e981a7041e0c5420885f10be60f0c1e58981181a17a4120856105aa21d4167886711b2166c43c83e7082a120c68284bb1ffa299422280c302fe0c046e8815709950f9e6588cc711922dfa1e9c1a7041e0c5420885f10be60f0c1e58c0d0482166443a826513d612a425883d3161e24041b9840b14d24c9c702917b164a164c066865924b644cc4bd43d38d2a17a412086031aaa123c0e991ed18523a1c0c78ea707a622a41b941a7841e0c5420885f10be6)) (q (ReplayFast.packedGroup 6 0x17cc132816126524cec423855f0876148c7438ea70b3a1fec4568e59075e19d42b38647001907867218d9304a639d20ecc73b05760a5469340e3955a16d413740c5a4da03fc06c869080d7031448b8015018a07cc09e8417017603d405c806b062619ac5f288b90a2205c43ef867903b21a4436193fd059e4534892852d0a5e452c071875b07ee2092071c41705e6104c07141d984661c5a035c0c5017203d405d801503e604f420b80e9064e47240ae91df0d1607640b793ed0a220b1c5f890d10b8e01aca0e89b3042e07820ecc0c5027a0c9c8ef815d02fe105c96893fd059e45346048dd10606253c36689b3052209347b540c5827a03140ec8231066a47449a8834105be3354850433583b208c419a82cf05824b449fe4335a57e03ec0ec813d05be4534892804b0a56301c0a8889084630764062836504620cd41a0c2cf18f50cd6062836503b208c418982e3027a0b7c8a691d1066a45cc4d48424866b0d9490191d1032245cc8b142319b8206040258f1683b3031409e9147064d031609e8335062608c40ae81f7059e0dd434580c523a249b407f8407214103160258a95018a301c04e80991612486c0e884ff03b10cd609e832705c608c48a682cf08260d048e883350da247440c889cf0312140445e843b134e0ffa19ac335121610921a0c13d064e03ec02580c5180e026c04c815105e20cd451e890b198908c609e82df06820c4c0ae81f718f6035c11b941d27fa03a407a84b1009a08c496887ef0192214a258c24301890d0616f813d01d20c9c78b82c10afa50741a08f211bce50247b84231a272088c9e3823081af035c4034487809a0602212cefd07ff25c47e4803d1da5069e0d382531ca50dce0ab8ede8507109c0e8423f8d1a40920c7c5a5050504f602a8015047e04f4098813718d904f61ff805505aa0b4411f84170b8604f485b83af06ca407490191d122e60a1209ec41707fe170c02a82d505a208fc1d78135002a04f406a843b082e170c32d8bb907d609044318e871d4e063c41f8372835b07cc0d68131026e216a1ffc05505aa31ec11fc05505aa08fc13280fb01ea0c5420b88030fee170c5dc81930c6908fe02a80f501f6107416a82d1062a0054024826510061fdc42480291ab21a7c85b9343047e0f0c254920327062d7211fc467077618a43128b5d047d0f6e47e816f25a1054e1f582cc80d701ac0a94331a97a4cd2137c5b315d108c6a1a91390445085e10b8f2e83c337cc7f4805b0b6d028e231839a80ab028c132826f04620d9416f831503c2105c1f58bb900aa08fc007801900361c7c8de82cd239a474419d405584ca105c5dc841309620fac16f801501b208a490183cb1cf60b340148055066202ec07d8be50fde19fc4dd8473241a10946208850879700841638c3884df028c16f831503c2105c2af85410b32105c69b8bb907d6099480e823f001e006c16683db239a4742118cbbd03c107f620b87e5082e2d4a0f0c0a3048203a40f083bb2162164c1b985390d9601f40ab9133050e3afa0f0c0a3048203a42be823103fa03ec07a80a305be045c18a8265009a07841cd826f00d24afc45c85110c2d09be10280290487026c9fe41e1840a14bc0f082cd045203740144231a162088e2c98373251a0a1c1ff8fd883c314ac29781e10599085e6fa83ff1fd507f60518c7a81ef08c426b40a384b203dc0fe831506460c7c16780a2831b06344d5833f137106361a2834b151d028e2b08a711b824ad402582030482105c07a80fb0b8623641f58217031a0eec11184f9102a028c236422381d2301c0628b0908ea467c6f38fd31da6183c7e5418d882e0fac2e180fb01ea063460380c51612121c62442178ac2105c2e0859b07d6170c5388dc10b56012c1018c87042e4a1c11181cb033a05ac08684370ca9088e05c84170b862f940da85c70c39085e20b84e92162090c48a41fd859e085418f8323062a03dc02582590406090418380f5098e088c2d083bb082610ec07d80f5082e03a490f820f0796085c0fe8811102a42b45aa8a730b663fac7da8ee11f260414017826f0d9120460628c0701322c2419a83d7135226bc48588110bcd205605c87e10b8e4f22111c0f50b4210ec07482230795201624283c2898f03dc07a82cf042a012c12c84c70b43026c64e80c502de16846e08388898f0c1c10180f700960c8c18f82cf190e090412c84e910f220141bb8815036a50d40b88aa1098e0762402c323082e0c7c361883b100a35d40ec48798cf246ac40ad37917ca205405c85c71049205626289af0fd24c9a274cefd10f1088e11186cd042e532c10743cb8ca23f546f38fd31da622a401783bb02ae45ac7e5439f882e2b620c6c0b908e622e42e38cfa81ef105c07b85c3073e03dc1dd85ab031a080c390926d04b20c1c20b914727860f2c086942f183e12446e0818914e62d5427489c087970eec936841708c6123477d8315064618721cfc0f7082e170c0c68473082e03dc0c6866d0cde13cc45283eb177206ce209846f0786180c0d940f7831a080c39091d1073e0f2c07b8814912b198444a9008917f400432f9002902b06241e582030e42474420984c3063e205419182cf12160cd40bd86d103a2517a261cfd11da6379c0ab88be81ef158c12c820308260eec07b84c28797158c101872124da474412c8307228e) (ReplayFast.packedGroup 6 0x6ce1dd865b09f219bc13f8525015a19b42b984130912105c04885c11a6e0fac33784f909e619b480e81b305aa04d416891ab02fa148a13fd34b011a04f41918241087603a41dd8cb1050e09fc16a82cf19a232c4023835d0ab215046158ba902ae01622a0c83f233e341a13fcb7718c620fc63541b3811a105c0d9409f802a09fc04f887b0fde3cf219dc59b0a810b060ee833b058210522c9c205022e0bdc44980288afb173c387409f9612027a119c6950d1a11f411945798a7219d42e245398b32262a274c4610fb9114e229818b0251093e2ad8031049e43ea26bc15b00f9131e5d3927c8987198c4e844bd895e342a05ec15701790cf612f813c84132e744338209067912ae20c849507b9123ea528824825f04bc9104445802a1c8221bc4c9252a186a212c0ef10620522116c029045a0b32207c79d0729102e131805c87a3043c5f24333802a352481f4281848201741f0409181220a02163c8e105b20b1c199868887971244246868d0d2a130437b426f8c6e00aa048c561011a0b2c13780910b850e7e55d80b7137905ae3f487a30ffe0e7a07fc9310fd2370a06ac13d1b760992048c08d01aa157c2b0852d078605ac04880ff21764c4417980ac81ff1584046855f0786104c06a80eb01fe307c79b8019257e25ca07fc0eb228e1584046855f078605ac296826f01aa0244336866f06ca14ac193835f194a03fc7008891257e148a048c3c302d6451c183810d183e0c9c048941d161e288c4c7840b147a4a0c4cb4091a28e043460f83c302d60c9c1af841306ca0bac8e084a91e2e064ca308723012105ae09e931104c903fe64d860321d903de07b83d081ab035407f83cb050209bc2b085330b8603e405d80b9059605ac401810d183e1034349869b0ce9103607c813d19ee2f920b5c561050203e4165826f0b8603fc1e5855f0a5e11cc4148055036a05c40b5810d086e307c65c40ff850209bc2af85610a6614ac2e184f901aa02ac0d2819d01f202ec05c8c9717ca0b2c2e3813d253e372206ac28101fe45c42998131026e035417dc08d2179075635081d524d21952160c2fb1a0103fe14081f30a66073416080fe879709bc9ad42c18eea0172140c55f02c218dc015826f8abe158420b85bb044218dc1e5826f249204ec208828112022d245808ad305fa2c92140c4ab161d09be1e58561044216ec20b85e90abe0a041378501161d09be061873904de05dc7354281882e030c16585330a5e14b4295813500ba098c0318c1b05b239ec160935f0502148a1e5c56104420b82165c26900bd0ad616d82df03fe464c07c813c8227105c08942af8ac20ad49d182ae856b0b2c02289430ac20b3c18082b485971584165859d0796176c2e043cb8ac20b2c2ce916d0ff205cc1e5917310e90b262b080152326012c207840d196e167404d864d059203ac06042c9845208ac1648546881f012c2b0840f1932170c20b80c0881f176c9cb440d809615840c98c8b2746363a203c1a51a250ffe2dc85bb0f250fde0ff85f4875f17f408289ca86e70c3c1b643718b9e20ba1a1c05d00bd010e1b882d500860d0c09a801501aa07dc02e914701fe105c2e184b086e304ec1a1c32110a5010e0218049009e31ea021c011008601240d8871f009e148a1a0c341157607a44b2434183e2362a19ac25d00b90c0e5a6914d082e0582180c5611a6e088620b81ff83fe011c10d816107760f04180927d018604ec29282211cbd0c060ff81610782011c180914d198e2dfc61e856f0b010c060ff81d50d4205841dd849106461112144c5f10dc907fe07e83c102c1062647782de81fb05841dd818907923bec4518097081e030c20c85f310ca005402687df1142157c64580fd04420cd40ff422187923bec4518097081e106445780c324920134450927d01560c1c8c982cf11b209041918259083217cc2f4843b0abe3bec0bf85ab002a0a244a98221018e379c7699401005e1b7a110c2bb0602055c6f18df704421452180cee31dae2bec76742bb86e637ca144c43b0716131405184f909ea1e1c54683f90ee21bac2f3814906864f8c07742359f66378c1298f1c83ff0b7c45a82cd00c2459c6064189846a17c42f980fd02c2157c0c4831f06260c848a682df116a0eec15d8015283a148c2ce88531a1a07fa0c4c161046a17c42f980fd060e104418182cf229a0c54191825905120eec0c44289990e0eec2af81af158a13e44a09187068106268a6801500a60a2446c855f06e206244a989a709850a262ce8e01051222b4326830086e3321c21d914d00a6157c00a84c51282461c34a83010f0e0a2446c890b135226bc27985e68513167414488ac868312344c08c0d0c5d0c0e0b083bb0abe08d42f885f301fa005445a8303066a0c9c0c1861f10ce148a19ac2df0be217cc78b8e5b06e222b2181c5f10be622d416f855f062a397c15dc52310ce15e4206426f9cf2390c73a8e6b1802320a11ac1610a8216740b0802b06464534291423385e608e207ec0fd0463030c09d8217a4fa058207ec21701fa17cc16a801502c2157c1188c110b3a148a118c161267604ec1dd8051108e4ca420882d50466491c0e081c3091a148c3688a3d215a12f4118423382c2157c2088015064e43b4291859d0da226b40ff90ad046a08c607b8d5c81fb03f40b0421785aa0b441208315091e))) (q (q (ReplayFast.packedGroup 6 0x345c421806b1141128e22c8541086a11d4a4784a28a83116479d8613020a1202292c63712f1143e7b384590a1d14661f283ed09b20eec02680a3005e1464846909102ae154c3244519809a028c1cd843b1ff2143e083802f02ae11dc752812a89b339447508c870782461c8f183bb0876368c7598e3b1d523af4083847707461bbc3f943d18882504a088c11107a23222210c64308410dce0f4837289ab001461d43d386a20f4a1d0c62727ad079e0028722831f063c1d0417382e638420a4c1e7029113468ea84cd882e0bfa263c0150436011c35c8d60847b08f429b82050a561c0c11b44c18eee0b821c1c54b070512568848a9680c30054030449383e61f8223cc0f50fed10de00a8b5c87971a541e5442f83ca138c05b911d22811086311872e87970c8c88c43898abe2aaa1afc88705b90d761fd841885ff024469b427fa4fa01542e14221848245320edc25502b645aa0eac0411ea9071e10d804725ea019403488b881ff03fc33681cf03aa021420b81610d72071c13182d9043611f40238e630bf24f442ed93b2838f073c110846f082e058407f94cf09e613e426281d50d7210442dc80150b76076c0e382d304b60abc5b1939d24622f248cf827e844303fc27981cf03aa16e420b85bb02c2119417082db04b61ebc0ca924083ab104420b8161002a0f0c4a186050be215ec98886e481ff073c239813b0d7251d49b681cf0d7216e420b80150b7605840ed86750c9603fa0e7c1c70b7616e435c8015039e4ca43e3822127ca19d4a67864b0c9a03fa0e7c41703fe16ec2dc86b9002a17c41e082670436011c0e7846d0cda2a4473f41cf8436011c300854708fa19344f682da838f0bfc0ea8417018613e40e781c703550bfe20b80c305fe04ec20b8cb501850bfe20b804d05fe226406184f9098e52e217fc41701860f2494385b90b7613e464586b90386067c17f8537233a11e217fc0150af10bde02480c0856f46fc17f426d8186066416982b7071223f416a81a505ee19e409d8c8704d90cbe01480d10b8e31f41e5426da2c22c3c1ad8aa715aa0cfc13642b7800a0b540cc819f065e0854098813b05a60054024879703ba0adc1ae850f0052096c1138d8f16ba2c2434e86970c16321c402432f8e16017a17bc2c90ac204c40cf8199034a0b4c16a8015000a18dc197942f021a0d7c17b82ff0a1a00ac04b84950d72365c26c435f834a0cbc08680491eaa06648fa942f05aa18dc8c98131033e005400288490052025c015813b0d7232a46bc930f09163472197c2d50c6e45840cc82d3071201247aa8561098e04ec0d280151302303443e918b03c62cec5368ad3154a0cbc5a0435d8262067c0cc800500921e5c15b850f1bf10d6e6078895117d09b67c58fc91fae3f4422d826c85ef0b5454042f387de16fa172c52b042a08ea15bc849274a52cc3fc42b590d613844c1428b834a19e2116d0ad086e179a002ccd1000a08b471b4005815608b46378cb103aa011c1458c3d25f233442ac8ca3195632142fe8291199a170c16a865b194e18541728004851708b4658820b050e090402e85e4845b08b41af835b00ba49a4193805e845b0f04116804704360b54132422d8782498402341d5882e1a9434985f50d361a4c0e780491eaa030c9608675098204ec4c0918b03a9076628f851904aa16120d6c91723a249b40d641c1809a3d520d8c1b1149a135450f41b1899213420bec055011a05ae8e880ad02d6005402a8417012210bc2e08d370d76166c91f91f527ca03fe07b919f1fa1035609e826880ab0054056808d082e03fc06a856105aa464c217869300a9035620b83eb1772104c5d680fb01ea03fc8a380ad02d6043400a808d01aa0c9c1af81b1283a4d3c0e082b505da0b0c31d817d0176356433b83b5077639320bec0fb082610ec04680e9257e301c0be83991aae109c89c83b90445070619382d11b5506c6193835f253e30cc764416ba7121d2a07fc637228e005405685ab011a105c20980f501f62ee41f58bad01fe15848c98213059234dc217821904ce4734349816b05b6200c09d91f50c6a43cc0d889af01ee3f420d8d3c3082e2d5453985d1215a10dc8f7416b822e2a1411682f70c7502b605686370cde495c27c84f3098a05ac0468417059615844528d370382467c2098de7214e2b248fe8c7682d702b431b866f24ae13e404684171f7205ac2b08d370382467a0b5c0ad01ff023416540ad81fe086c023866d0cde11f427c84c5087616ac32d808d082e03a4183813d015a513c91a8bbf0c624b0c31990bb047218641c5855f08d2118c8a6833b00ae4afc0d8867b084236a49e182df056e05ac0ec82f306ba3a54145868f0a9a184424487db1c722464860448982ae1922179c39f05e50d761a589d30926279a179cabb14f225541fc81430e560b9a056c21b008e02b4179854504660c9c95f81b084ff252413a91fd159103fe20b83eb09f2196c04680ff04fe099a0e0c35d22ce07040e586c123a109fe046813d06be0d745f992f319ae0b3413282d5036733446558c851946331c601854d0656434a07fc1b306860c1c8a384f9278619bc27984c50b56023420b841304fe513c1e1914d283a13340b580ff126229240118a2884ff02340d98343228e0c9c1b2835f0d4e0bbc1e18469229a0b7a0d9c27f03660234133427f8686) (ReplayFast.packedGroup 6 0x40e00783d11c62000c16781b300ef1534717400187a2379c00f83d1001e000c16a8077020e17f432f81290206000414d8d988003197c2a985fd190e461c21d86791b6a06bc1488615006a0ebc4e887d51b22368400083e90d8e36741dd86d11b46163c6cd41038006041c00f85fd0cbe04a403b83d1020605fc0c588c1023e461c1488ddc825300f42308300823f23041d54103820e01dc00f83d1000615c40818cb1023e0eac02583d10406108c04d8b75118214b49bc81a315ba149a08fc65f0aa6007c1e880031c3a117c0c6410387a2003c2b18423041d01de1e882cf0636007c00180770ac6321c21d8103020e154c14886150faa1df401a811f0846375208fc01f00ee321c21d83d11b3e2e5c1dd8d9a806b00d40c383ae820f0f446fb410380ee321c21d83d1059e0c6c001801f020a197c7148107057e1c9c3c18102820f197c643843b0ac6000c00f810507a20cac1a48de10846369c01a812d0dde1df4081cb970776388a03bc3d1059e0c6c001801f020a003c16a86591b6201dc32f8e21007a0e4c08d874d0692444a03bc3d105aa36c4167831b0006007c08280771c4200f41c9811b0e9a1c941a282be80ef0f4416a8db1059e0c6c00f80030522185486987db06521d542748e1b1bb633f46cc8b2b0845007e1678fb707a2003c0018303067a007c8188e030a9a09fc80980bd06a2473a00fc33d06060b3c7db83d1000607240298563190e028c1dd843b00ee37f418d8dfb020e314423b801e80ef0724643843b0ac6014c1dd830301460b3c7db833d0cbe000c017835d023e339c671901702ae016c30887d50fb61b1c37a86e1259e340c081812900ee11fc0c281870c7d047e1678fb7023e000a1aec11f204d07261678fad059e3edc00181c906790c0e181833d859e3eaa181c2cf07a2378c1678fb700063ec4330845f02ae18448e3845284ff014c2b180a30a9a00bc24490288393197c8e741b39c0638546ef85fd075e185486b90ca831b24f41d7802f1bd1003e0ff84cd001e06348c990b51b2637541478de6831b07fc0c684cd082e003c2b08003059e097c19e85c1008e2ec46588ba9171a2df45c2858b0ade0dec2ac8666831b105c1e0827f2299003e007835d02c1003e007817f06ba0b3c16a818d2326286c19e418d801e01c416a8916801f0d7403885610b560b3c16a8203036610a4181816101d2105c0e485c10b862ee48b684130b36003c8a3901d04764f0c25189b1135206344d7917b0b9e0eda251cefd198a1942180c5d5195d06ce8c98301059e0b54061833d0186105c2e1865b036510a6038842886bb4534038835c885307fc5f9833c80f3016c03c40038006128a0e4d1ab17c210a2001c1c905aa000c0b08c030679000e0e4800306bb07fc20b827f867a09fc5f941c9839245340b041c9a3260b542668ed31d960a3c71a400384be453412f835d05aa3b8c16781c91dde3c0478486590bfa509c93791450faa000c01c8725057e38f486583291d9a2cac89241c9808a0722251c35d05aa3b82211cb7525f20cf489243d184be01721aec2d51da60d7416a8ee3053638d489280071dbd0d7616a829b06ba097c6018e35027a2dd21aec2d506ba3b4a1d5ce0d0522376a1bccdb71c0638c42b88e1e85e30bc45f8415f862e057a1aec2911d95088620b80ad0b85001e1ae8ed50a5a152422a80070ac23b8411087db0eaa35a4657838d1aca36b441683ef1db23b7488883bf1db6002c76b4221800e1584770835d1daa1154110400786ba3b5422a8ebf193e1d3c3de83791d8e001c4118dac86bb158c75f83bb07823b5c6d681118ada1602003c0071d7e00fc1c590b1193e1d5c38a9337066a3b42003c38b04b6023485883bf1dae001c11090b51dc1001e2b6854d0faa1f6c3eb86c70eaa1ef4657857f0222001a110c6110cbe3b4a092c02d024a1bc436e822100f90a3673e846307360044009853c82170eac28f87ea819f16ac067820b021635fa088c5e906b9042e7f883e51fc2401c1e084a307760f4422c80cf021604442d9828d052e108c4508f9e8847105c15d8ff908c625da1e8c0cf07a211dc7f443d188b2155c08385fb08461df42da87d507a1128e0858edf0223013408843c7809a119c1cd852b253e1352085cff107d23ffa067c10b1fe20fa41f290831eca0f047158c87087616ac40d80cf1e2600bc0ab909b0cf2154c32f83c7083e0b3c816441f820a17f498a43c79c563c4c0ab86371319033e1f483e521060f0471583bb211e016c643843b08ce426c84b85530cbe17ec23b80cf0d8e1df41d283c7083d042e7f883e502163f82240c4f909ee4f721d1c17f0185047e083848118a1042e08583c11be5042e7f883e507da1364026810b022311a400281a5022204fa085cff107ca0fb426c804d023e30ac7628203230e0eec7888f0b08ee042c77682cf0746122c440848d0d1a1a5434e80990136025c0e182c0874718dc77b815b12fd042e1dd8f0b230e3c4423b8c8708763b8c2a98ff102160e8c3ea926e8857189424590ed11021234215868d0d2a026404d81c3086e2fa208fc5190ac6047c1dd8f5a823f0f941f684d90a32158c7b3845900e214cc2978549009a0e742878f6308c6128c2fe8f3b023e10d49ee85251a2e210c3108cf4894701c494084a31ecd1496940852518c616ac08f843527ba)) (q (ReplayFast.packedGroup 6 0x104c02a8b2d16424a1c23093a718090ab602a927c837b06cc2e180c3036e4a1c27b83c91eaa07546618cb30092012c5c08cc928360ab20d9c417037a030c6569249082206ca156c823187d06ce28585070a0a2eb45969287236206ca0deccd3099a026c45194ad09a22dd46598b81187e33240248c0508c2208a0dbc6870a0e06dc0de86810a0a2c34483851716b50aa6285850928dd09de1f283cc841b125c3228a6883e30174183805e81d710cc21840dd80021592040c32128d9008e04083bd01ba07c451b802306960cfc4ca89ff0c9a497426688c31469008e49381e9082e28cc50c802301d507c6518841714660d342d8857d01d7104c51340dd877a07c4075820d04ee2d0c1a6841301b909de10683bd03e209dc0758413055a0d3426982a8855b47f42be8d6b15d909de20b82768553105c1a6897b061e09dc893420d841a0ef404081f101d6023415485b3055a0bec20982dc85f70c1c80f830885bb03ac89385cf163e2c8424c896c855b1adc310944b00be080c183886c8553083457e827310dd08361de808103e20d8c4a5841701d612543a287b9160216cc1068413164909de2d9933483e3105c1de8977061e2cfc996888f0c4207c460f8b4683e3105c42e8afe831718b441240eb83e207a44ba408786ba42f2040c4a3077a05a4040808706c6105c0468413027a4f0c31b932d10e229a206ecb2100462bf2043c0d903e6021c0468413217a04f405d8717044e08a41ae8d590fbe093408b82dd190e1812043c0d902de021c11480dd0955021e06c82ad04ee37042ef85e30d2e05bc0f98339022e021c09e86990551020606c83630762370407585e30bbe1bcc17d80dd02de1a641db818b010204f217dc3630de6036438b82fa8763036411483b1076e02e417d43b783e6350c25583b70eea04f2255c1f31a862024081811700510ec61a583630de60ec43268193099a230c4ed43b186960ec20c5c0d91b82062c15644a3894612ac52f44a3877a0d34537834b09462682255c41714d60ef449a81e90046104c53144a390aa0ef419f8a570646244c32684cd2571124e101864b06350ef624994cd077a104c1bc84a3158512a62d891ee8947105c56885cf15aa254456781eb0b0e2ad2249cad302ba29b2244cba311d911fe1918f4888bf2f5c0188bf488a70994254826885e30fc46348190800b0014178442b800a10aa226c00515090b0600282c0813f001404f432f800a0cba214c0050b25035600280d4835b00140d64407800a101a206c0050819108e00284aa866700141994289800a0a2207ec00501f904f6002813c818b0014062406b800a01aa20fc0050995039e00280e68633001418c441d800a347220ac005199d1026002840887f7001437d43f3800a22e21dbc00509810ebe0028a908757001439e437b800a1c6208bc005022d0de600289d686bb00142494349800a2daa19ec0050b3d0c6e0028838860700143724301800a2b3216fc005180d0b6e0028be4859f001442442bf800a250214dc0051081034600280d0852300142cb427f800a1a9a126c0050d3d092e002867c8493001431d4247800a1802112c0050bf10476002811c84230014286420f800a1072101c0050829077600281dc840302348d441d7a552109c25f41c9800a06646a1819f01a106ce5438a9f067e2b2a0cbcfd51cd20fcc7e4418d9e5a0a5c802418b811a0aa20c3c0910b8906162728196825b0e9c55d412b800a0f0407e4007800e3b7a092c24100ba047a003c0071dc5047ea0e8125023e09541248f78824b50746e68df30496047e0009048820b4c3c87691be82070b7c00082da815f02442e040779f8a0a447c44047950625e201ac5db249d007e444896e800b007c653800119a2331c61e80051806156c01d8047048e08443888c570f6a32fc36792fd1945001661e8005198e2f0c01b9423008d007e663801f194600d460192fd197e011c125856f19a217ec22681d6806b0014169888c803f011c1128cd0801f00bc72b400384aa2f72000c003000202bc00f8937006a02bc007865f003e17f400181291fc2000c00f80af001e154c643843b000200bc01a865f00ed003e05780030002007c49b800f200902be081811f1fca158c01a80af08460a447ca40af8776000c00f81050002055c0178c87087604ac37786c7006a080400782d51cf202bc8038fed06fa016c68186c507f6024c3688ff4815f04140ab802f190e10ec09586ef0d8e08040c38291024a3e8c7d4837d00b652bc3628fa5015e461c33c8fa7035e130a08fc00f2011040e0018001003e041400782d50716040ca1381570cb2468a081c5550002000c00f810502ae115c8d140359fae000c00f8001006a21a40819058820f093440740358006000400f800f006a24dc83a41038002007c49b8002806b321c21d8553003e000c000802f006a197403bc157083d00d61dd8c87087624dc8378035020a418c3f98d77172d00d68c3906a8003007c1e8800f000600047188e150bfa00d46ef832b21d61c943ea8d851c5d00d600783d10002385400182cf05aa01dc1bc80351c5d01de0bf81871182369201ac035003e003c1e880011c6217f470a80030ac6461c2118e271b4a353c8e38d84806b003c1e880011c2a38c400f8003059e0b54716845f031619841bc85630206108c6d280770069) (q (ReplayFast.packedGroup 6 0x5244a51845917ee044460c40af8006025405783c1190e0eec1d28107175651dc5ca4107836e055c6a88c530242524c5eb40af812a041c23181bd015e02541dd8cd3290e1e2c3eb87910e2a2f5c3c687bf28ee01546a58d5318a6320400081d919fd02be04a810708c606f4a3b80af00aa334c2838505172a352c6a980f90cba0dec6a088b30c2205fc0d987da837b000c04a8c2d077635440db83c1175506de284850502ae0e041544107820e01c404a8cd3077606da083c095020e0f045cf4107812a334ca3f877d0faa0f0408341218a121414250410799a617ec0018bab1b0a2dca001c0030876041a001c00301f603d41078095009a00541cd93a7080e104c29680b9033228fc1ee832e820f000c04a8cd30a161414a4387890d8e1df4a3f810708ce0a32001c0950782000c66980af0217106c22081b6815f0eec04a4003812a0f0400186c7077602bca4b8baa815f025400186c7020e0eec136805519a60aa46a98d510a1214149818c53015e1c4c3c7849d08a24c1c6a54107812a0f042848b9f1ade4b3c1dd8d468007025413683c10e1a000c5cf94951add000e3dd870d012a0f04026805519a6119c1cd83bb0a92042c00180af1b06354c1298bdc800702540268467073615241dd826d0242334c1ea8c530006041c5ee8c47186e09041e3410b97562e54a3b8451260e2e92057c29717ae348204accd3012a042ca4c80af021706f41de809500aa334c0858033076e075413b83b10656359c1f182dc865701247aa4277812a042c0de8033076e0ef40ea804900aa35f413b8f551abd0b766698559072a1d4c3cf80550a0e14141d884ef0cc2348a0eac095021606f40198cd3065601546698c27076230ba085c3bd012a024c02a8cd30a0e14145e98d3b1a661974085879b03a9042e0498bd319a6015469d80951a6619741de85070a0a042c0eac3a309e1042e02a8d3b01262f4c1de87a10fb6042c13683e48217334c36380551a760254699837b1a5a06f428585051826042c694840508e62c82085c50b0a12016c08541bd877a0254049805519a606f45e98d3b1a662e3c16e837b03aa34b21bdc3e928e10b760de8095079906f6669845507920ef400a809500aa06f46be8ba505ba309c1368c5f007e09dc6af809d070a06640cf813104210b7604a8cd3007a0efc6a582dd1af506f61bd83bd07920154669838d185e09b4633803f03790e36669855907de0e321eacc2d04da31921e4ccd30ab20254049805517de2f9c1f7845b071b51ec3cf875307190ef61e483bd012602345b743c987920f5402a8d3b19a60254699865d0c221f6c3c78431081e33e2218c5090a0a056c250440f80aa34ec00083e59a2231321eac09507920f36a4c8cd2876315641d843c999a6115401981bd19a50ef607c8b80876f334c2ac809300aa2fbc5f383b187de103ca3d428d88262c8204accb307620a3466983b7012a01240d2930723f22e646ad803323cd025604a8033007a2dca04ac09519a50ede669845500aa2e04019832b04ee479c6b843b1851a03e4960837b19a611541df83a5983251dc616437b86f6334a146c09319a62f4c1468bb706f700f423081bc865711842848505290a35a213bc2770eca4d02146c093051a2f8c0498bcf19a61124a3f877d0faa024c02a8bef0aa6312a146c09308ca0cac1468bde8657024c5e784650a0e141425784bd0e0e2f0419b8bcb06562aa2146c09300aa2fbc28283e5015e2bf20dbc50b0a1206dc3af828d07923542146c5090a0a4c0c24e94791a8d06de284850510fd024e049805519a606dc69d83bb0782354c6c18baf2606153436387bb17ba0904129914d18cd06de0498cd30a1614241bd83b119660f046a88bab00b60e943af875d0f021e343b38cef1ac60edc0db843b08821144a508d6f1cfa35ea0dbd47f1ade0a340db83f51af50ede2848505185a528c24f43b1877634e21bdc09306f60eec659437b99a6024c28585090a0a0dec69483b1093a1e243ac877d19de51fc6a08d47051a06dc1fa8d4a8763334c22084511a8e352c8c3829918a50dee2a9850b0a121414981856d0ebe1d74363878d0ece1eec24e8cef0b0a10ec22c844108a209041d883c1011a304c699837b23090ec612083c3229a0a6462c8c5f051a316a0dbc5090a0a0ec42098411036e2c142138afc8763142c283850915de2bc42138aec815f1154669409399a600e404a405580aa2f14049859b015e142c282841708222bcc05a88fa8127334c04983b10ab2183465d409588aa06f2049c55f00aa334c28585050776024c1db859b067617cc208801518222cba049c3bb0abe142c28385090a0a0ef45ec8d5101260f3424e87890f161d643eb809507aa324c2908d450cb642aa1e6c43b08b24cec60c43bd8782142c28483bd26060f261d2805b17550ef63af875d0d8e1e343b387bb012a33242b6854d0abe1424282849d0afe10ec22c85e9267634dc5ff43b78a1214146b18d4126061d7c3c6849d0876116499d8c1c876301545e985050762058431b8909016a2c521d8c50b0a0a105c20985c3147e09cc59743398be619bc2e143098be24e3a0dec5090a0a06f217dc559195e45143a7851f219d0b7665790f9260506f669e8cae83671e84278405580aa2eb420981bc80ab06f40d985c3055a32cc0de8cd30366170c28585070a0a) (ReplayFast.packedGroup 6 0x3720d5c9b70d7e513a0d0c4c503a2075c21386290c9d066e31b89ce83130624a6781890642273a0c4c189082227120c4c189139e1af44e689110932272431092350796080a0c4c41711be03344e689b70d6a264c15c891082db3f8c3998fda82bf1334901403b8076220c39887110a3e1ed46c24131847a049208fc4e11481034620b8130813b105c06183bb082e02740b080d1077e02549c5815f06aa0ecc08f8453062a176c64c8161002a05b495c922504f215942a3416d82c2322c9fe8b370205047e04a83bf077602740af80d124920c9c78b811f0226214a0afc001013b034420883bb077e105c00a894313e647048df815f0022025c04d809d23da0414987848521e6107c165847327ba0b945a5415f877e105c06092d500bd034620883bf082e0054068894302be072490c415fa37e105c1368097013647b41348b5081a30eec04a815f082e058413685650226067c0cc80d1034a00540e482d101360274124816d031220942b283b30bea1a2c11f8c42831312141bf416d802a1764242876882bf044c9d34095812a336a0a9c0ff130104de23486708263004c061412985de0be41304121802a1b4a086cebf1dc20a5c76940e795c6256424c8ada8007000c1ac408980061bb2037c003037d019e00187b2806b0b3c130401b80363174791401b807e00ec76a401380de02240d284f9006a004c00d8c7b21420b4c1789385136a230c534401b80ce006c137806f0cde19b427c8067002a18dc2dd85b9104a17c4180401380de13e40338013190e2832044c08900ce004c17082152722039c03786b70d1a006c04484f9020612040d540e780ce18dc073806700de13e427b848e81cf006c044802b003600d48ef806f09f2019c1708c87020612047fe8cf10ce6092c4da8c8b008e3182044c06f09f2019c00980150d7218dc17088cb042a19b42dc808906022092044c01300ce0b8410a806f09f2321c08184810c6e00548ef865b0da63ff42fb82c5008e3eec7e381291da101be033806f05c219e40378089006a043400d942f035e012c08180e70d72322c125410da4ba4ad40d740898cf201bc009801b002a52e41ff808880df19e40378067003604340904089821a11fc015406f806a019c009801b002a1ae4a3a81370bea16ec9188153009e09b4208810d0cea04c4854903f092608640b680891cde01ba0a9c6b90bea098c1348ca900c6181c51641378be2308a090cf49005500d601a8013002a19e4a178121042a0b2415790a904560ac410c86750d7234da090c067002600d4a17810d250a19e400d82e105b204c48de874b0cea1ae40154035803600d427c8067002604dc09088cf056608ac0a98ac502be1ae446583af1cc5057e20c826f19ca244c4be41538026006c09b8215002a00d409088cf056608ac10c822704520ac427b81a105a610546a1841d04f60c042a386b9047e1064242889a826f006c01a84f909ee019c009801505c2530409b87970342066c34686b92512243420c9399049904de17082d90f2e04dc20a822505660ac40348227058d04860258c8b05922dd429f933f0561019e090800100ce31ea090c15f0242040c0a9801b031213e4240802b19ca06ae20c9399104906260a9801b005619e20afc8cb002603fc00d82168243048414585288243048400d816082a70c8c009412182764cea06fc19902de0f7a009c0130685019e00d81fe8027006c0ff801300cb000463d4013803601940338013009a0124025810305c246f40b088c323be0c9a033c01b0686037c27c8067042e232a033c06702060d0c00080650036039c8ea93fc81bf019c08183430002019400d867901be039e26883eb0965037e35c8c8b0311019e1a1801b02a5019600d8015024207340e281d302be019c032841f0355019604b81a51a860434032879480cf057c0908097038a073400d801500ce069409882d10f2e043406f80e680cf0c5c000815f0242025c0e281cd002a040c59a81ab05de0b0c27b84f90052019c221415f8242074c0e281cd23be012402581031e2e06ac170848102be13e465c41218686006c090815384620a2a090c01b02060bb41f981ff0cf1006e20b81f3024202ec05c80f5003600540a98813036619e4081810d05c20fac226872f232506ce09080f9027a04848ef801b02a600540f9936b03660004a5c80b901760434764812513f906ce00086b7062e06220a9c121002a07cc00d936b1ab20d9407a80b9017603e407491df033204ec0e482db059e0ccc0a98001081a19e435b927d2272049418c81e30445054e0908015033207cc00d936b1ab20b3c07c89428037048405c80bb002a03d41f9866b09f206940ce84170956040c0d9801b237a13341288152836704840d284f9017202ec00a80f507e619ac2e3819d0956040c00d91bd11862092090c08d03590446132810b8002099a083c56d1ee902be0b88872812b105c049c1ff0c6d01562a783928007334c0498095000601545db80af190e0f045dd8bed16de2f5c389878f08b2521a057c0930006025421d83bb17b251dc5f640558006024c02a8be3012a334c1dd83c10215015604a84670126000c0578bbb00aa0f045b740af990e025202ac09300062fb41298093000602545f68cd300aa2fbc2a983bb17b22f7486c82a8800702546698003015e10ec1e08c870776))))) (q (q (q (ReplayFast.packedGroup 6 0x16c4125894d032a25ac1a6819512d6259426e895f098a080405593e48403092c4a6896524721d0438e820104d60a72100c22b04a208fc1258341129a25940898967087a25748f785d1040109460ca896b12ca13744af84c527c908ae0898967032a25ac2d8824b06822534089896704a225742e7822b18e10946055824b068225344b2819512d6044c4b391eb12660d3438d8897128a1d043db92b72362258a125c965032a25ac08989670496235c69a80dd28a225a2125c19512d6044c4b389650496091c1c380dc84970574492819512d6044c4b389330fe21f9c3e48945223e104c4ae80d31a560aac49d424786a2079427285b109521a0c74d423f832a25ac08992cc845706541a6896a840347ac499419592d2004c0ca9147129a065406e8113069637fc2d58413049506560ca89450026037432689651bfe1d2c07e8161098a209ca36894c832b004c06e8965032a257c26f811312ce0d148f888d706f2125a0cac96501ba512c6ff83450e96044c4b384c5015a47c446b414581fa0582089c113028a0c844b441458686044c20b88d7063e4db4013896512d6037405892b308222572089c1130fc625a2089c965129a44243a387ad0d6a105c46b81ed022642b453481450a26205c26282b5084e18a4115839708d5051608990ad12ca253440b87e9098a05142eb82891845051608990ad14d21ae440b85f50d72105c07e830301fe16ec2dc8161032a0c0402f82012045044e2c88965129a44243a3948b10de48d44b086bd0ef21d0c396823f098a4b6415a931f0c6e4e240a2879902260e448ff893b07320e5c1e2919505d2104410d895d10c242e4499423f8e8e1eb44a689650d6a105c46b81ed0a2508ae15a823f25b101ce1e0863704c20f041158c87077618dc233824700e642b2123c3c10456321c2348467077618dc07e90ad1a2e122c13a91a5048d08ae31b822a848f510458e422b84d20f8451141cf89d60af2095c477045503f61e0816b082e04ac07e805e825709440b5801507760f042af812b04d2250c643805302a6073c0de824704de09dc21590ac84ef04e4856426f878204ac128884704c30c344b4412b82d6105c095425182d6105c1e080fd0c6d093600084528497259c4ae894d0afa2592124c01302b2170a123cc0d10cd057e2a7815e841f105c10741d983b20fc210ac417042907660ec81908343068466f8dc7005a391a01bc2471d3e00dc7a94247807e194a11fc64f192106360c68fd283b31b442d38408831712d49864055971201520afc5ad24fe01520a8c15102be407c015415f80260054337866d0b7616e407f87370da61dec9e883a10426075a0a8c41726ee005c31b8091271e004c056827f02be062c20b815104e9005e04980170cda005431b866f03b217c41e0847d0606017c07f8824802f08fc2fb84170026030c337865b0be2091c00b8fbb1f8e2164733423f882e004c0618e630ace17a47e18fbb1f8e399c22a8039190508f62379241020508c604e83c28457197458541b184924f84584411f8362287408f8a46822f0b84081811705da0b32112cc170447459452684e7146108868cf844e842b0244184863702be05ac2e1821501f602442e0859b012645ec110415188722e0c0798305129103ee046805f082603ec009894305961814987804b02a20b7a110c4130b864ddc00985ab01ba0d0458c8abf06961bfc52e8c70842b02340b583c282eb1244412416b8782170c0ba8c8702d605d4000826e82d70ab40b541758b8604a40ff82ad05fe148a094c3c10595024e1078093099a0884048833907d6170427e859b236204a410a81031cb60b3497d8175118908560948093011a04f4000841301220c2419c82bf0442083c9948c8f0786151479b84ce8253024c266820f044213f48d880910b82166c1848339057e00541f58bb90b86023402f8215191e088c1098128844712b4610412980be0b6409488e0842b024c1078215012217042cd8bb9011a0ce4110809106120afc1e182cb0206088c24184348447017c10984fd002a024446293ff184108561109329190e0b82049c0930055083e00985c283e312241e74105a37e120c08241d98782250a0ebd3cf086a040a0eac5db082e1af41fb8636839b0d3c23d41c989fe4e2c22e41bf84a6117a0dec33b039e0e22084c109295d06be0159010818b4b4406241ab848214ec8e982390249068601c8033007e36320b2c24100ba0c8402f406d8af601b414d415982ca1f8c1838027002605640d088d082b307c40d583070fc605641348b3304d2022c1318015037a1cbc0d782c50042209409d8a0d1c9906f617c81af9c120d7a0acc1af02b106de87983b90aee0ada0acc1f103560b8c12085e91fa63b4c28a87c30daa056418841af860e1f8c0d5813b05a643cc4124165835605949c5939482cb05bc0d581f1060e4e540b294f50b3208bc34c41ab88221f8c1838027035e105c4768013129206cc0a48015181a06ac0488538835f004c18380270fc625240d9841702924e2c0d788ec83671ad472041af882206ae00f80cd002609d405a880d0dce1eac28984c5099213845758b61242e47fc44f81a1869a0cfc558419b919a27520c4c1d1181a2d2a06ec9cf139a06240cd89110932272424d89c701ba20dc3108307183e06843f481aa81bb18841cb8c1f0b86) (ReplayFast.packedGroup 6 0x19ac034929f0b8e222c0148535046a040414285fd06521c220e0c00d011a0b6c4018dff052e07020a5c08d2821033e209800d011a1b44a0840518416033c2d98125040a0eec04680bf057601440a58a69215a0e5c23381ba8297023405f82bb07763fa409282050eda00349c4813f092e119c2348ff91aba04aea24812a827f014403f949f029e052c0e9926d08ce0d7409f40cf8776023420b81cf019e02fc58c8b130576126c24c8023192a2c1a0e7c413001a1b449b241c19faa3b4c42f81fc83771234215926c835f12645ab41ab850602ba0d3c1a7019e0da20cdc1e906e106666fa81571dc1061608a8d2f22dd05f620b89ef06962ba20b6c08d027905860568d4501fe017a0a2c43505b103ce0d282d681df212c59740e78292241453980e7045a4f8c2de80ee81a7105c2d980f280472d140768b3f01a62764271814501a6276459f84e3004623fc059816101b60c844bb90c50d5a51b45a34161907a2d120a0c4e302c1034e0a080d3004623fc59f81ef06c6196c56880ed168e08041b587b082c307bc29840d381a62b420a2c82715a1034ea288b448047051400680ed12ee008c59f81eb00262d1c19884130d5a13842898b2320021e942e980d309f6447c0dd82a3154609ac8d84145828a0c1c31b8b44828b051456894cd26590516447814506f22d120a2cb3f13b206145a3414180262d1a030cc0d1a8a269c43d806081db020441e8a68810302fc02e816d14d228640408ab5061e058457e8ab522121d1c3748de5000236fc0a088f7028a37d414c80ec8283105c006814082c32bf435a801301ba21bc1bc920f11ed0206534816101022c0a0b0ca1914d2533435f8161041a18e40a281aa82db29a450c80bf00ea23dc0b694cd156905b650c8125143202fc03a88f7082e2bfc11f873f223e008c10d91b508262bb20b0c65b11ee286402e80bf00ea170c0a0c3311be904c67c78e73051e3f4208fc14105e605b206dca4f1492047c52886ad01b623a40f78a211366009405a820102861e9c4cd871d0f6e04c414e92a5240a09ac52191b11405050e27281428263514487e411f9492293c49682731475036e06d8a1303ee0dd435f800281b70d0c1838a49144200943f440ad801a07fa049c6370005003610a8bbd228e00340be8bbc801b2ef40568093099a083c08f9101178e105c1f58bb9011a04f400085ab01221704209859b001a4cec64782d1078606bc3ad918d05420884011400d811a04f420b8f170a4600340c9832d283a4d3406d40ad977a024c1078365082e2ee4056827f05de18b4081933b191e06ba08fc417177200545de80910431024e046811327122ef420b80930e9503ee2c482e080971744638400d801a37fc006933f011a004c08f813d01aa012c643818101f60f0a08fc08d00d6017a006c08d082e49f41e1821501ea024404983b3076a0c1c09e83eb001a451ca1a8013047604944c740af9aea281c0e740258262004c1118131004a1314057811e804b04c426281610332138408f80251422239c20882fd14510096524825711ce04ec01286830381009650881ed2876449c21f8307004a066a0e0ca11069a04ec0fd8a0127ca48340e085a283f7284435788e714222924a1c873f0e6a17444fa85c90bde485a0ccc131098a047c09d88b1084e11b20b0c11f044a04c4262817103e64c02098c929098a265c325874b0005043e120813081f303e40cf8199059e005410b8d4281f3043c07c83c102c209b412191c5021f03e41368265021d03e608780f90279043e00a8199033e012410b825105b6043c2e38029059e049409d81fa84a30bdc10bc13b017209b404d821727f9092e20b80c304960004025841723aa0564660424b882e464c1208001049609b40ac8fbb1f863b4401e8e8905f63f1a125d14d0482000420b826d07760f040618c8702b205fc21d800f9da23ef46f2805b001d051e0a382688397000431b40058396001211fc6b306e508ae29b842c8413081410441e5a85e254a0d7c08d112106562a790f482cf11548a2416383ee140a0a3c1d5028d029619e80a4822704f41934083816a02dc47140038006292a037c08318e1000e08980031be2294c4ce806f149e105c47581438f0a4a9c0dc882b0f4d01be0018a53022626741a8910d1445000e089899d0006138c511400380de000c089899d0286209c0d78a148287000c5278113133a050c3d8881e82871d2468f9147142901be5028003149e044c4ce842f1445000e089899d1446138c4138a1500062914497806f093628d2037c64b09e62062001c41711d6288c089899d09c602c40b3800302c603342088a2a8007044c4ce8167094e105c4758a2309c6209c50a80b10d7207941a28a05055624bc4fd83570286000c03789f7019a176c7728a2b2176226a089c113142a004c529834d0455044e0898a23032a293c427884d0cb616d42e1823f068e281415589fb22c20004183892f03d6050c2c382010d0a1a0c2e685cb0f521eac332872d0f720b9c2f585af16d908fe51184e1032a293c11f91e511d508fe51185b50cb6105c92c4195832a009a115c8351445080635693e8832b49240098a5314460c1c42e8a148227004c52940bf832a25ac4b2824b129a044c06e92d9017d044e0ca896b049625341a68113049625348fe8964822706544b5811312ce)) (q (ReplayFast.packedGroup 6 0x34002808d1bea000c7f1802501d207dc06b805f00020c4c0258f2e805300140128003011a03a4014803103ee057402185b106de02b400083131fc63cbc6fa80d700971574a0482371ef5010e002841701b600c40fb8025011a035c092815d03ee4bb411b40318052009420b8043048e0d4495384e50f4e209c3b587b700622af474d83fd016e18f499e940307f1010e9e18417008626fc06e85870b9e01da021c34d009647f2014c005004a000c0148051008601b448f89c3061e1fa4262849b0932277402b89de8087105c0218ae880db0094014806d11ca07d44ad406d80520014012800309361264209806d09c6200441385cf159501b656080811616209c2628057835611aa028c8b7133e285c10f8a24805307dc970802513e205740fb92e1005229d42e88801163900a60fb92e125dd001696b80252786090420b802900ae20ec0028b6513ce261457088970e8e1d04380876f0e3a2c4c05b84ed00a10016209802500ae20ec01493c3048201b435980050db231c43a085c90b9e1c7490189d315e62cc413583d280db20ec4de8ae5158e0e7c4aa8abb0d56173c27685ed0fa21f2c380876f0e3a014202bc0250052015c03693c300de01e41a5857d043e104c57b4079804a4f0c014805700da01bc41e89f080df01e406e834d09c201ba03cc4e5069e01ba036c4170a864f0c1d3851323de1e9c34185cf0f6e01b40ef8077882626e2036c4131595015e0148241082e009402189bf15d2255c1a892a709ca1e9c55e86fd0e3a1dac05b805187f20a7c09182868087010c1a691fd09ca012e27080dc8087105c4f7817d043e2c6a018c41701c500a620b883d071d009620b8029004a00c400989b306460e3a018c025000202b4014817f000602340d68f2f1bea3f8c07c855d110a3b82012c013177a02340d69161004a004c0148417017602e4025804300624584012808d1bea056c0018fe3011a37d40258207017202ec07a8013005207cc0bf80bf018e489428885c700a23b840d2847915f2047a028c0510876112c1a48ffa80a303a440e4031a2c20094018804b9faa004c0468417226a07f424d8b8702760cc2018c0b90176004c01484170062010e4d981fd01c60c2c1a6838f084229fc2d98a888063005484f80b9017603d4009802903e6000c04680e900624dac8008d5900ae012c021805102760b4c1f38377112a2aba028d2911716031a025c0bf151a2e2c1698376808740047f18df509b642743b04031802a06941f98b8b0b8e031c8d892b902e619a427d4025804a3ee41078076804b133410381f302fe000c046802504ce09a4109803101b2481c1148fc51f7611e46ac85551da2040408e8db9023500c610381f3011a03140b781ad059e03d41ed835d0d46027a012c4cd0052004c0128fc480530234120805f006200a402180b9017603d4001847307e613d400a85c70479010e0468445005300c404689170482000401480310086005407a80bb01720fcc2e384968087000c0da81711882032c0404031811a00c2014c08d005200c607c81ac805309040f98003011a00a407a80bb0172049403683c280530004056824103e6000c04681a7257a458c0358317005204941b08d1a805302348e84025882e26ca002c04b04e231c2001c08d01d200341dd80050006090409e8025209e382c82290510a9a042403c904b005e00c47688f4308ce321a012c08d00060354643843b000a0234120800d01d240248028df50d96135a001d14d000600141dd800d011a00a40468025022629ec6848092804b02348fb8093008601aa001c0050826003431b8001299a021c001808d23ee28244918a11141600940f587fe8007003400286370002000c68b83bb010e02348fb80a7027e0142053c169108a384c4054087811a105c8fb80da8007003400280030c6e0004a668307011a47dc209841701b6029c49888b1004a1fa4495819b1451000e0068dff000501467979009200a00ec7704003811a017c0018005001a023400091f68053326c8fb8a3c800b105c002802900a2036c2d98a2280a300a40288417071d014604683bb00a204f49bb939f1a2e00a406a807304ce004c64380530ac6034c1eb81bb230e03dc7e040518052105c4fc4029800a105c31b816d01b600a42d980a6805318dc0b68005082e09cc4d94005824a0eec014805100fe070c91a8637048202341028005029e074c9368087090d01460148d1704820eec02881f7024a05745a88239000a518a028cd1704820234089805e805300a420b8051088d01a64c68b5916cd01469c4800d00a2230c0fe40518052105c02891350b6616d40d74051a71200344614029848245340148015017e0eec006808d024a1db47928dbf02ae3afc028813f17a2119c5344051a15a125c9c4846708d23ca40958f2a80530144129820b04820234140876d024a00a4067810f1a2e01a40b18112821f02341dd8deb048a052c6f74069809a03d409282411a2e01a400c810e82970034046882508ce01aa067c029011a014412983bb1bd60494105876d0502090420986d105320784026809b00d220948568245275e118c6f74069840a0eec0468d1725ca044c0ae823280530234105802905320782014c00d07760904105805104a60a04046876d024a033c6f6814b0b1a37ac2b6837d040a155c026809b0382) (ReplayFast.packedGroup 6 0x5c2f4825f04ba0bd472e81770085007612080170bd242cc00e40c98192092c00b818c8193005c6468fd280c31014368806110ae43b48e081b7005601dc11880c9075609a41f8814d05a6506c07640c9880a01dc368885721da1ae45e4815903560532030c40510ae43b48e081b70c1218b401581270e0e018425786d122460f642968077098e032405cc15918c1022601b805280ff0fb4410406f80de025455f406f95762af4358806f03de02fc55f8ab7093601fc07680b90a261c143d881b9011102e63108c1f157611c4419812c80ff02fc038815715762adc31080bf093603b460f8ac1157a01bc07180f101f61bac04481b901fa035c1ce80ab0786527c03f839908c6119c0e1814f017103f63108abb0d6200ac0378c5515660eb49cc83c308ce3c3207dcabb0d6201bc0f787b10fa6246c96f8ab915660eb494b40f180de2aec06e8143158203ec55f4089817e03f452c806f157607bc55f8ab7093618840768089019a2acc1d6929711350226375806f011203c453b9357141103f655d8abd156e2afc31085d1183e2b0407e87c9186103f655d806f157a2adc07f877308062acc1d680fc81ff0e7407ec0bf157a17440378abb03de2afc55b849b0c4203b494b8c1f158211c425440fb8c6e307c0568ce4815f02bc8e64005867a0012054c017015103de00b877e81eb4a2405840f3802e17d2058c01723a5021e00b938a802b14bc00a4083810603740588086805703cc00b802a81e702b431b40e9802e1002073c11703b902660098052809702b420883c3263a026467681c900ed000e001804a81cb000c07340838006020a06dc003038d0366001826c81af000c21240d58006108a069c0030291005600a822a819f0054072402b800600aa065c003114d031e0018e60818b000c1fd40c38006438a060c015110102f600188a28177000c5ba40b9802a06a205bc003114102be00191d4815300543fa40a7800623b2052c0150bc1028e00a85dc813f00541084097802a171a049c0030181024600181f8811b000c4814087800623e2040c00311b501e600188d480ef000c20c406f800623c2006c555001901b63ec90fa80d716cc076406380063d52030c6092901015e00b87ec80a7000c061405180922dc2023c01702d501162ae80bc806f056400b8cdd049632f2013c9a7275a12da012c0170b8500767338fbb0072009200bc411002e007401390b504b602442f98051002a01140f28036808b0244013824b00a500de022824b216a024400a8085030e35142cd81890261005e00e8027216a011420b809104960f042f985f1002a02b415f80370b721f1c009946d002e03fc0a889e9008e075c0f84037803a009c05694cf012235142f885f3098a00dc056863702b2011420b824b216a01c40288015010a012c0308c9b1cd2020c8564037849602b45e44027812217cc2f8801d082e02b401382bf0d2a00dca5680c3231e068c0ce8097058203ca01bc027003a02b41a18037012202b41a1840b028e015c6a289810be217cc15f869508fa018c262807100a2105c00a808b1792056477484ff1cde05e40548d25002a012c64d80fa80af02b400980ff01163c62013c01d00ba009c01bc0ad04c617cc2f8859b28c2472c0c3864b195228ba013c01d015a051c13180270116018c12080910782014400a85e922f6014c01b818901fe2c3c0764053815a05640098d451791009e0458063043602441e085f30be2105c00a80ad01560344a5680c3175a322c4c08187181a363c01381590fbe0a4443e8bfb0c5a08240734037806e015a00ec0ad00be01ac2af80ad04d2092c64380ff1a8a17142f982911792105c00a855f015a09a464380ff181a14e46a281bd02a6072c029824b01fa01440ac806d014613fc09c86db003a28e2036c989010639ca035c0510785015e7ff8fe711563f7a028c41100a202b48df83bf1285014600a83b305120eb4056841700a2015c0618501015e01ac1708981082e02b499d94cf00de1bcc4d3806d03c61b4419b406f889e1ce4749406d8de6269c25d81e280d702bc28084170186260400a8561190e17142cd806b286a078c027818480d7105c05687391d26533c379405780ae15842e2859b0496014464380ad0c8a09242ca8a6880af02b49c3834280a301441d68981015a17cc0488187077e0d0c4a182911a8a09a4082804f026a10da028c3bf13020eb41d980150122058429c812100a20eec0568943046217cc6e5820323da0412028c3bb0191012e4768275129206cc861404391563b047ba40259f7a3f0c4558fba800b029425c4003800a000c0568064800b001400180ad1bfe009400180ad257e000402181e727f9010e00180ad011a01aa018c6d11b9d003667587cd1b29000e1a1808d022200c40008637000600340188025000a451c209808d0086012c46086d123a24d440c889a9162a2afc8568a6923fa4a0c07b404b8086000c006803100024fc4209808d009643cc302404b800a08141178219042600341b28025058a151c2d491f92141010e018821300020904001808d118e00940029147082600341b2865b000602340c981810da2064413a8fc31bca3eec41f8fc68063023406a402980023f12002c00d082e00a489a8025000a05740184005882e00a489a800d004a0014018c83b1fa9001620b8029226a))) (q (q (ReplayFast.packedGroup 6 0x32bc3a987b500290016804801d003200148028fe3003e3f1412a800d01b239dc0168d810a3e059a00fc01d05aa003200cc01d00520074802800d01b239dc01690090a9a076c00c401d98f601c400682cb002f03e402480d90961005693782d31f6900368028ee1002e3f8c0068f2f002a37d422b8822801b00040064017801a000400b80151e5e40146fa81bf0031005e00a8198801b00547708df51f8a0554006801700330eec7f5400d801a02fa00bd0051dc200546fa8fc502aa00bc12a851b201100561e08ee11fc6115c770803d00ba090400a8fc51e063cbc12d8f7b02be401200ac05d04820e2c1e8827c801b3f8c0028f2f001a3b8402286f9008a05fc029400da0123f8c0028f2f1ad21d5c38a824f1f8a004473b82951fa900167f1800501b206441f890091ad21d34363800d1ff612f4850400da00a000ca578feb080a01da004c4552011001600a8ee102ae3f8c22b8033001a0e4c00287571fd61b8c802800900f60904092825521763f1417182eb1c8900267f1845702ae002418e817f0166014c73b40159dc2055c7f18457006601c40068393011e01643ab875300123dec371878d063a01f4802824104aa476c25280810c72332c03c400da13a3f8a002c39d00e20f0a001c0030002003400b8c7a8007000c02e8004801b0034001805c801f3cbc790865f1e6100361188005000202dc00b93fc800b017c001c003000a00da001c05300050016006800300a6000c04e8011000a025402b800f297205d2007c003001e099406d8411002e00541f980c5054e4ff200ac003034606740e98003001e004400280870462013487880af01cd003e001800501a2021c00b8041010a018c00a8d05001e04641218e64801f001404a8057001d00560018053000a004404a80572972003e98b8824800b000c002800f002303e40294005800a00440068003002e090c7374011804200148e28002801f0224001400d8496000a002c003000a00341258a0c801b000c029800d00060014208809d0002000c02b94b9092222ec924804d010e0994031821b23fe000c183804d012a02ac04380b7015e47b4072400d800a118c001800d0346013402b809d091600040d88092801b000c068809d0095001611880038022001400b841100061b44882825918c2001420880030da24414113801104b2003c0ea80f701d2015c043801704ea056401381968007003c00281d501d2005c0c88015044e09d400280e90006004400a825901a6005c007819100de0d4c05886a9019209042f48de51f763f147338fbf06da00b4006889d07061cfc3a6856b0ad21d64033864100fd0056008800302150046007801708220bd4208801700620014074806f06a6000c1348307001e068405886a90192090400b85e91cba1d8c3948d19113a0d9c3a687570ea214742b585690e7e1d6438a87c500ce2f5c00b85e91e4e390c797807f0c820872001c005000600dc12e90e503a60714882800f03aa015c00b81d9262e42b2001c071001e00140ea80f70bb603a404383bf0116004412f825b01ea44143fc8af927960744001801c80230efc208800f002e0bd406b400f800a004407a80b10d52075407b80e9002e01cc20883c1141a099c00780150032007c06380a712922e0c0668140802b02a40c5400f80222834643843b07820eec120817f02b204ec0074011877600041e080c9002217a4208805b002a010c6c9405b814239b2021c54b048230943e18715002a2f5c72140158ada0a4c14c80910da23c6a008c00503aa032412080170bd237d473b8feb1e5e15b402d855119d2309405a87bb0d8e251c1d440058192090400b85e900860014008801507763fac0008f2f0aa230943e1871500d900560028043019200542b68061049a39b2030c0c90ada0934030825901430a6479240158192152c00a8011000a010c02b82410bd2160c1dd87bb0f821b1c37080911b2639b4a57805b075239c43fe84751c6a060c2338824812309042a585830f821b843dd87590d8e0a640008f271e4a36fc03f805b075252bc25387fd08ea3ca475f846701d501862b78106802b001400080171d6100460028043049a0f0a002c411000a010c134826700ae021c0648241002e17a488c80110786158c0398c87087614543df87b50032056400a865b0d72131c09b85f7061a42ac48e8e790166020200ccfc51cce0fb47df40159312517c8f1830d0102261c48e898d14ce4ac2008c05722321044002804304ce086c00b839d0776064457a8a61025e46d2002c04304d2099c02b80870822533c00280130d72035418d8011003202845168091085206dc9f586b9002e17fa002c061000a1af420883c50086099c00a8d17043629cc15280ee802b0184021801504cd0186021826900c2001435e94cf0822099c987818b078602a62b180a923c602e2054c6d1015202e61868959123a26340e6898681530b4c32b89a713123f42030c4110da2005c05c40058086099c13494cf010e104407993bd003228b4002801580c20f0a002c41101e64ef405080190022015c002831b0ac6321c054931f221e0054048842880870f040648241002e17a441e8411077e010c01b80ed0ada03ec0788575032103ee0418e6a81e326940ca40ed810639b206bc0c90482005c2f48e5d02ee22ac7368f2505323faa021c0c90482) (ReplayFast.packedGroup 4 0x840358002804f2c5406e882700dd0086009802100a613f43258013191e00ac63d90a105a6013c0bd93cf25a5008e032946c8043004c029802b2162321c755400b80261f8c015800500162c72001c0030045007e0018330803b000c1c74011800652f2007c00301c5002e0018b688013000c89a40078006002c0568011009a00241cd80070002014c0098005003a0cc2004c3bb0012003c91a8bd50179003e1cb800b015a00041e083bb0022003c00480530026013400f8463004201a2007c00f021900860528bd50181007e00183970012002c0298011009a22ec23681030c12028c03180ca803b001422c8019803e3cc2007c005001e006400e801f852e3f5a00ec65f153a00ea00cd0070cbe3f4a005c129000618dc00c8c87008e00141e08073003e002c233801c803f000c0398637008e00141e08469003b0c34a6c4019808e001400ac00301320e3a005c005002a00647388e7500160eec7364019800a0fd47fb8fff0776002c7f340159cf20fd4801400d80060c940b289b28013000c03b400580123f8c00283c11be9002680480091e5e00fc0028df508aa00347bd805d048240142b78054801b11540048f2f000a37d419a862b050d002600680051bea036473b83c11fc600e480480090ab20052004c0051bea0f040048fe2802b)) (q (ReplayFast.packedGroup 3 0x1f3a013c00127fa02dc00e401f80024ff400e8027016e007a013c01d00024ff404d80230092005c0288115028a037c0cf8e65012e53040c780e103b9007e0028013004e007a014c005052e3f2436b824100ea01746f34019800a000400c4027800204340028efd052e4772003c00708e5008e0008c7b01864ff2000c01d0046000401580bb1981008e015801d000a0c1c31b8014803b004c0118001004a001431b801c8047004c0128c7a804325ec2d88002802700ac33c802900020d0c12080210c6e10ec015801300a6008c26280050cb6020c73c8e750c22009c3eb85b310ed00a6015801300a631ea010c02b000a) (q (ReplayFast.packedGroup 2 0x740098003098a00243f4800f001a0052001c0030016001c00e40018002000c170800b803a00049fe809b0046005c06f8133033e033c1a1809f0069000e00e800127fa026c0018023002e014466e835b0015000e00f8019000a004c000810d004e3ff400d80110042000c2d8808d00523c847918f29176a) (ReplayFast.packedGroup 0 0x2600940008307000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30621 : (runProg 6 (evenMask 217) (s30621,get4 s30621 0) p30621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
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
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h60 h76 h86 h88 h90 h94 h100 h102 h104 h108 h112 h116 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4028,(R (R Z7562 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5254 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),Z6112,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6815 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z173,(R Z4500 u112 112),(R Z7758 u122 122),Z173⟩,⟨(R Z1071 u86 86),(R Z5630 u60 60),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2215,Z6288,Z2215,Z2215⟩,⟨(R u63 Z3235 63),Z6972,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z406,(R Z4887 u60 60),Z406,Z406⟩,⟨Z1390,(R (R Z5800 u60 60) u102 102),Z1390,Z1390⟩,⟨(R (R Z2400 u102 102) u112 112),Z6460,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3456,(R Z7126 u94 94),Z3456,Z3456⟩⟩,⟨⟨Z677,(R (R Z5049 u60 60) u76 76),Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5975 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2669 u60 60),(R Z6700 u122 122),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3703,(R Z7340 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4100 u76 76),(R Z7609 u116 116),(R u65 Z28 65)⟩,⟨Z926,(R Z5282 u102 102),Z926,Z926⟩,⟨Z2105,Z6146,Z2105,Z2105⟩,⟨(R u127 Z3050 127),(R Z6847 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4552,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,(R Z5689 u112 112),Z1129,Z1129⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6348 u122 122),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u127 Z3259 127),(R Z6998 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z459,(R Z4925 u76 76),Z459,Z459⟩,⟨(R u90 Z1433 90),(R Z5819 u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2518 49),(R (R Z6523 u94 94) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3536,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3536,Z3536⟩⟩,⟨⟨Z710,Z5095,Z710,Z710⟩,⟨Z1784,Z6008,Z1784,Z1784⟩,⟨(R u113 Z2739 113),Z6727,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3747,(R (R Z7443 u94 94) u122 122),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4184 u60 60),Z7650,(R u65 Z62 65)⟩,⟨Z970,(R Z5303 u112 112),Z970,Z970⟩,⟨(R u44 Z2139 44),(R (R Z6180 u24 24) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3127 63),Z6902,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4684,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),(R Z5724 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2345,(R (R Z6380 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3299 127),Z7040,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z512,(R (R Z4989 u60 60) u76 76),Z512,Z512⟩,⟨Z1503,(R (R Z5848 u60 60) u112 112),Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z6571,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3615,(R Z7235 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z742 79),(R Z5146 u60 60),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6043,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6751,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3799,(R (R Z7508 u24 24) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4350,(R Z7699 u94 94),(R u65 Z116 65)⟩,⟨(R Z1017 u88 88),(R (R Z5479 u60 60) u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2156,Z6220,Z2156,Z2156⟩,⟨Z3196,Z6937,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z343 79),Z4761,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5747 u112 112),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2362,Z6416,Z2362,Z2362⟩,⟨Z3357,(R (R Z7093 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5023 u76 76) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5868 u60 60),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2574 113),Z6616,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3649,Z7270,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),(R Z5183 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z6078,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6792 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3861,(R (R (R Z7528 u24 24) u88 88) u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4053 u76 76),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2007 104),Z6118,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),(R Z6826 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4520 u102 102),(R (R Z7767 u116 116) u122 122),(R u100 Z180 100)⟩,⟨(R u22 Z1081 22),Z5651,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2235,Z6298,Z2235,Z2235⟩,⟨(R u63 Z3247 63),Z6980,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4899 u60 60) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1399,(R (R Z5805 u60 60) u102 102),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6478,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3464,Z7135,Z3464,Z3464⟩⟩,⟨⟨Z689,(R (R Z5054 u60 60) u76 76),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5982,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6712 u122 122),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3725,(R (R Z7399 u24 24) u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4116 u60 60) u76 76),Z7621,(R u65 Z34 65)⟩,⟨Z949,(R Z5288 u112 112),Z949,Z949⟩,⟨Z2112,Z6156,Z2112,Z2112⟩,⟨(R u127 Z3061 127),(R Z6873 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,(R Z4612 u102 102),Z244,Z244⟩,⟨Z1168,(R Z5698 u112 112),Z1168,Z1168⟩,⟨Z2300,(R (R Z6356 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3264,(R Z7006 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z482 u26 26),(R Z4931 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1447,(R Z5824 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6535,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3561,(R (R Z7209 u24 24) u88 88),Z3561,Z3561⟩⟩,⟨⟨Z719,(R Z5129 u102 102),Z719,Z719⟩,⟨(R Z1789 u36 36),(R Z6018 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2750,Z6731,Z2750,Z2750⟩,⟨Z3760,(R (R Z7487 u116 116) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4240 u112 112),Z7665,(R u65 Z66 65)⟩,⟨Z978,(R Z5307 u112 112),Z978,Z978⟩,⟨Z2144,Z6188,Z2144,Z2144⟩,⟨(R u127 Z3152 127),Z6908,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z300,(R Z4704 u60 60),Z300,Z300⟩,⟨(R u90 Z1268 90),(R Z5730 u60 60),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2350,(R (R (R Z6391 u24 24) u88 88) u116 116),Z2350,Z2350⟩,⟨Z3319,Z7058,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5000 u60 60) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R Z5852 u60 60),Z1510,Z1510⟩,⟨Z2541,Z6580,Z2541,Z2541⟩,⟨Z3619,(R Z7246 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z746 79),(R Z5159 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1879,Z6050,Z1879,Z1879⟩,⟨Z2806,(R Z6761 u116 116),Z2806,Z2806⟩,⟨Z3826,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4364 u60 60),(R (R Z7709 u94 94) u116 116),(R u65 Z128 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5490 u112 112),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2180,Z6228,Z2180,Z2180⟩,⟨Z3202,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3202,Z3202⟩⟩,⟨⟨Z353,Z4781,Z353,Z353⟩,⟨Z1366,Z5751,Z1366,Z1366⟩,⟨Z2366,Z6428,Z2366,Z2366⟩,⟨Z3397,Z7101,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5027 u60 60) u76 76) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R Z5872 u60 60),Z1629,Z1629⟩,⟨(R u49 Z2595 49),(R Z6628 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3671,(R Z7292 u122 122),Z3671,Z3671⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5188 u60 60) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1932,Z6088,Z1932,Z1932⟩,⟨Z2859,(R (R Z6796 u24 24) u88 88),Z2859,Z2859⟩,⟨Z3874,(R (R (R Z7536 u24 24) u88 88) u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4064 u76 76),(R (R Z7585 u94 94) u116 116),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R Z5264 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6128 u94 94),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z6835 u94 94),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4532,(R (R Z7795 u116 116) u122 122),(R u1 Z200 1)⟩,⟨(R u22 Z1085 22),Z5656,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2240 u108 108),Z6314,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3251 127),(R Z6986 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4912 u76 76) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5810 u102 102),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6495 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3493,(R Z7160 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z694,Z5062,Z694,Z694⟩,⟨(R Z1735 u36 36),Z5992,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2712 49),Z6716,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3732,(R (R (R Z7408 u24 24) u88 88) u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R Z7630 u116 116),(R u1 Z38 1)⟩,⟨Z953,(R Z5294 u112 112),Z953,Z953⟩,⟨Z2130,Z6164,Z2130,Z2130⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6883 u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4636 u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1179 u88 88),(R Z5707 u60 60),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2327,(R (R Z6362 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u63 Z3272 63),Z7014,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4936 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1490,(R Z5834 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z6548,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3579,(R (R (R Z7214 u24 24) u88 88) u122 122),Z3579,Z3579⟩⟩,⟨⟨(R Z723 u94 94),Z5135,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1798 100),(R Z6026 u122 122),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u22 Z2768 22),Z6738,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3764,(R (R Z7497 u24 24) u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4248 u60 60),(R Z7687 u122 122),(R u65 Z70 65)⟩,⟨Z985,Z5311,Z985,Z985⟩,⟨(R u44 Z2148 44),Z6198,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3163 127),(R Z6914 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4732 u60 60),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1317 90),Z5735,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2354,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2354,Z2354⟩,⟨Z3326,(R (R Z7083 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z557 79),(R Z5005 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1520 22),(R Z5857 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2545 49),(R Z6591 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3635,Z7251,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z750 79),(R Z5164 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,(R Z6060 u94 94),Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R Z6776 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3831,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z141,Z4448,(R Z7728 u94 94),Z141⟩,⟨(R u22 Z1031 22),(R Z5497 u60 60),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z2187 u122 122),(R (R Z6240 u24 24) u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3224 u122 122),(R (R Z6953 u24 24) u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4850 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1375,(R Z5791 u102 102),Z1375,Z1375⟩,⟨Z2371,Z6442,Z2371,Z2371⟩,⟨Z3413,(R Z7106 u122 122),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z648 79),(R Z5036 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5958,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2610 49),Z6667,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3679,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3679,Z3679⟩⟩,⟨⟨(R u15 Z768 15),(R Z5192 u60 60),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1942,Z6096,Z1942,Z1942⟩,⟨(R u104 Z2888 104),(R (R Z6802 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3881,(R (R (R Z7543 u24 24) u88 88) u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4088 u76 76) u102 102),Z7601,(R u65 Z24 65)⟩,⟨(R Z913 u86 86),(R Z5278 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6135,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z3018,Z6840,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z225 65),Z4542,(R Z7839 u122 122),(R u65 Z225 65)⟩,⟨(R u22 Z1095 22),Z5662,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u44 Z2249 44),Z6328,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3255 127),Z6992,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4917 u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,(R (R Z5814 u60 60) u102 102),Z1425,Z1425⟩,⟨(R u49 Z2511 49),(R Z6500 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3510,(R Z7185 u116 116),Z3510,Z3510⟩⟩,⟨⟨Z702,(R Z5069 u112 112),Z702,Z702⟩,⟨(R u100 Z1753 100),Z5999,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2731 113),Z6721,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3739,(R Z7423 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4156 u102 102),(R (R Z7642 u94 94) u122 122),(R u1 Z42 1)⟩,⟨Z965,(R Z5299 u112 112),Z965,Z965⟩,⟨Z2135,Z6172,Z2135,Z2135⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6890 u94 94),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z275,(R Z4660 u112 112),Z275,Z275⟩,⟨Z1247,(R Z5720 u102 102),Z1247,Z1247⟩,⟨Z2341,(R (R Z6368 u24 24) u88 88),Z2341,Z2341⟩,⟨(R u127 Z3292 127),Z7032,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z503,(R (R Z4964 u60 60) u76 76),Z503,Z503⟩,⟨(R Z1496 u94 94),(R Z5843 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6559 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3595,Z7223,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z732 15),Z5140,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,Z6034,Z1817,Z1817⟩,⟨Z2781,(R Z6747 u122 122),Z2781,Z2781⟩,⟨Z3774,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4328,(R (R Z7694 u94 94) u116 116),(R u1 Z91 1)⟩,⟨Z998,(R Z5455 u102 102),Z998,Z998⟩,⟨(R u44 Z2152 44),Z6203,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3175,(R Z6921 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4747 u76 76) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5740,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2358,Z6404,Z2358,Z2358⟩,⟨Z3341,(R (R Z7087 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5010 u60 60) u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5862 u60 60),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6600 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3642,Z7259,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z754 79),Z5175,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),Z6067,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6782 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3847,(R (R Z7522 u24 24) u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4478 u102 102),Z7739,(R Z164 u36 36)⟩,⟨Z1064,(R Z5604 u112 112),Z1064,Z1064⟩,⟨(R u44 Z2192 44),Z6260,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R (R Z6958 u24 24) u88 88) u122 122),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4874 u60 60) u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1382,(R Z5796 u102 102),Z1382,Z1382⟩,⟨Z2393,Z6455,Z2393,Z2393⟩,⟨Z3434,Z7116,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5040 u60 60) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,Z5964,Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z6672 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3686,(R (R (R Z7317 u24 24) u88 88) u116 116),Z3686,Z3686⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5243 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1950 u40 40),Z6104,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2917 49),(R Z6807 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3990,(R (R (R Z7554 u24 24) u88 88) u116 116),Z3990,Z3990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4036 u112 112),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5255,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2002 u40 40),(R (R Z6114 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),Z6816,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4502,(R Z7763 u116 116),(R u100 Z174 100)⟩,⟨(R Z1072 u86 86),(R Z5636 u60 60),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2229,(R Z6292 u122 122),Z2229,Z2229⟩,⟨(R u63 Z3238 63),Z6974,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4888,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1392,(R Z5801 u102 102),Z1392,Z1392⟩,⟨Z2401,Z6462,Z2401,Z2401⟩,⟨Z3458,(R (R Z7127 u94 94) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z679,(R Z5050 u76 76),Z679,Z679⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5976 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6703 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3704,(R Z7344 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4104 u76 76),(R Z7611 u122 122),(R u65 Z29 65)⟩,⟨Z940,(R (R Z5283 u60 60) u102 102),Z940,Z940⟩,⟨Z2107,Z6148,Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R Z6855 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4592 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z5690,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R Z6350 u24 24) u88 88),(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u127 Z3260 127),Z6999,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z472,(R Z4926 u76 76),Z472,Z472⟩,⟨(R u90 Z1435 90),Z5820,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2520 49),(R Z6527 u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3542,(R (R Z7205 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z712,Z5120,Z712,Z712⟩,⟨(R Z1786 u36 36),Z6014,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6728 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,(R Z7460 u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4194,(R Z7651 u122 122),(R u65 Z63 65)⟩,⟨Z972,Z5304,Z972,Z972⟩,⟨(R u44 Z2140 44),Z6182,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3128 63),(R (R Z6903 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4688 u60 60),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1264 90),Z5725,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2347,(R (R Z6387 u24 24) u88 88),Z2347,Z2347⟩,⟨(R Z3316 u112 112),(R Z7042 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4991 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R Z5849 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6572,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3616,Z7236,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z743 79),Z5147,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z6046 u24 24) u88 88),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6752,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3800,(R (R (R Z7509 u24 24) u88 88) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4354 u112 112),(R (R Z7702 u94 94) u116 116),(R u65 Z117 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5481,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2167,(R Z6222 u116 116),Z2167,Z2167⟩,⟨Z3197,Z6940,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z344 79),(R Z4766 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R (R Z5748 u60 60) u112 112),Z1341,Z1341⟩,⟨Z2363,Z6425,Z2363,Z2363⟩,⟨Z3359,(R (R (R Z7094 u24 24) u88 88) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5024 u76 76) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1606,(R (R Z5869 u60 60) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2577 113),(R Z6619 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3651,(R Z7280 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z761 15),(R Z5185 u60 60),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1929,Z6079,Z1929,Z1929⟩,⟨(R u127 Z2850 127),(R (R Z6793 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3866,(R (R Z7529 u24 24) u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4054 u76 76),(R Z7567 u94 94),(R u1 Z15 1)⟩,⟨Z864,Z5260,Z864,Z864⟩,⟨(R u104 Z2009 104),Z6120,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2961 u122 122),Z6827,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u100 Z183 100),Z4524,Z7774,(R u100 Z183 100)⟩,⟨(R u22 Z1082 22),(R Z5652 u60 60),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2236 u108 108),Z6302,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3248 127),(R Z6981 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4900 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,(R Z5806 u102 102),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6482 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3467,(R Z7142 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z690,(R Z5055 u76 76),Z690,Z690⟩,⟨Z1712,Z5984,Z1712,Z1712⟩,⟨Z2700,Z6713,Z2700,Z2700⟩,⟨Z3726,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z35,Z4124,(R Z7622 u122 122),Z35⟩,⟨Z950,(R Z5290 u60 60),Z950,Z950⟩,⟨Z2113,(R Z6158 u116 116),Z2113,Z2113⟩,⟨(R u127 Z3062 127),(R Z6878 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,(R (R Z4616 u60 60) u102 102),Z247,Z247⟩,⟨Z1174,Z5701,Z1174,Z1174⟩,⟨Z2317,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2317,Z2317⟩,⟨(R u63 Z3266 63),Z7007,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4933 u76 76) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1452,(R Z5826 u60 60),Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6536,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3574,(R (R Z7211 u24 24) u88 88),Z3574,Z3574⟩⟩,⟨⟨(R Z720 u94 94),Z5130,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1791,(R Z6019 u116 116),Z1791,Z1791⟩,⟨Z2753,Z6733,Z2753,Z2753⟩,⟨Z3761,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4244,Z7676,(R u65 Z67 65)⟩,⟨Z979,(R (R Z5308 u60 60) u112 112),Z979,Z979⟩,⟨Z2145,Z6194,Z2145,Z2145⟩,⟨(R u127 Z3153 127),Z6909,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4716 u60 60) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z5731,Z1280,Z1280⟩,⟨Z2351,(R (R (R Z6392 u24 24) u88 88) u116 116),Z2351,Z2351⟩,⟨Z3320,(R (R Z7068 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z551 79),(R Z5001 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1514 22),(R Z5853 u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2542 49),Z6587,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3620,(R (R Z7247 u94 94) u122 122),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z747 79),(R Z5160 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,Z6051,Z1885,Z1885⟩,⟨(R u63 Z2808 63),Z6762,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3827,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4366,(R (R Z7720 u94 94) u116 116),(R u65 Z129 65)⟩,⟨Z1023,Z5491,Z1023,Z1023⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6230 u122 122),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3203,(R (R Z6949 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z375 u40 40),(R Z4782 u60 60),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1369,(R Z5752 u60 60),Z1369,Z1369⟩,⟨Z2367,Z6434,Z2367,Z2367⟩,⟨Z3399,Z7103,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5028 u76 76) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),Z5930,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2596 49),Z6660,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3672,(R (R Z7293 u24 24) u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z765 15),(R Z5189 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1933,(R Z6090 u116 116),Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6797 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3875,(R (R Z7537 u24 24) u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4078 u76 76),Z7595,(R u65 Z21 65)⟩,⟨(R u90 Z904 90),Z5265,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6131,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z2989 u26 26) u60 60),(R (R Z6836 u94 94) u116 116),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u1 Z201 1),Z4536,Z7806,(R u1 Z201 1)⟩,⟨(R u22 Z1086 22),(R Z5659 u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2241,Z6315,Z2241,Z2241⟩,⟨(R u127 Z3252 127),(R Z6988 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4913 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1421 90),(R (R Z5811 u102 102) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2478 u40 40),(R Z6496 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3495,(R Z7167 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z695,(R Z5064 u102 102),Z695,Z695⟩,⟨(R Z1736 u36 36),Z5994,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2717 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3733,(R (R Z7409 u24 24) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4146,(R Z7633 u94 94),(R u1 Z39 1)⟩,⟨Z960,Z5295,Z960,Z960⟩,⟨Z2131,(R Z6166 u122 122),Z2131,Z2131⟩,⟨(R (R Z3119 u116 116) u122 122),Z6884,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z262,(R Z4644 u60 60),Z262,Z262⟩,⟨(R Z1180 u88 88),(R Z5717 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2328,(R (R Z6363 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u63 Z3273 63),(R Z7024 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z492,(R (R Z4957 u76 76) u102 102),Z492,Z492⟩,⟨Z1491,(R Z5837 u60 60),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z6555,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3587,Z7218,Z3587,Z3587⟩⟩,⟨⟨(R u15 Z726 15),(R Z5136 u60 60),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1799 100),(R Z6028 u122 122),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u22 Z2769 22),Z6742,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3765,(R (R (R Z7498 u24 24) u88 88) u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4318,(R Z7688 u94 94),(R u65 Z71 65)⟩,⟨Z986,(R Z5312 u60 60),Z986,Z986⟩,⟨(R u44 Z2149 44),Z6199,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3164 127),Z6915,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4733 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1322 90),(R Z5736 u60 60),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2355,(R (R (R Z6399 u24 24) u88 88) u122 122),Z2355,Z2355⟩,⟨Z3327,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z562 u76 76),(R Z5006 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5858 u60 60) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6595,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3637,Z7253,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z751 79),(R Z5168 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,Z6063,Z1896,Z1896⟩,⟨(R u63 Z2826 63),Z6777,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3832,(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z155,(R Z4464 u60 60),(R (R Z7729 u94 94) u122 122),Z155⟩,⟨(R u22 Z1032 22),(R (R Z5504 u60 60) u112 112),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6244,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z6955 u24 24) u88 88),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4855 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1376,(R (R Z5792 u102 102) u112 112),Z1376,Z1376⟩,⟨Z2380,Z6444,Z2380,Z2380⟩,⟨Z3417,Z7108,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z656 79),(R Z5037 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1655 u94 94),Z5959,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2632 113),Z6668,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3680,(R (R Z7310 u24 24) u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z786 79),Z5215,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1943,(R Z6100 u122 122),Z1943,Z1943⟩,⟨(R u104 Z2899 104),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3885,(R (R Z7544 u24 24) u88 88),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4092 u76 76),(R Z7602 u116 116),(R u65 Z25 65)⟩,⟨Z917,(R Z5279 u102 102),Z917,Z917⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z6842,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4544,(R (R Z7850 u116 116) u122 122),(R u65 Z226 65)⟩,⟨(R u22 Z1096 22),(R (R Z5678 u60 60) u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u44 Z2255 44),Z6336,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3256 127),Z6993,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4918 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R Z5815 u102 102),Z1427,Z1427⟩,⟨(R u49 Z2512 49),(R Z6504 u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3527,(R (R Z7188 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z704,Z5070,Z704,Z704⟩,⟨(R Z1763 u102 102),Z6000,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2732 113),Z6722,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3742,Z7424,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4168,Z7644,(R u1 Z43 1)⟩,⟨Z966,Z5300,Z966,Z966⟩,⟨Z2136,Z6174,Z2136,Z2136⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6898 u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z284,(R Z4668 u60 60),Z284,Z284⟩,⟨Z1248,(R (R Z5721 u102 102) u112 112),Z1248,Z1248⟩,⟨Z2342,(R (R Z6371 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u127 Z3294 127),(R Z7034 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4982 u76 76) u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1497 u94 94),(R Z5845 u60 60),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2533 113),Z6563,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3596,(R Z7224 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z738 15),Z5141,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6035,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2790,Z6748,Z2790,Z2790⟩,⟨Z3793,(R (R Z7502 u24 24) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4334 u102 102),(R Z7695 u94 94),(R u1 Z92 1)⟩,⟨Z999,(R Z5462 u60 60),Z999,Z999⟩,⟨Z2153,Z6211,Z2153,Z2153⟩,⟨Z3177,(R Z6929 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4749 u60 60) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5741 u60 60),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2359,(R Z6408 u94 94),Z2359,Z2359⟩,⟨Z3351,(R (R Z7089 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u44 Z585 44),(R Z5011 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5863 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6607,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3644,(R Z7262 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z755 79),(R Z5176 u60 60),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),Z6068,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z6783,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3848,(R (R Z7523 u24 24) u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4492,Z7742,(R Z165 u36 36)⟩,⟨Z1065,(R Z5606 u60 60),Z1065,Z1065⟩,⟨(R u44 Z2193 44),Z6264,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3229 u94 94) u122 122),Z6959,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4879 u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1383,(R Z5797 u102 102),Z1383,Z1383⟩,⟨(R (R Z2395 u102 102) u112 112),Z6456,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3451,(R Z7117 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z660 79),(R Z5041 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5968,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6691 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3688,(R (R Z7318 u24 24) u88 88),Z3688,Z3688⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5245 u60 60),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,Z6108,Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z6809,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z4002,(R (R Z7555 u24 24) u88 88),Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4044 u60 60),(R (R (R Z7564 u24 24) u88 88) u116 116),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5256 u60 60),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2004 104),(R (R Z6115 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2955 113),(R Z6817 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4508 u60 60),(R Z7765 u122 122),(R u100 Z177 100)⟩,⟨(R Z1074 u86 86),(R (R Z5648 u60 60) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2230,(R (R Z6294 u24 24) u88 88),Z2230,Z2230⟩,⟨(R u63 Z3241 63),Z6978,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4892 u60 60),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5803 u102 102) u112 112),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6470,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3460,Z7131,Z3460,Z3460⟩⟩,⟨⟨Z683,(R (R Z5051 u76 76) u112 112),Z683,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z6706 u116 116) u122 122),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3706,(R Z7351 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4108 u76 76) u112 112),Z7619,(R u65 Z30 65)⟩,⟨Z941,(R Z5284 u102 102),Z941,Z941⟩,⟨Z2108,Z6154,Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z6861,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4600 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R Z5691 u60 60),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R Z6352 u24 24) u88 88),(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,⟨(R u127 Z3261 127),(R Z7000 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4928 u76 76) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1438,(R Z5821 u60 60),Z1438,Z1438⟩,⟨(R u49 Z2521 49),(R Z6528 u94 94),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3553,(R (R Z7206 u24 24) u88 88),Z3553,Z3553⟩⟩,⟨⟨Z715,(R Z5125 u60 60),Z715,Z715⟩,⟨(R Z1787 u36 36),Z6015,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),Z6729,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3758,(R Z7478 u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4202,Z7658,(R u65 Z64 65)⟩,⟨Z973,(R Z5305 u60 60),Z973,Z973⟩,⟨Z2141,Z6184,Z2141,Z2141⟩,⟨(R u63 Z3140 63),(R Z6906 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4692,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1265 90),Z5726,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,(R (R Z6388 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3317,(R Z7050 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4993 u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1508 22),(R Z5850 u60 60),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2539 113),Z6578,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3617,(R Z7242 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z744 79),(R Z5157 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R (R Z6047 u24 24) u88 88),Z1871,Z1871⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6753 u94 94),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3813,(R (R Z7510 u24 24) u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4356 u112 112),(R (R Z7704 u94 94) u122 122),(R u65 Z126 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5484 u112 112),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2169,(R Z6223 u116 116),Z2169,Z2169⟩,⟨Z3198,(R (R Z6946 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z346 79),(R Z4775 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,(R Z5749 u112 112),Z1343,Z1343⟩,⟨Z2364,Z6426,Z2364,Z2364⟩,⟨Z3392,Z7098,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),(R Z5870 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2593 u116 116) u122 122),Z6622,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3661,(R Z7287 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z762 15),Z5186,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1930,Z6080,Z1930,Z1930⟩,⟨(R u127 Z2852 127),(R (R Z6794 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3868,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4055 u76 76),Z7576,(R u1 Z18 1)⟩,⟨(R u22 Z876 22),Z5261,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u104 Z2010 104),Z6122,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2986 u60 60),(R Z6829 u94 94),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u100 Z186 100),Z4528,(R Z7784 u116 116),(R u100 Z186 100)⟩,⟨(R u22 Z1083 22),(R Z5654 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2237 u108 108),(R Z6308 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3249 127),(R Z6983 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z429,(R Z4904 u76 76),Z429,Z429⟩,⟨Z1402,(R (R Z5807 u102 102) u112 112),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6490 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3488,Z7143,Z3488,Z3488⟩⟩,⟨⟨Z691,(R (R Z5056 u60 60) u76 76),Z691,Z691⟩,⟨(R Z1733 u36 36),(R Z5986 u94 94),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2706 49),Z6714,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3729,(R (R Z7401 u24 24) u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4130,(R Z7627 u116 116),(R u1 Z36 1)⟩,⟨Z951,Z5292,Z951,Z951⟩,⟨Z2115,(R Z6159 u116 116),Z2115,Z2115⟩,⟨(R u127 Z3063 127),Z6879,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z249,(R Z4620 u102 102),Z249,Z249⟩,⟨(R Z1176 u88 88),(R (R Z5703 u60 60) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2319,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2319,Z2319⟩,⟨(R u63 Z3267 63),Z7010,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4934 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1470,(R Z5828 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3575,(R (R (R Z7212 u24 24) u88 88) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z721 u94 94),Z5131,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1796 100),Z6022,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2755,(R (R Z6734 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3762,(R (R Z7491 u24 24) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4245 u60 60),(R Z7677 u122 122),(R u65 Z68 65)⟩,⟨Z980,(R Z5309 u112 112),Z980,Z980⟩,⟨Z2146,Z6195,Z2146,Z2146⟩,⟨(R u127 Z3154 127),Z6911,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4720 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,Z5732,Z1287,Z1287⟩,⟨Z2352,(R (R Z6394 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3324,Z7080,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5003 u76 76) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1515 22),(R Z5855 u60 60),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2543 49),Z6588,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3632,Z7248,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5161 u102 102) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1892,Z6052,Z1892,Z1892⟩,⟨(R u63 Z2811 63),(R (R Z6765 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3829,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4426,(R (R Z7722 u94 94) u122 122),(R u65 Z130 65)⟩,⟨(R u22 Z1025 22),(R Z5492 u60 60),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6232 u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3211,(R (R Z6950 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4836 u60 60),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1370,(R Z5789 u102 102),Z1370,Z1370⟩,⟨Z2368,Z6436,Z2368,Z2368⟩,⟨Z3403,(R Z7104 u116 116),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z646 79),(R Z5029 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),Z5954,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6662 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3675,(R (R Z7307 u24 24) u88 88),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z766 15),(R Z5190 u60 60),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,(R Z6091 u116 116),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6798 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3878,(R (R (R Z7538 u24 24) u88 88) u122 122),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4080 u76 76),Z7597,(R u65 Z22 65)⟩,⟨(R u90 Z905 90),(R Z5266 u60 60),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u104 Z2066 104),Z6132,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2990 u26 26),(R Z6837 u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4538 u112 112),(R Z7815 u116 116),(R u1 Z213 1)⟩,⟨(R u22 Z1093 22),Z5660,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u44 Z2243 44),Z6318,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3253 127),(R (R Z6989 u94 94) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4914 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1422 90),(R (R (R Z5812 u60 60) u102 102) u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2509 49),(R Z6497 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,(R (R Z7174 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z696,Z5066,Z696,Z696⟩,⟨Z1737,Z5995,Z1737,Z1737⟩,⟨(R u49 Z2719 49),Z6719,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4148,(R Z7635 u94 94),(R u1 Z40 1)⟩,⟨Z963,(R Z5296 u60 60),Z963,Z963⟩,⟨Z2133,(R Z6168 u122 122),Z2133,Z2133⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z6887 u24 24) u88 88),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u22 Z263 22),Z4648,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1181,(R Z5718 u102 102),Z1181,Z1181⟩,⟨Z2329,(R (R Z6364 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u63 Z3274 63),Z7025,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4959 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1494 u94 94),Z5840,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),Z6556,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3589,Z7219,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),Z5137,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1800 100),Z6030,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u22 Z2773 22),Z6744,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3767,(R (R Z7499 u24 24) u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z87,Z4322,(R Z7691 u94 94),Z87⟩,⟨Z990,(R Z5441 u60 60),Z990,Z990⟩,⟨(R u44 Z2150 44),Z6200,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3165 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4740 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1328 90),Z5737,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2356,(R (R (R Z6400 u24 24) u88 88) u122 122),Z2356,Z2356⟩,⟨Z3328,(R (R Z7085 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z579,(R (R Z5008 u76 76) u112 112),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5860 u60 60),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6596,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3639,Z7255,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z752 79),Z5173,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,Z6064,Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R (R Z6779 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3842,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z158,Z4470,(R (R Z7730 u94 94) u116 116),Z158⟩,⟨Z1037,(R Z5508 u60 60),Z1037,Z1037⟩,⟨Z2189,Z6248,Z2189,Z2189⟩,⟨(R (R Z3226 u94 94) u122 122),(R (R (R Z6956 u24 24) u88 88) u116 116),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4857 u60 60),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1377,(R (R Z5794 u60 60) u102 102),Z1377,Z1377⟩,⟨Z2381,(R Z6446 u122 122),Z2381,Z2381⟩,⟨Z3418,Z7112,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5038 u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5960,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2633 113),(R Z6669 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3682,(R (R Z7311 u24 24) u88 88),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z787 79),(R Z5218 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1944,Z6102,Z1944,Z1944⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6804 u24 24) u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3915,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4096 u76 76),(R Z7604 u122 122),(R u65 Z26 65)⟩,⟨Z922,(R Z5280 u102 102),Z922,Z922⟩,⟨Z2096,Z6139,Z2096,Z2096⟩,⟨(R u127 Z3045 127),Z6844,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4546 u60 60),(R (R Z7852 u116 116) u122 122),(R u65 Z227 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5679 u102 102),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6344,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u127 Z3257 127),Z6995,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4919 u60 60) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1429,(R (R Z5816 u60 60) u102 102),Z1429,Z1429⟩,⟨(R u49 Z2514 49),(R Z6512 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3528,(R (R Z7202 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z706,(R Z5071 u60 60),Z706,Z706⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6723,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3745,(R Z7433 u122 122),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4176 u112 112),Z7646,(R u1 Z44 1)⟩,⟨Z967,(R Z5301 u60 60),Z967,Z967⟩,⟨(R u44 Z2137 44),(R (R Z6178 u24 24) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3125 63),Z6899,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4676,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1259 u26 26),(R Z5722 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2343,(R (R Z6372 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3295 127),(R (R Z7035 u116 116) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4984 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1499,Z5846,Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6564,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3613,(R Z7226 u122 122),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z739 15),(R Z5144 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1848 100),Z6040,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2800 u102 102),Z6749,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3794,(R (R Z7503 u24 24) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4338,(R (R Z7696 u94 94) u122 122),(R u1 Z104 1)⟩,⟨Z1004,(R Z5473 u102 102),Z1004,Z1004⟩,⟨Z2154,Z6212,Z2154,Z2154⟩,⟨Z3194,(R (R Z6932 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z340 79),Z4751,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5745 u60 60),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2360,Z6412,Z2360,Z2360⟩,⟨Z3352,(R (R Z7091 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z586,(R (R Z5021 u76 76) u102 102),Z586,Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5864 u60 60) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6608,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3645,(R Z7264 u122 122),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z757 79),Z5177,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),Z6070,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z6789,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3849,(R (R Z7525 u24 24) u88 88),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4494,Z7755,(R Z166 u36 36)⟩,⟨Z1069,(R (R Z5623 u60 60) u102 102),Z1069,Z1069⟩,⟨(R u44 Z2197 44),Z6272,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3232 63),(R Z6960 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4883,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1388,(R (R Z5798 u102 102) u112 112),Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u112 112),Z6458,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3452,(R Z7118 u94 94),Z3452,Z3452⟩⟩,⟨⟨Z669,(R Z5044 u76 76),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5970,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),Z6695,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3697,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5247,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,Z6110,Z1990,Z1990⟩,⟨(R u49 Z2921 49),Z6812,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z4008,(R (R (R Z7556 u24 24) u88 88) u122 122),Z4008,Z4008⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4052 u76 76),(R (R (R (R Z7565 u24 24) u88 88) u116 116) u122 122),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5257,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2006 104),(R (R Z6116 u24 24) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),(R Z6818 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z179,(R Z4518 u102 102),(R Z7766 u116 116),Z179⟩,⟨Z1075,(R Z5650 u60 60),Z1075,Z1075⟩,⟨Z2231,(R (R Z6296 u24 24) u88 88),Z2231,Z2231⟩,⟨(R u63 Z3244 63),(R Z6979 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4894 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R Z5804 u102 102),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6472,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3462,Z7133,Z3462,Z3462⟩⟩,⟨⟨Z688,(R (R (R Z5052 u60 60) u76 76) u112 112),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5980,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6710 u122 122),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3724,(R Z7395 u116 116),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4112 u76 76),(R Z7620 u116 116),(R u65 Z32 65)⟩,⟨Z948,Z5285,Z948,Z948⟩,⟨Z2110,Z6155,Z2110,Z2110⟩,⟨(R u127 Z3057 127),Z6872,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4608 u102 102) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5692,Z1167,Z1167⟩,⟨Z2295,(R (R Z6354 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3263 127),Z7001,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z481,(R Z4930 u76 76),Z481,Z481⟩,⟨(R Z1445 u76 76),Z5822,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2522 49),(R (R Z6532 u94 94) u122 122),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3560,(R (R Z7207 u24 24) u88 88),Z3560,Z3560⟩⟩,⟨⟨(R Z718 u94 94),Z5127,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1788 u36 36),Z6016,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6730 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3759,(R Z7485 u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4210,Z7663,(R u65 Z65 65)⟩,⟨Z974,Z5306,Z974,Z974⟩,⟨Z2143,Z6187,Z2143,Z2143⟩,⟨(R u127 Z3151 127),Z6907,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4696 u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),(R Z5728 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2349,(R (R (R Z6390 u24 24) u88 88) u116 116),Z2349,Z2349⟩,⟨Z3318,(R (R Z7054 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z531 15),(R Z4996 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1509 22),Z5851,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2540 113),Z6579,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3618,(R (R Z7245 u94 94) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z745 79),(R Z5158 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,(R (R Z6048 u24 24) u88 88),Z1873,Z1873⟩,⟨(R (R Z2805 u86 86) u102 102),Z6754,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3823,(R (R (R Z7511 u24 24) u88 88) u122 122),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4362 u60 60),(R Z7706 u94 94),(R u65 Z127 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5486 u60 60),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2171,Z6227,Z2171,Z2171⟩,⟨Z3201,(R (R Z6947 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z349,(R Z4780 u112 112),Z349,Z349⟩,⟨Z1364,(R Z5750 u60 60),Z1364,Z1364⟩,⟨Z2365,Z6427,Z2365,Z2365⟩,⟨Z3395,Z7099,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5026 u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),(R (R Z5871 u60 60) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z6623,Z2594,Z2594⟩,⟨Z3665,(R (R Z7291 u116 116) u122 122),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z763 15),(R Z5187 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1931,Z6087,Z1931,Z1931⟩,⟨Z2855,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2855,Z2855⟩,⟨Z3873,(R (R Z7535 u24 24) u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u76 76),(R Z7584 u94 94),(R u65 Z19 65)⟩,⟨(R u22 Z877 22),Z5262,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z2029,Z6124,Z2029,Z2029⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z6833 u94 94),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R Z188 u76 76),Z4530,(R Z7791 u116 116),(R Z188 u76 76)⟩,⟨(R u22 Z1084 22),Z5655,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2238 u108 108),Z6312,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3250 127),(R Z6984 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4910 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R (R Z5809 u60 60) u102 102),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6492 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3489,Z7159,Z3489,Z3489⟩⟩,⟨⟨Z693,Z5061,Z693,Z693⟩,⟨(R Z1734 u36 36),Z5991,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2707 49),Z6715,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3730,(R (R Z7407 u24 24) u88 88),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4140,(R Z7629 u122 122),(R u1 Z37 1)⟩,⟨Z952,Z5293,Z952,Z952⟩,⟨Z2116,Z6163,Z2116,Z2116⟩,⟨Z3068,(R Z6881 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z251,Z4628,Z251,Z251⟩,⟨(R Z1177 u88 88),(R Z5704 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2326,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2326,Z2326⟩,⟨(R u63 Z3268 63),Z7012,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4935 u60 60) u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1471,(R (R Z5833 u60 60) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3578,(R (R Z7213 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z722 u94 94),(R Z5134 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1797 100),Z6023,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2767,(R Z6737 u94 94),Z2767,Z2767⟩,⟨Z3763,(R (R Z7495 u24 24) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4247 u60 60),(R Z7685 u116 116),(R u65 Z69 65)⟩,⟨Z984,(R Z5310 u60 60),Z984,Z984⟩,⟨(R u44 Z2147 44),Z6196,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3162 127),Z6913,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4724 u60 60),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1316 90),(R Z5734 u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2353,(R (R Z6396 u24 24) u88 88),Z2353,Z2353⟩,⟨Z3325,(R (R Z7082 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z556 79),(R Z5004 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z5856,Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R Z6590 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3633,Z7249,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5163 u60 60) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1893,(R Z6059 u94 94),Z1893,Z1893⟩,⟨(R u63 Z2814 63),Z6767,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3830,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z139,Z4428,(R (R Z7727 u94 94) u116 116),Z139⟩,⟨(R u22 Z1026 22),Z5493,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6238 u24 24) u88 88),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3217,(R (R Z6951 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4845 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1371,(R Z5790 u102 102),Z1371,Z1371⟩,⟨Z2369,(R Z6438 u116 116),Z2369,Z2369⟩,⟨Z3412,Z7105,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5034 u60 60) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5955,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2598 49),(R Z6663 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3677,(R (R Z7308 u24 24) u88 88),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z767 15),Z5191,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1941,Z6095,Z1941,Z1941⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6800 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3880,(R (R Z7542 u24 24) u88 88),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4086 u76 76) u102 102),Z7599,(R u65 Z23 65)⟩,⟨(R u90 Z910 90),Z5267,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6134,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z2991 u26 26) u60 60),(R (R Z6838 u94 94) u122 122),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4540 u112 112),(R Z7837 u116 116),(R u65 Z221 65)⟩,⟨(R u22 Z1094 22),(R Z5661 u60 60),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u44 Z2246 44),Z6326,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3254 127),(R (R Z6991 u94 94) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4916 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1424 90),(R (R Z5813 u102 102) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2510 49),(R Z6498 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,Z7176,Z3498,Z3498⟩⟩,⟨⟨Z697,Z5068,Z697,Z697⟩,⟨(R u100 Z1752 100),Z5996,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2727 113),(R Z6720 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3738,Z7411,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4154 u102 102),(R (R Z7640 u94 94) u116 116),(R u1 Z41 1)⟩,⟨Z964,Z5297,Z964,Z964⟩,⟨Z2134,Z6171,Z2134,Z2134⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6889,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u22 Z267 22),Z4652,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1235,(R Z5719 u102 102),Z1235,Z1235⟩,⟨Z2330,(R (R Z6366 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u127 Z3291 127),(R Z7026 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4960 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1495 u94 94),(R Z5841 u60 60),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),(R Z6558 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3591,Z7221,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z730 15),(R Z5139 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1801 100),Z6031,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2774,Z6746,Z2774,Z2774⟩,⟨Z3773,(R (R (R Z7500 u24 24) u88 88) u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z88,Z4326,(R Z7693 u94 94),Z88⟩,⟨(R Z991 u24 24),Z5447,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u44 Z2151 44),Z6202,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3166 127),Z6920,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4742 u76 76) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5739 u112 112),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2357,Z6402,Z2357,Z2357⟩,⟨Z3335,(R (R Z7086 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u44 Z580 44),(R Z5009 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5861,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6598 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3641,Z7257,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z753 79),(R Z5174 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1917,Z6066,Z1917,Z1917⟩,⟨(R u127 Z2837 127),Z6781,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3843,(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4472,Z7733,(R Z163 u36 36)⟩,⟨Z1063,(R Z5599 u102 102),Z1063,Z1063⟩,⟨(R u44 Z2191 44),Z6256,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3227 u94 94),(R (R Z6957 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4869 u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1381,(R Z5795 u102 102),Z1381,Z1381⟩,⟨Z2384,(R Z6448 u122 122),Z2384,Z2384⟩,⟨Z3420,(R Z7115 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z658 79),(R Z5039 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),Z5962,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),(R Z6670 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3684,(R (R Z7314 u24 24) u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z792 79),(R Z5220 u60 60),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1948 u40 40),Z6103,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2912,(R (R (R Z6805 u24 24) u88 88) u122 122),Z2912,Z2912⟩,⟨(R Z3976 u76 76),(R (R Z7553 u24 24) u88 88),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4098 u76 76),Z7608,(R u65 Z27 65)⟩,⟨Z925,(R (R Z5281 u102 102) u112 112),Z925,Z925⟩,⟨Z2104,Z6140,Z2104,Z2104⟩,⟨(R u127 Z3049 127),Z6846,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4548 u60 60),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u22 Z1102 22) u24 24),Z5686,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6346 u122 122),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3258 127),Z6997,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4920 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1431 90),Z5817,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2515 49),(R Z6520 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3531,(R (R Z7203 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z708,Z5072,Z708,Z708⟩,⟨Z1783,Z6007,Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z6725,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3746,(R (R Z7441 u94 94) u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4182 u60 60),Z7648,(R u1 Z45 1)⟩,⟨Z969,Z5302,Z969,Z969⟩,⟨(R u44 Z2138 44),(R (R Z6179 u24 24) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3126 63),Z6901,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4680 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1260 u26 26),(R (R Z5723 u60 60) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,(R (R Z6378 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u127 Z3297 127),(R (R Z7039 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4987 u76 76) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u22 Z1502 22),(R Z5847 u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2535 113),(R Z6568 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3614,(R Z7227 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z741 15),Z5145,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6042,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2801 u86 86),(R (R Z6750 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3797,(R (R Z7504 u24 24) u88 88),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4348,(R Z7697 u94 94),(R u65 Z115 65)⟩,⟨Z1010,(R Z5474 u102 102),Z1010,Z1010⟩,⟨Z2155,Z6219,Z2155,Z2155⟩,⟨Z3195,(R Z6935 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z341 79),(R Z4759 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5746,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2361,Z6414,Z2361,Z2361⟩,⟨Z3355,(R (R (R Z7092 u24 24) u88 88) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z618,(R (R Z5022 u76 76) u102 102),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5865 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),Z6615,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3647,Z7266,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z759 15),Z5182,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),Z6071,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z6791,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3854,(R (R Z7527 u24 24) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4498 u112 112),Z7757,(R Z167 u36 36)⟩,⟨(R Z1070 u86 86),(R Z5624 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2198 44),Z6280,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3234 63),(R Z6971 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4886,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1389,(R Z5799 u102 102),Z1389,Z1389⟩,⟨(R (R Z2398 u102 102) u112 112),Z6459,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3455,(R (R Z7125 u94 94) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z671,(R (R Z5045 u60 60) u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5974 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6696,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3699,(R Z7332 u94 94),Z3699,Z3699⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5251,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1998 u40 40),Z6111,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2932 49),Z6814,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4024,(R (R (R Z7561 u24 24) u88 88) u116 116),Z4024,Z4024⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30621 ok30621)
