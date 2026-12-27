import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s33423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 7231871355800711905300) (lf 57349)) (node (lf 88858040197222780681601030) (lf 9298239956233342550032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174948497) (lf 1116994970223018042) (lf 16174948497) (lf 16174948497)) (node (lf 16175194319) (lf 936842187357421610) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812045835) (lf 3539325) (lf 7969885243834116915238) (lf 1812045835)) (node (lf 1369155863667081232) (lf 123151745450008) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 9076798002144061571222) (lf 1008919572671791182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 1004417079266902084) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 927848738104918074) (lf 1098989372101787722) (lf 14161436819)) (node (lf 1548349) (lf 981870486714220572) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 1004410478170505224) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105000128732) (lf 1004423677276291154) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 85837127663781805736230924) (lf 8043483056850111528976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575865442498) (lf 8264979110216524578862) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876165) (lf 1004396185324437524) (lf 1876165) (lf 1876165)) (node (lf 3490077) (lf 828760197098258440) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3391835) (lf 909828289731313684) (lf 1597575)) (node (lf 2751782921) (lf 92364614205464) (lf 2751782921) (lf 2751782921)) (node (lf 133605361377491) (lf 138551351017536) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584161873) (lf 1004413779524010034) (lf 7584161873) (lf 7584161873))) (node (node (lf 1206980094371930122) (lf 981891930814890000) (lf 972878685991010346) (lf 1206980094371930122)) (node (lf 7852154901) (lf 7084306414808068325404) (lf 7852154901) (lf 7852154901)) (node (lf 12691900407449987498008) (lf 1080981565829988436) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 13872528070710259417176) (lf 1099000917779185732) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1237015) (lf 14631329882) (lf 7969876248729490063420) (lf 1237015)) (node (lf 139100906021021) (lf 95668786282536) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 74774039224328) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 1098997064119607384) (lf 2056415) (lf 2056415))) (node (node (lf 778263) (lf 8855220860888101011472) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 138550143057966) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 1004417076045676564) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244337) (lf 7748515291257270468616) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 7748515297854340235284) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 1008906378532012056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135158341) (lf 9150666030031676768320) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 122609640865874) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 136347495194648) (lf 7674692309255023198258) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 7084369465202851627036) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 9150593984532266614870) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121530463204868280) (lf 1099000917913403462) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10330573011789929414664) (lf 131954482479188) (lf 8560226106682844512324) (lf 10330573011789929414664)) (node (lf 8657575997) (lf 8855301938875533361192) (lf 8657575997) (lf 8657575997)) (node (lf 1013431976446263456) (lf 12348809228) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 8657969249) (lf 134155384815724) (lf 8657969249) (lf 8657969249))) (node (node (lf 8191210140627507527822) (lf 864770298930003984) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435743043599) (lf 9298239972726016966702) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621465828) (lf 1004396186532397094) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522875) (lf 846758097832804364) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 1098959680724369428) (lf 7305658333200028598407)) (node (lf 855780147877691534) (lf 13825064984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254355) (lf 119861129461846) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028069) (lf 936852082962071612) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936836693155233928) (lf 927848737299611694) (lf 1098981675520393276) (lf 936836693155233928)) (node (lf 33539064487979) (lf 8855301932278463594524) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 122606687084582) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 1099000918181838922) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 837748699420622864) (lf 8560262142076933308496) (lf 12550627467)) (node (lf 1613893) (lf 8855401018067335692328) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 122609640030220) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 6272640657369000624136) (lf 3293449) (lf 3293449))) (node (node (lf 15100813457) (lf 1008885487811330064) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 8855419040162426601526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 1044940128051331110) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 120958627840012) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548869) (lf 3227987) (lf 8560036929110215540756) (lf 548869)) (node (lf 100617059377319) (lf 864776894657298456) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618231379) (lf 8855446063959214129210) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 1004421475568648234) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033385995) (lf 3441023) (lf 9002956955159259398182) (lf 5033385995)) (node (lf 92487031319406406267060242) (lf 1008923970718318616) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53332287348821) (lf 8043744299713359953998) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 972885278027612228) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946361877) (lf 1008913531397734458) (lf 114361558204496) (lf 1946361877)) (node (lf 4094124061) (lf 1134992876326518812) (lf 4094124061) (lf 4094124061)) (node (lf 16980386013) (lf 1004413776705437704) (lf 16980386013) (lf 16980386013)) (node (lf 139104597278908) (lf 122609640243282) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 846764701413228692) (lf 9297861653864642740240) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8486466157489704943750) (lf 864786791604420654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 122607895740436) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 882806691161735176) (lf 3440927) (lf 3440927)))) (node (node (node (lf 873778601320824964) (lf 3195229) (lf 990893083024130068) (lf 873778601320824964)) (node (lf 12416524455) (lf 1116985074618007576) (lf 12416524455) (lf 12416524455)) (node (lf 1089990970954113218) (lf 981890277923520576) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175186152) (lf 1004421476105519154) (lf 16175186152) (lf 16175186152))) (node (node (lf 3154255887) (lf 107212852920344) (lf 7674728333653995716650) (lf 3154255887)) (node (lf 1387172460931465236) (lf 8855193845887406506012) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 136354476007638) (lf 1117012562409111636) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775554745) (lf 936857580520210502) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 16913031292) (lf 8560226102284798001212) (lf 5838921751)) (node (lf 16980091037) (lf 8855220874082240544808) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471084095537232) (lf 1099000913752653832) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023615) (lf 120953527591004) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 100065222246416) (lf 1319055) (lf 1319055)) (node (lf 14832722117) (lf 963865983540953134) (lf 14832722117) (lf 14832722117)) (node (lf 13282196226605860044900) (lf 972858889748545556) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391797) (lf 7969903241739952013320) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 9002920916466635718676) (lf 4764803079)) (node (lf 15772016811) (lf 12482723864) (lf 15772016811) (lf 15772016811)) (node (lf 64327672078421) (lf 117661569302606) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315699) (lf 122610043519064) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973577) (lf 756690501989851164) (lf 9002893911361545863218) (lf 1140973577)) (node (lf 9076653869361651826838) (lf 7896026204447548293148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 8855446081551400173658) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 1004418179181199434) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 138546787287075) (lf 8117513256112264724548) (lf 1946378259)) (node (lf 106115624304824) (lf 117659019165736) (lf 106115624304824) (lf 106115624304824)) (node (lf 942187) (lf 107764957872140) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 846751500762972168) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 8855301925681393827856) (lf 4362346525) (lf 4362346525)) (node (lf 114912858300615) (lf 105565330604086) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117024664621449384) (lf 122607895887910) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440961) (lf 101166210138124) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9002812839971183280166) (lf 9739988966106397196292)) (node (lf 4362461225) (lf 15033171992) (lf 4362461225) (lf 4362461225)) (node (lf 65426780905495) (lf 123159932829786) (lf 65426780905495) (lf 65426780905495)) (node (lf 136355885498596) (lf 1004421476776607804) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3422724115) (lf 1080971124630487086) (lf 972885284000301124) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 117658213859356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 122604673400840) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 1004421478118785104) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 963849490866044944) (lf 9003002015344788996178) (lf 1286173)) (node (lf 11953940565910645915652) (lf 9298239969427482083368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 120952655151116) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 7453232278088559411208) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 8265105194513416765456) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 9150666024534118629430) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314408036) (lf 1098983323579875366) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 972880879511109644) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 8117333085738890510356) (lf 286739)) (node (lf 127005875314855) (lf 981870486713761816) (lf 127005875314855) (lf 127005875314855)) (node (lf 63228026216531) (lf 9298239979323086733370) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 1098983323848310826) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 107212047581200) (lf 8560280133385698639910) (lf 13624369291)) (node (lf 133603213598867) (lf 1117012562409111576) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287348761) (lf 8855419053356566134862) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440393833) (lf 1044942878508122180) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5704491029) (lf 12885450816) (lf 1098993770148298834) (lf 5704491029)) (node (lf 8389140541) (lf 8855419025868775440412) (lf 8389140541) (lf 8389140541)) (node (lf 1135030266232520860) (lf 972882532000006152) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 990910671653404760) (lf 1007735) (lf 1007735))) (node (node (lf 990895282853224596) (lf 756683907872915472) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12175328519692063694914) (lf 9150449847353957941294) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577798375) (lf 882810540257738772) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 1044936277747367944) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 7231970434992514236436) (lf 4630585349)) (node (lf 128105521160359) (lf 11677319192) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056095482002) (lf 1135012667535818816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 122608164470844) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 107215269134360) (lf 972870985248866346) (lf 5301985295)) (node (lf 1499191) (lf 7600842270470639566876) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1135030259721961556) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 990900776048754758) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642887) (lf 1008919579315667022) (lf 8560262131081817030716) (lf 14429642887)) (node (lf 516151) (lf 7084387486198430908456) (lf 516151) (lf 516151)) (node (lf 106390194929471083827036192) (lf 105014500835340) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1126035162746568894) (lf 127556167499880) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1269903) (lf 9297978747454954586128) (lf 1269903) (lf 1269903)) (node (lf 13960298692) (lf 1116988373153251374) (lf 13960298692) (lf 13960298692)) (node (lf 13282196226605860028456) (lf 1044916484390510612) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408183) (lf 9002956938666584981512) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 8117513229723985657876) (lf 10134560903)) (node (lf 1053944579064422538) (lf 1080966172666970136) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327403610133) (lf 136353267253326) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867123) (lf 134153237889140) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5435957257) (lf 13087506460) (lf 9003056040948131495986) (lf 5435957257)) (node (lf 136901614297257) (lf 102265050841116) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003407790235) (lf 9150666047623862812768) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 990902975072010314) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 1080981565829988387) (lf 9003002007648207601732) (lf 6107389979)) (node (lf 565315) (lf 138549740404776) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 108858027065356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 828743704423596040) (lf 3252619) (lf 3252619))) (node (node (lf 6509830169) (lf 9664364560) (lf 6509830169) (lf 6509830169)) (node (lf 131405666967695) (lf 123157516910646) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742795) (lf 1004410480183771174) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 972870983906312204) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92918464454789) (lf 3539321) (lf 972878685722574886) (lf 92918464454789)) (node (lf 7583834159) (lf 113255335444504) (lf 7583834159) (lf 7583834159)) (node (lf 119311441748167) (lf 131956428636256) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 1099000917242314812) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 927848737836482614) (lf 1098986073566904388) (lf 10134659219)) (node (lf 102816351084699) (lf 136349911810076) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 1004393985495842824) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 1044957723055947856) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 1116971880478343184) (lf 1098997064119713880) (lf 51129237020685)) (node (lf 47834057990151) (lf 100067235512366) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 127558314950668) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 8117315064743311228936) (lf 3375385) (lf 3375385))) (node (node (lf 1876101) (lf 8265123208911926280208) (lf 1876101) (lf 1876101)) (node (lf 1513271052884099088) (lf 12482936890) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1639378441600868452) (lf 122607895920682) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293515) (lf 972885277557686284) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 9002812830075578630164) (lf 1204357)) (node (lf 1035923583082487942) (lf 1134992876326060056) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 102157552558725185994768402) (lf 119859653066816) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722695761) (lf 1004406082942500914) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944059559941) (lf 878304191582781456) (lf 9002812842170206535722) (lf 15944059559941)) (node (lf 133053390676114) (lf 1135030259721961496) (lf 133053390676114) (lf 133053390676114)) (node (lf 66526426865689) (lf 9298239990318203011150) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950943320) (lf 107759388057668) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10470203538) (lf 13826023502) (lf 1098997068683182168) (lf 10470203538)) (node (lf 106115557187741) (lf 9150666010240467468316) (lf 106115557187741) (lf 106115557187741)) (node (lf 778327) (lf 1044940126038065160) (lf 778327) (lf 778327)) (node (lf 974943) (lf 118760074477656) (lf 974943) (lf 974943))) (node (node (lf 221207) (lf 95667175669776) (lf 221207) (lf 221207)) (node (lf 14698537163) (lf 117659421818926) (lf 14698537163) (lf 14698537163)) (node (lf 16040911015) (lf 1004411578487455764) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 8117414143935113560072) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 8560136008302017871892) (lf 10000343173)) (node (lf 15637749897) (lf 1080959575597105176) (lf 15637749897) (lf 15637749897)) (node (lf 48933972369429) (lf 9298140903429819285568) (lf 48933972369429) (lf 48933972369429)) (node (lf 7718199347) (lf 108864470450246) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 117660831105048) (lf 891813893235064882) (lf 13892722831)) (node (lf 11437512784544503480342) (lf 8855220867485170778140) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 67626072694859) (lf 8855419057754612645974) (lf 67626072694859) (lf 67626072694859)) (node (lf 1121531563521933528) (lf 108864469827654) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 48929945329673) (lf 119859854393428) (lf 1044938474891575356) (lf 48929945329673)) (node (lf 1564855) (lf 9150422822457658785832) (lf 1564855) (lf 1564855)) (node (lf 123709622460577) (lf 122606955347980) (lf 123709622460577) (lf 123709622460577)) (node (lf 8658067521) (lf 1099005860212703327) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 8855274904083629555728) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 8855419035764380090414) (lf 1695823) (lf 1695823)) (node (lf 136905372803301) (lf 1098983322371915796) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359035) (lf 8560280116893024223240) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 972858890620960788) (lf 13355835527)) (node (lf 3154468903) (lf 1008911876090232856) (lf 3154468903) (lf 3154468903)) (node (lf 64327135043605) (lf 15033172052) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 882808887433527356) (lf 8121131093) (lf 8121131093))) (node (node (lf 87970662170760) (lf 13087604776) (lf 972880885953790012) (lf 87970662170760)) (node (lf 136352328261814) (lf 105563585773596) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029609626) (lf 122604673818632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 1044957722653294666) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 1135043458626453624) (lf 972886378411655238) (lf 12550643867)) (node (lf 1614019) (lf 1080956277062533160) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 122609103093772) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 7748299118475156291592) (lf 3326211) (lf 3326211))) (node (node (lf 10805813393) (lf 131951059927056) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125297862) (lf 8265069186607118663734) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 1004418176765280294) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 107764488110092) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92368641532038) (lf 3391869) (lf 7674728331454972461094) (lf 92368641532038)) (node (lf 7583637521) (lf 1117005965339246616) (lf 7583637521) (lf 7583637521)) (node (lf 135804116164807) (lf 138554572243056) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 909834889686761540) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 972888582535184458) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 8043708243428550230044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492372788973043740) (lf 122607895642120) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245789) (lf 972892981051457618) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 6862891436130552741904) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504384708614) (lf 9150404811357684154414) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 134148203995148) (lf 15638241477) (lf 15638241477)) (node (lf 3244315) (lf 828755799051681800) (lf 3244315) (lf 3244315))) (node (node (lf 30239724199943) (lf 8855446040869469945872) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027448465) (lf 138550948364346) (lf 14027448465) (lf 14027448465)) (node (lf 7584210991) (lf 1004410480452206634) (lf 7584210991) (lf 7584210991)) (node (lf 3490127) (lf 1044953867785797644) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 7748380189865518874644) (lf 90117)) (node (lf 88859811084653856798556166) (lf 9298275985030361579536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353681) (lf 1135009369000935482) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 1004417077522071594) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885787659) (lf 3359103) (lf 8560199068592405823526) (lf 2885787659)) (node (lf 1466419) (lf 131948912214040) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1080977167783460942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 945863686705791044) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 107214866645050) (lf 945870283305795664) (lf 7748434236364146507923)) (node (lf 4362575931) (lf 1008892084881096732) (lf 4362575931) (lf 4362575931)) (node (lf 16980353243) (lf 891817738707189768) (lf 16980353243) (lf 16980353243)) (node (lf 139105000128700) (lf 1044950569250971730) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 121506572230805) (lf 8264843985735028801552) (lf 121506572230805) (lf 121506572230805)) (node (lf 963883583311200390) (lf 9150422825756193669166) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 1004400583371014164) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8560090965708674318344) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3490139) (lf 936849887495585812) (lf 1204363)) (node (lf 7046766631) (lf 963862685005709336) (lf 7046766631) (lf 7046766631)) (node (lf 120410953375891) (lf 7896134310629814681664) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279995991999184976) (lf 936846585403932722) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1206980094170578948) (lf 1008913528579162128) (lf 1044936280029069354) (lf 1206980094170578948)) (node (lf 7852236821) (lf 92369446043676) (lf 7852236821) (lf 7852236821)) (node (lf 136904298930391) (lf 1117010363385823316) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710125199448) (lf 909835989198389318) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 3691192343) (lf 15033983072) (lf 9002893916859104002108) (lf 3691192343)) (node (lf 12953559197) (lf 783718699776720936) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 122604674187272) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 1099000919121363032) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 9297942718657935556624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 8265069182209072152622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 945837291984273428) (lf 1908841) (lf 1908841)) (node (lf 3326257) (lf 8560172030501967134728) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1613957) (lf 3309923) (lf 7969876226739257507860) (lf 1613957)) (node (lf 10994736881380117200906) (lf 1080963973643681816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 46734814781461) (lf 9298239982621621616704) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 118759604551743) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 136347495456792) (lf 9002857882564526833714) (lf 1187857)) (node (lf 135801968418983) (lf 100066027552796) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 9298167937122211463254) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 936859779543466058) (lf 2056315) (lf 2056315))) (node (node (lf 10330573015638421454856) (lf 136347495596067) (lf 936856481880997956) (lf 10330573015638421454856)) (node (lf 11806492703664705601568) (lf 9298023796645367906344) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 14966784012) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 666607512983797768) (lf 8657969217) (lf 8657969217))) (node (node (lf 1318945) (lf 7896071233846752313360) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929465358) (lf 9298276001523035996206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992019110461608) (lf 860285396503117862) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3350935) (lf 882786895388639244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3309941) (lf 828755801064947750) (lf 1122313)) (node (lf 1071961176664260774) (lf 688152) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587159) (lf 123159664394326) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982863588) (lf 1004418178241675324) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 114359947894920) (lf 107214061338670) (lf 909834889216999492) (lf 114359947894920)) (node (lf 94902964506261946789871642) (lf 9150449837458353291292) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555816989) (lf 127558314950719) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 945870277333106768) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 864770297587499024) (lf 972891875969794128) (lf 14698111115)) (node (lf 1459221260487139394) (lf 8265123222106065813544) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925315) (lf 118760074313740) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 828753600028393480) (lf 3326217) (lf 3326217))) (node (node (lf 15101075617) (lf 1080943082922999824) (lf 15101075617) (lf 15101075617)) (node (lf 1712209) (lf 8855446061760190873654) (lf 1712209) (lf 1712209)) (node (lf 1126030764498567338) (lf 1044957720237375526) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260743) (lf 127555697704972) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 90119) (lf 3277139) (lf 9002758786880050085908) (lf 90119)) (node (lf 96218610196615) (lf 10469212184) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834460741651) (lf 9150593969139103825978) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911023) (lf 1004423674591936554) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 3506559) (lf 8560262118987189125158) (lf 5033517067)) (node (lf 102816619585683) (lf 1080981565829988376) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882133) (lf 8265105228598277226574) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 1004421477313478724) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 1116999922454822970) (lf 1098992670636671056) (lf 46731190542357)) (node (lf 8389107771) (lf 8043744272225569259548) (lf 8389107771) (lf 8389107771)) (node (lf 15101304989) (lf 936853734980976648) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 1098993770618060882) (lf 1056891) (lf 1056891))) (node (node (lf 990879889489084564) (lf 6420223621556246741008) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 846758098034458644) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 909828288926007304) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3244381) (lf 1044936278552674324) (lf 1089541)) (node (lf 11342766217) (lf 819750793317302296) (lf 11342766217) (lf 11342766217)) (node (lf 981902380672499858) (lf 1008911876090396736) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175186128) (lf 1044957721042681906) (lf 16175186128) (lf 16175186128))) (node (node (lf 5301739535) (lf 107214061027352) (lf 7453376411968333201450) (lf 5301739535)) (node (lf 169332575715348) (lf 6715398554930970476572) (lf 169332575715348) (lf 169332575715348)) (node (lf 16644776150) (lf 1135026961187029076) (lf 16644776150) (lf 16644776150)) (node (lf 136905775456473) (lf 1004417079401119814) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282159251) (lf 113262784577614) (lf 936852083834486844) (lf 12282159251)) (node (lf 1135012671898730652) (lf 9150368779262130241576) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106389051217826615441096736) (lf 105013292728332) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1958111) (lf 122610311331932) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 819734302656217104) (lf 1564833) (lf 1564833)) (node (lf 14832771269) (lf 981880382318870574) (lf 14832771269) (lf 14832771269)) (node (lf 108807751488355205487820840) (lf 1004421474092253204) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424565) (lf 7969930263337716285448) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 7969930269934786052116) (lf 4764917767)) (node (lf 12550758539) (lf 927843783054671896) (lf 12550758539) (lf 12550758539)) (node (lf 51133264076821) (lf 119860592590926) (lf 51133264076821) (lf 51133264076821)) (node (lf 16309182643) (lf 127558315606120) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957193) (lf 878297595318222876) (lf 9002947954557074407474) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 8043600157037493141532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 9150593986731289870426) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 972888583004946506) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 138551552344148) (lf 9002956971651933814852) (lf 1946378251)) (node (lf 106115624304800) (lf 123156577386536) (lf 106115624304800) (lf 106115624304800)) (node (lf 876579) (lf 107758515421196) (lf 876579) (lf 876579)) (node (lf 3195139) (lf 972852292208394248) (lf 3195139) (lf 3195139))) (node (node (lf 6509830173) (lf 9150449830861283524624) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967755) (lf 8855301946572114755638) (lf 131405666967755) (lf 131405666967755)) (node (lf 1925227) (lf 860290894061338662) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 972868784883023884) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061023700435124228) (lf 3424633) (lf 846777896155971622) (lf 9740061023700435124228)) (node (lf 3154452497) (lf 16107044888) (lf 3154452497) (lf 3154452497)) (node (lf 103367511432038939215151174) (lf 131956025983066) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 138554908754148) (lf 1044957721713770556) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570207763) (lf 1135014320159031342) (lf 990899682509815876) (lf 5570207763)) (node (lf 103916399648939) (lf 119857237147676) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 666607518017028104) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 990906273606893648) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025421) (lf 981863889643962384) (lf 9003002018643323879512) (lf 33537051025421)) (node (lf 11953940565910645915652) (lf 9298275998224501112872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 122610311200780) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 7674593206973476683784) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 8855401004873196158992) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 9298239977124063477814) (lf 62128917192721) (lf 62128917192721)) (node (lf 1639371844329750628) (lf 1098969576328912934) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195211) (lf 990895278289027084) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 9002776801278559600660) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1008892084880637976) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 113262583201856) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 1099000916034355242) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 878287698908119056) (lf 1044926380263669798) (lf 13624500363)) (node (lf 102266796662930) (lf 1135026961187029016) (lf 102266796662930) (lf 102266796662930)) (node (lf 66526426882073) (lf 9150566958536455831630) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621122665) (lf 1044942872669577284) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83418980732527781374738436) (lf 13087801408) (lf 990910677626093656) (lf 83418980732527781374738436)) (node (lf 68723839311901) (lf 9298140883638609985564) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 1004421473286946824) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 1004423677678944344) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 8855193839290336739344) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 9298023799943902789678) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257863) (lf 882786897200971796) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 101164197445640) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 7453331363877431509012) (lf 1409392645)) (node (lf 128104447402121) (lf 927837185984806936) (lf 128104447402121) (lf 128104447402121)) (node (lf 51133264076883) (lf 8855401031261475225664) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679251) (lf 107764958822468) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 1597464) (lf 9002983978956046925866) (lf 9731956875)) (node (lf 11437260579116744491030) (lf 783712102706954268) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 51133398278219) (lf 1117024657037197396) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 1004423676470984774) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 1080977173353726030) (lf 9002983988851651575868) (lf 14429905047)) (node (lf 516143) (lf 102265856147496) (lf 516143) (lf 516143)) (node (lf 123709890961617) (lf 91265840758796) (lf 123709890961617) (lf 123709890961617)) (node (lf 8658067577) (lf 127550597431391) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 102264245534736) (lf 1564827) (lf 1564827)) (node (lf 14765654218) (lf 1135002771931168814) (lf 14765654218) (lf 14765654218)) (node (lf 136905372803303) (lf 1044957719029415956) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 8560262102494514708488) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 9002956945263654748180) (lf 11208302727)) (node (lf 1548459) (lf 1116994970222805016) (lf 1548459) (lf 1548459)) (node (lf 64327672045637) (lf 138552290541646) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566579) (lf 134152767570015) (lf 8389566579) (lf 8389566579))) (node (node (lf 5436088337) (lf 107212853379100) (lf 1098976173398786098) (lf 5436088337)) (node (lf 136902151184553) (lf 8264979100320919928860) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029675210) (lf 9298240000213807661152) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 1004423676739420234) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957988797898440714) (lf 1135024762163740707) (lf 1044942872938086468) (lf 85232590957988797898440714)) (node (lf 581699) (lf 963862685006069800) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 122608834625548) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 6936642379230459625480) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 117657408552976) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 131953610063926) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742763) (lf 1004411579695415334) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 101167015542796) (lf 3195205) (lf 3195205)))) (node (node (node (lf 756683911430455428) (lf 3187075) (lf 1044936279760633894) (lf 756683911430455428)) (node (lf 7583686673) (lf 963883575726948376) (lf 7583686673) (lf 7583686673)) (node (lf 135804250415315) (lf 136354475212896) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 891820491177246788) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 107214598209590) (lf 909835988728627270) (lf 10403094675)) (node (lf 138001260109995) (lf 138548935098396) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492374438441861204) (lf 1004396184519131144) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 114356457824336) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 1134986279256260624) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504854511682) (lf 819750795330633774) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315693637) (lf 12818677772) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 8560036922513145774088) (lf 3408153) (lf 3408153))) (node (node (lf 15302197380) (lf 8855419019271705673744) (lf 15302197380) (lf 15302197380)) (node (lf 1513271053890756624) (lf 123157785346106) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1957999) (lf 1004406082405629994) (lf 1957999) (lf 1957999)) (node (lf 3342667) (lf 972886377069330444) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 846777894948012052) (lf 1597573)) (node (lf 1035927981128999046) (lf 783718697226534936) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102158438002440724053245970) (lf 123158187999296) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194665) (lf 882810542271004722) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887580933094851559428) (lf 878307490117713936) (lf 882806693443436586) (lf 9887580933094851559428)) (node (lf 1089973376620322962) (lf 1117024657037197336) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526963769369) (lf 9298276019115222040654) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872528070710259515496) (lf 122608700719172) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10000416900) (lf 1597524) (lf 127555697737832) (lf 10000416900)) (node (lf 139101174472891) (lf 9298239962830412316700) (lf 139101174472891) (lf 139101174472891)) (node (lf 778319) (lf 1044909887320743944) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 118754504335448) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 783705505637187600) (lf 221199) (lf 221199)) (node (lf 15772278987) (lf 123156980039726) (lf 15772278987) (lf 15772278987)) (node (lf 16577781959) (lf 909808494965243924) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 8560136001704948105224) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122437) (lf 3514795) (lf 846758101054357524) (lf 1122437)) (node (lf 128105521160329) (lf 1116988373152940056) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995625029) (lf 8855446067257749012544) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 122608835559494) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 119859854393368) (lf 936849889508851762) (lf 11745222795)) (node (lf 101717107957927) (lf 9150368772665060474908) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 9150566962934502342742) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531563521933496) (lf 108858899685446) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10330320810210796666888) (lf 123151745450019) (lf 7674737355146901635140) (lf 10330320810210796666888)) (node (lf 1564847) (lf 105564391079976) (lf 1564847) (lf 1564847)) (node (lf 1013431976714764496) (lf 97862910623756) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8658034801) (lf 1099005867393450088) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 9150422809263519252496) (lf 1826967) (lf 1826967)) (node (lf 44535523139655) (lf 8855446057362144362542) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789388457) (lf 1098959680724262932) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 1044909887589253128) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 9002983966861419020308) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 1080969471201902616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632852) (lf 16107044948) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 1004410481660166204) (lf 8389566549) (lf 8389566549))) (node (node (lf 936836693155233928) (lf 878301994572759086) (lf 990895284463304764) (lf 936836693155233928)) (node (lf 136351858475176) (lf 864776895999770652) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956382669815962) (lf 14965792780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 111057922941002) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 702640708586242064) (lf 8560262138778398425162) (lf 14698127515)) (node (lf 1630403) (lf 1116985074618368040) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 114355585286156) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 8559955857719852957704) (lf 3178761) (lf 3178761))) (node (node (lf 12953329821) (lf 136349106503696) (lf 12953329821) (lf 12953329821)) (node (lf 8191291231262545068174) (lf 1008906378532257846) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 1004421475300212774) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 111063023042572) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92368641532036) (lf 3416479) (lf 7748515307749944885286) (lf 92368641532036)) (node (lf 7583834129) (lf 1135020364117164056) (lf 7583834129) (lf 7583834129)) (node (lf 118211661586583) (lf 138555109113976) (lf 118211661586583) (lf 118211661586583)) (node (lf 113038991888536552793096246) (lf 909834883244310596) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161207443) (lf 1116999922186387510) (lf 990902981044699210) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 8855364982673246896156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441811996) (lf 1004406080123928584) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067245757) (lf 972892974609006674) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 7084252365015470014480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 9297978763947629002798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 134155384815628) (lf 1908965) (lf 1908965)) (node (lf 3375389) (lf 7453250292487068925960) (lf 3375389) (lf 3375389))) (node (node (lf 56628540203047) (lf 9150593946049359642640) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085573265) (lf 8265069188806141919290) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449731119) (lf 891817740988891178) (lf 7449731119) (lf 7449731119)) (node (lf 3178833) (lf 118754504278028) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 7969741118750436147220) (lf 155653)) (node (lf 88859811120682653817520134) (lf 756690501989793816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1080987069898670224) (lf 8265105217603160948794) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943823) (lf 1004418177033715754) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 3383707) (lf 8560226090190170095654) (lf 5033271307)) (node (lf 3959873587) (lf 136347495596056) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 1117005965339295822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 945863680263340100) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 963877535123947578) (lf 972891881070067792) (lf 1220629)) (node (lf 35738222026781) (lf 1080949679992766492) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853149) (lf 1004411577682149384) (lf 14832853149) (lf 14832853149)) (node (lf 1139548161054572732) (lf 1044957723190165586) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121506840682645) (lf 8855139796094808195088) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 9297996778346138517550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986815079) (lf 101165002383380) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 9002812823478508863496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3539291) (lf 945857086750343188) (lf 1597579)) (node (lf 57727112241161) (lf 1008898681950502936) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092909203) (lf 8265069192104676802624) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192074449) (lf 1004418177570586674) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1206980094371930116) (lf 1080971122617221136) (lf 101166479147050) (lf 1206980094371930116)) (node (lf 169328817618964) (lf 756690504942682140) (lf 169328817618964) (lf 169328817618964)) (node (lf 136354476007638) (lf 1135024762163740756) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775554793) (lf 909835982755938374) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838675991) (lf 16107724912) (lf 7969903270327254335548) (lf 5838675991)) (node (lf 16980123837) (lf 7895990182247599030312) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1098983321566609416) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 1044956066809110620) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 6863008529720864587792) (lf 1319067) (lf 1319067)) (node (lf 14027415749) (lf 8855364992568851546158) (lf 14027415749) (lf 14027415749)) (node (lf 66528037642343) (lf 1004418175557320724) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162419) (lf 9002893888271801679880) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3342691) (lf 8117450179329202356244) (lf 1105927)) (node (lf 12550791339) (lf 1116992771199516696) (lf 12550791339) (lf 12550791339)) (node (lf 64327135158293) (lf 9298276011418640646208) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 118760075100248) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 136352529055768) (lf 7674728338052042227762) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 7600878299267658596380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 9150666042126304673878) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 1004417079669555274) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330573015638421438472) (lf 136347495596099) (lf 9002947964452679057476) (lf 10330573015638421438472)) (node (lf 106115557171361) (lf 113260972589096) (lf 106115557171361) (lf 106115557171361)) (node (lf 876647) (lf 103360468844556) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 747672307484426248) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214830105) (lf 8043645186436697161744) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929432590) (lf 102266795671606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117020816129425576) (lf 1004400584578973734) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375425) (lf 972858889278226444) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 7453250308979743342630) (lf 13745036271623)) (node (lf 1071961176664260750) (lf 14362001432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003847) (lf 131955757547606) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863588) (lf 972882535489667132) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 981891932828155950) (lf 936856486981271620) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 113260167282716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 105012487356424) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 1004418179583852624) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 9663873040) (lf 8117540285406610391122) (lf 14698373275)) (node (lf 1459212463387459588) (lf 8855446054063609479208) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1990851) (lf 118753631862796) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 6936723444023752441864) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453062800) (lf 1116971880478834704) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62128917192783) (lf 9150593966940080570422) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930667) (lf 105014501408806) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293511) (lf 12348915724) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286727) (lf 3391829) (lf 828755799856988180) (lf 286727)) (node (lf 127005338443943) (lf 927827290380009496) (lf 127005338443943) (lf 127005338443943)) (node (lf 63228026200147) (lf 9298167921729048674362) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040714415) (lf 1044957720505810986) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3539327) (lf 972868786225610790) (lf 11476787339)) (node (lf 133603213631667) (lf 1117010363385823256) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106603545) (lf 9298122896727891165262) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577650871) (lf 990899676537126980) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677893637) (lf 1135014320964337722) (lf 972892980581695570) (lf 1677893637)) (node (lf 68723570860061) (lf 8265105201110486532124) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 1004417075240370184) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 1099000918718709842) (lf 1056887) (lf 1056887))) (node (node (lf 990895282853224602) (lf 7084306408210998558736) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 58829979639883) (lf 8265006131814288850990) (lf 58829979639883) (lf 58829979639883)) (node (lf 6912794663) (lf 846758100181942292) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 936849886690279432) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3277149) (lf 101165002752020) (lf 872488965)) (node (lf 15637749927) (lf 837765192095219736) (lf 15637749927) (lf 15637749927)) (node (lf 1089988771729391762) (lf 1080969471202066496) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507124957392) (lf 122607492759602) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5301723147) (lf 107214597963800) (lf 8560199070791429079082) (lf 5301723147)) (node (lf 1387172460931465236) (lf 7084333436405832597532) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 136354476007638) (lf 1080987063388209236) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775456441) (lf 1004418178912763974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642899) (lf 963883583041880142) (lf 9002947960054632546364) (lf 14429642899)) (node (lf 532543) (lf 100066832859176) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537184) (lf 81370235961356) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 1098999263142862940) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 8855256889685120040976) (lf 1826977) (lf 1826977)) (node (lf 120960239354052) (lf 1008901980485746734) (lf 120960239354052) (lf 120960239354052)) (node (lf 13282160193960349040680) (lf 990873288258060308) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506485) (lf 7969939270536971042824) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 9002947938064399990804) (lf 4765048839)) (node (lf 15772115115) (lf 102260219002904) (lf 15772115115) (lf 15772115115)) (node (lf 64327403610181) (lf 123159127523406) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 12819300460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 878301993364799516) (lf 8560262125584258891826) (lf 44531361882121)) (node (lf 106115288719529) (lf 8855256896282189807644) (lf 106115288719529) (lf 106115288719529)) (node (lf 120410684874907) (lf 9298167939321234718810) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332443) (lf 972888576562495562) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959660571) (lf 981902379597906006) (lf 8117540277710028996676) (lf 3959660571)) (node (lf 106115624272032) (lf 131952670539816) (lf 106115624272032) (lf 106115624272032)) (node (lf 942147) (lf 122608700391436) (lf 942147) (lf 942147)) (node (lf 3219847) (lf 1044909887320064008) (lf 3219847) (lf 3219847))) (node (node (lf 2214797329) (lf 9298023783451228373008) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967751) (lf 12214501430) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976939) (lf 882810541465698342) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 1044926379994693644) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061028098481635332) (lf 3449251) (lf 882806693175001126) (lf 9740061028098481635332)) (node (lf 7583686697) (lf 16643981336) (lf 7583686697) (lf 7583686697)) (node (lf 103367511432038939215151126) (lf 136354072559706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138555110105316) (lf 103361341546556) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5570256915) (lf 878304194132918326) (lf 1044942878038360132) (lf 5570256915)) (node (lf 103916399648923) (lf 123155772080156) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 1004384089891045384) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 1044949475577888848) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143888187405) (lf 1008885487810838544) (lf 1044953868054364248) (lf 18143888187405)) (node (lf 125357547602052) (lf 6863008546213539004462) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852597349) (lf 127556167467020) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 7748380183268449107976) (lf 3326221) (lf 3326221))) (node (node (lf 1384581) (lf 9150548910053085855760) (lf 1384581) (lf 1384581)) (node (lf 1513271053890756686) (lf 105565599039546) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1639378441600868458) (lf 1099000915765919782) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244363) (lf 1098981670956531724) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 6936777493816350752788) (lf 1106053)) (node (lf 819750800968704134) (lf 1080949679992307736) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 63228026183699) (lf 12885590080) (lf 63228026183699) (lf 63228026183699)) (node (lf 7584211053) (lf 105015709941810) (lf 7584211053) (lf 7584211053))) (node (node (lf 909820593553129611) (lf 878297594512916496) (lf 9003056034351061729318) (lf 909820593553129611)) (node (lf 133053390700723) (lf 1080987063388209176) (lf 133053390700723) (lf 133053390700723)) (node (lf 66526963769429) (lf 9298140911126400680014) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077785) (lf 1044957722250641476) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85771907383428) (lf 1008913531800387648) (lf 1044953873154637912) (lf 85771907383428)) (node (lf 8389107741) (lf 8855446047466539712540) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 990866691188293640) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 1044953873624399960) (lf 1007711) (lf 1007711))) (node (node (lf 270359) (lf 6715398548333900709904) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 113261375242286) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15638257831) (lf 1004410478975811604) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 1098979473275912200) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 7674692292762348781588) (lf 4630618117)) (node (lf 12416524425) (lf 95663149137944) (lf 12416524425) (lf 12416524425)) (node (lf 48933972369477) (lf 8265123235300205346880) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 107764488331332) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 113262784528408) (lf 9003001993354556440618) (lf 9731956871)) (node (lf 11437512784544503578662) (lf 8043564128240474112028) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 67626206978131) (lf 1135039055815114836) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905641107641) (lf 1044943978019749958) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 963870385950048390) (lf 1135020368882270286) (lf 8560280145480326545468) (lf 963870385950048390)) (node (lf 1581247) (lf 837761895305265192) (lf 1581247) (lf 1581247)) (node (lf 123709890961569) (lf 122606686879756) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067569) (lf 127558314983528) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 837748701165731856) (lf 1826971) (lf 1826971)) (node (lf 14765605060) (lf 8855401021365870575662) (lf 14765605060) (lf 14765605060)) (node (lf 132506789404841) (lf 81371108990996) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506487) (lf 972852293551194120) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 8117540251321749930004) (lf 13355786375)) (node (lf 1540266) (lf 12885426200) (lf 1540266) (lf 1540266)) (node (lf 51132995510293) (lf 14362001492) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 134155385372788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059465) (lf 1008913529384468508) (lf 882808893406216252) (lf 114908697059465)) (node (lf 105565532897448) (lf 8855274910680699322396) (lf 105565532897448) (lf 105565532897448)) (node (lf 8191345281055680184474) (lf 9298276029010826690656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 1044946177043005514) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 1008926176385433690) (lf 7969903275824812474438) (lf 10537361555)) (node (lf 614467) (lf 981877083783987240) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 111063492804620) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 7231790284410349322248) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 119856431841296) (lf 6509830161) (lf 6509830161)) (node (lf 113813078204559) (lf 136351656640566) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960523) (lf 909832139229970470) (lf 7449960523) (lf 7449960523)) (node (lf 3227973) (lf 1098976173398310924) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79174032212100) (lf 3219847) (lf 101166210711590) (lf 79174032212100)) (node (lf 4362412049) (lf 981897974504865816) (lf 4362412049) (lf 4362412049)) (node (lf 119311441748119) (lf 138553498501216) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 891820484734795844) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 963877534855512118) (lf 972886383511928902) (lf 12013707411)) (node (lf 138001260109979) (lf 927827290783072284) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839366271999406669852) (lf 1004400582565707784) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852565098911132447113276) (lf 122609506025552) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 6420169578360718196752) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027664488512300269574) (lf 8264961095818015064110) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564549) (lf 7248535564) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 747672312182259720) (lf 3424537) (lf 3424537))) (node (node (lf 1368103) (lf 9150566924451595370512) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 131953878499386) (lf 15101206735) (lf 15101206735)) (node (lf 7584211051) (lf 882810541734133802) (lf 7584211051) (lf 7584211051)) (node (lf 3359055) (lf 972888576092618764) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 882806691967041556) (lf 1138823)) (node (lf 1035927981531652230) (lf 864783491727163416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102158438020455122562727954) (lf 131954281152576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584194641) (lf 1004410480989077554) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887580933094851559428) (lf 13087408144) (lf 909828291207708714) (lf 9887580933094851559428)) (node (lf 4094058517) (lf 1135039055815114776) (lf 4094058517) (lf 4094058517)) (node (lf 12691900407449987498068) (lf 981902372551442516) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 13872528070710259515480) (lf 1098986074036666436) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 85771907383428) (lf 14362001443) (lf 134152767570028) (lf 85771907383428)) (node (lf 12685107357) (lf 9298275991627431346204) (lf 12685107357) (lf 12685107357)) (node (lf 1843423) (lf 1044957718224109576) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 122610042896472) (lf 2056439) (lf 2056439))) (node (node (lf 778267) (lf 7895990169053459496976) (lf 778267) (lf 778267)) (node (lf 15772377291) (lf 131953073193006) (lf 15772377291) (lf 15772377291)) (node (lf 16577781927) (lf 1004413777510744084) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 9002857859474782650376) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 9002857866071852417044) (lf 13221568645)) (node (lf 1044936279962468488) (lf 1135002771930857496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045651) (lf 9150593972437638709312) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 122609103994954) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 123158389325848) (lf 972878686527881266) (lf 11745222791)) (node (lf 135802102669491) (lf 9297942725255005323292) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 9298140915524447191126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521802424) (lf 122608834936902) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84628054144109948558278664) (lf 123158389325908) (lf 7969903274725300846660) (lf 84628054144109948558278664)) (node (lf 1581121) (lf 864783493069537320) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 122607492284428) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034785) (lf 134153237332076) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564815) (lf 9297996761853464100880) (lf 1564815) (lf 1564815)) (node (lf 61028331806791) (lf 9150593962542034059310) (lf 61028331806791) (lf 61028331806791)) (node (lf 136904835899561) (lf 1099000914557960212) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440955) (lf 9003056017858387312648) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 9003001981259928535060) (lf 13355901063)) (node (lf 96218744414351) (lf 1116998268757737496) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400518164) (lf 16643981396) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434676557187077582389332) (lf 1004411581171810364) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114358941237384) (lf 878307492130979886) (lf 1044938479991849020) (lf 114358941237384)) (node (lf 136352328261800) (lf 8043645193033766928412) (lf 136352328261800) (lf 136352328261800)) (node (lf 1810525) (lf 122605479125012) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 122609103372362) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 783705503086870544) (lf 972888577434910794) (lf 12550627475)) (node (lf 1663171) (lf 1134999473396285480) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 122609505796108) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 666607518889443336) (lf 3211529) (lf 3211529))) (node (node (lf 15100813469) (lf 138548129792016) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092566125297806) (lf 1080963973643927606) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250187) (lf 990896932522786854) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 114361557975052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 3441021) (lf 8560172046994641551398) (lf 1138699)) (node (lf 1369155862459121680) (lf 117653516222488) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 9076798002144061571270) (lf 963883575726997582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130803) (lf 1004413780731969604) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 1135014320695902262) (lf 1044946176573243466) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 9298086840443081441308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 882810539452432392) (lf 15101305051) (lf 15101305051)) (node (lf 139105067049149) (lf 1004421478253002834) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280076) (lf 85771570872336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 102266258800686) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 860278798225293332) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 7969759126551875895304) (lf 3391773) (lf 3391773))) (node (node (lf 56628003266567) (lf 9298167898639304491024) (lf 56628003266567) (lf 56628003266567)) (node (lf 16175079633) (lf 9150512904345811009594) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 1004411579963850794) (lf 16175194347) (lf 16175194347)) (node (lf 3211601) (lf 828753600833699860) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 8117315071340380995604) (lf 286725)) (node (lf 88859811120685952352403462) (lf 783712100156669976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 9150566947541339553850) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 972882534281707562) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033287691) (lf 3408255) (lf 8560235097389424853030) (lf 5033287691)) (node (lf 7718002739) (lf 138546787287064) (lf 7718002739) (lf 7718002739)) (node (lf 1777753) (lf 1135020364117213262) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 1004418178778546244) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329107) (lf 981891933633462330) (lf 1044949475108126800) (lf 1946329107)) (node (lf 68723839311931) (lf 1116978477548601372) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 909832137216704520) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104999932092) (lf 115455969452114) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121508719730837) (lf 9150287701274697891856) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575395639430) (lf 105564793733166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 101165002645524) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 846777894142705672) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3178845) (lf 972878684514615316) (lf 1597587)) (node (lf 7046766601) (lf 1080956277062172696) (lf 7046766601) (lf 7046766601)) (node (lf 133605361344659) (lf 9150512907644345892928) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507124957392) (lf 972882534818578482) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1171471) (lf 1135014318145765392) (lf 7453367404769078444074) (lf 1171471)) (node (lf 169332575797298) (lf 8264898035527627112476) (lf 169332575797298) (lf 169332575797298)) (node (lf 15034163414) (lf 1008926169741606996) (lf 15034163414) (lf 15034163414)) (node (lf 136905775554777) (lf 1004413780866187334) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3691175943) (lf 16644595832) (lf 7969930291925018607676) (lf 3691175943)) (node (lf 139101174472861) (lf 8264925063722461151272) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555800657) (lf 1098953083654496264) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023647) (lf 1044957723861254236) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 7084369458605781860368) (lf 1319063) (lf 1319063)) (node (lf 14832771275) (lf 9150512897748741242926) (lf 14832771275) (lf 14832771275)) (node (lf 66528037642281) (lf 972882532805312532) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 7969885227341442498568) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 9002893894868871446548) (lf 2617319431)) (node (lf 11745452171) (lf 864793387331960856) (lf 11745452171) (lf 11745452171)) (node (lf 51133264076869) (lf 13825114190) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315731) (lf 118759604609112) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973581) (lf 138551552344088) (lf 7969876243231931924530) (lf 1140973581)) (node (lf 9076653869361651925142) (lf 819740899725983772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 9298239994716249522262) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 945866978798223434) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 136352529055828) (lf 7969939303522319876164) (lf 1269787)) (node (lf 869299194305118368) (lf 11274977320) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942183) (lf 122608163454988) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 101164196659208) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 8265006115321614434320) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644899552838074382) (lf 837769591886659638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1117024664621465768) (lf 105015709843494) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408193) (lf 1098959680723648524) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541666230281) (lf 3309943) (lf 8560054953404329705510) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 14630469656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 136353804124246) (lf 47834326425623) (lf 47834326425623)) (node (lf 138555110105330) (lf 972880879981101116) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1812111379) (lf 1008913530592428078) (lf 945863686236028996) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 10469670940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 74773166129160) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558125) (lf 972891875097378896) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 79170474541072) (lf 9002984000946279481426) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 9150593959243499175976) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1089999768121016514) (lf 122610042732556) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3195149) (lf 7231871349203642138632) (lf 3195149) (lf 3195149))) (node (node (lf 319523) (lf 1134986279256752144) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 9298167919530025418806) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930661) (lf 122606687453222) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342663) (lf 134152767569932) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 6936741465019331723284) (lf 155659)) (node (lf 100616656707719) (lf 85767544340504) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033483997203) (lf 9150666026733141884986) (lf 50033483997203) (lf 50033483997203)) (node (lf 8855513644349823500462) (lf 122606955888682) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 1597475) (lf 9002983976757023670310) (lf 11476885643)) (node (lf 133602945163411) (lf 1008926169741606936) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769431) (lf 8265123242996786741326) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 1004423676336767044) (lf 2039929) (lf 2039929))) (node (node (lf 5704458261) (lf 12885426211) (lf 990907379091210322) (lf 5704458261)) (node (lf 4362575901) (lf 8265123215508996046876) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 1004418174752014344) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 990910678095855704) (lf 1056863) (lf 1056863))) (node (node (lf 990895282651873428) (lf 92368640737296) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 50033081278475) (lf 8855301942174068244526) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040927463) (lf 1004406080929234964) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 972878683709308936) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1098979474081218580) (lf 1409359877)) (node (lf 101716168335497) (lf 864786790262095896) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089990970752647314) (lf 1116998268757901376) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175136976) (lf 1099000916571226162) (lf 16175136976) (lf 16175136976))) (node (node (lf 5301723143) (lf 107214866432024) (lf 909820590465564714) (lf 5301723143)) (node (lf 169332575797268) (lf 95667980976156) (lf 169332575797268) (lf 169332575797268)) (node (lf 16644833497) (lf 1117015860944044116) (lf 16644833497) (lf 16644833497)) (node (lf 136905775325369) (lf 1004421477447696454) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159239) (lf 981897981551394894) (lf 8117540273311982485564) (lf 12282159239)) (node (lf 516155) (lf 819747496795750440) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 122605478772748) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1827007) (lf 1099000919389798492) (lf 1827007) (lf 1827007))) (node (node (lf 1269911) (lf 9150404794865009737744) (lf 1269911) (lf 1269911)) (node (lf 120960239354052) (lf 1080959575597416494) (lf 120960239354052) (lf 120960239354052)) (node (lf 13282196222757368004648) (lf 1004423673115541524) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359031) (lf 8560235080896750436360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 7969939277134040809492) (lf 9597689991)) (node (lf 102816082649227) (lf 1008908577555300376) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972254741) (lf 131955220676686) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 14966784108) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 878304192388087836) (lf 9003001997752602951730) (lf 5435957261)) (node (lf 136902151184567) (lf 9297978754052024352796) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003407855771) (lf 9298239996915272777818) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 1004421477716131914) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 1008923977362178134) (lf 9002983993249698086980) (lf 6107144219)) (node (lf 1597507) (lf 136350717116456) (lf 1597507) (lf 1597507)) (node (lf 942115) (lf 108864469516300) (lf 942115) (lf 942115)) (node (lf 3227907) (lf 6124985639985762959368) (lf 3227907) (lf 3227907))) (node (node (lf 4362346521) (lf 113259361976336) (lf 4362346521) (lf 4362346521)) (node (lf 114912858267791) (lf 117659958689846) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255283307) (lf 882796792805621798) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 909820588183601164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 909828290939273254) (lf 92918464454791)) (node (lf 4362461201) (lf 16912449560) (lf 4362461201) (lf 4362461201)) (node (lf 103367511432038939215052822) (lf 138553095848026) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 122608163848252) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 13087719478) (lf 107764488437828) (lf 5570453523)) (node (lf 138001394393267) (lf 131951865233436) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 860278797419986952) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 1044949469739343952) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 1080943082922508304) (lf 9003056061838852423768) (lf 33537050976269)) (node (lf 1630279) (lf 7084369475098456277038) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 127550328922124) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 7969741112153366380552) (lf 3326229) (lf 3326229))) (node (node (lf 1876137) (lf 9298122862643030704144) (lf 1876137) (lf 1876137)) (node (lf 1513262256791076880) (lf 8855301948771138011194) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1639378441399517284) (lf 1004400584847409194) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260747) (lf 936856480001851404) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 7674647256766074994708) (lf 1138821)) (node (lf 1035927981531660455) (lf 1116978477548142616) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 102158438020456222141603906) (lf 117660629778496) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926084186217) (lf 122607895986226) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559947) (lf 878301992559493136) (lf 1098969576329019430) (lf 15944059559947)) (node (lf 133053122240658) (lf 1117015860944044056) (lf 133053122240658) (lf 133053122240658)) (node (lf 53332287332377) (lf 9298167932724164952142) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926621024345) (lf 107764958199876) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 85771907383428) (lf 1080971125838446656) (lf 118759604715608) (lf 85771907383428)) (node (lf 12953559227) (lf 9298167905236374257692) (lf 12953559227) (lf 12953559227)) (node (lf 778331) (lf 1004423672310235144) (lf 778331) (lf 778331)) (node (lf 974959) (lf 1044957723592818776) (lf 974959) (lf 974959))) (node (node (lf 778273) (lf 7084333429808762830864) (lf 778273) (lf 778273)) (node (lf 12175328519691862294538) (lf 11677630510) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911047) (lf 891794096455729172) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 7969840191345168711688) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 7969840197942238478356) (lf 4630683653)) (node (lf 15637881001) (lf 1008901980485435416) (lf 15637881001) (lf 15637881001)) (node (lf 64327403610195) (lf 8855419045659984740416) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896979) (lf 122608701341764) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745239183) (lf 13086916632) (lf 882806693980307506) (lf 11745239183)) (node (lf 11437512784544503578646) (lf 8264925057125391384604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 67626206978123) (lf 8265123247394833252438) (lf 67626206978123) (lf 67626206978123)) (node (lf 136904835801273) (lf 1044957722384859206) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 48929945346057) (lf 117660831105108) (lf 9003002003250161090620) (lf 48929945346057)) (node (lf 1564859) (lf 8043618178033072422952) (lf 1564859) (lf 1564859)) (node (lf 123709890896033) (lf 105014769303564) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658067553) (lf 1099005865245966440) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 8264979093723850162192) (lf 1237135) (lf 1237135)) (node (lf 14765654212) (lf 8265123225404600696878) (lf 14765654212) (lf 14765654212)) (node (lf 136904835915945) (lf 122605479493652) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522871) (lf 9002983960264349253640) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 8560262109091584475156) (lf 11208351879)) (node (lf 1433647) (lf 105558753935384) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 14630469716) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389599349) (lf 882810542942093372) (lf 8389599349) (lf 8389599349))) (node (node (lf 114909770817673) (lf 1135014318951071772) (lf 936852088934760508) (lf 114909770817673)) (node (lf 1116998273120780456) (lf 9297996768450533867548) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956933029675162) (lf 9298276037806919712880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 1044946171204460618) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 1135026961187029027) (lf 8560262136579375169606) (lf 10537361547)) (node (lf 680003) (lf 1008898681950863400) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 111057050353676) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 7305577260705321746440) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 123154966773776) (lf 6510092321) (lf 6510092321)) (node (lf 131405532684431) (lf 138550679928886) (lf 131405532684431) (lf 131405532684431)) (node (lf 7181262891) (lf 1004413778718703654) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 103366441533452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92368171745412) (lf 3375485) (lf 8560136018197622521894) (lf 92368171745412)) (node (lf 7583834153) (lf 1008919572671741976) (lf 7583834153) (lf 7583834153)) (node (lf 119311441649815) (lf 136355548954736) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 1004411581708681284) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 981891933365026870) (lf 945866984770912330) (lf 14161191059)) (node (lf 7010609527555859234970) (lf 7896134290838605381660) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861148) (lf 105015709597704) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792886373586534460) (lf 1098992666073096272) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85835946946058649289785356) (lf 6715317483540607893520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736546106338197510) (lf 8855256906177794457646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443580645) (lf 14966161420) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 9002758780282980319240) (lf 3490073) (lf 3490073))) (node (node (lf 30239724216359) (lf 9298140877041540218896) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174948559) (lf 136351925076026) (lf 16174948559) (lf 16174948559)) (node (lf 7584211023) (lf 882798991828877354) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 972891874627551244) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 891813891221798932) (lf 1204359)) (node (lf 1384489) (lf 11274616856) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222074355730) (lf 136352327729216) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8657969257) (lf 1004411580500721714) (lf 8657969257) (lf 8657969257))) (node (node (lf 1206973497100812292) (lf 107212048072720) (lf 936849888971980842) (lf 1206973497100812292)) (node (lf 7852236851) (lf 6420223628153316507676) (lf 7852236851) (lf 7852236851)) (node (lf 12691900403601495457816) (lf 1008923970718318676) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 13872496543863466164312) (lf 1098986069003329604) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10470203524) (lf 14362894422) (lf 7674728343549600366652) (lf 10470203524)) (node (lf 16980091067) (lf 7084333443002902364200) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 105012488142856) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 1098997069152944216) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 8264925050528321617936) (lf 188431) (lf 188431)) (node (lf 14698504331) (lf 136351119769646) (lf 14698504331) (lf 14698504331)) (node (lf 15503777959) (lf 936830092729516052) (lf 15503777959) (lf 15503777959)) (node (lf 3211569) (lf 7674728314962298044424) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3162467) (lf 7674728321559367811092) (lf 1220741)) (node (lf 1400875) (lf 12214255640) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 9298167925027583557696) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 122609506648144) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 131954482479128) (lf 1098979476094484530) (lf 13892968591)) (node (lf 101717107859607) (lf 6863008536317934354460) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 8855446079352376918102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531562716496056) (lf 1098987168514957382) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10330573015638421454868) (lf 131948912214051) (lf 7969930296323065118788) (lf 10330573015638421454868)) (node (lf 4362575905) (lf 8265006128515753967656) (lf 4362575905) (lf 4362575905)) (node (lf 1013431976714698912) (lf 12819300364) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658034753) (lf 134148204101727) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826959) (lf 105562780467216) (lf 1826959) (lf 1826959)) (node (lf 61028197556295) (lf 9298167915131978907694) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905372803241) (lf 860280998456541222) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506491) (lf 101165002031116) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 9003056024455457079316) (lf 13356032135)) (node (lf 131403384971431) (lf 1135012667535654936) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 16912449620) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028083) (lf 1004413780195098684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114359947894926) (lf 13087653934) (lf 103366441926716) (lf 114359947894926)) (node (lf 1531963) (lf 8265006121918684200988) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 105013293342740) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 1098989367538212938) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 819734300642705424) (lf 9002956978249003581520) (lf 14698111123)) (node (lf 1728707) (lf 8265105207707556298792) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 115455096930316) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 9002677715489687502856) (lf 3227913) (lf 3227913))) (node (node (lf 12953329809) (lf 981863889644453904) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125265038) (lf 1116992771199762486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 1004423674323501094) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 118759604551692) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006739467) (lf 3506557) (lf 9002893904764476096550) (lf 1006739467)) (node (lf 11216124835161132302352) (lf 119852807913496) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 8191327264458147414166) (lf 981897974504915022) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 936856481008582724) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 13087752250) (lf 111063023321162) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 963856087936303132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 882780300131205128) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 990907373118521426) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663780156267462668) (lf 702640712344371216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393151111) (lf 837765193840148526) (lf 118211393151111) (lf 118211393151111)) (node (lf 2007269) (lf 1004393986301149204) (lf 2007269) (lf 2007269)) (node (lf 3440925) (lf 8560054936911655288840) (lf 3440925) (lf 3440925))) (node (node (lf 56628540137479) (lf 9150666003643397701648) (lf 56628540137479) (lf 56628540137479)) (node (lf 15101206673) (lf 1080966172667183162) (lf 15101206673) (lf 15101206673)) (node (lf 16175194343) (lf 1004413778987139114) (lf 16175194343) (lf 16175194343)) (node (lf 3244369) (lf 6936723450620822208532) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p33423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc06f4327864e0d2a919c739068548c628a874107d614ba917c1df069548b61a8857306cd1fa604187e8901715c4405522ba41e1cc2914c35b0a4614841c44ff18d5a1cc27e1c08b04811e9643987a481c73fc409c8fc281bb038c0d480dca44f00fc0f9499784da09dc4cb45418a3a078c2a052258172036a911c10108610ade19882b6a44300c41b38069243f1d443e9521d806200b47f7521b80620d9a90cc35b00b202fc1c4428f805204ac14782c6a42f108c63f479d910a1e7290ac5150a5e05e4909c833242321ec3be411f8936047a907c6d30da2159a906c5d90c1d0d3619a82cf0699482e19a834ca413077c0715205829e12fa1eec523017e0f728fdc0b701b947c63e58839907620e28f6c3250e0547a6367815105cd479619b86df23b317f439851d38a3e0cdc3708730a393078c1a651198c96040414b4853816e1f760ef80d8832318ec2b3867f0cd1063e0c781a503211e562a892050bdd1d762c6804d06f11d4643a875c8a9b180c31540e581ca15ec88a45478ba243e2072c5471f1e1604874854d01ca43e41aa8569222e0d9c3ea875110a61d262e891d68a9b00c48f840e581ca0d448f840e5a3e215342a38f8f0afe44642ac85550f2a1f443ea87490ea21f7442980e5222647241d191ed220a445c37486190a854726072857f2232474c8899119222e1ba462f874d8daa1c02072c57f2232474c3ca87d30e9a1ff43e88749100e476425884c1239244348138633083a039428291dd807e04728ecc54d0a8e3e3c2ac855507460e9c1dc9117220a3f7c066861907e1474e22c84530882409c889910d01ee47623cac56906cd15362b4858121d2474c88b87d50ea21da43e88749107e1f743ca85471f1e160487483511fbe00b404990a103d201f4011857f2232174c3f4854d220a42f48f691e8a3a31ba42f747e9805a033404f45478a8e47c22a7d1a70fa1151e2a38fde8a9b155c8f245478afe44643f48635217a153c2a685490a8e474403e80230ad2155c8e987d10e921e548ee90a123cb090c8f1c2df0531477601a91faa3b315642ab844123c51fa688b91d10ad2160487491d30fa21d243f490f9012642847ef803523b91fa62e891d10b0243a41a8807d004600742bf91190ad21fa441f83950772482487a85870aa247648f2880b21b148262ac8553070947960f481eb2142479485e51d986a201f401185690ab2155c42788530e921d443f487d5072e0d8c258844123b1481e2a89205909e21cc41f5203875243e2900c5d10bd547468e8857f2232156401d91170052186c2c090e9222e15a47ef803524021f543a888530a8617ac37585d321b2094c850520186a2473c1b59027088203dc88651ff8ba617aa8fec6eb0a8547ce01d8074a3a347cc2c091d121d147ce7ef91f32142014c838858121d2015487a858706a6011400f856906ce1f443a487dd06ee0ee42b4911706ce1f543a888531056079c2bf91190ab215548fd85d121f20e8c258825321b21bac2a18619220a0e9c889845302ea13e28fdc56906ce1f443a4883f222e15448fc86350dd642f48f290d8a3e7014c838858121d2445c02a90f503ce0d4c2b485d323e547e61b385ef23ef1f548fac86510a547ce7ef808306ce1f443a4879504b209028f8c58121d147be0b48116a3bf477c3ca51ed87720f2487a858700920dda8f4c28303d615a42ac85531c8a18d42a885870b1243d4838805f071247a410d91eb8d1a04cc16351e984563e3c8f3c0cb013d47962ab82eb0531478e88684c1085d47863f491df90e61f428eed1170ba6160487483510af644541b391db8faa1d4442991d6a3b310bc88651d78c3617aa8eac01d002e01d28e9c35106ce474601a8fdea39f15d401b845906d5473634681330901472e0e581a30a5a1e144428830a39312c4260910d06ae18cc075841ca38f1a9439851c582e202928e1c1250ce247060a186a1237f1ddc41d886ea37b0fdc8ddc6010c5546e60d481a704ce1c9416451b78c06099a08fc331024619cc15c86a10f5e221443441198daa135a03dc11f0032046203cc07b002a01e22f8c51d0a8117b63558730857f165411882bf00b7016c10d45438be2150c2f651b5a34604528d9c5d10bdd46c62b3860f0c7a1cc28d1c0f301e207023c6d1a30f190f7630683dc84cb0cec13251af8a4618341f0519d8012000c8ce51ad8a460f723f2c82f0fc946ae2c0835900560db28d4c8730fd1469e3a487dca34b1f748d1c873108d468643987948fbf1f7c3f5480b8dd617ba3a9c7531015467e00480010b0e0dda424c74d10911f7e3a687dea33b17441ca519b8eae1e628ccc5ef0fe31fa4439884e8f1f21d43c74261867609823abc7570fe1465e3c788750f2d4656439878ca3270d641b6519181ee04728c7c12d026200a2095c12f025600a21a5c3350695463636a815b09ad462e02f821aa3130c640ed834aa30f1ee44428876a30b03d414b466d80de01c401446678cda155c3335183892e12542448a8ca3034604219844721cd4606874843b221945fe310861d223545f607a917b8c820a5a48bc1a7035e063246ec1a903620632452c895122e226c13988dc912b2254474826f114944e630e862122712256138827b112945e602b805b038145de8bb8495091632da8bbcccb091232ea8bac435088e41428b9c1d70685) (ReplayFast.packedGroup 6 0x4a9a8b9d29b25093f0e19d925a932f072c90a488d86a24882445c493238522268019290910f1cf491c488580664712441c57123a121ee19b92b690f3145c950487580624952439c6d323b121b619d927690cf09e44cb4865865a48ca1b5c35106d521761a8921a9077175c7e1482f8a2e4812411c1ab237109060f482408a5f1454297437386a60dca1bcc35306f10ae619882b8840b079c102420383ce080a100c1e70401081e0f38206872b0d541ca42b586620ad2159c33105650b9619782e484b70ccc12d428983d60a223e7c32d22e50d0e196834286cf0d441b3436386a20d8a20dc35708350dd61a9837486ef0d4c1bb437b86a60dea20bc357082d107e1ab841e88330d5c20c44bf8a2e12fa1e1c51b07851f363e787cc8f831f3c3e047b78f9e1eda0d1c83b03451e0641d87808ff320ec3fc47c39076208a3bbc83b0eed004e3e180128f471f0c3d1476d8f861db23b1c7c30ec51d564178754900720bc401476b905e1daa42dc85d10b51fde42e87f6901f21b440747ab90da1eaa40ac86d1029218643d8878904321ec410480d90f620323ddc87b0f751ea643d87a8907f221441f4759910a1d6240fc885103d204644288108feb22143fa47b9910a1ee23d7c8850f5d216642c8860905b2164416481d90b220720a9c86502a520ae432882a8fff21943ff47ed90ca1fb23d0c8650f411da64328768903321d440c47fd90ea1ff23cfc8750f3d1e2e439878a8e8f21cc3a3480790e6201a38dc88d0e352116443871a9087222c38d484191121c6a41fc8830e3519ee433867a8aa321042a8478b907e15423c4c8450aa11e16421855083471e2c0d147798f12068a3acc7850345054e3bc815280271d6400947558eaa004a3a7c74f00251d2e3a580128e8f1d1c009477d83961454297883310f61df40a6817b10f21b2c3788831110a1ee415082e6a59b0e8c1e483b685c70cbc17142e7865e0b9a174c32f05d112f628b84bc88d71464235446d8a3211b2237c51908dd0f1e28d83c6878b146c1e2439386aa0e4a1cbc355072d0e461aa8390883b0d5c20e452d8a2a14b2294c5150a5114ae28a852aa2eb113c8ba507b83ae41ea1b6c35906d9046628f8118a50f08ac9435273866e49ca941c35f250548c60ea9230a46b077c91a52238c96488a8e7c351239d47a619791e88ebb0d4c3ae51b7867646da965c57923254636283918c84c70cec13143e18a460f82269c51f09a50e8e1ae83a287b7148c1ed43d98a460f621efc52307bd0b1619c82c485930ce416442cb86720b2a214c35f08510bfe19b82fe85f30cdc17c42f7866e0bda218c35f086110ae1af842a870f0d6c1c344858a421212241c521090512062908480858f0ce41635189866e46221c4c35b07110e161ad838487030d6c1c0438386b60e0a217c35f085d11f6290847c88ff148423f4349866a0d221a3c335068d14f628e853c89b7147c26d44d78a3e135a26ac51f09a9136628f84d88a77147429d453f8a3a14fa958c35b256149ee1af927aa59315fc913432783b60c9a8e6c521239947ae19c91eaa58f15dc33252c5827e4b0e41a877590da1dd2960c77b02f54afe13080bd016e01ca3c3c78703454af601b8368a577157433248179076205a3d9c86d0f654ae63018628a56f091417b52b582b2062283fc215042e00542a981f2a003400483f52b38b3a165435d52b180be167c1c452af817a02ec01452ada4264a521b4c35106d14aae2af8021043141ee28a87450a59400e801843708a211348205003a00611142209042a007413c22c9146885b0d7c2165001a002400c22c907aa00311142209000a55311148a452a78e7a14649508409103e2084442887b1062204c91c819508d94a9639e849509da4a54951c1cb107a05ec3c1c7cf0f054a860a886cf081212f2298c5150a614a7e24a848b16bd0db601e836ca53b16542e2529b893212542458a88a53317fc2fe8566a52f20d4435c86d10d54a5628a81cb09da14b261bcc3718594a4e7cd8f4d02de3d6a61bcc33081230da948d047229e10e48a5528fa0ba45442219168a1131c74380442d8c9610b283fd00b2112110c83f528d9b7a3c342218ea0885b0404216528b86ba17842b352898abe008410d42fb866e0bea943c03b00a601ca3cdc5d30106154412088450f861e6a942d18322ee1024660528381ee10ba940c01b004201ca93ed27924f949fe290851d095149f6029821aa4f7147c2908428a4f316742cc8730a4ef091417c4b9184e62e4293ac35f01ee10b2939c6d705f549c62e981e90f2949be1af842ca4db212c3b0c82f0ec149ae1ad8593070949a62ca821685fb0cdc17e5267866e1b5c17e526582b20632931c7330cae1bc2930c1d901bd099e19d8266a4bf0cd40ed8346a4bb15bc2d7525b84c6496630586070acd127e22f849e86cb0d441b2424383d2020c12152578926124463952558ade0da2929c229058e0872928c3a307960eda927cb9f183e09bc4ed524d819e03447a34fcd844e08847e64f759eea088c7dd524b8e6a1bc2924c3370c7a190417f5247806a0dae2b9836aa3bf15cc2e9835103d2020c01a824323be0daa3ecc82f0fb149162c0804303e5490e2bf8664a4831bfc333523f8fb61dbe3e1876ea47b156c2ae86e2a317167c8c5523b822205ea91cc4950a5948de0f1834aa46b)) (q (ReplayFast.packedGroup 6 0xa4a234c4690cb63fb406582351f3911a66008bdf050a11a426e84e1031a056c654446988d248c4282883119521ee48f4438f859a0e3a522c13309050e3e13c838f16b62ce432d84eb0d9629149254a2999a21cdc5144a45a59e48c2514ccd1181e2a6c65981d50d9613ac32d8945892e230e29688c1a59e1bc2417c519065e19e414287b7856e19ee3db871a8cef0c8c91b4653815602a45d34615a55e099a2c5c35f06ba135225ec0bf04cd11a67f5818f24ca0634065815b1f32049c968861b226a08d4942434786460d1a143c679056d025e57889db172231dc04b8c1e81330e7c0b184d8812f0264234809709e2317204bc3f5246e071c04b819b0156321432d923b0f0221fc92586cb062e2ff204bc3f5066a472491b86e50cce0a1c03d8317012d0f7632d811120b9025e13c858b0212417432d8b5b18020b3404b8bde850f0fd419a91c9246e0f8c29984fd062e314413c81c7024e162c0848bf707ba17dc28d8735038e0cbc0a6809702f61dec40f8759107e0a1c25e81210cde101c240458b84f2294c5148097059a2912234c1c7195e13c49cd9304812f1b2c0a68735038e0a1417387bf0f721e0443b817b0de6042430a88c3118229e428d809687bb053463683dd17aa4e8c5a743dd8a2e0cbc14291e90f7e068c091812915190a3e1478566850f146c19787b90fea1d6441f82e905ce0f0c1e2808b0bae0a1c234858b072e1d5c33d409981321374278853f195d0e3e13c93a316cd041e0d891ac81334e8441781c70dca199c982853f09fa049c083807b07ba32a413c838f01310f7632d811120990e3e4a28943190a2d6c1c793a317bd049e36586c9180d041e3728667038e09cc04c83dd27322ec204cc6e50cce4e6460040978d9605341978735038e0a1417387bf0f721eec3c081a310ee2114083817d024e194c37991d90cee025c04c80130bca1e229d1c2cd24150e3e2fb80ab0a361b2c0a6832f0e6a071c14291e90f7e1ee43dd87c30f02068c43b8845097e041c0be81270ca6476433b838d071e0264929482f905e4e869cd939f862e48da9cec88102f94e6e139938717790f760a692d707ba08fc65482e924764e363c087bea60b32bc605865b02220534365817b1102492a417c6e50cce033c9828c010cb6044403d8fc687bb053496b83dd047e0e2c41753058e6a071c067861d029a1b2c982817ca6c71dd43bc4b91a71a2e445718b19130e4e1c617c27315752e464ed938d18ee4d8c5c884ef246220cc4309211106a1eac0e58c2ea6c713bc91888330396484441a877526c54e6632d811100f641329cbc8810de11df6277877ca71b4e345785395848e09929c6c9db271a31da9c9c32f0f721d64173812105060b1a417c2e9105e1f0c3df538d89de1cdc1f5938ca72306c426c4c2f848a30bc32d81112476492c0a386c305fe0a0c156538b8412098c130872527154d8e1398279062e0d1c9b18b2b059a28ec5bc810902460604065813aa71f0e9c26d538d8efa2fda9c5c1b705914e262cf805f070d4e1e18b9362a70b091496bc0bf25ad194e32986c524954e0e01a938186ce4dfe04f937d8eda1f6a0a4c7550f31041e0838148a6f721243e9537980c607d42d1823ca6ef1c8c38353758dbe4d1e12682fca2670cdc9a35121a26640dc22c9120a6e74b3c29652ed8daa4bb29aac1cb092e042c9aa9294a6e303d408d536f8aaa1584334428b84960a2a9b6d36725ba18ba9b5c82110654da63c087caa6cf08e431753658af608dc9135363848a0d2c0d281a9265d4d8638f930c90232044418853085170a2c014535f8af617120aac15502ae19b29aec24524cd4cae0a6932aa6b705540ab8028a6570c34995535982b606329abc53126ab4b0c0a253538e3a1c1a9a8c5ef269f1db442b534d8dae1c1a9a5c6850e614d262fd83c2a68f1b6c17d93458c8a1cc29a1c1db06954d063e5933f907214c2998c15926614cf601a80a2a677177c12853398dbe0bf299bc6d509fe1c1a99ac63b0cd14cce27787370a5d4cc6122932fa61a4cb638f82fca6571b2c17453298afa464a993c8610f8d4c9610482c9036e46da991c81508dd4c8636a931f82b64bb298ec5312586050a968c74125a248c298dc50925bd4c661a192db02854c5e09582c8a62b02c41e253138dc2136a0a4c14902f54c4636d815d05220bfa987c0b7261b0914132530b8efe1dd409f5309a4221e1a983c3a307614c1637988818f062202981c1e124494c060a886cf05d14bfe05b9260a5fb014c10c52fb84320b2a97cc59504314bde0928142a5eb0774286853ea5e7142429f52a183ba4a82978c15b09b14bbe36484bea5db0e6426c52eb82ca1b8426c52e9821605ea973c0b704c94b9601d81f2a5c7484c0be52e1a3e214ba96fc1e107fe14fa96ec03b24ed4b6e3bb87caa5b3180c13252d78c1a099296ac03b00ed4b4e3a987d6a5a31bcc967c86110654ade19a91c8a54f006493752a18a1614fa948c7d90f094a1601f92778af607ca92dc83f106149563ac8830809f013c02881c0a4a71d543c252518346210a91cc01d00e548ce3008626a4431cdc277852ca437180c13147c18f8220f290ac7b905cd4816080864b053147e600a801f0239476637885710de51e6e0f4879aa3a30d7492851cba4a60862147c339051d471628a91caa3870d448fc51b98ce2) (ReplayFast.packedGroup 6 0x3ae42d68583042e08a471c4eb999de508c30d8eb8a8df519c1b0945f28a621743e988490fb61d8c19d83350092161c03585ad28db09cca35c27b170d519e677836128be514c42e87db0ec6508c75a804928ce01ac0658d6ca8d309cc2f5546799de519619c833b28c7087c83f546184e609ec517545f99de0ce419d822d24d1517631f926ea8b71ac42e05459810602146fa94331cf1515e0188369243e01aaa2ac337067226e414289aca88b00b4a225453a8a63a442b98f30a8a715ac2b78e96a8a308ac9f9544f830e045aa26c125274e512e8df813ea89309ec1398b88a88f13042145445819601aa04dc0cb0e8e1d9404d54438c7e49d29ffc339066a4ffaa20c33706720ceca1fc29505261574a1ec01f043950ee19b83391d3a377470d54398106027aa1bd42306720cec2c18587043a014c68154358fb22172a19c337067650c62f0809304a150be30d85aca85b174c3c5542b8452489a99fd33f0f6950a624d8cb6a84f1d4c3f14ccb8922332a4f4c493093627a24f6c9ed12e212444fd54258a3602c40d1542386720ceca0cc59f00be08729fec58706e54b2e30c85ea9bcb11c42ebc055070d022e04585d7072d378629984a69bab005c1284dcd8c7e198a6e5c3370672371e080864b0535370e29984ae9b7f01049654043808635f62c091929a63010c8c94cefa7fa33bc01581ef1a6200d46e64cef9baa35f46778dc31b9533be6ea8dbf065234c46f28d7d27fa1cb40de81ab1b8e08d411b8cef01b2378431480cb0c362614084896e9b7f37949fe8337066a0cac0b482531b7e34c42e9941b0eda215c6e382371bc237a62b591d69b870cdc19c82a3053a37a46e18ddd8c820a526eacde51baa37a419c8337151a370ca0c8dd51bd215c46ee8339066e2a346e193fd066a0cac37294231b7e34c42e980830bde21543b5809f019633bc11a8dc69bbb379419c8337151a370c6ea94231b7e05a46f485d3284a061c6988ddd0106220c9a780a2a84b50646f454239bd2094ca0cc29f1b95375619b833b283201ec0b494231b7e34c4051807d010a3752a11c1691a62506e04180a2a8333794a0c8765234234c46e58339066e2a346e1941b1bba50746df807b0a1e00fc2bf8337067619ac2b082512843008c08d541f8dca19aaa0ec2e10487174c121541b8e460cdc0d581b3067213740ba86ed031a1c1c567828515ad50663b68857007e15fc19b833504a637946df85d328320cac372941b0bdd506619486670ece212434794191b8d506e2b98dcda3263732a0ccde527fa087c11b8de10ad6186c2d84dd59baa1784128541780824ca2a0ac5770cd1504e2c3941180920de2a07c58724b950362389274a81718e4077841aa81303dc08d53ffa7fe0b5aa03c041232550162be836ca80715e41b654018c7e4a0a9ffc3390e520cd416a86baa7fb0ce419a82d51b8d4fee01d93f98afe07ca9fbc33706720a5414993f58aae00640f953f386720cec0298214a77b124c9de53f1865e1b2c41f53ef835206c40c453ed86160c445f653eb860e04a433c8285056e21949f4c7af0f894f9e9f393e9189a0fa44eb53e987d60f944e753e793b2313c1f38c70884b15741c2842509094d162df86288c9319249a253e58ce60a1415a53e38d961bca9cac029255e4e529f0c1e1080614fa9efc26504ce09241068566a7bb06bc26d534981624d229edc7250c514f6627086c90e6e072c9998315118125160ea80ab128a14c29ebc1d903194f560b286e109ad230e39b88c2a7a702cc05a8028a7a305349e7c6cb05cd499e18f9266a79714249e553cd83c614fa9e5c31f0e0d4f2634582caa78f077429e53c586460d2a15cc67902520ae29e1c1df27830b4c90553bf89de05f29dec1250ce211b29ddc7b30f794ee63dd8844a59f4b3c37b5255a4aa31da9dbc3e515dd4b8e0e5814f09c64b8c29653b587f20e129d9c1230ce60ae29d8c4930932327a9d7ca6924ae318a9ccd39914d94eb60998484a63b074498e4a1989c228629d5c1d102854ea6247849114d94e9e338869ca74b048c9ae53a181fe03ec0e0539b892e31729ccc49514c54e3600b801d00ed4d7639e81d109364c72990c1cf26170c4443253058a0214fa968c15905f92096364874502a212fc41287cd0f9d309e4e583e7184d49561f28c50a497183405f83de850f04a414351d98f761f1a8e4c503264146264ed83e718a144de2878706a26b05649394feb8c8219a22e4c14f09ce48ea2e3c5c70aa617227cec3a307693e660ac935c981704a433c81a30f6a0ada603c5150922049492a85308193053419781c7019205dc06380cb0ef21dd409d40c98efe1dec3ba8759019204ea5b3cb6702be0a4a600c047040912f630684bc97fb06dc1654b67a2322d9c14a4be582f6066409d4bdf821207140bd4bb18d921bca5d3c7770f692e46985818086334e340bd4097812e0c6460f4b678c92135a4fac03900e925161e187f78fee20da1a3c31d24c90c663728667068e27fc4f287350cb6251418c923713f613ac89b850513ea1b242348970928b26ec4a2897096730a148f44a29850a0b9a4a2c6cb0cb61cd4234867713f520be3d582ae88d313ac0e88944868f46241a3438f825220ba1a3c677068e28a4372866706460e3c16d84690dca199c6578c0b152e2f9432d810f050a40f48618a8d81ea))) (q (q (ReplayFast.packedGroup 6 0x18cc20e80eb01da003c0578417024a1f5c42c87db0eda338c28e85130a3e148c6538c7f24aa0744248927f0d1e1974277813f0ee21d646b880ab013952fe8f0836aa97b174440487530fda1f5c1cb800306d552ee02a9228a97311642208a0d941a36ca655c6e9195552de215927b0032155c8c954b58d6a49faa4dc5210a4651faa4ad4071b652c060d681b50a3e04140b8818b096610fc58052558a3a147c65387271e2e1ae42478ca88863158421851738dca199265ac51d0a3e2c2465584e319612a4e6188cb504e22eca542c51f0a4629fe04985e1074529c637f8510946b190414c4a118c4e4eda1e0d25518e50efe233846507820efc92840af815e3c5c230c51d0a42129a057ca93293602bca4a8a7f0d922a4c327851d0a3e2844372851109ba338c39581bf0a4206b40da85130a46117c2308eb7256210245408a710e6e2a140c483010de221dc41f85fb04ce28d2542c727090e2a1435f949514fe2a4c28e851f142202bc3728511030e45cc7354a7f8a3a147c547848914fd45ce32787210a3a06d42048a8129260c2c52b8a4d059e45f417d4a93890e1c9ca5a86b91b662a14506d4851e0902be508872b0a462a4c6d980af0a1e45cc1f18627150652dc0888a0ca96f147453483e514d52a0e28e8523150229c41f28a82a2e728445498db31e6a3bc41d383ab1db235c474a80330ae652741b487d523ea46ca057ca931b66284454380af293a3bc453dc3ab1d2902be28e8a990a4629ec39583e307ca189c54e40ad815a02bc3a34a93a92a147ca428f0522e62a4c2048a86a2e752dc5084a85a92a1474290851f09523c5c8b98a84a96f143c03d54b59e76525428e87271e2e1ae42288a85950a123c5404a1194223c9c28f94b509c213ac53f54b59e4e147428f8a8f09ca2a02a59c6e91e692846a598f270a3a147c5088a190e5606fc3148a9d04a60c8c1328a5f04e228f2a59cf271422147428f8a19296306b40da818c942352646d98f270a3a06b40da851f1ae2062c0b88a131422137c507c51d0a3e283aa57c5210a3e520aa56c5210a3e148c1c083830ab600741d15499a93201eaa55c2cb05b152a654c8657152d286650c94a9151e13bc54954a989c613a454c4a0f94fe2a042718a0ea94f12b478b54a58c8219aaa4cc7212931528e0d681b50315528635d84aca93f129c78b523fa47e044a40cc8190fa5527622c84431e76526ea438f04a9330ca438354978ed21d3a9dcc6cf27722ce2a4ac52114c9524e0eb87450d921384188930b264e1bc2a48c05300ed523e10f92c8a91b148428f86310c66358407b8430a90b148428f9484a91703d48ee548988b2110c6bd8d61290f18fc93d548581ee10aaa41c35f244535ce2d68d7300d5520628e85210d1e12b2a3fc055070551f639b86f6a8f714349e3547989c22c02a3bc6e102ca0bf2a3ac5d11d6b15cc75a547387fa4a82443c51509d619544439471a52e1a729dbd3b715c928665088a19142551be2b784050c220d8ca33d37b0b595196113942e93d327a44f65463809a080aa2fc59524a51ede33987b6a8ab2114a28c7bb05cd481e90392caa8831a5424e543b8daa134aa1bc0cb1a9d50ce1ab80ed01021d1aa12c15b09b5508e2578681094d0e560428394a75b161c0248376872b17441ca52538576086a8cfc6d70e0546762c48c008e971e3c3a5519985760a5a79ec5d124a53cde34693ac9e6302142e8919907291e86101827d0f231e843c84e51866e0cd40c38e509e171cfc1a18eed90e21a7276ac6b524813a8e2bb863f0d6219a270ac0ef1c29394637f832a9c2b18e420e4e11a84a210a6dcc13900d935ce13982029adb174c2f74d3f8d6a19a269bc6b50ccd21c63e688709a571f5c1b44d259d4621542f74ce59daa372c3a881e7066e0ce419d8dfb1c7235cc149829527ee008c318856104a2339470a8db91e1638441a884430ba6394411a82371a4a3bb479b4ce59bf634ac19b833905260a542b0833b0046094431893f71ae63b546a4845906a21d440f38d3f1a6e08d411b85d319ca35b4776c8750b124a42431cea310c53b5676a85750ae23a5a76ac337067238542b98ddd1e793ad61b491f70bd53a8e3ec91ce9c730cdc19c8ddc9c2b0a0ca1d4dfb866e0ce45464d5588860da268fc5d31105346604284b3072d342e2c380490b5a01ac1f483769a0f18642d64d0380d649b42d64cef8c4216b23a8ccef28a21d448d587668fbf0eec8ce87df233d1d9e3b38031005a35223b3ccfd006a33923a8ce39043e347ca2f8cef28461cb40de81ab28a203643148d031d223ad468c8f311ada01240658dfb0c3a3bb41d28ed5010a027c3b3875100d5340e396945f19de18a40de81ab28a203641148e4d1a06174c2e88d0b0c36341a685cd3728663552683ccef28a237ec06580cf19fa342c1d28d069bf708a4a2094551c29353e042809e9a0737a46779451043e508c42a88510ed621246a794370ad6186ca298cef2846340c6fd80cb2866027c0428ea29a9f15ac6a7861b28a7161c2d6543790aa1dac6778083013e08a4a2880cb19ed507642a876b28713ae6a0e87990ed6506a71cccef06760ce483f4d1f99de51441b0945f19de514c71c8d19286e0d9c3e9884928ca16b430d8d1e9c7333bc19c833b28c6519c1b0945f28a621743e9884928de33bca1183390676) (ReplayFast.packedGroup 6 0x18a4043856b0a420d9c7438e2b0c66186c8eb884f23521e2c1cb893f08122542349c5d1010a194628e851f0fb61f543b686508d2332ec3e94651a3ea028c2f781690dca14422f4c589008e089410145d593c627cc20489ea896f3af49588de6882b061c28e851f14e10e369be8366802700446ce8013071a365401a80870ade0d9c3ea91f50e9236da1c6c3ab010e1cac2918da1077636dc3138619189d004e6ce8011010e3664009838d1b2a36dc2918521256235fca4d8ced008e089401686e71b4a079c04283551c9615ac2e88415108e341c1d58da0882b1d1c20a878a871b00446ce80130a4614846cc92b11afe079c1aa80871c9615bc01a83670fb236dc2e884b70f0a1b94318927b1b4a10341c644b78faa47d42b785d10c3617a21c6cd9d010e148c2908d99256235fc0f38e4b006a15bc1b487d906aa1e1431887d523ea1f4c424861b0bd216a4328868f248636f2009cd9900263654a4d8ced010e1cac0df81ad0a3e0eac6d080db1b6e189c066861913e5004e04380850ade00d41b387d1235232ac1cb4011810e06b40da8ccb002636bc6ce818b0022250c6de8daf1b2a06b40da818b090e0e346de8daf1b2a114c235c51f18ad0e3672584530ada00d41b487d710b21f6c3b687d1234e02141aa8cdd0a42144c28f84b3096e36941af92231b0607ac31a8ca90d221a4c3c585d5071a210c40b8e6b08d611b402583769cd7147429085231916138c57b4e4b8a42148c2c485871afe4ac46cc4ca98c6a197427480a2928736f46d78d9508a6021c28e87270a3e36ac35c8695128632a2008cdbd0022021a4a1ccaf09c62c1a008c56d12863694319843d1c9636642c380109c97148429183810b0600460088cab8ba236da4a1c5210a3e52da009cccb002639ac4a18461290a1c9c35c8e4b0a3e3bf42598c6c9287004c6658e6b290a520428e85210a3e32ac7918f0d0866250a655c0870e42147c34a8efd087a12cc3808cab1e3939ae0438ee11d2a39ac34a927f1d9d3a5628e85210e4e129c35c4e6b9c9611847674e4b8a3a148463993a918cd375e29085230b12161c6eb92b11d4d346620983710e8d0276033809c802312cc1aa8d190fde1d5c3a9878500221072715c5210a4616242c38e0d9ba24ac473b4db38092161c2b7851d0a4651bc0619456994714842918ddb25623aba4a1c4b3194e123c64e47898a42148c6f692b11d81004e6658013005600d46be8e8e80273cbca428f010c66021c6ef856d1da602141aa85210e4e147c79585d108c21ae478984370d2a328c65489430826117c3c48db30025377e29085230b12161c6ef92b11d6536ce75980450a42148c1c14d71887610cc68ec4611d15338e28e8c5899970ed42be8d30997721242d44a7b8c82283607a829892771bb48d94675846a4b9225fd41b26fa0daa062cc6307ca3192057c49b2761021e04380c51d2a15f4a4a8087018a3a542be80af097e3c5c09c836d1a3912fe043851d0a4212a435a8e4a818b021ca438f05097e10ec793949d1b6600fc08d807b01ea05a40c38e2b1ae239ac79a80350ae60d9c75c87db1c1a1db454280c5014512fe057851d0a42129c62a8c5909223c5a043c0af0a3a1c9c2308f170d72495c79d80871d2a12fc33a84611e2e1c9c35c8cbb12763b64390851d0a420ea41d28f271de23cd438085270dd2330a49dd49b1d6e24ec79380af0a42148c1d58ef1077632142498c7c92770d64290851f0966530c782481f89662baa33ac4610cea3b640438e950e4e3c5c35c83a51a3a35c405781bf0a3a14840d68ef101b603344f446759a3a19d440f8f2708c202bc78b8cbb027212cc506481f810e29ea33ac6751a3a35c425f81bf035a3bc406d80cd0e5614744f083e50c4e278a373c5210a3e10ac93d801f0aba48a233ac0871d2a19d479d87210a460eac79a8f270e021ba462946759a3a35c40df81ad0a463bc406d80cd139d12fe79d851d0a4212fc6d98451293d12fe79d851d0a4252147828437293d021e79d94b9010e00d46b840ed86960b72043cf3b0aea02bc28e872706d21f443eb880710b203b46658633285203ac20d94a70cba042425f8675010e121c24886b9195d19d63738f34897f3ceca598f26810f1b2405783690fa2201c20d81250fb61db41a88ce30a3a144c29184dd097e531c76c8d71010e0214640893b013a0e3405687470f1607343bc83710cea4c8a25fc4bb02a23b645428e0d1e6a477c6b840c5810a3b62043c1d10a5a20d44188775103e1d640a184bf010e031404e54a79e76332ca539428a98f2a14706941b1ae1529e28e8521015e1a3c319857506d21f4440380eb0836124ca535429a98e36cc79d857506d21f5c416865729963c9ca66942909f5533634780af0a3a148424d94a6a9973cec03d81871cd60a7c71594c981ea00fc08d54c79b663cec66586330aea0da43eb88590cba52cc7938f350dd639aca62c18700f550a60b4807a99973cec290851f199503b679d85210a3e03b4665d4c51e0932ee057851d0a421c9c28f8f170d7250a46658cbaa8531474290851f092650a2a62c35f2987488c7159485054236ca076cf3b0aea0da43eb88590fa2201c0578633082e107407580ed29861974347849324fe3c5aa61c0af0a3a147c65394c1824a0744248873724ab4b1429640ed9e7615d41b487d1100e)) (q (ReplayFast.packedGroup 6 0x2c6a003cd2f0003001c04380010012036c5428d810ad60ea46ca80350ca20d9a06dc009000e2a146c080011b5e036c6de87a11a3e365442a8581074a0db43b58da10fd233b206dc087000200240038a851b0236bc39581bf035a521c6d281271b2a0e94a0286271b4233b406d8619019a1752093c57f0ba6392c2b580350aa2470c318941e8013021c000856b000e2a144a18009290a1e6c3978087000e00044a180090f361034a428a85024e090c21a8e04848715ac01a83670fa621243eb8859150a103c70986950cba090c2a285e50b51090e2b5803506ce1f548fa8a85074e4b2c7014127810e00042b58035000e250c004840d06ce1f548fa87db0eda1f448d083510f36121c26e8a850a261c9c28f81e90106174c20785a50486027c8e1941b0bd61e2c35c832f05be049c0a6830d038e184c30b858502f61e0c38d479ba90a15ac54285490c621e6c01a83670fa2468449f86330c72103c7178e1301ea478c121493f8ad600d41b387d523ea4b2c1d38ee4881b5214206893f150a18cc20784611e451e6ea428721036a3a1c31986391d42387420a82fd14f51036a42856b150a1034397cdf91c563a1c0f485d306ae481c1d38e80881b2a143978e0929021032397c351290a15ac54281e90ba6118477e840f1e46110492387d10f1616242c38ca28ca3174c04180350ca110362b5840d081e384a208d37b24b91036a428e0506a2147428f8441248e1f5c42c865d0dca1bac28881871be500264a180870ad62a143cd80091c1637e41a894851c0a10ec92387d70fa6216442484110c661032208ca85010e384c964821f281e52b46fe440d8dd21972004c1e91286021c2b58a85290a29c439784111d0e0d5c206884f001110460438943290a29c439785d30ad60d4401a84110aa218c46508f0d087618e48ef8e2f05be2832650c57f293219aa397ca85010e1cbc39581bf03761c9c28f85230b0616242c387890afe526433585610c820e8c00e92291ba609948e54551806a0d442e981e90aa21e2c3ca87690fa2506c2789246882307a401f80870a3e148c6ef8f2f0afe526433586310ac215441d1876900461042538c5d303d215ac53883510f42377c78084410c664a449234a718ba607a42b58e871c5629c4747479b928652043cd4a7186ae1ba4319879493e705a48ee479b950a021c3cd86951c123a2c78987a186a2114c68f91f7248d1e6e54280870f3638247458f23006a174c347856b23861694372863124851e6e34780870ad62a143d08e0b1d1e3cbc2e980350afe470c3cd91728f43021c2b58a850f4215fc96489f31bf237c42238363285608d43e98dc119e621242c4946493e715fc043868f0cd21e6e0df8a850e56099439781bb0e4e147c291855d0c62158432083a3003a472c914879b006a16923cdc56b1cee38ac6e8835304b21e6a2d2c5d303d215ac1a883670fa21f543c591f50b4a17aa3d0c56b1d42384c01a83670ba6476a000c0871b6e00fc00085690ade464c74d44138e0e0ca403d440f882a0952000c087081e001c5428e0f0826000401a802d1d36348c1d28ef5248a087c1158de7019e188425bc2590f41104e04380070e56104c1b38e9b074a189c1d28ef5150a491410f84b710961dac707851d0a4650e406193e688271f4c4248413074a3bd425b8951843e491225bc40f19dd104e3e988490fb61db46db803f081e2a14707851f0a463a6c20985af0d1e12dc7a0857f0cd21584a0d83a302d21f7e011811c896f1a3c4a8927f1e39104e3e894851e120d5c5428e0f03d2103c28f8523043e4b247a086330f16172c1d180230fb61db401f8411a3de506a207c5210a4616242c384b6881b174c8d0878b048618e431982df1c3a29ec750401385521eac3de401189c6334a004ce9b1bf2174c8eb40078022004c20780870e5618a401680350056521420980071d923a1c687949b07563ab43ef8ee4800f46ac2b580350012000c00385211cfa38ac2e8861b23ae213c8d4878b072e10442068ca08bab148428f85d4882735f474d440f8022004ca4280870e561c9c20784130c9e18a476e8f090c66118478e86b90d2a10dc4f98e9b075632cc3108ef493e71a54042856d035a0da43ed87d70fa61db442c8849013e028c32e895101860c5413a809692a31484291869524ba503c2c484b6927f118477e44138e5618a40088013081e52140438edd1e123d0404292c90826188477a83ab1d3624fc69182351c9d24fe2b786e781964e02209c1bf0a4206b428f8e4f046a348c06c89f2881f004c00880870e5618a4373948514e2104c30d840e882717442b5851d0a46475c42a876b1a9e030c06784051dc9103e2e8808506aa15ac28e85210a3e475c349884f10aa47d48d4876b072a0e5c6a780a3019e032c0b485110dca103c1b4893f194210442098d190f2a1d3c2c18e2b008a48a41d58eaa881f15ac2908409081e10344a8874f0f2a01142c185890b0e48a43c48d051ba608ac9644a71a90a06fc29081ad0a3e3b24770861b259238f411a80d91a1227ce06585d48dcf1cac31480870ad6004400994850dce3b246eb83570c66186c4f983ab1cfa11041b4893f0fa21f543c591f50ba6150c6ff86eb04a6397a4f9c1bf0a4206b428f8ec501be033c2ea46e7810e15aca4286930dce250e0208d7c8dcf174404283550e56) (q (ReplayFast.packedGroup 6 0x341e2cb838499df1cb439285210262120c670c0590381337610782c899b703440678f4a99973eac0658ff6998f076405a81c0998316241014cbb84724b72659d2c9244e15ec9ff4cab8c920a62654c52301720702651c1cf027d32861ad859f241d22e645c8566993b07240e981cf12b530de34793ae8ca3123c3284bb9905620225d2c5150a323302583ca17021e2c1a538c49709da4152508ca110222042452b4a119412043c56d49578812139c8284953a3062a5c8c1848d1981252614282a892870c9491746058c0a159a49fc4fd073214fc0d281a909b2247638f91ac90bf078c29e481f8e3e1c02408c3f901721fa60ef80de8f3707649124783887211442278ea1290e3a1a3b7c4010c551cbe244887926d614aa349c1cb02f5194639e93a689733b845428e12881f1cf40e88811277902b61df81ad036a168c23084b9290e19446b38efd0002041420786930316168c0008f1302e2147c05683a5103e3b3a056c5a3015a3ba2349c72b0a46168c1d483ab1d9e3c74313872f1dd1194625c9487077e1cac29185a30ca21a4c6b08f0100020ea41d5840f1d923c243138ee50e5f0eec30c8c828d27168c1df845f0a42001c2078c548ca30efc25c85a30ca210cc22f84dd0a3a14840d681b50e5e2ba40c5810500021a4c64f84b30a4e35641d28d5c8e5f117c28e85210a3e31842718c628ca3137425c9487009606b40da85a31ac200040b8810503161cbc029803d0ca23902397cd0f0272282a349c5210a3e117c2198c9c8973168c25c80068c6f2d4c2478b568b4b21ac34e44b98c6e12e4207856f006e0da43e988490fb61d8c3e8851d0a42169434986cd98aa124462c4693a34e00dc207856f08c20efc68982271b66342c77445a5881e298a25cc4611d1612e420786370b4a3402328c22f00ed18de309804a893f190433243bd8afe08a40f941138afe19a2056c72b0a3a148c5088aec8097012c2308dda8097168c0258dd1000e103c32885a519e1012e2d180070b461e0c2b783bf19c20d4c206851d0a42144c291840f06d21f443ed87d7234e201c3b7881d0d261fa43978dd908be106c20c891d1892318c1bc86370d9a02b4025879b0226127c34b814f0396068c3ac884310620ef4297472f8a42147c1af9223290e1cba3f4c5210a3e03ac0748dd9290637123cdc3bf0a42168c62a84870a3a1c9c22f92571bb2521c35c4693820a147429081ad036a147c26e869318c2318c271818b15d11a4e1df845f0d2637623c4c23500ed1e0e01b80068d27148428f85a306be488ca438dc50d26001a397cdc50d270a846f64651807a103c24387270b464ca435c8c5d1bda1a546ed45d5848a499a207c0430b46175432881050a42147c207872f08b24a343498dec8e5f148428f8dd11d0e1a4e114842b27ea49ea207c6931d4211442078e8a8d271164227840f1e4519462ea8043290e3a1c6ec856f1c82521c22a8f01089e3bf42bf80370a3e148c114855103e6158400b8f0907465224764869306cd17560218443087234722a8c57f1a7d12ee225843f1df9104e01183a2877f168c00383bf008612ec2a843bf8086168c00383bf082615442ea8351077e104c43a87d31092103428e852109521a3c113925c8bab328c2d2c13914c5154629085231c190efea4d8dd3077e154c11592e4877f17542a885a5077d1756a5d8dd300a606ec39382830baa0b1c115821a8bab52ec2ea440d8b46160c2c48587081a104ca5d80070b12161c20684130b06374c11592e50c26155c3c482a305420efc32885508c2708ac9fd440d844e160c2c48587081a16242c383bf0c26168c00382290272287a38dc01f052d194639581bf1ba6397415d8297052a007c17582650439154629085230aa1184e2c3858908c2328a2f2c229248912ee22c844309761e222eacdd30b5308d401d94908b4b526c6e9822f00a6494a25dd487097510362068dd28b0b041400345519c3e4ac46e244bb8a42148c6ec92b11d5912e62d18006882714842918d05256233c2207c51d0a421c9ca50440d8a42148c1c043bf8a42148c71d92b11b910d068ca875a867f31fc2758c9484870aec14a41279b3a2a146c04007800e00046978243010e049c6a985871aee15aca628d771af61034a4694851ac20d5c39085210a3e1c0c9388d39150a35642e8879512ae254c20489488487049c6a98d431aee52146b08cdb010e1cac0df8521035a144c28f85230afe4b2420a942b046a351c1a5862904ce036412a861b186e1754542833f068209bc6ac8ba5176a2ee425d84b9077d049e6a18d77290a3584043872b037e14840d6851f0a464ac40938d7b2592105411a834b0c52099c06c861b186e17541378bb5175e10245dc41278a4614849588d350ad652146b08357007e5234093824310be103432e868f0d2a49fc6b3440d8a3a147c37286eb0a22061c6a342438b12079c2b5878b0012174469c8a851ab1049e2208d7d1a9900260f4856b2859001e39080070826001c00080091a86021c39581bf0a3a147c6b58d770dd21bb46bd8d470afe094ca1582651a7218a469a82590c362ee42708bba80130004043872b0c52049c0048d6a824f147c0938cce80130024093c61b1aed002628e8521035a06d46698cc700124f1462181d70e8a063454e8301024a124406dc13f00234b6c1a140098022) (ReplayFast.packedGroup 6 0x2f5aa70cbbf17864af45bd54df83a2048c96254dd8d92053ca6dc6f129b322040bd47878f761e1a9a4c38b2691535e36582e4a9ab0e2c26d46ef8cae1bbaa69c7b3056d5346188919ca99f049498ec7372639533639b81d10fed532e2dd94aca98f074444386550e2211a2978c15b0a0a1362283c50725e1525ea4b80a2a98b512c34e54c3a57a26a2951c517254552e65ba828517014f4608493d0a96f126ca59c73d0a6152b61fe862e901f1ebca56445b906a203c22d47b78a361b2c14281230f6d52b63dc82b304b20b929aac199026e05e4909852aa58b4b14295499789da073439e899701964d524cbc10909361cf44cb91d6a94f04cc165547d82120c546fc84ef106a20cc3ba9211027a066434953d1862a4f429b9d37328f9528639e8657259d527e094846ca59f13bc6fc8315259d4ee6084810f16093ade0e885311066484408491d71d6e06640658176a5470cc49dc452fa54614ba437c2cf0d751bbe37787110d3919ee3bb886f01410ae619886790cf60ae2583c109160d527639b84eb0a59526e27e853aa93307646545495850649ca311c3e503a2188aa46c12d085d265e0cc8996a913048c6ae548189b2134c0af926ea5c31d1497087cea8e31cf499fc1d1267d51be3a08530a8cf071456c546589fe13629d9c30f243d4cfe9d9849b267d518e1fc80dca89f04c410e5183a306514aa26c49b183d188e3a086230a6150b67d9861b1f694d8e9b1813e8023073c084830f0022050296dd2db028150a60b2815d085d507e24d873d028646fc34e540f82660b229ffc4a30d7d4fd63ba8140a7e71634a31533181fa4cc29e5c1c9062621929cec1e107fe037a5d8c14f273a2ec23bfc1090275064e35b85c682ff05fc0c981808d37195c39a877f0f0221ac43f92630dee1c449e541458cae37e494b869a828305140ca8140a54b04449524be5838e13bc6fc93d1106a20cc065877524222f929efc19902f54f462778df9242606029e5c61b0d354f1639b877ca0e70e1405e8260998b334454d849119893e462c6804d0fca080a7b1c15d0cd933068bf91090c36441a3c8c7911f22088c7b14791844e0884839427f99821e4413f5319839e4c629dfc05109094ef650f93b182122a8a976d2ed18e14ebe5cd8b9f14624ea695e8b70a73731dc5358c71093631e460e8c7115de13bc8ce539998ca31c42488a6aa6f7059417f536b80be08629abca6b02a7054c63b53338f521ec23c6c5890bd21e342d651ef8e7e073c8f74ec5985a487c656474f8cb2043c24c905a82a7126c24c8cac821b3edc8b7914f1d8a423a073c65728e214c204bc673110d022604b8cd680cb195c39980ab0a36073434e886f10d21ddc3fc81a327e220fc09f81430786039c04486c90212043403281530e9d4cc61768298a647074429588350eea04fc0848b19263f4af456653059c564e62976d2bd17a54b764d692bd83a2126c33981230e7a4af2965c9730932279a95ec531106a49f63ba87b310d649f2958c6cb071d49f66ae813f05421a728b1c61b228530de61b8caea2c3458430d9162a4f7043c32c82aea4e31ccc32b869ca4db0a0c153525d8ce6048c928525780a6014416552478e7a074424d8530a4531fe44375225a32e080a3f2c7930fca1d72911c5330e01487e0eb918ca40f0f3402f8384a3e3017c93551efa7664fa41a151e387fe12ba8d9c1cf236543368b79057054243328edc10923af4b1429851d1821e04fa8e1c13f237306640bb51b38936463279dcf3b235706dc06c519da0f647c43e7518d8e8a4d043e75183a4da01aa8b9c1df241543860248f2ea12b14cc2024fab87f203825c8c1c517213e661138f749e7715542a9872d1e0a036465480b70c1d029635a84ae814319cc3504003814a000c0504f2f80623cba79ac05524d53cbe0358f27a43e217278bd2970a61216e84a82211f7920de05b82608c4720dc42d86229e27195c8704f0984be183a782c1a5036203621a0c031008e17a41a0806a9e0307640c44ef58a8a37a2778c05507093b9601a8edda8ce0d9a76cc3cd1a0d3b162c48ec49da717447574ec983b2036238dc2bb0e36494a762c0311b8235ce02387d10fb61f4c8ca8763109235ca75ec49328993ae692c93de981714646054eb783a24d5a412c3111049301e0e88c069d6717648e84eaf8ae6470a397c4df0e5d24ee2b9893a9aab00dc6aa4b0189ba2c02756c03506cd221e39988869d5715ac9654ea78ad651924a2c3e712893a560e593be88d31cdc23443dd89e20f72740c48f23711df6185877c9cfb4fcc93e4953a536254a207c48f081d39de2b792bc9cd700d41b44e4b8ae646ca715c49b2735383e18e9330823f1cf408f4cdd825e33723cdc3f90f353836112919c9c0b0c349e84e038dae4f2a6ffc31f1f3137f60ee93049bf3072c9994de38a064bb26efc505263d37661a8924690eb0d4443a483b83d220ea3e7c7450f9d24fe1fa893e9baf147c8c6404b8096378a6e2c1a50362037a6e0c56f10b936ce04185d3048136be22783689b4315d41b44d9d807e513a6ccc039023529163468a449afb163c2c887309aef076c9e24887892a221a6aec673056d356612294768fef14bc3fb83c49aa7056c26b4d398e4a1c7c32692989a3f01741c14d1d835e069c0c54425803e04b42124d198bb20e8a685c23b00f1))))) (q (q (q (ReplayFast.packedGroup 6 0x55eaad7d55f252e54f4ac8866512a646acade821f0e4a56dcae282550bb6183c2cc95bb021a522cad792070546415aae2c301240f254cad495af2ada0424ae24cefa3563c1426e83e32abe56f494b872d0e5617cc392836f0b2e0f341c292070702183c6638cef0bb6070c0ef82552b760c0414195b7273656d408482a50f5a1eac3c087f90f9205ec0cd83c518a64c84609555faabe037256fd58f15bd557e1fc955eab9b29144a955cb8aee542aae4c5792a15571e1288023053156a64a995a9183557163a09512aabf4a5c38f953d2b22557c3348700ab8730ec0e88a5aab83165c1c055bf83c214f28d5c1a7235556e6adc8a9aab23154cac8555fa52e56f4a9e95932abe341c4a1931b2a7a0f8c39285030a1e01eca4689532b6207bc33455b18e3e1c0cad383012ad3487cabd555f92861c9400a801d2ad253ec1d580b5008a030c10f80d9034e14dc03089532abe083c16c5569803e007400a87250b2e55a402e83810bb61204ad8831f28ee10baaded1e301b956be63c8c1d2b5e29aaaddd4ab0479472e39687252ade472c11e5595ab2a2b8aadcca5d04e228eaadbd59f15b156d652a8271146156ce0e481cf142a09c450355b18e4a341c02f801f047a0a6461b4bcf824a048c5e7428f99ba0a3aa7dd37929f555a61ad8381231e55a2ad7c7392a7556b6181830f06222b5a070c1a701c156ae0848318aadb29b4ab68a6eab5329a46398aed18c61cfca9cc12529f1103e39e840e986f54e416c495392a64c1461b555fa1d23e3caaf9114ab4f305452a874f183d55a63928d070702017c240823d03de55a416c55a5895a54ae392952aab47306cabdd57b18e1568639f874318ed567e5778271155d567662d8271172d04368a7916f0ade04320c0c30f2a864da40c0559b84aa0bec128558781ea561aacccb9f04e231daacbc271173d565655d82711631563eac78b14ab271cb438f872b1afa542cac8c5550c1d563e1388ab6ab1b2b6461095231835561eac393d2ab170c3c57955898ae63cba789c3111e2505de0e4830f2a864da40bb55878aca0a5aac2c30f06062b52a90c55f2a415606ac082712b070c3c1888abcab030c3c1888b1aaae31cb438f872b2ae155fe17f832aaafb334461e8271177955ee1388b9a9d673acc1da557992260c3c46855778c82490a060c015002e0302abac0fd05da0a4a02cc059070955ce14282868cf31cf40e58678aae349e410e556f8b1e166411e4a7d891e29f2ab6d523141555ae24d95229c5738ac6395569a67e0b2aab3c49b2aa9559608584f10e6e125ca89552d834e54b29f1c71f06361c0c1a58641034a49ca8c3d18727c5558e24c8864aac3168c34f555f8ade3cbaaaec49709da4b12aadc4211a7155664d4897d2aaf04240e287330cae54d2aaac49918b14eee9dd82e2aaa718042f987330f6d54de36484e9029e54daa74c6570e7a53a2aa8c1230ce6074432b92bd01a2507a0bcc833033248440bc544ba8961a82aa6c7332a991ede5f98c7517a2313419787b6aa9f04240878ac6aa031264a80554d838a126408586552a6954be0e2952ea9e7048ca79954d12f225fc6ae8659021e1ec43d48948aa9b53cc1428978a9e7071409186730212540409f89b50ee20a14a79554b87ca2982aa4c125182d551e31f84af27454e9638f8702881f0744a5b883510d6126c38f8725081e4e949d3527d824619cc93e554589da544a2e4c30f0b91495639b9254a4471c7c911554383920c3c1a1554183aa0f9c29854d189d65342a9fc12312920a1440787a6aa7b15742b0860eaa77042418793df838a4f7c1a1553984520b2a432c10b039e0c4c278886527bf1f243e587750f024f7aa9bc17b110322049315535824619cca625533834e1202776c6731dd904be16382c5025e0862a98c737021213bca8940e1836e0382a97c109289554b60db80deaa5712bc241529788020372776d3210cae3bb2050c1d1296e4a5c05053a5880e4e92a94c3090191028624d873d0141536e27894daaa4f01ec2579026aa4b17fc2e255238e66072ca8855218ac6183aa8fc307243d54760a68309247549560e88497021e13ac92a551b83b202e41fc80de974f0424142813f174e3572a8cc39909a5545e0e888868cf7126c0e881230e764af408486210cf604faa8ad2970d3d544618a9510aa270714296883510661dd490893dfa7be04faa88c4ef0cae53a6a74852caa1f13c418cce05061a053418c550d9a0e3cdaa85c58f0b81542616691728c0b18243025507894e1af233cc5310cf220d2a82c7330caa1a72961c4ed021614ac961813ca0b3142c96f5057a0b2186c82b550383c64f02a7cc1cf29f119e643586790c9e4e9aa80c10f0cb25312a7fc12303a2476aa7cc109061e036a9d2c64f0c994e8e240847d02620e129bcc35f06b611f299fc35f0c96159a411c2cd2746082441140a1a67e4e949bc80a0902b13f429f46798cf204a438f8725102a1ecca7c54fd80ba0b2aa7dd18f090553e62368287080e0a0c32646a38c7e19a234fc6a30e1a1a7aa7bc6550de153d607a8d9ca9db195c39e94eca9e71ebc6ae54f18cb2195c5ae54ef90ee498aa76d4e90a5153ae1f18528a9d320d4419886b10c21a743889262a91b120ca46847ca9cf10043174b1d98f6196462f4acf963a4af456754e589b606bc24254e3a57a) (ReplayFast.packedGroup 6 0x2341a48cef011f3e3c0658fde811b07bc0f68a0d0796332c31783e3043e08a404682cd011e464c25689531f8a2f3c12a862f07c60434011824b0126477476986e501c62bb41848bf29f8b3e5c0658fe89da7438418a830b15a104361a581a504aa18bc1f185fd0e3e3cecacd948b021a1c0c9f18668821b4464abb810d200656bc62e92bd1799023e4ed94c313ad02360f781ed04aa254c2568a0d0e5a1cac0f28cef2b52476cabc9299186e008c046824b011e024c8ee93ed038204848c980e3839a0ed426e852b106a1dd40a180cb1f8a038c7fa8ed31ff5336e12a871f1e76336cacd4c3785b21c9479d812b051a30da8edc95319de56a40e6918d183e2b6439e8eb6a1c331d45eb92bd18f5332e1e58953095a283431291db060208dc870832519964bb2870c953095a4382976c97d13ae54c44ee5207a416069c16451db879618944a984ad141a08dc1a490e199de44140688f8e99df254c4ed897d13a6275c4df81250e7a53e266dc2910051332e66d8cca8cf32e6c13789d6823f188408f43cb8cf20f2c4a984ad141a45844a984ad13b231dc6328c7115de073466d873d024a476a4ffd57d13fd22965ce840f84de30721e5c953095a28341f1840f06020f2cae488a5064a33bc7c78fdf2396032c4ec4cef867a0c0497648a592a656dcad181c5243e51bc60e43cb881e19e4506840507960ed42568953079a0f8c10f8cef114a3e3c7ef80cb21c122964a984ad043e0b344524cef89ba254c25692070dfe01ecad8467983de542a207ca0d080a0f8c4a9871f081e0d241668cef06b20eac38381ef0c0a4ebcab8955904e631dc6328c7115de19e45e9557d930a2804aab89aca647334466b84ef16313fe64fd8a0309de261a677c40f06920b345068405079a0f2c1f18953095a087c11b88a584522f3c9d783b509ba229413989db12fa3fe433d89d6914b4c8c638440f941a229420283e303de18144a9871f2b6e568c67781c50e0651bc3208c77081e3192976c345059a4ebcab892ed04e65566aac89daa5db4bb4044557193ba09cc63c4bb793e233241398bb6a9cb1c7c39294e484b702c412d53678b7618ba620c285063128365068c4129ce18949b3554baa9629a2aa4c30917d954fea918c98a6bb0424365953e901f1b2c4078868a4f70a1427795aa98832834620823522e53bb658a8cd32aae2f8a620d27b14d6310482c8a0d24f63104392935d2a3654f4ac895c518ee552460e955f02a631e47768bd2aa931c7c19495baa6bb283493d8063024254b41f1935d18ed49ee620905924f62834ac995492b4e5652aa4ca0d2b1e56e293dd51b188355f462083fb2b225484a9e8a0d0e3e31dcaa4927b14b656ccac287c90f564c6c11a8a5b0cca2a7432b82a71e260a0c19582531ec60bfa93dcc4107f654f4ac8957d2a9249ec60e55498602570cab8527b941a56cc620957d2a9231dc03187252b9e561409187c90f56571493d8bdcab9f56ccac287c90eea1dfcadb4f6382c23d8aabeca0d18820ffcabe55c38e3e56ee3348702aa9306dc9ce43fb83c202e41fd80dea7eb437c30d90dca7371d0c1a14c41941a018c62095bb27364d5c5358c1d2b665614ae787c8a0f71c7c83d8706a737283462095bb27361c7c180870727ea054c83d53f594b60c3c50a507b89ba557c031907b1876570c570852d02124fd441a507b89ba557caa484dd00c641ec41a95cf8eea4ee40a0539baae24e6aae2c23504560b22addca0d1882569cadcccbb2b2b08d425791caaafb32ec11a8cc0a6bb4d74ad14c41941a018cabe95b92b2a56ec62081530e8a0042addca0d2b7255f4031958f0e82004460f55b5895e0392ad3d5a3093656d2ac7d5b92afa565ca26541f83a2507aac2c73f06855526a9d958ea8df1d04a3795b5107a04243e691d72a865522ac0c123056533161388bac95173314ac08a8b1529560624d8493197d2a2e2478a8aa25744ac894c61b225155c6ac09570aadb02e41ed4befab0a2fbc1848ae0aabf1cf439f8c3aa85b02d403051cba22e186c88a4ff9a85a42048e58ff91c1a08142c691569ff31e4c8ca8761108e3fe28e5d08b0c3642327fcd08100d600b47fd8ff31ff2161c7534fc5805a00bc7e250e1a22e43a487a8f8f0ae64382840c049008e42028b0d1610c4218748b64a0d941a0372583c1d7039607445044a0d87f24a5c506959103da464a506d297141a0fe4ac94a0d960e4a5c396872b0e4a3c148d5955f03b235dc0c5818d198e32a418e953d141a30dc8e5555f87f2557a677ccef2b51557e8d595bd160e56fc1f1955f252e087c2f987252a7a564433283b5071648342cb85990906254c086956d2b5e0744677922f03be0c0406c80a7163a1cdc29888310fea0f0c62894c7188d33be4a992072b6e33bc277921f184155c6621831515c155b6ab68a68a40f56dc6779206960f0ffc58355098932124c62a54ed94c629942458a6c9e77176c1284cefab6e560418a8c20960f46ac78284dd07c6557cade9297043e1cb43928cef0906254cad3922f1aee077ca84830101b23cec65480b52a7a55c4332810d2b5e55b40e88bcf258a2c74a768b06ab5f31cc32b8c74ab4f0fe4ade8cef0e4a46ac24189531e0a1374aaf92970e3e54f4ac886652b5e3b2405995a704aa4fbc2ed81ed023603d4acd55a789ba0c040c395a7233a)) (q (ReplayFast.packedGroup 6 0x3ada34dcbbd02121a6c60787a919ad1a6e139874107d62e0c3be8bc287bb27a41ee896312b625844b98ccb0cae1b2c27788c287bb1dc41ee869b140221044fc4771930e26244c194e909ba138426b89808d370f7439d81090d36137426b877113fa54dc4f84771aa62138c4fb469baa2627f418c89b687bb26ec5018ff92b550aae27892e8821b124ca9c4089941a17cc0868301081e0c5c19282ab01120f744b883310ce61a6c50a8a51153a0a1436587330ee11a6e39d82732ab2281c5168a2b147a332c14286cb090e381442f87b909ba53ba1eec1cd101e1a6c5668beb02122104a9b8be317c201ec3338bdd09fa0f7234dc1cd04e62aac5b68b7b029a2dcc278869b2475210624d9530901f17cc1988673101e229458d8ad50e660a1436594890f621ecc3dd8841033a0b9a452c74f182255345ff474f8212048c3a7480f824619cc0e6873b04e6203ca808ab2901f09cc0e6880f2a9a19ec08495570cae121c452885f09ba1a6c0bd814d16fd22965c094b912924ccca44480f82462e14084874f850a0534a9494890e2a51443d8408992c602245bc8be88113073419e874f04e62c640448c0f19ae04240f182850f534c8c18c474f82462e0c55d8bc3050a042470295290f7a1c64a6942ab8be60aac3a7896f12be256c4b089730e760cc433982850d961dc670287bd0f761ecc42281a11ab91d3e155877100f6199c4ff89ab090e1d3a3b8c2ab0ee226144d089b9153628023b8c2ab0ee2121c24d84990f52217c965897f09ba0714084869b02f605344da47a993fa26dc4c18a9b133d1dc609182ab0ce61dc44ba898912f249c4142880e8ee3555c0e28123174e26f2155c963135e261c4dd8a03038a0424142950f13c905ae8c3932a821b043491b88a5141a48dc4f6410d92ee0aac5068915021a332c52f8b1517762f8c19980a90ce6048c0a98109069606940e68eed0ee204fc76987730eea193c3d494c5055e1c3c0b58778922b28341e582ab12ee24541a48235132e033c06883eb00f64ee47a1499783aa52dc41a877509361c7c95e899704e64c7c0849523028204fc5f580cb28c213749aa491592ee126c1558a0d122a0b6495e9551249a0fac83d8b9292ef3f2c155ca0d13ae2e2c50689eb069208dc15583cb13d60d2c0e1873d12ee26b433981232a02278a4bbc49b07c612bc8b042ab941a2e2c4f582ab0d2728344b242aba5ba0d2c0e194b71066484441a87ab0eea126c0d2871f257a25dc08493af027e3b4ca3081990c9e137434982ab06120a0c93989a493d71cf44ae8b07122a27ac24d867302464af493e87c91c5618845214a5f84e62e6a4cacfcb13b524565bb899491cf28f41378a5e9147228c473826f12292e8e05580a91745525652e89faa8930c54a9b51db862a30320c0c10903012e4632b873303a64c2c43893a68ee3476c58a8be30212048c5c8813f0e1e1dc4a9487af18125254a4451db8e7609cc55b8b751723048c084871f2a6a04fc32787710e0a1ebc26e9489053e2e425e0d4492afa30b2515ca07147a28b48ed8a2a97272e4c1378bc0aafb09bc5d75571838a54fe0848c40933727044f18271133546360ea826f231a4c2c1818b84aa330754137958323194d060eb8530a5c7075c9a081d7231a4c2c18189bc999f126c39e810925c65444a9f9513199e1374a8c54c387d629aa4cbd2bd1556265c5b953af83a2126c39e95110cf626c25bbd4c304f62dda962d3af183d05e60e8852b02f24b12571cae304de2aea622cbc304de3112a26cc3b2899220639e9559142a294454e814d09de1b2c4408e94aab309cc1f58a07145a1df451e4b7984e62de24f4c487239a27a2aaac101085d54be27f8700a987530c5e54c43914a27b25c9cc4304e62e4aa79c26f146126564d389951359530e1398b6ea8df0f9c629546d8e6e1fdaa35c6570cb2279aa30c3250e0d4ebe1378a5d23124ecc55d535d86220c3c4c452ed84de074cac28a07062628f290ac9a7139a2704aa6897a9163069429f48ab916209bc45551ed91be09bc4894b7784de2dda4cac2711329476e3399271029a1b2c142921510d127fe4ff873b29e625dc4d589b1134a0714278869b2a39470e0e28109238543861428e049ddb3bb41398ab716ea555c5df4cd1aa4631e25decbbd04e633427e5cc7704e62e7a769c71f23d933be3a094fe986707742f84bb594622e361378a54971728344ed4a9b8cae4d72207ca9b171609cc2074b8b953651ac5ce4a9b941a27b2521c2710e7625eca9786a093db26fc52189d893d327a44f68ccb091e25a24f5c9a112ea19ec4ca499d971627ac4ce410d953604325c5cb8b04e609bc6194a9b953609ec5c64b8b971609ec5da410d821a27e24f5c9c304e227aa61eca5904de28da61dc26f173d29765de826f187928ee52e826f14752296a3688a4953730ec1378bba948709c44cc4971948609cc5154963953628ec139897092bb33bca30896304e22572715c9c92a8626125c6c273171933be52d896f04de28e2665ca37152a09cc4b643cb92ca29ac1398a30821b267c13889c681c74c14aaa8e2a811b0f2c4a984ad141a332c31783e3011a0c0407191db064a023c97640e3811a0c041e58ccb0c5e0f8c4a984ad141a476c19282cd25da4ebc129822901c6032c7be82591edd038e7e582591fa102364a984ad141a) (q (ReplayFast.packedGroup 6 0x553a3fbc7ad03de559c084818112261ede006831f081e549a3d6c3c3141a5254a2687ac826704ccad28a448f5b0f0c0098601141a4b122e4c1ed232614241fe83b687870f0c009800d03da0ff428483b726ce464a1e1ca0d12ca28344be8a0d13b607bc4df81818026559c00686010bfe1c7c392873f29f20044a9d812100c6137404687012a8e54ac1ad9298801b004c006818107fa004c1e192b6830306045da85c88efb21c434f477190e249c2349ca0904de281a329ca4704de28b22e4c1810d250a3e00985ff0bfa1c9412a840f03da07bc125828e881f004c2ff85fd04aa07b40f7824b186e159a0c0c013001a060495b83fd078708dc3174353824654a20c0c181141a25f4154cad904de2aba0c0c013001a06041fe862f26da08dc146d24d1fba032c7c641818302071400985ff0bfa28341a982a90e66103c2e4889b0ace195c08495371d7a27144e18421242a199c1e18d39051a0caa2e4c353038a1dc2207c00d2996004a154ca0d06a606040e280130bfe17f44e688a70e7e5614084810d0f921f2c4f787ab0f0207bc2b3866728d6279c15485c90506556c4fb43c3a8d6194a1a9d35d062a27320c0cc1f18762e2a0a2cc45140500360098601141a1c7c0c0800d028a2a5c4b68a1314ee2a64a548a371746071c18a851b06660f0c18b834b034a0bec1a983e3019e4d9c24f8fec87872a6450983150e3e17cc3928a4f029a1b2c1e18a41059a482c9c981a5034e21dc1639263240a137426b8a1887871b2c3998673050a21143dd8e0486a70ccc28d83150e661c7c2f9834906960b340d281a7148219cc1a98a890786446417d8a4f029a1b2c1429454878717cc3928481090a121c1b7869d24524c521a9ca410e3e17cc1a982fb2562293a1a9ca410e3e17cc1419119050e302c3da814f0ff22a3ca6a83c2828b00345768013028a0f8c9b3835301a2033c0c0800d081e18046398733039a17cc0848657062a3af43be831718c61edc1668fe7093e47aa3bed36d1e910516006814515d901962498671024a01920a2c013030200341a9840f0c022e8c6398733039a17cc39281450212195c18a8ebd0efa0b341a4920b062e069c1638283240a0aa43d687a70ff21ee41e28e0506de3cdc602477d802606040068353081e31cc3be83172aa51df60098181001a0d4c2078c730212195c18a865380f6199c81e41458e66073438f81090cae0c5475e95371916323c3298bd9059a0d2490591eb062e06941419205028a2fea329d54d1901103e3008cd5162e325c28d840f0212073438f872517ce048ca948c0d062e0d2c0d281a705f60a0c88c8d5d0f6a1ddc09f848709261204661440f992e146c58b81090e4a0b3466e834924160c5c0d38c0d058e54a490281252a1a330a1a9c00d141a275a0a2c31909ba135a006c18100261804207869314de194c00683e714c10036300861114161cdc0ea821f0be613bc6fc88350f56195c18a877d27b2203c05587f706a613bc18a8df91066218493186c70d8a1c44a508657106a21ac39b8651028a161c2b59453108e469c3c5800d06f1203e38f8a4b14ea0c5c0b2926d05f5194e39b81d5002618042fe8a0d0be623143299189142e29e43be84ef14a61fdc18b836f06920d2c1148255034a069c0d4824b03da07bc11a929900c2336a207c181002618040e8840f101e1cf424d882f10820f9ca888ae49083126c39e81d10026180438f85f30e4a52dc41a88310f5621ac3fa956b0cae55449d38841015625141e2838b06de217c166834924160c0418b81a5034e53a416384dd09c2481426c8f371615217e2f981d1296e20c43fa83c506de126c39e883510d6195c9d38ac910be0c04a638ac690bf1c7c392834b034a069c242911905f62afc18594e909ba138426c8aca9083195c9d38ac515ee0b348f5834905060c04153482f901e126c39e840f03a2060400986010e3e17cc392946f296e20bc4188afd0f7225141c58acf059a0d249058301062e06940d38ad7058e0a0c90291e909b62c4a417c80f09361cf420781811d6e0c041a482cd29c5203e20780130c02283463d918915e2042418a8be4881f28345c589dd2ad625f21eed2051e6d06060098601141a103c0c08c3d141a004c300840f030229741ee8c1b04de2adcab18bac830328340098601081e060440788e7105e2952102c04d040920be13792ed140e28cc3e583e7107237e2407ca0d0026180420781810936563413795190f530f9c5ca4181960e28ec5718c4502120c540c08c2717c906062778737062a04240c080cf17c9103e20789c713f625b44fe8983193a4d743b8d5850cae042434dc82f0f91103e5838965081e25ec4e6956b1395103e9ae874506861f243e5886b1072103c24d91b307c6277432b95610c5d103e4c38a03231237e21eecc3f04de2efa009c0131aee103a044c3290e3e44da009ca0d0e3e1c94044840f059a0d2490592b706020c5c19281c3034a069c1638283240a0f74009896319961cf44409559019e2854528877d1539004e009869b0ee209cc58d8ad5162a195c365849b1186137427084d716211dc655b8abd093653a426e84e109ae2ad234dcc2f1631004e34d801302121dc46048cd3063254dc26e84d7176d1dc639e849b1d6e033c1f38cce802709cc0848771177e2e0432b80131c091dc639d849b07d6) (ReplayFast.packedGroup 6 0x45e79f8f2d16323a7c02083e31b7e3ce430c851b2542464408b80f309ae046438f862715f6320c2788c9887672cc458c8e9f1e7e010428d851707c636fc79c861915aa3244a3987df07652b5679f8b191d3e36fc79c86191662145c28c83e315aa48cc65c4ad59e7e2c6474f8dbf1e7218646bc8041163e349c56a837f07f601d256ac51707c62b52598cf3f16323a7c28b851507c636fc79c86190c5e332258fc5170a2a03346348c6b27c2275256acad518d52c7602483749637146c28c804500aa0dd475f4b199af2033c01a851b0a2a0fbc3fe87d3245a3cfa51bc50f146d2c562e8839696234b94585c55325f92c1e0eb92e095fb197c330860495c70ce43418730959b017c5664add8b7216cc2b34ad78d021aea56ac6010a7e06a41ef4acfa2f20872566c59f07092b2e344848295930ff42a04ac78c920a524accb1d0cb6195c62e494b958e252c32c8958958f196c32b8946958b191c3218730957f1a14398864709092af68d294529577180c55bc3fd0c550166935859300b2017c8db43f387e62ad63ff87d4956718f431d8730956308c494e4aab8afe19aa172d1d905c9230639b84eb0cb61b2c46085289543392472281c0953f19fc33e8566953b180c9a24a9b8e8207541f58530952f150c9a7800294fb1a0424149938aa6155c9d1948d085e007c1c2498d931a2ca44c9826f1681266e5e0899a94f30e04ae08a718b361cc252ecd7d0b810ece1d983a30aaa464c1db4a53a9e2294a527d3ed149d26364c6827b04e2262a4c6cb1f04e6263252bd38904ce1834ae0405380524abc029826694a72d6c32d8b6a94a30d741ac83b4949f30841818bf8949715743344a478aee17042ae941494830f8c5204a438aba1702520d2f50ccd28f62ae80589477274462d827b182928de194870894670c8c91741338f921f143d987b902660ada517c71f0c5128b638f862a945716e42d9920e943b16d42dd920e943702b40434a198092186c2b582272305285e54f8aa904e22a82509c58f28b528365998aa3060a2cea504caa116860c345984a0789da137c56e4a03805e36ba500c56f1d5927fe2b98eac93fb137c74049838bb6260a4fdc73b2abd27e636a946493e317ec98a44258d0a1092283c6d50a0d27be346940e93db167c9b54321864244d24f5c055277d27a601b947493cb31c463584e315dd27368fb83629397006400f8076938f015468349c58b1e183a4e1c8892006113c21a9052937b30ac56d84e31851220644089bd173a09a460e49bd84da09dc5c349bb86d226e627989b790561f524d7c26904ee2eba4d6c14f029a2cda4d2c0b701b1267e2cc8216932f44541138f8e9313289c50e82711435261e2468b5e9307166478449818b1e15ec2e1497982164f7a4bbc1cb021655724b8c597079a183a4b7d54b14d5258e21c844b22d125862288449086e41421a0c2590681257e5918b3d04e22d624a4d01d205e11048124341844a0d0248ac91508b2110c8884915a1e2111487348e780922232455c8ab1eaa3d642208f5e915722ac22c84431f6122ae7d284451f412296a5e8e149147316c62383e518b1226e1368a2e91032c8459d8271169921c652a84971829217e631848d14d121165a78b47092a2d2a420c3d3241920f63259554905f174c0419351013d203e23884a68fef53b4a848c5d091a319a3e6c1cf0392282a3e0d051088241123becc1b0efa3072071d30501c629a23dbc48312a51eb633982b48f53073c09e477d87ca304a349c0e3260a2962329c10b14e119461cc83da815f02bc94d8a7d150117261228159063a0bf2207c6cb029a0f0ea6c86f2855337e43e0932a851f1eac4a441c39f2a032c7f340e78e7a039a0c0c73d091e3c5c32841459aba04ce0cc82e6811b195424a84eb1185004e009800d28e60232050c7f9269102360068089001a35dc0468bb5001a35dc0508c1b01420234009800d1aee18044078145014202340e68013001a35dc30085f3296e20d4418886b0fea4af461086570ca2304c05583c506de2f240998c16814302341378b9b011a09bc00986010f52051404680a10385051604681cd002600346bb8601141a52548c48145289a1cdc298883d0f9a4c8460f408d941a2594506800d1aee26fc50689db13ae2834009849b011a0f8c31785a313ba195c3be9320811b073c506800d1aee1c7ca5b8181236620d40ac831d05f61ecc14194890119070e0e694b7107a1f3424d918c83031cfc24d92e28143003418e81ef02b21c7c17d849f1aee283413780a11e260c4420791b311450286006831d1aee5384475828e811b0c44453828f1361003600986010bfe1c7c392800d01420c947699461069248dc1a581ef046e08d40e1862f07c6140c3349547011a4f8c5348a6714c629943978a488143003405081810b92004a0c0c013299602861e180a114761a4c0c08653029a0c24a798a59254a295a0c0c3c3014222ac00680130c0217fc2fe871f0e4a0c7c20781ef0e06159caa38641095a254c85e87b7053a4362050c3c30552004c1e187ad014207bc3fb83012ace18040c08c1b0e7a3adc407c3e718251fde009800d0c0217fc2fe8a0d0e3e1c9438182551e7600948ea85672a8e0232050c3c30fee02841378ad881431fdc00683c30f5a004c18f95670c022adc4658ab1081e0a3c3db83e70142)))) (q (q (ReplayFast.packedGroup 6 0x1d323fdc50309a51966020853f8a2a316229ac4210c0901061f6851b0a32010429f86590a6a24fc63e465987c622c428d8519127e323229ac3e30a7e37f402083ed090e146c28c8659034a06a429a81e309b21c7c8d68a7315ee219461146598a7e0f8c40a453f96ee010601e84a30cb20f8c2b4804107da1fec44287fd0a7e146c548453fa35a06a429f47fd87c600f42b4804107da128c32c87fb0a2e1ff2442c3e3007a15a402083ed094619643fd8517163e22143fec4fd0ff92c7ea85858f0c0627e600985c48ff71424979888503521d344fc87fb235927e628d8517189522c627f88b113f12a465488c5090071b6436e85668cb3010424384a318ba146c1f18c4714c6200c03180d1260627421f6c5190a3619641cc8c490cb20e641f6803d0a362c7c59b84a30e9a321432d8c9a966f146c28a86590732313258fc65907320fb428d8c470e9a00f428d8a918caa314a32cc487007a145c58f881b16362cdc32c8a90966f0f8c020803d0a2e1ff463692f515d6042c38c819703421c3ca254b1f96ee2c6628b8515094631a2442cf2508a6115c74994071b610fb628b851907da318428d85190a2a13f41cc8c8a8fff15d444243ed87da00f428b87ff07da206e28b851518d1200e38c819703421c3c8e047ff894614243fecc5718de195463647fb8c02542a3f5c51b0a2e31fa3efc0b924c10fb601e851b0a2a13f4281839919020ece32d8c968753005c3ef40418fd60ea401e8041076618642b6851b0a2a0fb43fe880310a2212c3fd8cff16863a9a3fdc0550f1238d23f5c5691a610ea60208619075200f428d851507da1fec3fe91a710a22d04758842b8dd2150a1d4c03d00820ecc30c8b850752010430c8b36875339d41d48ea4876715b41d98b5f0ff61ff48d387d31682473c1b1922d10ba110401a8b30808300f42b680411d322d7c78d87eb08a611642208f291b6a3c1c21584711d762d048d387d106ce00d46ba442b81ee146428a842b09fa318a3f5c56d1d322d7c78d85190a2a0f8c1b187d1234e201c5a088051d763c1c2388b7716d62dca27ac4531e210fbe5c58ecc86db20b427a40419aea01043f58f1b0ad200f428d85190a2a0db469080cd07de1fec8d388072826201475d8f0708e23152020cd750ad20db4690803d0a36145406683ef0ff646a41c98edb0752464c794804108ae36d23f5c569007a146c28a87ff08923ca41d48d751db60e4c3f587fd07de03341b68d208fff00f428d85151632206c3ff8b1e971700d41c991e106cd2cc66af8b311aa2339c2ae8b8a8f1300ec3c44b8b9bca35925c2c51b0a2a0e441f68b838ffa1faa5c0c51b0a3214549198c8a96f31a0435c4b3796821f843ff851b0a2a0fb258cc5190a2a5102400c5170a2a14142858c688ad316044008e99007a146c28a857b1d2618641f687fd10a215a48fe8e588ad33a4c28d85151d3218641f687fd10a215a48ff82531bed200601e856910022c6459b80371702114c5af83630fa22de440388049703155c2b48f291b5a0ecc5af87fb0ffa3c448d387d316820d8c7588441281a3bfa59bc569110a2cdc1b38b7987c61f443e991a70ffa2d041d98f071d763c6c2388b7716e70eb41cc8b728767146c28a83b2966f146428a844d0d2a2cdc1b44b778a2e14646304b738a3614646244b19900200f42ab85690a36145458c803516be22141b387d10fa6469c8d487fd16820e4c1f686191e0e3aec76d8f1b098211c42144b19807a2c644004b6b89fa327a5afc5190a2a113434a8363166f206424e4b198aae15a428d85151aea18641f687fb0ffa469c3e98b41239e0d8c226844116610e4e28d85170725200601e8b190af62002598cd5f1a5a3544a068d64900315a468d8b311e4a114c0688800966315a401888851e06155c59892831b62116458d4b3189823b5c42e87d123520e447994b19807a15a458c857b00762cc422c84411b6250247814b318a3614541b187d30ffa18741f64b1b8a2e315a1b9c5170a2a0dca442c44111092c662bd8f32910b0da496988058a2e146431984169003146c28a83ef156a0d8a250c5170a3218cc21e84a11772105a250c5170a2a1ba421e84f2822f145c28c84410c66045c1b543738dd213ca08bd2d3082d00f67298b191d3e045c6dd851b0a2e00f469383730ff620148d4876d1af2033425083931dbd12861d488851e590e4628d85170ba20e421b9c37316623ce21b9c1171b7600f4693802f0a3614541b9821f046237ac068804707de01ac3b1880486e700f4693851b0a2a0dcc3f087ff01a20fba1b9cb191d3e15e401e8d27022e36ec28d85190a2a0dcc30883ed100220742508ab10b8a37ac2c9875d1d7d128628c85150d1e1adc790813909410dce1b985c30b263afa01ecb191d3e00f459b87fb234e2c6c5af8f39047601da5afcb370ff6469c58d880310961ff44288b191d3e00f479f86190ad62d7c2d6821f00ed2d7e79f856b168715142f54b418a3614649fe4b378a3614541f780c31662342c79c43738a3614641b983750eba160c0248deb0b8608cc6934393810a0e4a20cc5170a3203ac20c411796323a7c08b8dbf1e710ece30c83ec822f045c76f83b30ff62cc628d8515163f18841f643b38a36145c8d483910ba23cfa08bcb191d3e0ea428d851507660e6408b8c4c95f7146c56ac5151899) (ReplayFast.packedGroup 6 0x38e46fd8e9d054636420fcca4104a6395c0fc8a6786aa0a7c74e4355a59208d471941f99cae0cec19b94311cf23a5c6a494590ba20d543a881e7035606cc19c83351b22062401980e902de353c3b2876d0e8e215c0fc85eb04e22b02520ce970ae215ac74e8e911c72386c65d8a1986760cdca188e791d2e3524a2c83550ea2079c67e8767008e353c3b291a90e8e2c5407780e909623a0ca008d90923b1d4411a823719fa17a474848b18ea209646fa48798b2608e42bd862b0b8521968d18d988fd7010c74787eb010e15bc003803706ce1f443ed876d0faa47d41da91a100863a3c3f58007006e021c2b78a851c1635ac79588219b6650e413991fe902b07a4041874690271ac425246e780621b9a3f5c7eb101f010c1da47eb80863a3c65d8d1700622a147058d6b1e561c6604185730dcd1b7622f875c8cb3032c50c45698a42148c2b44651a6fe2172313c73726e5090691282408b4b289c0848aa8828b0a143658657028a1e9c15341458f5e1ee40a2453f850a3814088828f851e1ef2289c4ef0396230a23cc4e510f10fb6340847c87af208440940418676182c398403d8a321c3c0d081970a2e146c38c803d0c9e01041f6847907ae32243f584a314ea324c289853f15f1144e28d83d70082145c23c83ed0a3232242518a4100790f5e28d804107c60fb427e93cd1826169428983ed08f2128c1eb451387da11e42d284a307c613f4020803d0e32146c0cb870f0daa1c1c2898c508b4b0f8c1f684fd279a11e424380410a360684387851918464a8453994f915ed15a62c9838088f3010428d851718960f8c1f6853b09fa0fb204cc5030131058e0b184788a7f042c24c94c487db010457d43a18de24c9cac2410795da04245344041820e010429f41af9006159c1d084d8820f010428b893f18ad01060d783e30082041c34783ed095614ea1f6c3ed0a12041a289c64f06021bfcac2853b0f92121c2d243ed807a06bc347866687a718f431f8d52820f06bc347803d0cce145c28a8519008232dc01e83e30a06145c28a8519196e1b541cc94810c7e041a1d9c1650dc20bea0d7c1af0082146428a8a89008206bc5d285170a2a146465b803d07662c3408783ed1986375ca218cdf07a50fb628c81af0a2a010401e8ba507662c3428b8cb707da0c2c60286e11bbd0fb63728519035e1454020803d174a043c1d98b0d0a2e32dc1f6866b0c7a377a1f6c03d0a3214541f1857d0aee2e0465f861d1d3236d47369443030e3c1c21d8f2887a7146428a894f0a2e32dc28986d515fa0f4a1d9c10b02d2146428a894f0a2e32dc38a8513033a065c38783b319861b5457e807b19be0f4e6c386a90e610ece32783d2835f24fc5bb80418a2e0f8c02081a9076606bc40d85f1094631b20d7c3b30a2e1454634804103520f8c2f884870d1e0ecc0d743d78cce00f21d9c3b3008206c46f181bd0a2600f4559924307660f8c1cc83d906fa0d6c02081b11bc606f4289803d156606dc38a819d032e1c3c28a868123a61cc436e83ed07ae120426183ac87af24fc1cc864f08e2041c2828568876701040db81b1007a193c38a819d032e1c3c28a87250e3e0f5c24183b3094629a46ef8de315da31d41e9c3150a690ece3928041036e0f5c241893f095d01061d983e3101e0ecc38f80410c4e194423883d30ffa0f8c0839425007a193c38a819d032e1c3c28a85030ad331d45348aed0ad22fca328c3e30ca1189e49f83b28a6b13c429a456989e20c3429ad39705550fb62be8566835f145c0d743b38082121c28b8b19076606be533851718da00f43278719032e068438783e3035d0ece0208b19095d06bea62810b25422baa020c03d0a2e14541f18041035e1c941d9863f0902069c2f88c6887671c949bc803d0afe18120d7c041007a145c289851507c646b41ef81af06fa15a41f683b30aee189c634853b186614241f185410a2e299c60c8aeb18d631bc08586192ac636c463692830a690ece1ae83b28ad30d742be83b287db3a6478d844f086a36d49418f0680830f8c020880e835f2acc31f863b03721202020c1af007a0f8c020863f0e4a4de430241af8afe00f2020c7250cb212041e981ae807b0f8c02083ed293600f223cc15f005100f628d8515007a31321eac4210d0a4e8a01ec3ed008215a428983e3007a0d7c1ea84210c0a205423c837d1006159c1d091ad037a1cc240ac60507b20f7c1d081b71596159a1eac5190a2a318a01ec3ed0732146428a83d507da00f440a865b193d06be0d781b7123a136a1eac3ed00820f8c32c83d50e4a1c7c1e993dd09010f561f183ed07aa06dc40743d587c6010432c83ed09021c741ea880f873246b21eac1b107aa136a32cc47f08fa06dc39283de8a6b17c4340953289a74da41a143ed903601041f1853b1036142401e851718ae145c32d8c6e87670e6c2b340418082145c28a83b318d10f6e1ec83db0e4a06dc24243b3876601041f685690a32145432c886506be22c426985351985134e1d983ed07c6203c28184d2901f010440788649163146428a83e3235a0f640d884711bc6330a442c6d509b521961d983ed008219641f181070a2a140c63a481587c6041c28c85150a06330a32cc6590cb600f2269c3d907b61c7c9c8410789a6135438f81068767146c28a8041007a19643a683b28ffb0594989474d8a06)) (q (ReplayFast.packedGroup 6 0x14042c54c858d02128c9bc47fb86ba0d7c36a87fa98ff18341ad835d017e0f8263ec35b06ba18041f04c6da2ca4534220916a98cf08e49644c558c020f622c5c15b0b15251e24d849118aa251c340893698c30d6c1af8123024a311262ac48709224de449b4c51817e46ba622c8f31e6e24da61fca35240a03f408c4c3d859e0d221a6c2cf0d060b1c0d3834c987718bc35c92230c51080e2a9855d0b66080a61bd18b097930be183808c85cb1b2c17242a98c3a0aa2616c4bd1a0e099a613c7310996303a611c1df06992ad655a83f0982309b44cc4c0f958a10ba606cb3b04de2c82605c31d256930265a682731641301655193c516652ffe0e584e30a5d2fee28183a297d7129c35f45d78b361a042eb4be980aa4b525f3c1e10be12f9624d812327552e3e5c7834a97c7196c24b8be2938309dc4e04be389d6189a50ad3b9022228525f0c4c10a2105ae39b84ef02d52f7609689ae97b318fc2174bcb8e4a1afa5e1c65f0cc2159a5e0c32324bd2efe5df862122c52efe8a0861d22a52ef61f593c49773078406f49e393c62ee45ac4bbba2422eec818844d20792eee227845122452ee613a8c2c976f09e413d8b3c976b44e48954bb18e3e098a5d7d0e5019e3f625d3d047089241125bdc03506ce1f4c42485ad0b6216245bd908d0d2a41d484b8ba5846a4fea4e6c9cd0a852726067816f000526be3408480934326bc5c4826d18591e7e2b0879e90cf219c4e489a0971f06a413349c984d609a44e449a1934209d45c74ba3a0e209648504b93806a2e162b785891db92e06301801296f71f4c3ea884923ea3bd42d6478f8ade033c3c74b77a40a47aa5bac0b704cd2dce0ea94b296df1a34a534411882237025b6c4c110792dae12686df05fd1e7e1248fc28f2f1e5c3cf827c8cb300b432c4b5f87922b32591c5b9153d2a4612c8b22927715742ab85c0914b086c934805704c91e8631f84c1085d1c8e104826682fb0534186817c8c6b13a45d843dd87ba47aa0fec5550ac219aa0fbc1fd008607da0fec1fd1e3113662298e6a83fb0cdc19c86351e3e07f46ee8e26872f1304a0041fd9ac600d40fe8e070ae613640b482550ea20cdc19a832b0dca35b41cb884e89b31d44a0d8765072f46840ffc2591b6507f631a8f1f0ae606e40de81ab036607f426c81ff1ac60e5c0c444d9806a358a0ffc6351e3e15cc0dc81bd035606cc0ff8d63072f4b24550821f0ea208d4688804701963cba0ffc1fd1cca0cec19b94311d96369c07485d106a21d440f381bd1ac602140b780a30eca1db48d4874710ae0e5c02280471c9624ec2588d110dca3c3c01d8511273a01d20fec33b066e50c431a8f1f06c207f439186ff076907f631a8f1f06760cdca188ecb0ea2079c26c8da70ba215cc0fe8a911df218fc0d581b303161bfc55541fd86760cdca1884d91b4e03a46b183010c6a3c7c1b08751076a1bfc3918169114a07fc0fe87a0914b0cec19b94311d96021401a83510ea2079ca4b47a189ba0cdc19c833b066a2db45bd8b6f0a161b2c5ba81d711851c8e19b83350655136676586351e3e1c8c0d98e5109b23c3ca008ef9096610ec45246358c6a11646d384531e1e110477c80f71b96389c14f8b6a8c6b15cc1a8833706761e8470394311d9617446b18dd90fa218d46d382a304a6399231ac75103ce00fc6fd8e270c6a1e2c2c48f150af606e40de81ab036607cc5a1c23715411e865a187a116be3be25a1cda705422d0c71347a19ac603dc6e58e270f42477c78782e116d736747324b5f9686389c31a80ef16be37646b14b5f8ba615cc1a8875103ce1f448d0878b1ac6020c6d981fd006a1d1a5a1c5d30ae60d841a8875103ce37ec6e58ce51b4e3be401a80831bb203ac31987d10e8e46843c581fd1b652cde192834a963f14849a54b198b8a4ae258ac55d0aae1712586c64905352bf6201862a95ef02dc9ce4ac1829a0b8a554d1a302352a461a88d550c724a42176c2ed0535203619082fb0db619aa22ec52d08ba20344194a898c020fdc3164a758e220b9a539c3250691299e5668a44948315bca2b4a198aa6157433549a7861605124a4c915129124762ad8561053204ba458c5bf0c5d21e62db85bd0acd1e669be80028f1f0e34001476f948a27b44f747578676180c398474b8b7e0b4435f43558d060b1a101d2990c5107e63a5820283ef35243a881f903ee37d474b88b11b661e5c3c7875127e639cc1aa8e7903ee37d474b88b11b66468442785d30e5a37a4748875710f21d9e1e48f348eaf07dc6fa8e97116236cc3cc876b28b233f43b391e686ab07dc6fa8e97116236cc8d0884f0f321d5c3b585d3072a37a41dc8e911e6a33f43b3943683ef35240fb80cb19fa094c72b8a411c36299c1aa41f783ee094c72b41f79482386c1aa81f7196638ca0fbcd491482386c1aa945903ee027c533876683ef07dc3b29195123a38ca1aac29d1b2107e6110822319fa32ec74841f78ea21cb419c833503f209ac134826d03ee2f2c3b789a683f33524a2c81f904e609bc0658cfd04a6395c5208e1b06aa21543b58a0914ce3642504c03302de028a1aace9706760cdca188e790ba2094c72b81ab03660cd44058de90a863a7474886e506aa08e40c48a0883f30cec19b94311cf23a5c6a485d104a6395c5208e1b03f21d9c50c8d4f1d3a1db442b880a9483) (q (ReplayFast.packedGroup 6 0x24f41fa893f07b60f6431a85f324a11fee28d88fc8ed331840e2848d18fe0514495919d2796146c49e87cb03462bdc3b4469d861a249c32a87330d961bc443f878110fa21ac0a6848d17be1c8c34e46cf8ff624d498d86cf001b1234010801b09560032367c94b126a0cbc49086cf129a0ff40a88517124e0d6c1af8f371166249444e88ef0e7617dc0558c9a929b24644a583f51269252e1d68934928f1cfc4bc4931924e0d6c1af8930875b0d641ae8509075924d625788f692671024a4f49318ce219cc62248e98bee17ec47448c386b60d7c3388673118524b6246869d0ce623ba485c1d123ad24263fe8924920f2e04314400d80ea0032482c1d9134924060e281cd112522e618887ce915b049465147238aca15642b1855f06b60d7c338867311723cdc45646f3816e1c8a295c35b06be19c4339852a8c6b146428b894c869f0cb4199834e833f0ffc0cf433186b60d74198419f86b20d741d740c7829e1b2428b86350de621fc06381a28287067c05387dd00c6050a47ec5fb1c2123de24683709187253479b88f69153123428988c303a222a23ded4d30f79223e21c91488ebf10cc820448d8ebe22cc246891a8ebf247c3af891a8ed302ac44f475f890e32344598499124d188e1898bdf26d24c82259c5f91265102e0da8730858b1a0c1624371801a0d641b88c99046a43a21b8c559003607cc1ae840b001a08e48ad856f0456087c1b8915d0c362dea205c00d081615cc2b78cbb22d9102e2058371010a00d42ac801b06ce1f443ed87d5232a1db48fa809f240207cc006835b043e08e4115861b04e6455c9f9908a88170dc40428035001a0d6c8ac83670fa21f6c8ca876d013e102c10f8239045645b48468b7b04e64fca205c0c3250200321b8c559003607cc00682351fbd0d9628c8517083d00361b2835f06b200348a3835d227a1594013855900360dc43fd892109664534287891b0cd20474444437186ca249c00685650ab20d6449486650cae453a1b2cc9906be0d6400691470aca009c646891f21d20b4414b88ef218e0a14397840912350d3e0a288de801b156400d81f312021d7c1a78365067a051446f8273124a4d0c1a4823705a600343144365922647b4abc8311060624a46ff88fe869f156400d81f311fa0d6c1af889d235611fc48f80dd111e0d3c1ae83f912320dc43118fad1e960d940428fa886cb00d404f87650eda1d1c3ed840b06c9188e44e80dd080224941fc89190bee0ffc491821f2b123cbc2b7862311651d7e4808559003607cc10f88fd06ba3e5c892803100922414035875f0ed2353c7f449059f8a24062ac801b03e6087c47e835d04a6240448380cb1fea3f447fd85d10ae6241442e49079f523d2c7be8fb50ba200d42b98367120b1f443ea91a123ea51a441d490192023d2c7be8fb5006a50e4481c57307192406018804900d61d7c3b495891ff650e485848fd86b60d747d3915500623fcc8ac88fb819602142b9865091e308b410d474b8d061d2a476c57310b92336793806c918f1c7435e42058b1a0812462c35906be400c8a788bfa0b6110c8b348bb8d761c74381488586ba0d7c44248b5890e270a3fec3f706b60d7462a433187f255b20a2c8bb028a0cc43fe8912915f180c57e47fd83be0d2c00d81df00421ff49e0807710a51ff649385590602006c0138115270e1ff445a88bc8ffb252c2b285590cca4e1c1ad835f0ffa243448188af0e66044424c81c51d7a242c79b89048ffb1594013938705321ff445f8c9f118d22fe0a681c50212406414288f311fa1b2c3998c88917b233c46b89a7119922ee0a28943122513fe27f8c968ef7129ca118484866305145198912828b244c0a28d7711a105e60ed93c0828b244c528889d09ba31fc1ad835f038e05e49c38145066222ec3fe88f111da146c055830b02120cbc0a686cb02f61dec3c0875910fe0484092926311ea23ec34084849177156400d88fd116b208c0f94331828a4e1c44e8c7f02d20cc449a8c9312190cc60e384dd116a240428d80ab062a0cc40a7890709fa2424ab289028663048c198930917bd22d60e384dd2a7d051644e8c7f028a02ac45a4145913a051445687fd904632620a2cc7f0ffa4e1c0a2814d115d1ff628d88b4828b4e1c19881c7118e22bc186814503461efc87041458aca15642b1855f06b60d7c090812911721214340814511891cbe1ae835f11fe1ff4490417992260c94539834b035205e48db92b904624a241678b1882f3244c192834b034e4e1c5288509113a071c26e8c7f06b20d6c1ae835f0a060ec41f1892d0a3602ac0bc8909117a24f4197814d02161cbc9b18487091a11fc4a7472f86b60d7c09181250a5723e479b894e82f314ac4578179120514ae055832f029a14ac4a08a6318c21d044a391c48a570cbc28d81c70aca15642b1855f06b60d7c0bc88bb117e1cbc36787410bee48c445c8831090a19bc41f4179838e042c24b852b02f220d43ba80cb028124b61ad835f120224c449788b512561cbc0858497125a537c79b88f099670c9491b4c9f934e22b264ec8dd04cd326e0e6925c963315642af8b18921723b4457890b2aae243264cc559003607ca0b5c30d02d5325e1ae835f2875324e28d88d7118e048c08495289923324427884ef1279324646984eb11a9323634093789913044432d94da8b17) (ReplayFast.packedGroup 6 0x159e006856690f7125c8e842b78f921f143d987b9056d21a608c832a90cf196c27586f089ff15cc446440b89fe0ec20d9c1b3081517e624b85f8860f072c18341478892051a1eac55d07a920962bb8a12821b1cfc08647fd8e8a4d02176c0fd05d913662ba84d88ff708ac58847578a3a1d5a01ec03d1b3d1f0e01e8e7e8f0f00f47774773807a3baa3b4c03d1c451d3e01e8e008e5f00f46ad4723807a3bca37bc03d1d851bd601e8ee28ddf00f477b46cf807a3aa234ec03d1dcd195600692ae8c6f1ccc377440f861a103a297c1cb0a5d18d6184874e8bf30714961458b89d253722b2c1cb28f909fe111827e8ac70c54a98455f838a4f422acc737259d0ae628c82b88a571384412452988a2258a27fc3b70a0a0e8a259c1a7059512ae2748bde892b00f4730448d82b614149eb4479806a506a237c2d30691100e0a68c888803076c9ac43db892a52721ecc3b117f60eda1ebc50b11b90ebe4588b8082770734033813a856f29d415b43ad8d060b521b8c6f70e161bd21afc49111590d76353873086b74a7c31b435998ea2bb42748c68869f1154221910e86631c9435c42df8cfe1682155c03701d648fc1b4429ba006222445a88be833f003436d86df15b9051e22684372291051622484470866452a09fc4e709e213b4666402790ce2632010c311061e2c2200dc9e3176e27044c8400d891a0dc40108a51001a13f4253400d804204fc2468371001a009c00d835f028a247c490891b023622cc0878409204a1ad4829865b075a24a20a2c021091a129c1b84021827e1234010800d06b60d741af8f37190a0f6c477891b1232248c45981230e820f940a3413f891a0dc40a2800d0a66321409f858b0036009c08d800d06b20d7c48f88b3123624840878409204a410482886b508a6414a09fc53307fe0034468801b004e046c642848d06be247c459891b024a24040848957027e2484397877309fe067c1849211055624a20a2c1451245051e087890a828b051c64c83e300420034198814512260b4c6bb82df053609cc46f433180421844246921f112a09ec188830f0606229c4498dff11310a6e0108741091a224444b94ff1125051e006814712264f0c64c414787c60084246921f04e20c04188830f0606051c47588d7121a02dc707414794a2143c12a88cb048a233a070c2d314e500864598925075e0384010855f043a003464c85bf0036051c48982d327860cc20a3c0e111de048c24681cf028e0a6c4944147839e242448c851b01c223bc0918925075e237c1a78565004e0a5c0a388d106420f5c18188fe85370c4439c829b01b50d3e05380b118fa24620a3c34f091a04249b18147029e221449043d781c223bc1a78565004e0a5c1af83211bae23fc49081510f0e2ce21d7c925001a2a7464c433180ea08f20cad30d036221ea070c00d01c20b4464c40e1924a0ebc19880e111b209d444e40e1875e23dc1ad800d06be3cdc0708195255622bc25340e18036008403b80e0875f24940068683264a16fc19883af11be09bc44e43af801a0d6c1af8f370d062fac201862e8663244c16fc349062e0b7a183c4ed2a390b861ff80dc85bf00342b2802705320d3214dc10f1235067e0a8814d124223442c584a681c3100407041958d060b220a1c7370a59048601888cc801b24d4090800d1c0623fa090c9290242246c272800d0e5d04860a189231236249c32a88f70aca156433181211236009c1ac801b06be0654299914522be110c08d904c832b246c2b285590cc6009c1ac801b06be046c947414391ee1494257412186ba0f8c1ac83b0804b19cca8b400d92361b3c01281210a16067c1ad835f001a3cdca3985650ac60b7c2c586e30a3a249c34e87330d960cbc32a8143028a244c19a93cd07ea11e4a9087310cde24b4434883f0a2e24820a1c6cb060e050c0e981cf1121050e32a8733091a0d0c1d087c909ca21ac46195048243249c1ec88d30aca1564367866305be1234013801b06b60d7c08e88c5117a3cdc25540258d3a1b2c1ec8927004a23544698c910caa0c2c45440258662048434e8927004a1fec4d388f2804b249c34e87330d9615942ac86cf0cc60b7c2468027004a158c1ac835d0caa13ac1eb87fb028a0a6c12890cf216a0b84378887f075e20e4a7541219236137428281950ff6249c34e8733065e12341ad835f066214541eb8145122611bc33786731186121446d815102421c8c0e8852d106a20c43ba87590152050c44e447991d212cc470446f87ae244c0ed84dd0d9611bc180834a88df1954399848d0de221f4435950487af1b2c0eb8c2e86631a7449387fb134e23e20cac7fb0d3a249c24681950662253c295895511f224cc1eb847886631a7449387fb032a1da44d388f4832b18d4493869d0e661b2c197848d126224f449c89370662054449581950f96210c2fd88e3028a0c1c3e741959072205c3e1852d0a524bbc0ca83bb08dd0cc62468c7f06621ff4471889f12822a6c2fc925a8ff70d6c1af8f37091a12941b847698c6a1a74493830b13fa19c432a87330d96023437881d503ae21dc450814527e20cc447285fb125d0036285819f00191a76367892887b31b3c49483d909e2246a1ecc69d116e1a74498830d124e1ccc365814d065e0714630876911c61fec49583d9066202a444f43d9891a0d6c1ae835f238a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfca438087081a147410f80430a4e187c6898d0119b2343c67487830ade18e41b487d10fa6201c4248685083a16bc2d885ad08c6124c247861b05562a644b6816d018d187e30f856f0ad63a6a30fc047081a147429088f91a9a3a2c06581390c3e25b44b48763091e21342d748f9881a35cc501887508863bf247bc95d021e266a38cc665010e0a841418d290e32087c1148ded1af6032c1298e1311d2096430d85fa8e331994043840d05420a0c9228ea111d237043e988491d4d199615082830e5606fc65d857b046e094c92281f304ca00543328d7b020a149c4748e131d421c64694466580021fac0dd87270dfe1acc33282db0aba4bea478c8f111ee362436ec0070e5606fc0d68cbb046e094c67686dd04ca360469780d904b20884065898a91ef07aca428585086639041ab80ef197615f467c82531c9e37246a18df1008e00b40418149829207fa47ad3651ca923ce30d8a8a91e338c46c79365000d204e00094f50fd51b762bd872b037e35fc6c7822d0b2a094c0f982650c5b005410c45e9870634122bec57b045a489a293c527006e00c467645279b2a00bc68043898a42148c1c444e58b2a23c21c4c5930711137e22f86dd284e502a245c40527ce38fa235c5950b8510ce9b28584886310c41d1440999f604e4734413f9d423d044f48ee080031184000835f027e06ec0df81ad0af904fe000813f0866286c043840d08d6102424584df09ca3a2c68988750ade011c3e887d328ae465442485e904e616b2272c00106bd137e043851d0a4208944a98d1289172e9409f4001827e10cc39386bf174a10cc09f8a1b010e088c20484330d1e021c206846b0002147429084df000e04245818aff09223a2c2088d12886704fc19f8001091610cc09f852700f6137c11c84e48a4f06b429381bf037615f60da8aa08a4f122c11b843289531acc2e3448b843e04fc2bb92e5027e00040df81bb035a06d424584a90d6201ec26f84e5154112a6245813f037e06ec28e8521035a06d419f89531541122e10f813f0d6615dc334813f0d662c52235c951086611ac254808688d706ec23081ad08d6122c26f813f037e06d45a184e58a3a14844a986b31b1212ee09c8cf88953118424584df027e521c2d1800709520e9425d81391a1e34245808ce8897704fca438efd1d9e2c046b344a9800e118426f840900021cac31684a909763ba2254c48b09be04e42548d0c89bf10240008a0e89771474291810927722c0c1f28af489531024000851d0a4e2a0c0848b028917501409f44338812000428e851f08650d6e28e852106b62d6a235d417027d10ce5528b5709c62d52204c13f0a3a1484204843f086611ac24588130afa501c6d5448b881210fc003446b9ae2102609f948700021024743845500f63692204c13f290e15f420494071b49102609f948708c212ea09fc72109ba1c04000813f081232d209fc51d0a3e04fc23584df09ca2c5a235c51f0a3a04fc58984eb161d1026000851d0a3e1024a3c8b028813147428f84ef09d2329a1afc51d0a42254a19fc6b124fd000600084dd294500064798329290a04141af846b09ca0cfc28e8521081235840008e4109163bf435b84a88917148428e8cc30916112466a86b31e1911ae19f835f11e60c0426e851d035a06d428f83230652062c61a851f0a3a333432d8739290a041423588f5086639046b08f0d0d66000247ac1050a3e14742908cb7151e234e0e788d288d71474290851f22ee199c2548f22867f0d7c479851f09d6137c235833f06520c8c61c446b8a42147c1948cbc867f23cc194835f091223cc180921f037e0f8c930833e86bf0d7c235477183ae123c338877086bf23cc18084dd0a3a06b40da88f511ee23e4191818b1862148465281050f9e1f243ba835f150d23e619488f291ef0ca465848f589c2338a479c4dd2961102628e85210a3e330c666840919610cfe291833f09be138464383e713cd0cfe28f852311e60f9c19f48f393be13ac4fb48ef824a242a475c1d1030123a671682a11e8123960238049077d238e74394af1c39238639293448e0b10bc31f86d10e09237e28593c691b74d9c44a862a91b3005c91c48d793da2912342c0eb0886106a096c685025a11fa24fc5770d66127a46ac7811d29234e09280da8957053c25548d1838a49ea467d05522ea41122c5c65b0b150ebe1fe83af156d233636c84271aa5232e2bb866a80bb01746704797916e062a147c28f167102360ea808c88071b2c201468588fa291434282968bf71e5c6d9441d81d61072030c5950b260184014425b8bf6096a462c7250d751f962b388730b8108163f28204918716542bb91c71566177c2b346978c8215fc51a8295003208240f9461f805e36e22d8c61f0d2e16c245fc59714e11dc63b8930a801b00345e14203801a080a30ac00d0c2922f60068b228f3f00343cf4879801a21e20d7c00d035d200e006880282c700340b14053801a014a45bc00d26b522d60068a1c9167003451548af801a2a7a456c00d262d22a60068adc8517003414548a7801a3d8a0aac00d02a9181600686049143003469c489f801a4e5244ec00d27a522660068eb8912f003492c4895801a4a62449c00d1f852246006922a832300340c8488d801a483a444c00d236104ae006812a910b00348c7466d801a19b2014c00d0051) (ReplayFast.packedGroup 6 0x14843938581248a19d411b8d130c52348c04386b911e500ce0fa81bf0e56099c2308009000e1c9c0198ce91ace35ec11a8cbb010e1ae434a822316b500ce04d803304a603ae2308009000e1c9c7048cf3046a32ec04386b904460d6a019c2590012026c18084330dba00cc00087eb02d214740d6851f0a1e506c5d68bab17661d941918c0b23422e245bf883b0a5503a60048433000e01b4290851f01d238bca41928c81d3002404d830108661b74036844508b2238a063c5210a3e33d4a418d0e815b002404d830108661b74003806d19ea23a432c8d3c800f026c00087eb0dfe001c3208aaa800f193c036809b06020a9c3d5887d000e00043f586ff00123b540df851d035a147c7148d3d174a33d406c8139019625cc4b5896d0d921cdc3784007813600043f586ff082a00240368007093e360a04ec23128bd026e03680ad0136521ca578e2e813702b4004843300da00043f58721035a06d404d8e2f1c4a386417d8ba50afe33d404e80871436031c70e8189075618bc716834b0c362fba063c225081a0024219806d1b0600bc09f409d801210cc0368d83005e03ac1ab8237248a07cc70e8015071234f470f816f009202746f78a851c4223ec716409d902a1d9423c409b84aa031c0568009086606fc0d681b5031203a40438007081a026c5d28a1b013a087c1a580d901da33a46b0802f024e353409fc56f088635cc43a4127943607d40df872b04ce001c00087eb0756049a076ca1b037e00240d68ba501b2079c0038a850a42148c01980ed1a1e34241ab80eb010a28243b28747008a01342f441278c5e23da076ca1b03ea06fc3958267000e05bc39580cb12ea25ec1388629130902760fa872b037e06b4314834b01b2099c013409b950a08fc0048433097235ec04d8d29046a49149468f410c3604fa04dc16f0066021478680eb06ae002421988e5013a08a46f681e7013502764728033010a3c340758357248a3a84946856f10ea1f443ed82ab0e8e1db404e88c881d308fc0568009086606b465d8237248a149c1a580e9097235ec6948ea111f63d02074c0090d660b72063c0ad001210cc7318d8f1ce20d5c0758641018e1acca0a40c7818e351c5428e5f010a00242198d8f015a39c45d28cfb005e01b415387a70f5e1cac0df8521035a021c50d840d11ca08940f381f90eaa095c3c98c01050e18a41a580d91339031e0568e710afe19040048721036a0bf451a8295003207cc1688fea815b002421985210a3e031ca4180ad000e0a8c6a3851f0a42002421980c7290602b400382a31cc61114075863306ae021c2b6840d006603a46f981e9010603b43c587850fa21d544728cfb046a491472d8dd91cdd03b62e98e6e81d3147c29080090866031ca4180ad000e00cc1518e6301d618cc1ab80870ada10345428e5f010a03a472d92450bca08d40258e6f19f6079c0238f3c81d3147c29080090866031ca4180ad000e0a8c5428e5f1cc6021c2b68d550faa47d43a48e6e818f01b470c82a31b0502b62bd8009046e07cc00a8389197610cc9228527015a0a8c7318cfb1cb6351c72e835701d611142ba804906d21f443ed876d102a37cc54294371cbd02b60048237197610cc92285271b1e36546d2857508820da43ea91f51b6e15d43758e4b1ada049a004c06d0e561c840df81bb0a4206b40da87270a3e385ca418e4106ae02b472a8633001238c41518d89000e32ec2be8cf9059237241338a8d03ce0bf45428e3d1c9e1c0c6a180d90ae2174437580cb0f2a26c40fd89a28013094c0048cbb19f201b470b88131b1200bc28f852129063904075857b1a860d5c39581bf1be2393c13280c71b9208b42ca862d03e5031e04181e9008e0522004c51f0a4201b470b94831c8202b472a8087000e11146a182531be2393c0568e55081a147c290806d1c2e520c720863306ae00043f580090ba61f444278eab1bb238fc1d58e36815b01b470b86410e4e06ec0638a1b03ea0b2414b801922fa362414a80870afe07cc056872b0a421c9c29180e90ace08f4a3f85a081d31c840da9346818f147c290806d1c2e520c72080c71b1206d40df81bb035a0cfc5508439197612ec53140c780da532470b406d837e06ec28e8521035a06d4291806d053e0a7407480c71b124b240038cbb01da2a844a9807b0b7e3b2424540ed80da0a7414f80e9067e001a074cdbd11ea1612063c0070d660c04074406d85061c840da88f10542031c71882fb1ce2521c5d28e6319f600bc0768087143610341128047296a39a4204843900da1d6c8ca8c01050a2932076c6b301d308dc0d680ec818f23c41508283037e06ec0d681b50e4e031c1638e55290e15fc72080e9010e0cfc550843902da372411681eb89ca00540f9416da90e39042b484df1c7503a61508e55015b02b46a1803300021faca438e410dfe147428f92410a221a3c0b480e9280a38dc1298e4f088612fc6f840e983ea10342d18cf9044a104471b823d2489031e4788665010e103415080e903d61cac0df80c7046a2e94129924525ca09947098ea10aa635ec3fd808306a200dca5d8ded1d820964111804d03f1031e4788665010e0a0c00087eb0e5606fc0dd81ad0e4e1c6476a9487143607d406c82cb018e491416a86291aee041429382230c3e169430d8d22818f06b40df80d911e2041450d80010fd6)) (q (ReplayFast.packedGroup 6 0x1c860dd840c8ca7121c5308c470ca62b92342c6810d7d06b639093db04061a140d6800c92e7035c06a80ae90e721cc063496b916604fa34fc5a3116a25ac34f41038c7e040a177c2ef06ad25ae327870292d31b5406349678e3e1c1a4b1d41d23fd2576320889492b707d410b816d8ea205b24abc9ed0b2653f41c348d796de27b479b456d91ae2dba26fc56d0b490d661ac84df15e6138c637495596a22d2c2778aa292a3281c4de494f885a0a6a4a6c339025600a405780fd0595252e2778ae68ac72a8c50f8b510ac62d2a348ca1f16a22cb45a58b4702464952316c04f0c59109e2b7869106c50466213811892830cdc057493d801a1c0a1f9c3f31d5924e6a0286ba8b4b08942d249378aa64aea264c3a309920eda49ac09102c60e8a1f8cab524590eee1dd839517060fc223bc00108ee02ba0fdc64915ae07ea499ca6716dd24c64a988bf159a2dba497cbc914aa2844a6f421d95960872496c687058d0afe0db82bf04cd0b5e49582d69027204c4eb492b97fa46da494c4fd260d249e27e8a7e924b1a1c1654923844240021a8c5770df60d423e0c2ff0db61f02490c29b14c5247e3c1905c92371c9435e46df8db61b7c43c4919903e04e243ac337018e049e093887492271ca40dc848291ff1c7447f490d915e1ae2484c3ff17cd240695986bb0d06087247fc5e30d0d0a5e07c829691fb1b849bd48fb80de1e2247cc33f24dd23c66108657183d217e5f9885f17a106f64788296835706ac0de80d891ef2ddc8e648f58556490a479c1d9031523c616182bd047923a601f95868dfb1bf406348e780ae086a472cb3b243e2d2a471c4712b812326301833b115e031a461c0d117c922fe24395cc912305b410d412da23204b2444c4550915221e2458459251d21f6081802890eb1b6c2b3486f98ea21bc63d4873963e1a242b3486fa9c629ba432c01f23e5039e33980e690c707445f1408d83aa0234388888690bf269c639481d94de205652489a7147d204e4be89dd12ca55ac4ed47eb801a23123f2d31105fe1f0636f85668f5f130453f47a794fe140c1db4795837649ba3c9cbe107611e1622c845722991e0e2278451089645423bfc43907091a2ea6f8bc88d0f1a2c34385668bbb1774063475b8e761cf463847558d52031a30fc0350c42187a3a4c499021e05023a3c5f72545047e08f94708e634ee450a8a628bd3089c2f4472b824653e2393c8b50e0d1c8639686288e3322bc35d46f181a2562236ec5890c4217a2342c8c5268919d630e91288ccb4fcca1a87928cc715cc55a885c8c931c7435d463380aa2b34616462d826a02ba148c2910acd187e2c385e88bdb0aac2b3447788ee0e0a2f4c56f1db916c62b78ee48b5f006414b45a5808e1624681458581ea00a22bec57d021e04444ad457d92ce04244bf4569835606f406f452ba7aa135ca18871f16e901d6028952d00e9149e392862a82cf059c057452393a609bc60b4521903a127228fc999137e09a44c74297837e0a5a268c4d1099f17741d141b3899e06ca28ec98f07ce2d120cfc337033e031a1cfc163073e0252270c3350381137e27784e115d512ee0b0815d005112e601691e6896f0b449c543d587020f5453f449f892e043c3a2830f2a89093e1278161265d02b627880ac891f120c53e93348917122c247905308a64102247c43b087a411a245c7c120b91226341886e88f307243bf446384be3cea02ec66300ba18ec31e8625018d017652186628003000402e44618002230a21cc001117d10ce00087e486bb00041ae441d80022b1a20ac001184d10360008c0e8813000455443bf800217b21c4c00116190106000804086bf0004432435b80022afa1abc00119550d460008a5c867f000456242ab80022aca0fdc00114f107e60008ace83d3000457141e78002331a0e0c0011af906fe0008648837700049d041b5800244ca027c001009d06b6000887282db000493c4149800239f209fc0011fe104e60008890824f00048f240ed80022222075c001236903a600091a2818f000439840af80020702056c73329ed026e04d80ad16ae12445a940ad892e261a04dca21144612245124005801e001404f408789462de2036c61923fd012e1898b06806715742ab85c28013053c5ff400790be122424b8a64800300240008007006608dc92240018002026c004872b037e08d465d82530cea012c1328b0a80670004230800901360c0421986dd0e5606fc0038253046e15ec13281f3002a0e2497c8ddb19e2379c6e88d351ba604e42b980cb11cd001e23080090002001c39380870d72012c1df822905b60aec056400183ea06fc395826708c20024003809b0e4e00040238221006649141298237010e1ae4206835f1ace3c7470480cb0c3612da019c461001210cc110809b06021b74003851d0a421c9c019813900da1ae44a9406d81d2002411b8a20806703a4110800901360c0421986dd005e1184003806d0a42147c7918e291d1615d4a4188f9010e094c11b8a911c11000607680e901da07d40df872b04ce1184003809b0012147429087270066000411a8cbb04a6021c35c80eb0c52088c12c8b2916562c9c592861b091e3c72000c4610012026c18084330dba001c03680010fd61474290851f1a2634a40638d010aea18cc28880af0dca218c32e40ed88c20024003872b0a3a) (ReplayFast.packedGroup 6 0x482c0d385270c5646ec35e8d07091e001a4c4c99b20e208844af41f783ee1dba4afcc0d131d25064a0894d8af64a724a0c57b248a17142c980e31f1e445c83890e91fbe420411080cb2b11249e1248888923f3e4c11090748d9b3e24110906c87cf274462c83e7188d001e00386cc923b263c59d827b16991b8e2ef86e291ff266c2e34381959a0e0228ec51d169523664638700919f031c0e0860e91971e9c80e845121e122960e08566870327bc1c08d1f0b360b2244dcf8f20e244547ef90e9044a2e4a447d3390acd22262ca88a4910f287c5a58497168d20ee2bd846a80d300c403447e98ade15cc88d47e5806200dc7a847a7889a113c81745218fae1a542904793a5f2007c48e405ba316016c53e476f8d4a04e415588ca82631dbc10a89ed042e04c456547898922308418a8ad88ebf45d43c4844b0ebd1e268ba888f119d1ae6821904f087641520f2d3d503c9132648f8782898f0edc1d884c7099d1246188958a89171df41878a4c8043008460a434588162982178c7a707610bb63a18c7084d305743f241b99006135a0d9c72511fd013e4c4804f147209a452d414981f22702013c1b3004d00ee39486be804f4914013807907fe00ea029c8870916115c444403b997600ea027c277113500ee9fd8149004e508c253807901ae00ec19a917306960fe4027403b940e22040a484af13964e3403c803b05e2014c16a88c482934fec65d83450992009c03c80d701aa0f8c50386c114ea0cc416a83350d720d2c0a4867d0d022dd43ca829b124212440dc90cd14660bb45978b5716b233bc55242ed9076088c30d8731200906e60dc82ed12e5124604d939904da298c5d6849117510d16264807917d2281c6118a45068a00cc4e5926f05362a0a1a2ca0700f213246118be9148a1a0c3608331068a0aec4a78b7512bd13263c482db140e01e48b98a2109911e269fd8be9148a254c26480791286281c01383e30b8e2fa4522895300c600eca48895922de45c4521861b144d132616e84c88e431ca435d42f193964e34013803b25ca5244095855705e1132607292e4836700e44e5811a809f009c06b80d5140e00ec972878904a652444f5804f257e56440d94345a4ae1e220d9c1b30e410bc606b80d506721a0c4a6897326620a64178825481fb45ec32080fd01f2250414a42b98bee0ae20b3c335068a0c5c0b341e59aa60caa013d24500f21fa401340778afa09e43984027a5ca155401d8a0717d22a2c01385691b8a54b40f2938d139601dc44e81e717722a641db83a30a06508c3c941e5804e4b942bf803b24ee2fa45038881150a524403b924b25fe0cc495f91f90f5e0b74039c9491505009e972855500762a2c50388d9004e2a7c50d80730676102c26483b7124e0792556c4fd25bd2aa6531810915cd2a860068510953f2fa49258026953b54f415545dd8bb21772200c32308011b363668a629533492c44041e583ca013a54bc4cf1a3207a20a0c10902811fa64e5803b0fd12a460ec8c0a912307a44484a8f8cc204e2545d245076123be34188ee950f177c2ed875494434d5c34982771089244e4898872943b30dc9254a179442287413b8a16942b49bc14d4793aa5a1e4c1db49a184922852396c6ed02ea2a5a2e1c55b0aaa170a262c3ff0e5a0e9c28884c529c91e4e2538793090913b627684eb15e5257e4d0895e950b4e344e5805311012a0e62d8b4704ee3052262c475098a25ca53cc0551db129d638e86b894bb2974a184a71a0963fdc0b79126944328845704a678ce6048ca0f47e9913a1fa2530c793076d29761d98a7e8f5f0ec43d783b6925324a41db4a518876459a4fbc9f7168d29369db8aec943700ec50d8026948745bc111908e944f2d845b48b65299e289a515c89704cd288e38f85a09443285c1348ab8943b285c1368aac94374a1c95f4a158426159a509c6871159283e39282ca940f266c03c483ba2da088c846408b9076466c04544278b0e109a477c2cf240d0f562ae83d480db15ac036487b892223ba201c30b0805219e39b88668f0b074443d453f8cb614fa14bc4510f0906e60dc82968f1f00d43c7479f8aaa1e7a25fc035097d093e0e59220817702ec127416d83ea05b229ac1c50a691946018865094070c546444947a7b630ea406c1591019036e0e780da8a7f0c3429f44998932251a460c30b11811e36112878c85230574148491f888e247a3c1ca030f062e9a501d14d229e115c821491f889a247a4fec435089e4092264c4c9076127de5cb82691829147e28f826b04ea2e1a081c6410205253692b894c93d305345ef49e3a5f2005493b499dab5a4fb46104889887e22248a54341a1663edc8b7914f0682423a1d0c733074117ee5d185fb2141151e4ce8547222d277e129957e85ff092c17f47b7890e1eda0d6c5bf03591fae2fe85ff0fd50a4614882fc938741c41108f8e938303f405749b18ea2088467b495592aa2d2c5838b3a9337266c94b49a38bbe37524ced0e91fbe445c87c8573006a17ac9a78d4e933732eca7345af8b5e07ca189caa316a20c4c59d4999a1ba089c7c3497592ea2bc24c6c293084a0a524c3d2491555217e42f8c7492f316fc4bc4291849a0a4417d498580e219b444281bb090925ee45986b30e0525e610186290bfa0034198497595a22bcc4d38ac2910f4a3c44392a90915))) (q (q (ReplayFast.packedGroup 6 0x10e63c4927303090e1e21c8386830b2ad4187818495bb2b7c0888adc95eb1be41db4a5d94ba0ed2571caa315e2169c577491f923e3162570c51100261bf256ecec515a733146154acfa012421c221907c86bf0d7c5a34acba1d60d3c8144ac78d62171a2f1c3a70bc52b162a98a4a957f1b849c793d495731ca42424ab5aa922b62266cfbb0442424a218c5711a490bb63a282ec81ff31dc5778cd118e1024607f8091099a10c2434d3d510d107de0e281f68a631cdc29844618e0611843484ab3806a3d0a4fec9fd044e088c7b8412d948a04b254fc20909790d8e2b7836291cf4b644738262922710fc87346478e52191c4894a998a2a146428d8c8a951749241954041801a22bc0204a85a1ba188486b48b7a1ba43547eb8b9320d521f645b887c94c33e6c110907694af3e5c11391308b43031c2d0880292d3046ca048a568993121c264475f8d6250520afc4870ebd04660af81188bd717842f54721866a25a218dc31b233d134604884d08b5f4fdc2d741fb8e4207ea02ec57700b90bbe38f82ee8bd300c42f4417394b605d40b98fbe826304c47a94a5ba036436c0b88fd694af03c424246e38dc6442a075c03f01d5084610882c882af0524149409582ae025202bd18b18a2015a222d05522d611148b249ef841627ba528c68711c9227e105889e847708ec0134a43803246642ae9252947b1a04a7d46478c8e11f251cc1630de128ce12389f6944f08d4013435f98b6169c62e418986be0622510c23108d5255696b89549437295c05e80bf0705281e449931113ed27f67dc8221212125564aa8acd0aa641ca4fcc0cb1fdd248e5a88c05169522ae49188aa93ef195413049ef84be227a4a4c949206a44b415090c08fcb1f9418491da93d7088c1138f76939725544f649c18cb62d424d8d21904cd268e6108c7904e22e821a3c1dd0a160d1a4cfd37d1b81257603d8bba923b24744ae89d904ee26fa4cbc62113b1264e0058650931309ec5e9496d857650fa4afc71f25cd257613c82751839255696b8acd112628f413049499292405c15190ca92930a7414f904c85f300844ce82f900a525061cc923c924f522c8ee80f10595247e90f8c1491cb223c08d812b01ea0b2a45ec0850ca1085663c8c7507ca314a02bc9ed042a267c02b83e09137263c5a683eb169506161818ad083071ca424040af830a060c057488f802e50823d3c12b0595051e19f9274828b051c0a2888f08a61e9a447c14514a2453a444ca63168e019c4e842f9a8ee20f417c414798da051c8a8843522d10be617c82f70c8e50a226ac15b09a9211638e872510e51fde41e947724091fae14a953d08391f9658b830b15a51ca638e87250e5221ca3d3c43d228d17ae04982f304a1123e24785ea8de3200c26d46e3a1ca110488143138626255220acf8701963f5a1aac1b506aa1052366cdc70dc220f2348c88d0e0517ee06780d11e9110560da888e87db1a049ff405987da52b402c43ed80b20ff402c84150b7e0fb220ac05907fa18ac2c7854d0af627e21f6c62b0bfa46ec494801724ed04be239841480b3016411e812f07da27bc25343ed80b208f41f687910c521fac3484563894e1dfc2424547a4de25221adc2f30dc504c68188411207101661f685bf13361e9c1f685bf06b6266c02c86030a3d01661f685bf025e0d6c02c83010fee16e42d981310c2218ac1df83e31006151c472435b87da482c0ed80590fee16e42d985bf0262184409786ab06b618941df81391006158c2a3c91f244e49dc12985fb00321bc4206894886b70fb490581db0b7216fc09886110c563b4c2b186cd123e489c1298573051a17ec3f289630a8d01661f685bf025e1aac4228625033e031c44484bd236e1e7c02c81b711520d6c2534889a4ee268c12a4845869216fc4cd854d0a3d1fde2df86b1025d1e9e19d83350a3d17ee7a382211f910fb61f681310bf51bc636686f10a8f3de4110906287db0fb409884af0c22151a1f6c131095e0fb22a3cf8f222e3f7c86c80cb0a8e1cb41d391128bf712bc3088f8f222e270c7ef80cb04a617ea3c9c2a1216d1d5e01a8eb48de300d429dc5d31d69123e8fb836688c31c742d041f7838e25b2098c487025e08f42df80e2825f04bc9ed8a2f133604c495b87570a3d04c6098812f2572266c4cb86f10a3d04c6097862f07fa04bc9ed86bf03ee254c95c813083ef04bca56812f27b61afc3088791108a226a097c12f08c216e4698412f88c2123c09783fd03ed123e0fb83fd091d147e28f895e891f07dc95b84610b72266c2a68c330a4e18ac1f686bd112a18fc4fb807b13fa1b344af446183ee0ff48de853b0a4e13f423080e513261fda230c1f72a4a2ada214c33f08510fb64e18f8f20e2011c2474355849a159a0fbc941040607dc097862506aa0fb2097c5b904061534293862b24d204bc4ae86bc87db231c35e81e9117a249c10b43558c4a07d43a886a508c20aac0cf888911521e4c96c81b70d2e0d520fbc94107da3e3c9229071008e0884101848f0c4a07dc35e88bd0f3e2624378ca731782158a0fbc5b903ed123e87491170de244121f6c887128216e4101922724ee491400a86cd091e0fb431289b10d7a1e9c45e879f13ed0fb6293862b23761af444a8d070c7e0fb4003448f8b72080c247862513621af43408006936326c42dc876e891f) (ReplayFast.packedGroup 6 0x1e6c8518a37001e0ca4287818f122e4d4c04985e1111a1c1c0c684b080570ca412a87070fd2003c0c686e502d212fc2f7885510a21f644248dc1005623a47a38027043e08ac7e485890c3616ac34784ae805712fc287800f146e22343838329031a4d4c4b39377122e063c447802b280212bc33081390ab612d4051841b087643da015c6e51bae50240158eae897f17442e58707001e28dc4468329031a12fc2879353122e063c25a888f087612c4283940121ed12fe2e885cb0836143c25ac00f146e22343838329031a4d4c48b818f21f6024c258c0a3121a375a20dc7070fd2003c51b888d0652063426e9353122e063c447841b01460ed220dc6e502d212c46eb84f910d25022051d401259a12bc2428bea801f28dc446870706521b940b489191c8e445c72190e9222a15cc3428fdf006a23a428790f92226063ca218dd7221a148c6ec84bf0d461f443ed87d70faa428488288070eda20b48fa8a7f0146000c27c84fb0bde150c1e4800f153612d43a085490bea43d4418841b08ca20fa351c5730c322732342c7070d0a0394194850f26a6245c351848092331c1c194818d0a1e4d4c48b818f0d7e254c240890d807e5022474c0851c964d3c99e488d911a21ca452c8971e752236a0b8a368d2316dc2de86908e0f1c1c51b4871a48e126ca8a47078aee21c419487070b6e223489b47078e0e291a439c329099d21c61948a372592133a393c6f905562292383c3290a1e28dc26787272591136e11b84da8da3266c36846d381c656d2368d29d00f201622f6c8b3145d1436562857f0bd90636194850d031a063a268c70110e21b4c3688878831b21cc97a947b0a721434194818d0e0e0fd426848cf936e0da2439c3290a1a2102438c6490e0121a6416802b1a552106384941707691e6ea0d934f1ad91c6e2ab85530e351e5688c93d516cd1cae0fa8751151d1abe35b929c8bc7048c3c245a185a606b22cbc99b0efa25bc1e08a4d13f600422c1c02701b90fee0139208810f32ec1fd808728fd158e2ee88ce809b1634026452b89462f9a291d18121d6443c21a91128a0314049e342bd818e0af420e44db845a08e402c405d8d620172267c50f031d13361be848288c3148c5cc439d94622e344b2424195de25f413d8ad883673e64266414594c2089c1118f64826304c49b280dd099e051426d8f050262118476482d111d246ac11493c303660e741208a4e873b06cc0a284cf09b60764782818d09ba04c401f84611d92029c1ff83e3134a1e6c9e1899b0d5e129c4b4836f1346568c1888c13183a29542fb94cc8367133c0ec814509b63c140c684dd026211841688ec911d246ac11483ff07c626949e1899b0a5609041ce81b28a5704c426781d9028a136c7828461007e50248d581e707fe0f8c4d2879b2786266c24386af0ac61b0c4d195a32ad2247c32d846914a9136e2878708828b118409884cf030e4b7c0ec89a506024f0c4cd80dd1d9228dc18e83e3016602d401f8043005250240a28bdd090e06ca0a2c4a7028a0d02267c07b026103160628c4888c304c42308d7700f5118609880dd1e0a0f8c1ff822905b201ec0ec89a5007e4dc403d80e3133607bc51b8a5116d6293c0d94131846e04c221cd2eb06b7165c420427d8c3609f2177c4750f2906fe0df835b018d090617d871d14ea52aa026c259009a0902094cbcf14ca04a451f41319e0a04c478083231e0a04c478081d9134a0374548832907fe3c1447984dd1e020c0406e83e3073a0bba211cad319590e764cd95a3160e21c20d9c1b3123d0bbe48f899b0367568cab489a311822fb2098c1b3245e06cc09882ef05a2037402181ef04aa0ffc53a870301ba3c141ce83b50bc224321cec3e309ba14441d384db22320ecc4ce895d18b22c1c60a42ef836604c406e83ff0452037402182d903de0bbc1f180e30f12257448f42ef84aa46ac9d28b750e061a4436986d10dae571c9e441b3826206cc16893c301ba07bc1ff825314ea0c0406e804307c646ac78282ef13be44644d7829b0683001c48f42ef866229d438085e3121906ce06e83ff03650b7e3a684cf0e0106ce09880430452030c12980e3068206cc4a189588367038c1148253106e07bc09880dd00860f8c8d58f0513360b640d982df05960ed4211842d020220f452282ef073a25c443944238602014c48f41b385b2037402182290262094c06180e3068220dc0f783a7036625643a68ae085bf1c7415e908913bd04c6ade86af05a20374021822905be0ffc1fc84a702620ed48d58f0503da09540498a7f084611c42954423a85a12142118028826303741d384dd07fe129c9e1868f090e010c1f18f05043e07bc23084710872144455f84db0de2267438f858316ea04c221cc68f01ba0f8c78293a50e061a445ba86d10dae160c14a843902632b74098446189ba03741f191ab090a446423085110b4210841d98897133a24ba230d3a508c10b7eade86af05a208a406e83ff094e0c049e1848700860f8c8d58f05133607bc129883715fa0b7c238886900a63b143958a11171226f4803825920211cae90f874317b62a043958b0285bf094c242911905be0cac4ef8a230f810b7e40f82df12312bf606e83ff090e2bf256ec99b15b92bf626e830101ba0f8c497c99b2b4655a44974add9422467456e4adf8a1e063255ac5730ca1)) (q (ReplayFast.packedGroup 6 0xe74349956b15b202345e4867301ce048c068941e83af06040da8c1b0a3e310c3a58bc9073a048c92a8c14836b147c1d78c428303147c62184810a3e310c0eb81811702493c13781b513ba22e43e5883907b627420dac26f188618ac04483e3036a25f2137cc4304de122c5d0862b01120f8c55781b5861e46cc1ce4181830211e41ce41818a3e310c0c089dd12f20224458848712fa0f8c9d941819886147c18888b107c62c1c27589d0811b1b949278c430a3e2e0419c89bf183623c40ea808d0602293c0ac81b511b60f8c0c084610d1a18a42dd85b510e902364df8c1b249e023460a43398672493c621851f170219e4245865706221dc4a49846113aa1a3406386d908fd122e1378311011a2e5a23fc8db073a0f8c8d944798a3e310c9a281d304de310c28f847917424c2c3e588390e7218045ca847f09030ebc33c447faa82125c5cb44798b7e06b49a28979145e18bc10185fd0d6a0f8c49e89470e020c045cd84dd160d022638380890c510f060e8849702850bb64ee826b174108764c1823c842b04c416a417382e6296c7f0816f205107ee39488af095904f63d49467027903fe05b8a2a818b010c06240df816e2262062c027046a45cc0138cbb01be03141f1952d00c601bc07f9423090a0e142ad8487043e15a40fd92610166102a0fdc99b0efa2b344b78a4d0b2e122c00887430e721d143bf81fb116e1bec66940ff890211fc2cd838481bf009c038821f018a32ec11a80df27861a0407f86bf13361df4243847111460874007821529a2568a10ec96f149a4644085901d1f7e407c30f902a81ff009c9e1899b07c654b4062896f1976018c05b92ff0c66293453e88a3090e0bb408592da81bf0f8c013823501be01bca9680c51976018c07f80b725fe48d4319821d09061c943d792e6843b121c2cb40ff843e0f8ca9684af01c608747ef90e920e2445401a86dc81bf009c1f1952d018a1a34ae240c5944e266c06280df149903164cd896f01fe1df406281251976018c17687c90eea11e2176c16913361df41f18cc109161f3c63840df87c607644cd80df25fe25bc03180c501fe04943be8007039e4bdc3ba87c926160bb498c83011346143c46e40ff804e4f0c4a9899b078225bc03180c50eb603fc19388a312b21d248df93a681ff266c01393c3078203144b7875b12a6077c0318a4d038a222c3108b3701fd185e2ae85531a7d16b653494c312c9167e2cf873d0e7e306a2cfcc730e8a307a247d1f3047910464ec8b9d04d62d32112c4bd0b3e492a051c5290889014602890610146417c021848e8147028c65d8f5f044a087c110883b2015089665d8f5f0086411c83085731f8e032c2d64121808e00c42b98dc1044a16243e88b851e5e048420891950c2e0734a9a8e0c8d0b15ec342485187923bc2425c56f0b5901460288f5e8fa703744cb45ad93263cba051c0430c2241847e380511ebe00b406590470b02404c129903d1f8e41842b980511ebe032c30880a30fb61f543b691f500060c542a145818ae6258a247c507208d01460289047091e08d4817448f8b024b92028c0511976417c830861b0b5a41342b78367091e1f542e985d123ea404c824854304a640f437683a720b916b68308cbb20be18842b78fc700a23ab424787d30a8a21242d6821f004d211611580269083128c53e44db8086136a052c0a500f6063469b42ef8c7e0bba40bc88515711fa638f8d531a311e3e97c8058843b506410e476b8a0e43723b0d0dd21aa437c2838f868e4f0b6416e822911c91a8e123825f0e4a07b4456442d866e06940d8815901d504b6096842c8c5b286c92544bb82620b721c4c149071212ec3164307892e4ab418345f5a6c221b223ec84508f9017e02f8f7b0bea08d484e45f580be009c7bd405f80be010c853405f8bea42bc10f805f20ca011c06195888beb017c83280470186491485390af097f0884ac4405f80be429c01885f5045a12fc85645f5933617d441d90ac8beb017c8538031097f12fc857405f80be42ac2c0899b0bea42b4342c22d08d517d67e78659215d017e031859f00be518c1c245ef8aee516a2f4c5c7253a01622f2c039232108ce119802688db205c0d1943308d916ae30d8b8489f313e485f4523845a278a27cca271f0a434c27c936521a2148c86492450bca087c8348589008e3a9c4258761288a3f52291d0d309f24d948688a271f0a141e01884be89f3289c7c290d309f2430c7ea850721a208dc12992452132432404180cb1569141e869856b1faa289c7c29019005e032c25f861b219216942f2906889f708dc93b44f9a032289c7c290d31faa05bc02190c90ae621743ed876d0196000a267c573091d12fe30d856b0bd2151424744b5846a04c2258c9eb10b5106e9028f3713190e362bb86b10e4e4b1a051c36710ba2aca028c037006a3f1a015c0c706ba4cd2007c707111a003c8778e4d22360ca40b48fe50f1e442401580c303b2000c3b687db1b823e4c013815501aa0622015c88d001e43bc7f280350e0e1fa41c6800f02d23f94194800301963e4c28788651b32063a007c02b111a3f6438390ed001e28dc194818d0dca05a430d854310aa1dac00180c3175e032c7c493fb23aa106c8f984050a1e01442678841073647249a980a2883706b4257402b8e0e1fa4372816900563f8c01a88e921fa) (q (ReplayFast.packedGroup 6 0xb1635995ca855b09bc25a823c852f0444502426f86760cd40444199833236ca12dc3150005093e9fc8019146908165318067276108061db83b507ee29fa0fbcc15168e09d44e840a3814614a422b843f22cd07863c18297099211548b541d7846e4d7a0eac61d099d06f61f29246836b266c14995750fd603e465441ad850a0a920d5c595112506668cb820082ff15cc900417b8ade514a01dc33d0075059e27583c082c31a24266415f82c20bfa0a5c1cb03ed050e18082f8825f29e4262412b8646059a08dc7250379042e09788f881e300741cf40e782be1ae2058c5770edd025e2828400811b003438040898112266c01d8c1d14aa0234030809718324c6c9ce82e107fe30841eb8cbb0e6a1b2456c8a110f1207140a784e90cea0f0a04bc061011a02244cd803b183a220498d848d05c20ffc3c48cbb046a2a12030c089007629544cd8c1d1102568c3a080f11842039c56c8061012e2fb2030c089133602c4046803b110203c461080e7183a2844a3b824d04960ecc36a80e70a064f544b3879503de07b4a458101267e07a4095866d113a018434984af20ad02c601d8089133622040788c2101ce2b6452a95a303a230743a0808d170e0ccc10f8c1909c6053c60a810b092e4a5441a883110661dd43ce87f5242205ec0f781ed030a178c5e48255047e092c126812b0d0e571406e83e307f2304c05889f104b6301c10240f18112266cad1808d007622040a18bed029607640aa8a9124ca07bc0f684dd020a0cdc52a899b182a046c9b884972a3603c440682fb0efa12d438e82c70d15052e01d814317da1b940448a551336568c0e8808d183a2b643c48a11001230641d981ab050637e460a88350cb61eac156400989de1d040a786c9001218741e14143811200ec52a899b2b46074460e874102860f8c30e877d0fbe2b6450884ef081d050e01d814314a90236044803b14aa266c0468329063a30845f6951b20b2568c3be8143982a04f624b88c0811b00ec56c808d18420c7c5f68089007629544cd8c1d2636568c3a08097860e3052046c03b15b202342788c14811b02244cd803b183a1cd452a8ad9038a0c04508808d155a30542c58c18811b00ec044899b06022b6404b8a11090e307439a8a55038a030cad18143106a20cc3ba921117be05fc0cc814b011a04f431385e70ca2117460a4097807602244cd8c1d0e6a295456c81c50602030c48495a3011a284404b8199029606ac2af85590bce305424b845d0ca217e20d5cc1d0c3a218c60a40978e6a2f7c29787810c3a21fc1b8408d8cb6305201dc0891336025c4d1808d007656640e793210f9620e40d595a307b656720d5c0891336023404b89a326421f243ba803b2b3256743a4806305c1025e044899b00765664046888101ce567c04b830f0932567204bc08913362204073959f011a00ecad084dd012e06b43e588390022018c06e83e30ffa06aa0d6c08913362204073959f00765684aa14097807602244cd808d090e56fcad181530936565a01dc089133600ec04b81aba63655ea0c0c6d52a5d05660e7830f09a648ea04bc03b0112266c44080e7012e567a073c1d902aa0ca456f40978112266c046849f2b3900ee01d80970112266cad189a3011a039c0ac84eb2b3905560aa8f0482b3546c4cd919d160e125c45140e78076025c044899b2b46268c04680e704e22abcab28b9681cf02244cd803b012e568c4d1808d15de266cab28c5a812f02244cd8311134500ee044803b19760b8201dc0891336220401d8097015312d411a81aa812f022435a8908811b28c41388a6a807702244cd888103de00ec2ad855d0cd61c6201dc089133622040f789a3011a08f401d8683058a529435d403b8112266c44081ed03de0fb404b825300760ffc660403b87da04a403780630622078439c899b14d631945e981cf26324fac2438bf50be22f2c01d88a70f8203541c440978252018c18887391336437c86e861b14d631945e981cf26324fac2438bf51796229c1aa408d8112266c440822b05c102260c08089090e039c9278c430a3e2e045c389bf043e2adc60d859f011a30843158629237a0f8c2d188b518262dcc41a883110d61fd44f886a10cde19c433980c7040a1d42046cc430a3e039c5c0924f0112121c4df8ab7183607545c3859f0152056456c808d1792025c60a41598cae244448784ef049e0c542898627106a1c4438986c70d8a21ac34c85a31bd215ac317884f07c60fdc3c58c130b0e51b2073c089090e06b46108c430a3e16fc4df9345145e17cc3008c1301ce06d460d8737128a0e2c9788c430a3e4d143008c13170e22c41f18487137e06d460d81d5035a308429888310fea27c41b7883310c2039c2fe85bf145e305460c86c91836121c460886717da0c040ac92d1094e0bec12581ef03da20f440b40e79886147c07381ad1886147c4df8ad911620f8c2438c21073a1594065855e835b310c28f85bf035a4d14458897905a21ad49d283e3073a2f244a383290246306c56c89771829022628f8c430112075c4bc8c208113147c621808901cf0ebc60d4089a49e1cf44df81d50a4a09bc621851f17020e7434980e7248e308441a883301121dd443592110c522b6450881410d3e242c0658301237109be621851f17020f8c31540e783021b940eb88f1249e26fc0da8c1b03aa) (ReplayFast.packedGroup 6 0xa2c05b81ef1132190431e81ed23563c1408189df13de09520d1c67d0d75023613e8b9709620cf425a84bb011a2bdc1a082ad0516068a1a0caf7016e09845ba860b0e3e1c943cf85bd10f21084129893d23f63c1428883a706821bc2210c99b097d023605b939d097602dc1308b750e3e1e7c305808d0e4a12f40d1842110f112fe16882c50429108611b80431e0a0ed453f84d7068318fc2109506834712f44cd82ad03462aac8d5863f114626bc1a044bb816e4e745ba84bb097a088c33680b7094e10940f78898897732ec39282350d7d12d65cb80b704c20764482815504a60622183c25304c109f6258833d172e266c0618af704fa07d410482d9045a08ac25a80e3095e487c1839114896b12d4540427d89622e5c57b827d16ea1c94111833d09760b6213ecb97016e09845ba821f1336030c02181ef04a6437c86a8fd71bb21f6c3d1827d01c612bca859130897707bc0f680a91fd61e9a25acbdb23de32ba258c4b1172d00e61ce803901b112c660a8853182a289c8b9449f8cce12664ac8050891b266c65d81310b8d122e18489e8888b087c2e3809e80972a945ab8b3d00962d72051c4450146258402842e7829a0b9a222c0a3088a014421e904e89032f3462e8c15188e315c62d8bf10ce61cfc3a3426f8212001210ac26f042906d613781b485df09bc177447f84de526223ec26f097511e6137850c805709bc015438d84de0e3223bc26f08f904c6137813080bb09bc02e42bd84de0af21c3c26f070d03ae13780ea837f09bc0df415784de055a230c26f0fd506261378188828f09bc0a340af84de02ba085c26f021510a61378428816309bc058414984de052222ec26f150d10ce13785dc883b09bc54e441184de2242206c26f12d510261378984880309bc4b943e584de11da1edc26f0df90d46137835087af09bc47a411b84de046a1e1c26f0ea900061378000878309bc219435d84de0d721dfc26f08390e7e137840c873b09bc204438b84de0efa1abc26f06ad0cfe137833e855709bc15541f984de07e20f3c26f03cd070613781c0837709bc0dd413f84de04fa09cc26f027103b613780ec81d309bc07440c784de031a1c4d277248a00543c743718f120d642888007225d0cde22a833686df008c9b7866902320e8a19dc30900090cd6137856285fb225c97341278e3a049a174c4050a7a142c03d42b5802e008c1074223802e088a157c31d05ed0a7611481ef03da0be2145c6610cbe037a144c23f0e2220dc0fa82b482830504065830923850a0605b82fc84974e2c10486a316e9088e0118a32841f227c30a404b89de012a103c253133106ce13781c102da08f20d1c23d0d6a0ab20a2c21f082209e4608409f843e009c140824b006a068c144809f044605140d9861b0a76094c7b04145813e088c140856f0512068c1258035043e05140d9861b1bb251d43ed87d70faa3da43b6885923ea083c2a184b10dda4b244fe8f4f13920e9c7b5409f8512068c125828105163dd40a28f73043e37643e887db232a1db404f84b125924fe47ad929300322824001800b04d609e43ab829d0a8a3e0c10382b122f5027e6ec87d523ea1f6c3b687d1232a00d410f82a323fa202c14f8f5b04f209b42a28f83244e027c2ab800b230a0ac4103428b85123dcc0d1824b050206cc6ec87d1234207fc1298f7e8513068c140824b006a089c06582210516089c11080cb051240240a2816f21261e646ec428ba12637643ed876d2872094c8334289806a087c9649093096237643ed87d50eda47d4a1c80031a9e419c8418253028a47f40ba861d13fa0e9c84241a38502087c144822704421e440d19009007e4b2425884412812421a0d1c361020a11642278acf0962068c845428985020a243c8828b1eb61164227844309623ecc0d18fae8517087c01f92c909621104a048fae85130a0410f82230f220a247a7803f259212c422094091ed90a2622c844f088612c47b781a31ed90a0610f8281044e0884922907c8503087c1408223248a3d9a140c21f248a3e8a125cfcd1e9a3f341118f44841f1bac40585430a92169c32e41a38c7e154209bc2290e3607ca034d0e526ca2efc034409d8516083c1254069a592087c01f9365174a0ef48a08f9f20f216248a1856b1d4e1e3442682570f4600ec4fc8280800b00140219030800b00147a98069066a4a1a034cfff00d240e42c4903b0c36088c2d88fc080d3001465d8f52800b40ec0028507207100162bd8031207615cc6c58d8d10ba1f443ed87d50f4a1d8c3b691f51f82032c25c80050006353ca1c83390016020403f9033201e3ffc03485e1045a16540e28567203618c427d801509ca0274158901505121abc81b81370eb24b043bc81a30f561efc15782e90b9e220a19cc047097d0cde2298050866b010c818903b066e40e419a85071ea50cd61378335004e12d480d433799763d4c2bd903b008640c42b9899b01863f04328800b2b12088480d8a211ffd0cd619b8335207223fc11b901a866f0cdc81c8335866a3d4c5d2901a866f1acc80d4335a076010c2839030866732ec06e430787c61f4a17ec24504ca1c7c0ae42f9848a281a126c4e90d921f1c4309262849709341258a1285ef091417b81b10be9057612280bb05fa05740f682f900510bfe4ce830105c2095217cc20b13ed0b86122824d1389))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c6ab83a71ad2146c6a88b3100aa0f2421d89f51336320a08bcd65006200dc397809100ba35bc6ba864f1b8204843e88d33234e46a421083911aa22d7c6ab40918dca35d439780310a2e146428a8091022e18c431f8d5f082e2024a5e882b1aae13cc1d38d68822f00c42a88d40812335d4048872f0062145c28c86310c7e19046af8d3b087603bc6b4841f074e202414f8d56812300c4048875f1add024639785170a2a02446af843b1ad214cc2818c6881231b946ba8573006e34b401885170a2a5004a0685031aa235a45a087e3234e20b43e884f710ba05a42f28ce6806f1cbc01880911ad208cc08b8d6f00ba1b946ba80370086352a01bc5170a2a115401b85731375045e0488d69050235441b18d4b08aa045a1b1c72f0062146ca028ce7074a4eb46ba8d570fc20a7e3f68390850308cc0488d69006205ec21f84551abe352c31f8471254e4ca2119cd65012235a4225817b828e1cba048c72f01220eac6a5409181221cbc0188443006e113c6af8d650c7e14cc0bd8d6f0aee017435886f9094a070423983c082f71cbc2b783a71aea0a046ab4117896a39da048c0911a9600dc39783a71aae0a7c6ba409187561cba018c043022e08cc1ba803107a20fbc22980911aea339c65d8d6f0c36009c10f823309420d8c1b98829166221240bd4363812208cc6738cbb06c635ba1f7c0911ad100c608b80911a960244119803108a635a2018c03107dd0dd6082811704660f441ba803707df08cc2ba80911aea35a4467837287a302446a543959336023412b8422853f52fc1c84117822e024411983a71aea352c6ab85d107221fbc8d487530fa2213c8e78d2d072a201414f4395812235d41198441053f357c07b8d9d1016351208bc72f012308cc0488723022e1dcc37484c506f5045e04882330e460a7c1bd81170dea145c1b08459099a0e0e2608c56853f02441198723022e1bd42b8851b007a0e0c24a86eb1e621bdc5b6829f0ed10e0e07b8d9c822f045c1bdc0430f85045e01a8116812302440a3c51b0a2a31641fa8c46812308cc1bd81470122134c0218e8c8123051c048823307060f441f783ab01ee0e541d38e7a872b146c2e883952352213c6ce880b1cb10fbe1e883ef08a20eac6c943ef87563a221e8c571089a0e9c1f7438387560e0c01a844d022e3bea1c1ce89086e3a120a3c233012215c4021838308ae051c28d83a71e6239ea0a3c38308ae08cc04885710a3600d408b845907a20e9c0a38f311b350f4628d83a71e623b1a0a3c4571bc211d403d8533015e12741e88146893b146c28b85150a0a323a22bc04306f608cc04885711d1a0dd401a81171dfe03dc24e803517160d9c76887d10002469c2108eb08893145c28a8afb087b0e6463443838cb608ca1bdc23308a610f422b838306f6010c74243838892114c0218e8886f7024411984dd06f6010c73a800107690dee374851b0a2e14540218d9301ee27cc27b8827234e46a41bd83951cf50dee07b84bb0092146c28c93ad06f63a4c2c68dcf0d0a189408540918122010c74c4091846615d401a80911e36113425f8edb09620e0c75d44b1846612c4799844d09ca36821c1c51b0792311a048c2330aea12e475d84d91e0e11c40008edb097e114c6f08f28800311c41e483831532024429c800089b308cc2ba8441097e201476d8753074e1f5c26c8f28897312e47998035046615d45c587ff1db63c1c2718f2909b213963e891a7084232ec69044e38a2e145427144b9806a08cc2ba85170a2a12e45c587ff08a63b6c7838f2909c714cc2608c68898712d491644b1889a12c20a3c33f028e4a0c23984c3018d12766cc8d1486c7146428a8695093a20641b144d3889a13d2258c5190a2a12c21b6c7d702e20db2266c72f0dee1f0c2ba8459097d131628b851509b2114c4dc44bf8726478473544bb9b3233fa25ccda1096b153c5a044b18a4236821bac45308b236b2119cf3f04661bbc1ba8edf0792146c2588d2714f232ec79c861b0c52313a258c6ef04660dd476f83a51d3e35e4065833916be37aa1bac5d106ea3a7c6bc8391010a1fcc8d4876d109e12e46f48d2728063ce21bac39106a646a430d87d11e7223b465d8d2686a70e443f8817e84673afc1a98d270466469c3e8837528063a7c4ff8d7886eb0d4c6938233234e211c1ba8deb0b1a3ce4213c56b013e50ba1bac353108a349a119c5190eba2d046f582331e710d4e6bc851b0a3201241ba91a70fa21f843f686ef005a0e5476f922d06a5108628d851916390d4e1d28e9e85030d9c8f0839080bf020c042805e80cf41fc42982d4803702345cb80672572006a033c08d172e019c4bf8aa504f24ae4582406780f6009c531808d172e4e1c1408a73256e019c1a688ef0d2e1222033c109038a0d4c7a8806701a22cd45ae93c516ad0d4e4da89ab13ce27842778c408503298c03d80270d1e0b3c444810919d60a041a0899085030a0404f434182122cd41a98b2e85033d6c9228f550502186c7ae4281a316109c7ab427d87ea4a820d1c4dd279906262d1809e811b0234258899b04ee316a046c08d168d040e0ec8102811b2e5c258808d067a0c040c482810309062605b81d9120a040e0aa8188811b2e5c046810304562412081c08d04562e5c046820b0412139403d8b97011a09f405b84b1067a07bc11488990346) (ReplayFast.packedGroup 6 0x163c65d899b00fa068402f8f8b0bb6260c307906f04ae2414110866500f643cc81088e3122a02320d0c1af07f2060c35b9173197600e438f872513360e9c16f8335120a0bfc0d089051336030c4c1824506563e1c19c906a835f0fe40c186b722e600e4021871f0e4a32ec4cd80c321de44747f28575035e01f4042808321fe42941d382df066a0914482832b133a437a0d7cf931fca194487741a18d0a20da0c1c99b197600e448d8131130100e601c80430bb20ed40fe85db01db1bfc12a40399976266cae5857707fe163c39285670c7e03b401c8183074e3b2478286f1154100e603d81d9007103b64cd80b9016e03b20c1c99b2b9632ec2c7857707fe010c16288250ace18fc320800d22e61c7c78291ab11e6135c0c183710656057c759419d8af234c20cbd33b037e24aa000c0011549064638e8681070d04e62d985b903d2200c341813909b6177c0df88a9067e47344ab93891361063e4a988bf289e1eda06dc4db1336036c247418d8f3e284a0bdc08f1fbe445c889872d21b105c6129834882c3158432341478472501411d85770d621b42020c57f028e190402086d70532090c01180ff26760952020c6410cd2051c0b0922f08ba01040444161828e09520add22f011104b60809205025a10e421741478dfe1bec0b080430cc219040ad81e90c0a0c7c0a383b482c3190408941478dfe190414c8c3f028d056e18f8ddc828f008c1d18a970aaa0dba000c00106810486000846c822f00049b140c98002032207dc001108503de000883e81df1bec0634091801e28dc1938873012200fc2bf936f03221c9a048ca37001e21cc330942b10e628dc007888f0cbe1984194809106420954452845d0786094437c8c9c81b7015411e406b8bda07a202ec4c90f06078419b9054807b00f463a8aed09e2316201ec4ed1296317a01bc5770556159a018c56b0f190006035803d074e00040a3803c8003017406d80ef08aa110c7888eff00023ac401880371e4900c602e80ef08aa036c78884431dfe3a8c01840ef81b603bc02e8dad1b5210ec6d180011b2e00dc07b8db0800301ac000803c806f01742b78037006a12d41b340f7806203bc02e8dad0876368c31f80db0ebe36a206dc0ef00ba113c2238dac80d703dc03584fd1636036c035803d0a36145c1fa850b15f1036e035803d00621c5428d8517033a065c38780db0dfe0fd45018c9481b700f4035853301de017401b80db1b360e4c8d487d113fe36d206dc05d006e05bc2278e6680d7145c28a8c6901b601ac28a8c5901f6140c38a819d032e1c3c28a8a0318e903ee07d851b007a0fdc56a40fb81f600f428d851507f2313207dc05d06c200f420283990769036e40080db00ba0d8428b8515087a0ed206dc5150a36145c647815b01de03ec01e83a70316076c6128a77031e0c0402e81a10e1e320408b8dad088e036a08bc5150a3632040878a7681f7145c28a851b191e01741b0811681df03ec077805d06c201ec08bc505076903ee40d803d07ea0ffc1fe80fb0a6614dc17440fb81de03de02e8361076903be01e844907ea01ec01880ef0892146c28c818d278e199c2518c4881df0e9c01e409194f619048be857f259200fc555842d1fd60b4404e9266807b0174391857301ee03bc01e8037006a00c49168b8b0fa21bdc40381170ed2024407d411781de532401e40fb872e1bd207bc05d06c20eda077c03700ba00d428b85150e4603bc3b9845506da0daa077c05d0e4615cc07786f5006e145c07b869d089e12fc1c186f681ef1c8c07b878701f61b3c01880ef0dea017431f836108e2511c1d840fb806e017401a84c281ef00c407786f5006e017439185730c7e00d42bb80f7089e1a743588dcd0dca1be437f81c1092a159c0b7879b11d21d3c2f086f681ef00c42bb80ef0dea00dc02e87230ae618fc28d8517097e1bdc3d0944701f6485c1cd86050e52159c1c68593090503be01b805d088610643a987d71bb21c8a02ec37b0a36146428a805d18c60fd4624405d80ba010c6c9803701ee045c0778e8c822f0dec28d8517022e0fd427e8c4a822f03dc28a804300ba041c6c940f79002010c1bd851b0a2a03dc08b8c4d07920ed208bc37b00ba045a07bc37b00ba146c28b812103ba062c0ad80f68243017468e80310a36145c28a8c69189a0f4c0ad818b035215fc0d786050ab605841f08ab9095e132c1ae411783ba062c0ad851b0a2e03de1fa8c4a81df05c4035c51b0a2e14545728aed127e2baa02ec03100ba505c3e1405d806e017401885170a32145403580ef07920f3c01f857f022e31a4631837f06fa28e407b847b015e047208bc03f0a6e0e72077c51b0a2e145462584fd189901ae01b803100ba505c96480371d32146c28a83b5079231341d783ff189e273c30d80cb1d261d9c67f405d80620174a0b8e7480bb03bc018805d00d6319c67f406b806200b402484210fce1d8c065948f00d503be02e80ef1d323a4c5a091a7108e161c74980310c26109a077c05d1d262d048d388470b0e33fc7538e9880bb505c0184037806200dc696805d282e352a02ec17b00ba00dc6968031088e10d46b48d5f2802141403d40918c7203bc1b2405d9aca35d42b980310e5e024402e8d6f022e339c013821f0c36048455e8b4082431cbc6b2811719ce35d401880371a5a024402e8d6f0c36)) (q (ReplayFast.packedGroup 6 0x96a005c00b1f1e32ec8e5407d8faa47d43ed876d0fa24684410402d806a48b426787d50ba647d4850854304a61bb486c400ba22e3f7c031808f001643d402190e900fa428412990d901ce44542c9802d01ca01fc6a7800321f205d4945911307aa0e9c1dc91050c3a198a03fc02d120501f601680e7222a1604a1c86110eca468434281ff20e1002e031808f1fbe0484850825321b204d40bd800b075644141dd920280170124031808f1fbe00b472190e901f615ccac484ff10ba133c03e8081010a01fc10f87d10fb615142e590f90016469c3b6837706f20e9c00183b9024a24a40a5816f022d04d60248063011e039c88a80e50c2206748749589043e11ac4e1412180c6023c7ef80e7222a174c04180fb248a087c116804d20e103ee7ef8ab521d1039e073804321d1002e874800b0ae6445a005cf8f01ca266c061865100163cbc88b89c308d6141c88a40e78a0e445a066c93b05290306565834f122502be25188de8147156c2aa805a80db070402d406b83b21e5a02dc5c509b6170202bc6b7006f180c95c8057027e16cc26d803711ce177c454833f0d5a067c20685b910061acc02d8abb1aee14441ac807b0146298c0068b3516ba2a94ab88b2e80b74ae402b84db05aa00de02b82cf257216cc2dc8603027e200c356819f0d66103415f84db00d6091c09c8197006e0974214805b00f636fc057820080b7136c4cd804300b501ae95c84db00ae0b3c2d985b91336180c09f88030d66486c4e58037248a4a14214805b853607da02bd2b90b72180c02b868300d607a435e863d0cd5015e95c85b90b66136c30188e70162231c12488c8806f291402d4033806601b481180370756407201bd02d1f7e15cc019806d20460e9c8108085006e1b9c7a84037806601b481183a72042174402b80350c36133a019c043203a40b4019821f006e40ac28380271ea100de80e902d0066087c7df90290af600dc42a87d91bb20cdc22390270d62171c0a385e8806f15ec8168033043e0ed4814806d20464b942bd821f018217a434285950c22189401b842b00a100ce80e902d0ae63efc0198f510196264cac4403380ae40b47df85a30a0e3d44019802680db01b4021901c80db40b430e8fbf01ce3d44066806d205600d407d901f205a0fc419c83b923e23ff207dd02d01ce3d4402480cd006a0d841f18573245a075427f83b707e61f443ea854509ba469c8fa94112982150a073c06d205600d41b083e31b0a40b42b980cf0b02403475684cf07e60fc49c187d10fb61f542a2854b0b9a173c1dc800b00fe469c3b691f51e6a1ebc0018543203e40940e5873706f2119407d846708be0482036ca010faa47d409a902d00da406c8fe8051205a0d8430980e6826b3d440668227109501b650087d523ea01b4129900c81cf407430c85a31ffa16247df809f0b61015e65d902a8067087c021901d006a40b4815822b0b563ff200dc66714a601ec028400d8066087c0068489069a30f418b824e801b003410f8033013e015c0b0801b064a05b418b894080370034019809f043e462c0b08609069606a41ef8349245e05b42a980571aee04d41d283a7073216bc0f9922720fe065400c8257247a1c24382861700ee039c00d4161843e00cc04f800d00ae35dc013821b042e005400f91f904ae183496b8a1d02c20e941d38399077a0e7c029801a82c30d241808206826b00cc544800c806700348de80330d0a12f2019c033028903067a882211ff900de3528433006d00ce006821f004e02e40ef8faa801b087c01982030182027c31492b9042e17f4244834d0afe0034a5240c18066087c01380c107120304019812ba41606a40b892d8818300cc2dc821f059e07ac01980c10c0606ba060c6b30d5a1adc16780330b72266c101821f0306491427d8015002e0064060926b0342189409f819f10064cec12a812b026a0584a4641a19aee18ac76985fd043e009c2a0899b068a228423b88ab0526001c1f38ae7062e29c20c1c5b9043e489a033c10f0222282a019c21f034200cc04f802700ce060c19282cf20fe4e1c12b8d77043e006c0df8279135225f44ee853f136506fe5778bf517a614fc63c419391a231e20c1c02700ce0b3c83f9387248a35dc91b825503064f9c123825f077e131c1e1807b1291019e16780668067068410f9245004e064c01986b309f64d943428981002a006493581af028a46ac53e8a15011a09b462d41af84c6094c5c741a1843e45cc95b920b0692069c0d48253034200cc2bd8685112605120d0c09f159a05141328725118a2f2c2cc86070afe159c253863f0909060e91b834b03be1012030c8b30715017e3068955138e087201cc99b007215eca854039835e060c35b8039008632ec061805f21e23e547f38573034222f4880405f835e0ffc0c186b722e6010c02f8fd903423f6c2e880611976266c05b890500f63efc21886eb0d0a0c1c7eb41a187f21c7c392899b066a0684342822280bf06bc2b883f903061adc8b9803900861c7c3928cbb1336030c02f8f89005a06fc1d38335103e43ac48282ff0dd24354417832b05c2426a0dfccbb1f1200b44cd80c321c6353c2e887650eda468442b8685101641b486a81ff04a6426a02fc1af018600d402f8d4f0eda1f6c42b8dd90cb6392a02fc035035e15c4061938107f2060c35b80390086) (q (ReplayFast.packedGroup 6 0x126054806f0d6e0b6c89d80a904763e7c02486b7228600c415880a30a46094c83c8fef2152088412c8198815301bc013805900de00c497c801500de49da041cc09131d01be037823521c901be037823721c901be8a08f9f2276450c32c8fee8063095c872914300de08dc11a822922822efc7cf803120f101be04180a9228218bc03740a9a1ca013602d914526ca40fc7f7914305420a8c862911f026e094c02690a8812b2efc5a64083804e3e7a035c06b01b901be5df8227169901ae09c90e4809b41e42e98083047e160c0658221009a096489d895513150156035848700aa32ec01380a90d82058a035c02700aa02a40138cbb00de01549e1806b01aa2314132808880fb2954aa18a0a80df0ffc03780e880ef4f145e2406f804e0154054406b808601ac129815a80d7009c02a81ef07f20ffc037807101aa035c12b8249048e037c01480d9029206ec212806b0c9a07ec0f4406b80aa035465d871d0e3e099c2d486bb02c101560aa866702aa009c078806b1bc2015403e812f02e10156078806b0a6637840aa81fd004e035406b8a190d4e01542048253012901ae02183b5004e01c406a80d7073a03c4037806b02aa286435393c310a2068419588a7080201dc9ea83f914fe261a0d0c02701aa035c12a809307fe1024253417185562aaa078c027046a009c0aa8a1900de4ed40d0800b004e4f0c038808907fe091c0b84095874e03c404a8aa08343009c9e18cbb011206845e592e682ab055432f86611286211407f808883bf06140024155a3c605540b1c3ff01c505560138235001501561fc802700de035406b838507ca50141ff83f9004e055402a807102c614442ad89350769059e275865b08b6059a0b7c24511f9027616387f7013a48120abc4610172055a04cc6d50131001e003800a81cb3f740b790d680b7016c35980a3046e12a202dc6b30aee077c02d40c1818200ca047c08f01c9080e60e83e9137d039602180e50d6215dc58a85510bd1080600f91f90a8d07a614d808c82770c7c9a640019aee2b9c0008d7714c6274409d8c5900f6042462d83eb0e82298c01982d310f607a45a9413b800231646bb8ae713a2316c1008203027635dc03d80e1270e07a49de833b1669080e09d8d7713a2316c531807b08de06bc13c8b5c827727446bb831700f62b9c1808c5b0d0204ec16788f707ba47ac243838105062a6c41887b917e20b9c36180c70c1a08061398b968277316c531813b04020c946014201979a298c0848301032104ee1f58df9106a1dd41008bbd178e0424091813b00660b4c59a42019bf220c43dc82cf23d60a0c7028bf0800335dc95b923705a600040f4899080030b3c1698a6303d20c5c00041ff80f61cc401941eb829a07241878123050a0adc1a1870b0e1a1ef407d41e9801a2a0a085c10b0996104a0f0c05d011900b6372802c835f0c54137419f8d2222ea0cbc31f10d904a66bb81290d6a4ef403d8051196605fe4e08b4682532b245a640578cb6043c34d93208033196c365830b08d1005e27d8017002a136c02b85230af649149b280191336028c35b86b30d5a16cc12a819704a222a40cf81270c02341c0bf834b11de06940d3959b0906192c4a7812918b2001c4448c5f12420f9c98e40a380ae075c2c880a309f6005c26d85230af60954036825105e60b741a584b305b5015e26d860300ae15ec55881e0803325ec26d8b1509f615ec0eb8017003222540368ab10b22095436b933b06ae06bc16b419f8d5a067a0f0cb8f05b9077e37d806c831b4e2c123818c83bb23149e18b750111013e4cd804f0212285a0edd3b1052d07564cd9356826f04dc00a8a428397074429692130915070637c8510837f2d3c5a48b4b143e147447540fb861203ea0dac315095503c600b80f08353073cac2400983960022073c165157d01de0db82ee80cf48dc95b802706460c940d4807701ce06d42be8067040906d603d849e835301ec333835f15c6044424c407780f6199c07385c71f7a3d6c03b8a52834308bc073883701110676005844f0065065e2ed85df027d065602b92b8822f31e44ee82731741040e4ba885f0206045a0c8c1230191060e1fc8a7e82ff0914044417b9196002a058c5b7016105d603d81d9073905c60718a3d000d05b618b832512e905864a984ad0015052e3c990f0828f039c8b94135a71206443958ad681d312bc00540d981d219b406c405b926e016a090c4db120d039e0ef8811026a0ffc1a5813910a61f740a380b5026a0f8c4a181df13360c5c191814b01ce04844b682cf088a248a0a5c55b0b8608640b040e786460c5c09c87dd016a214c8d5813507c6250c07383e306460c5c4a1800d1245039e92280e705b624c40a5924302c208642a984af244e07cc4998019142a317c5738c592a4631720b0c09f1245052e2ae8557043224920a3c94313360b4c054841d248504e647d8026826b0fec11a80dc824306d405b8156822f29245fc956b17ed040e29293c510dd03ee0a68a2881cf266c49d848d258e0d4491740c5818a4f9a072c147158d016e2bb805a811f1ac426d8ac50bdd02160338aa88103276c63b827b183d01fe03d8a11006501f606a8102805b199c32d805080173f7c88b804321d215cc01a922d0fb61f543b691f500fa428412990d9001605fc016854321f2444c1d39105019e) (ReplayFast.packedGroup 6 0x18ec55540138042015448280090e3a3c140a3899b1d9202e405a80b32356004c0218045007e01ca022c1f310fa1554acd81871aa63e72010c0090e3a0ffc02a804502620ab40d9804903b23b244828f05016a07e448080208093013402a80450262010c02480330096052a026c05500121c74022813103660ab40f786450586046c06f943c80970154004871d008a04c40d981ef0e4a003c0a3804b0602267478283548097011402a813100121c74007814700aa3c144ef90df0ed63e1a024c00903da07bc02280550e3a04c40d9800f028e010ca45811501e6277c148899d0ec101160f78009028e18ec06f808880830af434180208027002432187250e3a003c0a3804300aa030c00980b7120a4c3c1328b7506562674124859d0ace15fc0f7857b00561a0c3408411042a080402290dd1f0e43544cc8a408057051c007899d065601544cd847d009500863468160803b1aa49214009801201544828012801301ec007814707fe0f8c4cd808500420074004808918e2091413b8837006608a4189400987c6002426e800f003a1244583401d828e0ffc60d83ff0012003c288814700f6021401080e7080e00746108c15092e059a010c32b133a001200ec14714a9002602183b50056015478291ab001e051c1ff800903b23b24482847f03164f5c0f380b3074600fc2c28029121a233455581e5003a11f425780e3001500760078aab028e0ffc02a801d14ea192425382150262235a00ec879250900260a38009004215ec020804d003a23149738088803b015401580090aa600840f7857b008209540a3800f065608541fc8053003a012415d821912be057a024c00f028e0ffc1f1804880a7051c007825506560ffc1f183a311fa1c6c024404d80aa051c23e83ff0da5010612981830042003c0a380131ab20102010c57f00130024026802080972664041402180a6060c04980090aba00ac02a8f052356003c0a3804b01be0084128879500dd012e02981830126002401580551e0a003c0a3805d042a012c15d82130119012e02a81470012014c049818300ba11f410a855d005646ac007804307fe0f8c4cd80ff124e0b2c12885eb27aa012c35b804880bb157401580551e0a003c0a3805d0f2a01a407f808d84a201be37089df076501a60218147001e015406185950b3241fc987832b133a489c0b9806880bb00ac02a91ab028e266c49682c92916084c12882eb02e6285a029c0090aba051c17e8088809704048cc812d00ba012c09f809e809b1574007866a8093027c189402182620842004c02b00aa3c1400781470ace002431f81b903062a2c12a4009805601ec02a8f05001e051c021802104aa050c19587c1267e039c029808d04ae0022010c56700aa3c14007814704a60084020c99d0081008603d800f028e010c36d824505f64cfc073805300420022020c07b028e0ffc002810714220fe4050402b8866203a004c00f028e010c1ff899b107a014c0468c5b072a2a4c1388a1115b600246144013828e0222007c14701120134009865f0cc2003c0a3828b05fa225c02482d4802701340078041028e015416c82dd00261bcc10491ab141d004e0268147001e0b74009936f08f1003e015800f00dd020e5a68a0d27e901be0a3899b00f607fc03f8a83006609dc0ed4039809e00ca015c04d07fe01bc04180390d7e129c02a8095009a020c145866100de003c02183ff13361afc11e81ed015212141fc802b2ade48344c180ed076900ae077802b04aa027436a81c10d9a2972054cacd079a0dfc1be8134810701344cd8a4700de015402683ff047a15fc0b08083159a0f3465080c681070ffc2578082812b01548d5408380aa46ac241406f809a051c037828b011101be026863b022501361fc8083060228dc0378147014230541ff814700de28dc02a83e301060c0404a847d0e9a02844a8899b183a1d0450882150d0601ec02180a907b601342438ad92a262952054c81f076a1c04029805d0866042a050c07b00860f8c583921f0f9e137424386530f960ed405081e0812b01fc583921f09ba121c46c930481071c2426e8a37012a01bc0a383e31336020c0548b07141a09dc5f740a9828e01ec50881de812b025402a8131001e01bc0a3804307c6266c1da81ff00f601fc26e8271160e0234180817b033e370a04ac3a70e120c0402a813109a2003c037814707fe0f8c03f80e3243d01be1ff809100de01540a3813107fe266c04a8a59152a09dc5124095828e0ffc0488055010604c43a6899b012a31c413b8c1a812b2d3459f8b57154e2d8c4d6874309ce0562041c31f233d01be03d8107006500e601c80b080d718349874069a1ba3e1c7eb90d5133e000a026c039066101264d08b74808f00545258218806300fc2c2402f805e32ec7cf90e5046e0132017c62f177e3fbc0178257228200c4035804912aa092412390e504a608d4114911f1f3e41e425e80cb008e0bc4205935d04fd01260188be9169a089c7cf402f8092439411a82291f3e41e4034903f005e3e7c8a091430ad62efc7f780cb0b4901a67cf8bbf228201a47f7921d228a032c26f4049806227b404f8094806300c40378049228218bc5df8b4d044e06243fd8f9e809301ac018806f00920514041404980620224024913f0a4e28b4037803109c215040138f9f110e0884006818f20f1)))) (q (q (ReplayFast.packedGroup 6 0x24741048a9f05a2273c040800903521f243e587c50f5620e43dc81bd13ae0104009814d12fa02444ee8657054d01060e7828316de274c249867111a60a84785401385c647a49e7823f13aa27741318013058a060201ec0910002002c044829d005f008c120402b9f2200a604583c6804b12f496b81f5047e4eec3d640238012008600a8019006a048c4c48bc880332fb413d8bf4802b26a44df81eb1365004e000800b012202240098015270a12f496b8185108a08a412990dd082a437c30d89d8802b00040058089080a142402183b500320b7c9b7801480330244284813b030a010c0f6802304460ad404c82090452207c2408bd9023a030200ac50903da07bc16f83a3266e094c00a820b06de00a200ac9f70232224a009c001001602240098cc113b20a340218845076e0ec4111879f097a2fea009c22904461e7c25e804307b1003e0f681ef04120632005c0010112180c26d86288003000400593c1034e0b4ca8184db0b4218bc1fb800f159a036a007c4db11c21afc35d80131555002e09080018002006400780150016008491b8323004a07140158bf717ea2f1439d8673024654045f8402ba46e0c8c01281c51966007401a812317aa2f4c5eb873b08062f32012c16d246d00860078015001600044eb8bd118e62fcc017802a801f005400580012a0605e44eb8bd1001e2bb4091803517e500560008823059a4adc00a4019a73e003e9c38014801700041e58a6910464e1ca8180208003003c292840527ce00040058823270e00645358a6d147e292440a828514de02441928a0b06122ed406690c08033002c9c388230002003c29293e7004a00645ea8bd31352126c923883510661dd4908803917ae02440a08ac28073491c4198861106a21ac24d830b0cae18dc30d88708033003c29293e70002002c4119387004a048c95e89db006a2bc4048886f0032317201ac10906120322012cbf7257a2f12000c2d3069205e40708317000229ac4b28a4914162ef453740018016208c1698349062e03840bc800f0a4a4f9c202800115862bbc5728ad115e617dc3a082850d960e3c85d898d15d10006005882305a60d2418b80e1001e14949f3800100ee2f5a000c12312ee0002007c00b153e4e1400780252a0635dc07089d714d2041c5e88bf315da1f940c84025801e002c9c28a9f005e02fc0128020805f024433b885e804b00944eb8bd117e631cc015c63515d9009691b81e319660c040b680eb003a04240128bd503222fda012c109004a195c3338050804b2f5c31a8bf8804329a45368cb31039003e00592d7097a4e1454f8525001e16b4012825308dd003e00592d7047e12f40fa9385153e003c01089a91366048c08f828513b60acc6bb80e10f6225f44ee87bb265500860058a9f270a12f40fa800f0a4a0fac0108025845229cc5e081028043002c54f9385097a07d40078d7701c2008441a8775004a2f5c5618bbd17890096091878500010086292803d2461003e4ec8bd317ea048c14282b30f6a1ddc0078c771aee03840c98aee801f230ca38400b8796008408b809114e632cc070800f059a00540128c7713b22f4c01586350c9e0c6c0054025804a26a433d89da804b09cc1f593a9173d00861e586e500420054a818677246e4adc0078301062e0b34084800b003a03240918b7104e62f4a010c3cb00420b3416989950cae00ac0128b7104e626a2012d2bd004a0fac4e8402b93b22f4c95e80d114cd008639b83cb03a214943728bc1001e0424ab584ef00420d2418b800b2ae24f1418c840f050618741a68bd280433f2c409401d9352276c4d989a713b900566388a5f13ad003e4be8aef04e62aba005cbf5136609cc5be400994aa29ac13d89648007001c0018043005d000e0a38009000e003c01382351976030c7ee9107006a15bc1b487db0eda50e4001909f02d2094c03d800a801f009c11a8071001e005404480b702ea067200ac4af15ee0222007c02703de211411a800700e201d465d800f03ba02245ba80df15ee2f2c009c63f0ef5003e0138235000e32ec1b0899b001e017c1ad83b0801f32ec0138235001e0d840098087094e11c41b08007004e08d43714013800e0d741558af51555003e2eb86be80170394019400981ba001e004800b001e1ab4355868107fe001a007c0090016003c38e81ef00d9003e47f800b80121c9438e800f028e00840098041001600540158045261e057c01f8115244e03cc2aa8038802b002c009802100121c9438e800f028e01543418215002a027c4ad930f065626744cc40158016051c02a80090d06085401080130e4a003c4cd8015261e0cac0414015802a07c42aa80090d060104009871d001e051c00e83a9022a03cc01cc9df2b350076010814700aa002c10a801300710056005814700aa00243418215004219fc33e804100261c9438e800f133607cc2b380151e0a10444ef9375013e020a005c02100121c9438e800f07fe18ec1eb857f003a1a041ae81f300160054208809f0135010601080090e4a003c02083d70afe1a0c2d740418026522c01080090e4a051c02a80450d06085402083be808b004c01080090e4a051c16e802b008300cc987804e80270024392871d07fe01544cd81d91d92241405980b5008a004c0188a910082055a009c0210012051c02a8013075a11f2022c009001e) (ReplayFast.packedGroup 6 0xf427c801d1841003e000891d000a004c02d803d0012003c00080151842014400ec65b1475004e00080090066003e0878a3a800b000448e8089001e000400a8089123a0824002801d17da0cbc00480911842020400c8a9f182617dc1018911121e26fc0328c1716de28eca64810f005900160008089123a082454f8015137e09040098bed0012061450880c9024a305c5b7841b291625541298004802700040448013123900761228bb10b91004e122829d2715000600c80010026263c1398b21003a007c5a7806711362d2c1398b21270e2ccc011809116a200e450f402396962ccc551814d06124a945a3401fa70e35dc16792b714e6226c491401d8002004c00c898f04e62c849c38b33165a35dc5518a1f024600d2009c001001a007416d801d003209e4009401d803209e40a2938713664adc5398bc113ae27744be801d047e0aa40b5401d978225f453989dd256e275c9c389b325ae4f9c9e24019802a30740008b4d001a05149c38bf50032007463c8c770e66276412a832315de071c2018c5a803b0c9412a4019802a30740008b4d028a4e1c5fa800d0b8e027c63b89d9047e091c2318019003a31e40488cb315de1d6c6388a6b02a60b6c0e582c10e42279200ec015183a00045a68145270e2fd41858015183a00045a68145270e2fd4365823f001a31dc4ec80230f7e1ee441c801d10ee033c00f8aef015a316a011d32b26022bbc04b8c6a803b005460e8001169a05149c38bf5001a31dc41c8781003a007c57793c518e2094c91b401f8cee31c49238a6a803b005460e8001169a05149c38bf513b20f8c069801d15de0c8c01385fa803b053474a817d034631c200cd2b714e62f046388c7915de0c340a6932b278a1efc06788d4802b0cf4004833d0032007c48e801d0076005412284b70096277498587cb0ff21e043e487b313524e1410f802305060abc0b78241036a2752011c9d9139e17dc4aa8257050e56044e981f51f22098405381b7078a21049f340158032007c4ec801d067a247410f803b04ae26cc181801525ae12dc4e789a90bee0a149cd80230f921f2c3e287b30ff21ee4ab98b390012048cac082b71f22066c014401f867a073c004401580320cf411f801f002a0022011c33d050a0c0c00c89d900564e6c4ee87c501221ee45608240802b26a44d9833d039e00540158042803f00ec19e801d001e247200cc01d067a247401d81d304f6007c00c8023047e00bc007c2d1001d00be19e8bd3005600bc63c402b850a0c0c172930a80470cf400f8019060609ec0e9801d123a087c01d825725ae12dc6278bd301560a140118aef012231e4365930b27d61f243e587c502661ecc3fc87b90e2e2ce4a6b80090056560200fc27b003a0cf448e803b048a00c425b8044803b0cf448e803b003a007c1048041048a00c41308263060206c4996404180760cf448e801f0412007413d8081009231e40208b6f18ca2e44249800880830cf4040801d03a609ec0248c790cae006418186cb07421374ac287c50f7200ec48e801f0412088c54f8283240a01048f494d715de31ac11f84d50fd2098a024c33d003a006401d891d003e082413d80812b4202441208009029a0424086817718ca032c5b78011240a121c8e6401f803a09ec0e9833d0102247410f803b04ae2f4c024801906060a144d3958518f21f243e28091007a1ecc3dc824127ca55cc560801f1f2208fc4aa90b88093007413d803b00620116025831118f1007619e80812b4200ec024801d009627741888045055e05bc12089d5049a550a022c33d0076247400e829d067a0204024803b003a012c4ee8045006655dc789831d0482044451d404b8baa0c7c36b81a503620bdc07e8702803b0cf4024801d005f02440174049867a247401d8013001d011601f8105067a247401d8045009609ec361871f1352083c07a804d067a0204339827b2b4200ec19695430f921f143d580f7009217dc4d99385139d012ead0833d010200fc082803b008a09ec4d4804b050603d45468655048a1724130824103ea550c9f487ac809726a401d804b009b25f404882af0039012ead0833d010200ec0e495430f921eac02489b302de065c4ea944913b9012618781ac808b0cf40408105007627645e981d300960114018958500321f2414280488097276401f803b003e03d45468aef0caa383a024c7ab05490116180830305ee2fd2012cfd301963e0200fc28304f62f4cad0833d010200ec88c830f2a8600c43e48019052a0a4c3d9814d2ae615742b08557003e03e40128c65070a2ae2020c283060a05349e787b90f8a0cf4990800880630cf413d803b006231ac0b285d518f2002402b8a3a80630cf4018824104f600ec0a78041008a0bda020c33d006209040a7827b0082011618f8c7909d2188c0044041867a00ec48e815d048a1c7c17a8263041a07bc1aa403180760c7470782af017602f401893ee80270104044891d137e004c14e89b280830004167898f028a4e1c4d9804106160c24021c9dd012225f2020c001131e05149c389b313b2276c39d85c712ca01040218cb30cee27744be86570d9614d44e8404393b61cec4b28001131e009c4eb849b008625f4409810903960c9400284dd0e12029452b404381220c8c4ee9139007101060a6815112fa025c4ea401393b20cf401d87430606)) (q (ReplayFast.packedGroup 5 0x4001899b22fe167c0ea80111839002e00180071336002a006c003016e001c4cd806b273a002e06280dc8013000c05b800725fe266c56c8aef15461f343a1824b06862b0c3e487b300122b44035939d149900265058123000e266c14295732b02357457481f515e214ac25e8a4c800b051c000c0010c22002c0028d770012004c00693bd002a0c5c192800f0252006a00aca1f1aee2a8c91b834b002e0694517801516a2003c0d7948b05f5005691b80170c5218042fe85ff145e3b4c49e864f0afe12bc16d81bf1fd615b2006c0010016004c0048005001a006491b80a3002a18a404f8ed327f215fc02340198042007400283250032007a010c005001a00244ed826b173d007e00482ec803b00240028d77155e09ac4be40198e66001418b801912ca26cc0e2840313a100663998005062e002413581c716fa100c5cb4015800a00340048d77102609ac5cf8a3117362abcab58ba080270024000800b000a01e46bb8349256e29cc18b924500b2003c4f6907f001a0f740b0400f92460f8c8dd851c80130004005800502564ae40ca8b150146075c2bd825303550016000800b011200140ca82dc800b0004002800b004e491402c40058002022400580050002022495c8089000200dc301806100120e2c2dc85b3024e023c2438013001601e42a683e3002a003c0e14015937e275ca8f89b28027000455d808880130004005800916a1003e000800b03ee05fc32d8009984209d44ee40058c0625343144001802a00040028bc9001e020433980190e7626fc00481cd0246540451d400f800200540098bed000a2f244df80090246003c01a8240801f000400a80911842007460d8019000a003c0fa801317da1b2c0488c210e6a2f24057827d182e0ae4609401d800200540098bed012230844df800900320fac09e8a3a8027000448e8089001e083400a8245002608c42de86df0b922844019803f022a03d41344013802600040449385003200546608405068e01fa009c001123a08a4007c001123a0224007829d000a000448e8089097a00540078bed003200f461087351792304c2fb86cb071e305c4c6800900422b641428a4f040628ec32d810f027a13e41478c1b1a6e140460c400f8002001400a8089097a304c101891d001e08f40f781ed05f22f245f682850026101443282932175004e000891d001e00540028bc903de02240f682f917da0a143cf88af047a12f4609820307da1afc49c871910ca51746cc8ddd217628ec84a80c0801f0004044891d0b7a00540028bc9001e00fc17c8bed151a0a140098001002a24744df82390049004e00a8001000a2f24142891d00b6) (q (ReplayFast.packedGroup 2 0xc2d480dc801302dc00384bd1772002a001c0010602001404480091336003400392ff000629245358a55143e1d0c1258a3f00fa0a143e487c50f661ee4560828901f5000e0008005011202dc9ce8001000a022400392ff001a0cac180800900161834112924b0c5a0dfc19980dd00c6000c09a84bc8007) (ReplayFast.packedGroup 1 0x80070006087c2c140038002001c001922f011202dc06e8bb9108a12f400540038002001c00280890012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33423 : (runProg 6 (evenMask 217) (s33423,get4 s33423 0) p33423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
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
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h28 h36 h70 h76 h82 h86 h88 h90 h100 h102 h106 h118 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,Z7058,(R u1 Z3 1)⟩,⟨Z938,Z4902,Z938,Z938⟩,⟨(R u102 Z2072 102),(R Z5691 u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2840 127),Z6323,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3879,Z7365,(R u1 Z199 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R Z5038 u76 76) u106 106),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2238,(R Z5819 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3050 127),Z6544,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4484,(R Z7666 u28 28),(R u65 Z452 65)⟩,⟨Z1500,(R Z5173 u106 106),Z1500,Z1500⟩,⟨Z2378,Z5992,Z2378,Z2378⟩,⟨(R (R Z3224 u118 118) u128 128),Z6660,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨Z697,Z4763,Z697,Z697⟩,⟨(R Z1812 u100 100),Z5450,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6112,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3456,(R Z6806 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7110 u28 28),(R u65 Z27 65)⟩,⟨(R u24 Z976 24),(R (R Z4930 u76 76) u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2121,(R (R Z5716 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u24 Z2878 24),Z6420,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4032,(R Z7429 u28 28),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1298 26),Z5062,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2267 u36 36),(R Z5840 u106 106),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R Z3096 u28 28),Z6568,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z512,(R (R Z4572 u36 36) u100 100),Z7692,Z512⟩,⟨Z1536,(R (R Z5212 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z6687,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4810,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,(R (R Z5472 u36 36) u100 100),Z1911,Z1911⟩,⟨Z2645,Z6144,Z2645,Z2645⟩,⟨Z3547,Z6842,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,Z7131,(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R Z4987 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2144,Z5750,Z2144,Z2144⟩,⟨(R u113 Z2947 113),(R Z6472 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,(R Z4113 u76 76),Z7581,Z349⟩,⟨Z1376,Z5116,Z1376,Z1376⟩,⟨Z2326,Z5858,Z2326,Z2326⟩,⟨(R Z3123 u128 128),Z6600,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4664 u106 106),Z7751,(R Z589 u28 28)⟩,⟨(R u24 Z1621 24),Z5265,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2505 u128 128),(R (R Z6055 u28 28) u70 70),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R u63 Z3272 63),(R Z6712 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4852 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1990,Z5507,Z1990,Z1990⟩,⟨(R Z2694 u100 100),Z6236,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3596,(R Z6890 u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z139,Z3847,(R Z7172 u118 118),Z139⟩,⟨(R Z1176 u88 88),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2192,(R (R Z5774 u36 36) u100 100),Z2192,Z2192⟩,⟨Z3002,Z6507,Z3002,Z3002⟩⟩,⟨⟨(R Z404 u88 88),Z4340,(R Z7642 u28 28),(R Z404 u88 88)⟩,⟨Z1452,Z5145,Z1452,Z1452⟩,⟨Z2351,Z5890,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z6628,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4739 u76 76),Z7824,(R u79 Z658 79)⟩,⟨Z1712,Z5300,Z1712,Z1712⟩,⟨(R u113 Z2534 113),(R Z6080 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z6764,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z793 79),(R Z4885 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2029,Z5644,Z2029,Z2029⟩,⟨(R u113 Z2745 113),Z6282,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,(R (R Z6978 u28 28) u70 70),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3701,Z7065,(R u1 Z7 1)⟩,⟨Z948,(R Z4910 u76 76),Z948,Z948⟩,⟨Z2084,Z5702,Z2084,Z2084⟩,⟨(R u127 Z2849 127),Z6332,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3883,Z7387,(R u1 Z212 1)⟩,⟨Z1261,(R Z5043 u76 76),Z1261,Z1261⟩,⟨Z2243,Z5823,Z2243,Z2243⟩,⟨(R u127 Z3061 127),Z6551,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4500,(R (R Z7671 u28 28) u118 118),(R u26 Z471 26)⟩,⟨(R u26 Z1506 26),(R Z5177 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2388 102),Z6000,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R (R Z3229 u118 118) u128 128),(R Z6668 u118 118),(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩,⟨⟨(R Z718 u70 70),Z4767,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1817,(R Z5457 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2598 49),(R Z6124 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z6819 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3743,(R Z7114 u28 28),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z998 82),(R Z4935 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2130 u106 106),(R Z5733 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),Z6432,(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4052 u76 76),Z7446,(R u15 Z308 15)⟩,⟨(R (R u26 Z1311 26) u28 28),Z5070,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5845 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3101,Z6575,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4588 u36 36) u100 100),Z7715,(R u15 Z531 15)⟩,⟨(R u86 Z1546 86),Z5219,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2475,Z6028,Z2475,Z2475⟩,⟨(R u127 Z3259 127),(R Z6695 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4828 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1955 102),(R Z5488 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2668 u36 36),Z6151,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3564,Z6858,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,Z7151,(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2148,(R (R Z5762 u36 36) u100 100),Z2148,Z2148⟩,⟨(R u113 Z2956 113),(R Z6476 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4121,Z7596,(R u24 Z359 24)⟩,⟨Z1392,Z5121,Z1392,Z1392⟩,⟨Z2330,Z5863,Z2330,Z2330⟩,⟨(R u63 Z3127 63),Z6608,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4669 u106 106),Z7755,(R u15 Z619 15)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5271 u36 36) u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2518 49),(R Z6062 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z6720 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),Z4856,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2004,(R (R Z5598 u36 36) u100 100),Z2004,Z2004⟩,⟨(R Z2699 u100 100),(R Z6248 u28 28),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3616,(R (R Z6920 u28 28) u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3858,Z7331,(R Z163 u36 36)⟩,⟨(R u24 Z1187 24),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2209,(R (R Z5779 u36 36) u100 100),Z2209,Z2209⟩,⟨(R (R Z3015 u90 90) u106 106),Z6516,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4360,(R Z7647 u28 28),(R u1 Z414 1)⟩,⟨Z1471,(R (R Z5151 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2358,(R Z5956 u70 70),Z2358,Z2358⟩,⟨Z3194,Z6636,Z3194,Z3194⟩⟩,⟨⟨Z671,(R Z4745 u76 76),Z7839,Z671⟩,⟨(R Z1736 u36 36),Z5311,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2541,(R Z6087 u70 70),Z2541,Z2541⟩,⟨Z3375,Z6771,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4890,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,Z5650,Z2040,Z2040⟩,⟨(R Z2774 u38 38),Z6290,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3661,(R Z6987 u70 70),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z7078,(R u1 Z15 1)⟩,⟨Z952,(R Z4916 u76 76),Z952,Z952⟩,⟨Z2095,Z5706,Z2095,Z2095⟩,⟨Z2859,Z6346,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),(R Z3976 u76 76),Z7392,(R u65 Z238 65)⟩,⟨Z1280,(R Z5049 u76 76),Z1280,Z1280⟩,⟨Z2249,Z5829,Z2249,Z2249⟩,⟨Z3073,Z6558,Z3073,Z3073⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4515 u36 36) u100 100),(R Z7677 u28 28),(R u26 Z478 26)⟩,⟨(R u26 Z1513 26),Z5184,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2397 u106 106),Z6010,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3237 63),Z6675,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4777 u106 106),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1892 u38 38),Z5462,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2622 113),Z6130,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,(R Z6826 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7118,(R u1 Z39 1)⟩,⟨Z1005,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1005,Z1005⟩,⟨Z2135,(R Z5737 u106 106),Z2135,Z2135⟩,⟨Z2912,(R Z6452 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),(R Z4080 u76 76),(R Z7481 u118 118),(R u15 Z320 15)⟩,⟨Z1341,Z5094,Z1341,Z1341⟩,⟨Z2295,(R Z5849 u106 106),Z2295,Z2295⟩,⟨Z3111,Z6587,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z556 79),Z4636,Z7724,(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5247,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2479,(R Z6038 u70 70),Z2479,Z2479⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6702 u118 118),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u79 Z748 79),Z4837,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z5492 u106 106),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R Z2673 u36 36),Z6159,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3574,Z6873,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,Z7159,(R u65 Z116 65)⟩,⟨(R Z1075 u81 81),(R Z4999 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2152,(R (R Z5766 u36 36) u100 100),Z2152,Z2152⟩,⟨Z2966,(R Z6490 u28 28),Z2966,Z2966⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4152 u36 36) u100 100),Z7631,(R u24 Z372 24)⟩,⟨Z1429,(R (R Z5128 u36 36) u100 100),Z1429,Z1429⟩,⟨Z2341,Z5869,Z2341,Z2341⟩,⟨(R u127 Z3151 127),Z6615,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4681,Z7765,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5276 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6067 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,(R Z6736 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2013,(R (R Z5613 u36 36) u100 100),Z2013,Z2013⟩,⟨(R u49 Z2706 49),Z6256,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,(R Z6941 u70 70),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z179,Z3864,(R Z7338 u28 28),Z179⟩,⟨(R u24 Z1191 24),(R (R Z5029 u76 76) u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2217,(R (R Z5783 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u63 Z3024 63),Z6532,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4440,(R Z7651 u28 28),(R u65 Z434 65)⟩,⟨Z1490,(R (R Z5155 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2367,Z5968,Z2367,Z2367⟩,⟨Z3200,Z6644,Z3200,Z3200⟩⟩,⟨⟨Z689,(R Z4749 u76 76),(R Z7848 u118 118),Z689⟩,⟨Z1783,(R (R Z5433 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2546 49),(R Z6092 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z6775,Z3432,Z3432⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),Z4894,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5665 u36 36) u100 100) u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6304 u28 28),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3668,(R Z6996 u70 70),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,Z7106,(R u65 Z21 65)⟩,⟨(R Z966 u81 81),(R Z4920 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2105,(R (R Z5712 u36 36) u100 100),Z2105,Z2105⟩,⟨Z2871,Z6408,Z2871,Z2871⟩⟩,⟨⟨Z258,Z4004,Z7422,Z258⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5053 u76 76),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2258,Z5836,Z2258,Z2258⟩,⟨Z3092,(R Z6563 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4560 u36 36) u100 100),(R Z7681 u28 28),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1529,Z5190,Z1529,Z1529⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6018,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6682 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4803 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1899 102),(R (R Z5467 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2633 113),Z6136,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,Z6835,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7125,(R u65 Z63 65)⟩,⟨(R u82 Z1012 82),(R Z4963 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2140,Z5746,Z2140,Z2140⟩,⟨(R u49 Z2932 49),(R Z6458 u28 28),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4100 u76 76),(R Z7569 u28 28),(R u79 Z335 79)⟩,⟨(R Z1366 u28 28),Z5099,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2312,Z5854,Z2312,Z2312⟩,⟨(R Z3118 u128 128),(R Z6594 u118 118),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z580,(R Z4656 u106 106),(R Z7730 u118 118),Z580⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5256,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2498,(R Z6044 u70 70),Z2498,Z2498⟩,⟨(R u63 Z3268 63),Z6707,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4846,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,Z5500,Z1977,Z1977⟩,⟨Z2684,Z6166,Z2684,Z2684⟩,⟨Z3589,Z6878,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R Z7165 u118 118),(R u65 Z127 65)⟩,⟨(R u24 Z1130 24),(R Z5008 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2156,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2156,Z2156⟩,⟨(R u26 Z2981 26),Z6495,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4216 u36 36) u100 100),(R Z7638 u28 28),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5138 u36 36) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2345,Z5874,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6620,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4732,(R Z7789 u118 118),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5295 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6072 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z6742,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4865 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2024,Z5628,Z2024,Z2024⟩,⟨(R u113 Z2738 113),Z6272,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R (R Z6972 u28 28) u70 70),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3874,Z7355,(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1201 24),(R Z5034 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2229,(R (R Z5787 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u63 Z3037 63),Z6538,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4456,(R Z7662 u28 28),(R u65 Z446 65)⟩,⟨Z1495,Z5167,Z1495,Z1495⟩,⟨(R Z2373 u38 38),(R Z5984 u28 28),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3209,Z6654,Z3209,Z3209⟩⟩,⟨⟨Z693,Z4756,Z693,Z693⟩,⟨(R Z1789 u36 36),Z5441,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2570 113),(R Z6099 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3445,(R Z6781 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z934,Z4898,Z934,Z934⟩,⟨(R u102 Z2060 102),(R (R Z5671 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z2815 63),Z6312,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3686,(R Z7028 u70 70),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,Z7062,(R u1 Z4 1)⟩,⟨Z940,Z4903,Z940,Z940⟩,⟨Z2076,(R Z5692 u106 106),Z2076,Z2076⟩,⟨(R u127 Z2841 127),Z6324,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3880,Z7374,(R u1 Z200 1)⟩,⟨Z1235,(R (R Z5039 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2240,(R Z5820 u106 106),Z2240,Z2240⟩,⟨(R u127 Z3051 127),Z6546,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,(R Z4488 u106 106),(R Z7667 u28 28),Z455⟩,⟨(R u26 Z1501 26),(R Z5174 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2382 102),Z5994,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R (R Z3225 u118 118) u128 128),Z6663,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨Z704,Z4764,Z704,Z704⟩,⟨(R Z1813 u100 100),Z5452,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,Z6120,Z2594,Z2594⟩,⟨Z3458,Z6815,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7111 u28 28),(R u65 Z28 65)⟩,⟨(R u24 Z977 24),(R Z4931 u76 76),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2122,Z5726,Z2122,Z2122⟩,⟨Z2880,Z6423,Z2880,Z2880⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4036,(R Z7431 u28 28),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1307 26),(R (R Z5063 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2274,(R Z5841 u106 106),Z2274,Z2274⟩,⟨(R Z3097 u28 28),Z6570,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4576 u36 36) u100 100),Z7696,(R u15 Z518 15)⟩,⟨(R u86 Z1540 86),(R Z5215 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z6688,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4812,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z5484,Z1923,Z1923⟩,⟨Z2647,Z6147,Z2647,Z2647⟩,⟨Z3551,Z6845,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3773,Z7132,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1048 u22 22),(R Z4988 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2145,Z5751,Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R Z6473 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,(R Z4115 u76 76),Z7587,Z353⟩,⟨Z1382,(R (R Z5117 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2327,Z5859,Z2327,Z2327⟩,⟨Z3124,Z6603,Z3124,Z3124⟩⟩,⟨⟨(R Z590 u28 28),(R Z4665 u106 106),(R Z7752 u118 118),(R Z590 u28 28)⟩,⟨(R Z1629 u28 28),Z5267,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2510 49),(R (R Z6056 u28 28) u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R Z6713 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z758,Z4853,Z758,Z758⟩,⟨Z2001,Z5508,Z2001,Z2001⟩,⟨(R Z2696 u100 100),Z6242,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3613,(R Z6891 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3848,(R Z7295 u28 28),Z141⟩,⟨(R Z1177 u88 88),(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2193,(R (R Z5775 u36 36) u100 100),Z2193,Z2193⟩,⟨(R Z3012 u106 106),Z6512,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4344 u106 106),(R Z7644 u28 28),(R (R Z405 u70 70) u88 88)⟩,⟨Z1468,Z5146,Z1468,Z1468⟩,⟨Z2352,Z5942,Z2352,Z2352⟩,⟨Z3175,Z6631,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R Z4740 u76 76),(R Z7825 u118 118),(R u79 Z659 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5303,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2535 113),(R Z6082 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R Z6767 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z794 79),(R Z4886 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2030,Z5647,Z2030,Z2030⟩,⟨(R Z2750 u118 118),Z6284,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3647,(R (R Z6979 u28 28) u70 70),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3703,Z7067,(R u1 Z8 1)⟩,⟨Z949,(R (R (R Z4911 u36 36) u76 76) u100 100),Z949,Z949⟩,⟨Z2087,Z5703,Z2087,Z2087⟩,⟨(R u127 Z2850 127),Z6336,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3885,Z7389,(R u1 Z213 1)⟩,⟨Z1273,(R Z5044 u76 76),Z1273,Z1273⟩,⟨Z2245,Z5824,Z2245,Z2245⟩,⟨(R u127 Z3062 127),Z6552,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,Z4508,(R Z7672 u28 28),Z472⟩,⟨(R u26 Z1507 26),Z5178,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 Z2389 102),Z6002,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3232 63),Z6670,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4769,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1871,Z5458,Z1871,Z1871⟩,⟨(R u49 Z2608 49),Z6125,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R Z6821 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3745,(R Z7115 u28 28),Z35⟩,⟨(R u82 Z999 82),(R Z4953 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2131 u106 106),(R Z5734 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),Z6440,(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4064 u76 76),Z7453,(R u15 Z309 15)⟩,⟨(R (R u26 (R Z1312 u18 18) 26) u28 28),Z5089,(R (R u26 (R Z1312 u18 18) 26) u28 28),(R (R u26 (R Z1312 u18 18) 26) u28 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5846 u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3105,Z6576,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z550 79),(R Z4624 u106 106),(R Z7716 u118 118),(R u79 Z550 79)⟩,⟨(R Z1549 u90 90),Z5220,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2476,(R Z6030 u70 70),Z2476,Z2476⟩,⟨(R u127 Z3260 127),(R Z6696 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4831 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1961 102),(R Z5489 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2669,Z6152,Z2669,Z2669⟩,⟨Z3566,Z6864,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,Z7153,(R u1 Z103 1)⟩,⟨(R u86 Z1057 86),(R Z4994 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2149,(R (R Z5763 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u113 Z2958 113),(R Z6484 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4132,Z7617,(R u24 Z365 24)⟩,⟨Z1393,Z5122,Z1393,Z1393⟩,⟨Z2338,Z5864,Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z6610,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4672 u106 106),Z7758,(R u15 Z620 15)⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5273 u36 36) u100 100),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2520 49),(R Z6063 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3319,(R Z6726 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z762 15),Z4857,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2006,Z5605,Z2006,Z2006⟩,⟨Z2700,Z6250,Z2700,Z2700⟩,⟨Z3618,(R Z6927 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3860,(R Z7332 u28 28),(R Z164 u36 36)⟩,⟨(R u24 Z1188 24),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2210,(R (R Z5780 u36 36) u100 100),Z2210,Z2210⟩,⟨(R (R Z3016 u90 90) u106 106),Z6524,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4368,(R Z7648 u28 28),(R u1 Z415 1)⟩,⟨Z1478,(R (R Z5152 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2360,Z5959,Z2360,Z2360⟩,⟨Z3195,Z6639,Z3195,Z3195⟩⟩,⟨⟨Z679,(R Z4746 u76 76),Z7845,Z679⟩,⟨(R Z1737 u38 38),Z5312,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2542 49),(R Z6088 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,Z6772,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4891,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,Z5651,Z2050,Z2050⟩,⟨(R (R Z2776 u22 22) u38 38),Z6291,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3663,(R Z6988 u70 70),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,Z7081,(R u1 Z18 1)⟩,⟨Z961,(R Z4917 u76 76),Z961,Z961⟩,⟨Z2096,(R (R Z5709 u36 36) u100 100),Z2096,Z2096⟩,⟨Z2860,Z6348,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3980,(R Z7395 u118 118),(R u65 Z239 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5050 u76 76),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2252,Z5830,Z2252,Z2252⟩,⟨Z3082,Z6559,Z3082,Z3082⟩⟩,⟨⟨Z481,(R (R Z4516 u36 36) u100 100),(R Z7678 u28 28),Z481⟩,⟨Z1516,Z5186,Z1516,Z1516⟩,⟨Z2401,Z6012,Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z6676,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4781,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),Z5463,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2623 113),Z6131,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,(R (R Z6827 u28 28) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,Z7120,(R u1 Z40 1)⟩,⟨Z1006,(R Z4958 u76 76),Z1006,Z1006⟩,⟨Z2137,Z5740,Z2137,Z2137⟩,⟨(R u49 Z2920 49),(R Z6454 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7482,(R u79 Z328 79)⟩,⟨(R Z1362 u28 28),(R Z5095 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2300,(R Z5850 u106 106),Z2300,Z2300⟩,⟨Z3112,Z6588,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),Z4640,Z7726,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5248 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2491,(R Z6039 u70 70),Z2491,Z2491⟩,⟨(R u63 Z3265 63),(R Z6703 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4839 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z5493 u106 106),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨Z2678,Z6160,Z2678,Z2678⟩,⟨Z3575,Z6875,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,Z7162,(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5000 u76 76),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2153,(R (R Z5767 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u26 Z2972 26),(R Z6491 u28 28),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4164 u106 106),(R Z7632 u118 118),(R u24 Z373 24)⟩,⟨Z1438,Z5134,Z1438,Z1438⟩,⟨Z2342,Z5870,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6616,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z643,Z4689,(R Z7766 u118 118),Z643⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5292 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6068 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z6737,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4862 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,(R (R Z5614 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u49 Z2707 49),Z6260,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3633,(R (R Z6959 u28 28) u70 70),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3866,(R Z7340 u28 28),(R Z188 u76 76)⟩,⟨(R u24 Z1192 24),(R Z5030 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2218,(R (R Z5784 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u63 Z3025 63),Z6534,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4444 u106 106),(R Z7652 u28 28),(R u65 Z437 65)⟩,⟨Z1491,(R (R Z5156 u36 36) u100 100),Z1491,Z1491⟩,⟨(R Z2369 u38 38),Z5972,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3201,(R Z6647 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z690,(R Z4750 u76 76),Z690,Z690⟩,⟨(R Z1786 u36 36),(R Z5436 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2547 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,Z6776,Z3433,Z3433⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4895,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5668 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2806,Z6308,Z2806,Z2806⟩,⟨Z3670,(R Z7004 u70 70),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R Z7107 u28 28),(R u65 Z23 65)⟩,⟨(R Z967 u81 81),(R Z4922 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2107,(R (R Z5713 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u24 Z2872 24),Z6410,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z268 u22 22),Z4008,(R Z7424 u28 28),(R Z268 u22 22)⟩,⟨(R Z1287 u81 81),(R Z5054 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2261,Z5837,Z2261,Z2261⟩,⟨(R Z3093 u28 28),(R Z6564 u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z4564 u36 36) u100 100) u106 106),(R (R Z7685 u28 28) u118 118),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1530,Z5191,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6019,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6683 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4806 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1900 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2634 113),Z6139,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,Z6836,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3763,(R Z7126 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1016,(R Z4964 u76 76),Z1016,Z1016⟩,⟨Z2141,Z5747,Z2141,Z2141⟩,⟨(R u113 Z2940 113),(R Z6460 u28 28),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4104 u76 76),(R Z7571 u28 28),(R u79 Z340 79)⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2313,Z5855,Z2313,Z2313⟩,⟨(R Z3119 u128 128),(R Z6595 u118 118),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4657 u106 106),Z7734,(R Z586 u28 28)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5258 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2501 u128 128),(R Z6051 u70 70),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R u63 Z3269 63),Z6708,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4847,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1978,Z5503,Z1978,Z1978⟩,⟨Z2686,Z6167,Z2686,Z2686⟩,⟨Z3591,(R Z6881 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7166,(R u65 Z128 65)⟩,⟨Z1155,(R Z5009 u76 76),Z1155,Z1155⟩,⟨Z2159,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2159,Z2159⟩,⟨(R u26 Z2984 26),Z6496,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z401 u70 70),Z4320,(R Z7639 u28 28),(R Z401 u70 70)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5141 u106 106),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2347,(R Z5878 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6623 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4733 u76 76),Z7809,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5296 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6075 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z6745,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4866 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2025,(R Z5634 u106 106),Z2025,Z2025⟩,⟨(R u113 Z2739 113),Z6276,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,(R (R Z6974 u28 28) u70 70),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3875,Z7356,(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1202 24),(R Z5035 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2230,(R (R Z5788 u36 36) u100 100),Z2230,Z2230⟩,⟨Z3042,Z6539,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z447 65),Z4464,(R Z7663 u28 28),(R u65 Z447 65)⟩,⟨Z1496,Z5169,Z1496,Z1496⟩,⟨(R Z2374 u38 38),Z5988,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3210,Z6655,Z3210,Z3210⟩⟩,⟨⟨Z694,Z4757,Z694,Z694⟩,⟨Z1791,Z5442,Z1791,Z1791⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6100 u70 70),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3451,Z6785,Z3451,Z3451⟩⟩,⟨⟨Z935,Z4899,Z935,Z935⟩,⟨Z2065,Z5683,Z2065,Z2065⟩,⟨(R u63 Z2826 63),Z6314,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3689,(R (R Z7029 u70 70) u118 118),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,Z7063,(R u1 Z5 1)⟩,⟨Z941,(R Z4904 u76 76),Z941,Z941⟩,⟨(R Z2081 u100 100),Z5694,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2846 127),Z6328,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3881,Z7380,(R u1 Z201 1)⟩,⟨(R u26 Z1236 26),(R (R Z5040 u76 76) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2241,(R Z5821 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6547,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4492,(R Z7668 u28 28),Z459⟩,⟨Z1503,(R Z5175 u106 106),Z1503,Z1503⟩,⟨(R u102 Z2383 102),Z5996,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3226 u128 128),Z6664,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z710,Z4765,Z710,Z710⟩,⟨(R Z1814 u100 100),Z5453,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2596 49),(R Z6121 u28 28),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z6817,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7112 u28 28),(R u65 Z30 65)⟩,⟨Z980,(R Z4933 u76 76),Z980,Z980⟩,⟨Z2125,Z5728,Z2125,Z2125⟩,⟨Z2891,Z6428,Z2891,Z2891⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4040,(R (R Z7432 u28 28) u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u28 28),(R Z5066 u106 106),(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5842 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3099,Z6571,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4580 u36 36) u100 100),Z7707,(R u15 Z519 15)⟩,⟨(R u86 Z1541 86),Z5216,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2454,Z6026,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z6691,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4826,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1951 102),Z5485,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2652,Z6148,Z2652,Z2652⟩,⟨Z3553,Z6847,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z7133,Z88⟩,⟨(R u86 Z1051 86),(R Z4989 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2146,Z5752,Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z6474 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z354,(R Z4116 u76 76),Z7590,Z354⟩,⟨Z1389,Z5119,Z1389,Z1389⟩,⟨Z2328,Z5860,Z2328,Z2328⟩,⟨(R u63 Z3125 63),Z6604,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4667 u106 106),Z7753,(R Z591 u28 28)⟩,⟨Z1644,(R (R Z5269 u36 36) u100 100),Z1644,Z1644⟩,⟨(R u49 Z2514 49),(R Z6059 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R Z6715 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4854,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2002,(R (R Z5588 u36 36) u100 100),Z2002,Z2002⟩,⟨(R Z2697 u100 100),Z6244,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3614,(R Z6896 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z146,Z3854,Z7299,Z146⟩,⟨(R Z1179 u88 88),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2203,(R (R Z5776 u36 36) u100 100),Z2203,Z2203⟩,⟨(R Z3013 u90 90),Z6514,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z406,Z4352,(R Z7645 u28 28),Z406⟩,⟨Z1469,(R (R Z5149 u36 36) u100 100),Z1469,Z1469⟩,⟨Z2354,(R Z5954 u70 70),Z2354,Z2354⟩,⟨Z3177,Z6632,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7833,(R u79 Z660 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5307,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2537 113),(R Z6083 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,Z6768,Z3372,Z3372⟩⟩,⟨⟨(R Z810 u76 76),(R Z4887 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2038,Z5648,Z2038,Z2038⟩,⟨Z2755,(R Z6286 u118 118),Z2755,Z2755⟩,⟨Z3649,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R Z7070 u28 28),(R u1 Z10 1)⟩,⟨Z950,(R Z4913 u76 76),Z950,Z950⟩,⟨Z2089,Z5704,Z2089,Z2089⟩,⟨(R u127 Z2852 127),Z6340,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R Z7390 u118 118),(R u65 Z232 65)⟩,⟨Z1274,(R Z5045 u76 76),Z1274,Z1274⟩,⟨Z2246,Z5827,Z2246,Z2246⟩,⟨(R u127 Z3063 127),Z6555,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4512,(R Z7673 u28 28),(R u26 Z473 26)⟩,⟨Z1510,Z5179,Z1510,Z1510⟩,⟨Z2390,Z6004,Z2390,Z2390⟩,⟨(R u63 Z3233 63),Z6672,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4773,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1885,Z5460,Z1885,Z1885⟩,⟨(R u49 Z2610 49),Z6127,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z6822 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,(R (R Z7116 u28 28) u118 118),(R u1 Z36 1)⟩,⟨(R u82 Z1000 82),(R Z4954 u76 76),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2133 u106 106),(R Z5735 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6444 u118 118),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4072 u76 76),Z7465,(R u15 Z315 15)⟩,⟨(R u26 (R Z1313 u18 18) 26),Z5091,(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5847 u106 106),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3106,Z6580,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z551 79),Z4628,Z7717,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5237 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2477,(R Z6031 u70 70),Z2477,Z2477⟩,⟨(R u127 Z3261 127),Z6699,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4835,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5490 u106 106),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R Z2670 u36 36),Z6155,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3569,Z6869,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,Z7157,(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R (R Z4995 u76 76) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2150,(R (R Z5764 u36 36) u100 100),Z2150,Z2150⟩,⟨Z2961,(R (R Z6486 u28 28) u118 118),Z2961,Z2961⟩⟩,⟨⟨Z366,Z4140,Z7624,Z366⟩,⟨Z1425,Z5124,Z1425,Z1425⟩,⟨Z2339,Z5865,Z2339,Z2339⟩,⟨(R u63 Z3136 63),Z6611,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4676,Z7759,(R u15 Z621 15)⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z5274 u36 36) u100 100),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2521 49),(R Z6064 u70 70),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3320,(R Z6728 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z763 15),Z4858,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2009,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2009,Z2009⟩,⟨(R u49 Z2701 49),Z6254,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3619,(R Z6929 u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3861,(R Z7333 u28 28),(R Z165 u36 36)⟩,⟨(R u24 Z1189 24),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2212,(R (R Z5781 u36 36) u100 100),Z2212,Z2212⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6527 u118 118),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4424,(R Z7649 u28 28),(R u1 Z424 1)⟩,⟨Z1479,(R (R Z5153 u36 36) u100 100),Z1479,Z1479⟩,⟨Z2361,Z5960,Z2361,Z2361⟩,⟨Z3197,Z6642,Z3197,Z3197⟩⟩,⟨⟨Z682,(R Z4747 u76 76),(R Z7846 u118 118),Z682⟩,⟨(R (R Z1762 u100 100) u106 106),Z5431,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2543 49),(R Z6090 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,Z6773,Z3380,Z3380⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z4892,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5653 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6292,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3665,(R Z6991 u70 70),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7096,(R u65 Z19 65)⟩,⟨(R Z964 u81 81),(R Z4918 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2102,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2102,Z2102⟩,⟨(R u24 Z2863 24),(R Z6402 u28 28),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z244 u70 70),Z3992,Z7396,(R Z244 u70 70)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5051 u76 76),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2254,Z5831,Z2254,Z2254⟩,⟨Z3085,Z6560,Z3085,Z3085⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4540,(R Z7679 u28 28),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1519 26),Z5187,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6015,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),Z6678,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4800,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R (R Z5465 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2624 113),Z6132,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R Z6828 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7121,(R u1 Z42 1)⟩,⟨(R u82 Z1010 82),(R (R Z4959 u76 76) u106 106),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2138,Z5743,Z2138,Z2138⟩,⟨(R u49 Z2921 49),(R Z6455 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4092 u76 76),Z7485,(R u79 Z331 79)⟩,⟨(R Z1363 u28 28),Z5097,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2301,(R Z5851 u106 106),Z2301,Z2301⟩,⟨Z3113,Z6590,Z3113,Z3113⟩⟩,⟨⟨(R Z562 u76 76),Z4648,Z7727,(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5251 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2493,(R Z6040 u70 70),Z2493,Z2493⟩,⟨(R u63 Z3266 63),(R Z6704 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4842 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5496,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨Z2680,(R Z6163 u118 118),Z2680,Z2680⟩,⟨Z3578,(R Z6876 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,Z7163,(R u65 Z118 65)⟩,⟨(R (R (R u86 (R Z1126 u70 70) 86) u88 88) u118 118),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R (R u86 (R Z1126 u70 70) 86) u88 88) u118 118),(R (R (R u86 (R Z1126 u70 70) 86) u88 88) u118 118)⟩,⟨Z2154,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2154,Z2154⟩,⟨Z2977,(R Z6492 u28 28),Z2977,Z2977⟩⟩,⟨⟨Z386,Z4176,(R Z7633 u28 28),Z386⟩,⟨(R (R Z1441 u76 76) u90 90),Z5135,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2343,Z5871,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6618,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4696,Z7771,(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5293 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6070 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z6738,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4863 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2016,(R (R Z5615 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u49 Z2712 49),Z6262,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3635,(R Z6970 u70 70),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3868,(R (R Z7341 u28 28) u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1199 24),(R Z5031 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2219,(R (R Z5785 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u63 Z3035 63),Z6535,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4448,(R Z7655 u28 28),(R u65 Z440 65)⟩,⟨Z1492,(R Z5165 u106 106),Z1492,Z1492⟩,⟨(R Z2370 u38 38),Z5980,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3202,(R Z6648 u118 118),Z3202,Z3202⟩⟩,⟨⟨Z691,Z4753,Z691,Z691⟩,⟨(R Z1787 u36 36),Z5439,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2549 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R Z6777 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z917,Z4896,Z917,Z917⟩,⟨(R u102 Z2058 102),(R (R Z5669 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z2808 63),Z6310,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3680,(R Z7011 u70 70),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R Z7108 u28 28),(R u65 Z24 65)⟩,⟨(R Z969 u81 81),(R Z4926 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2108,(R (R Z5714 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u24 Z2875 24),Z6412,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4012 u36 36) u100 100),(R Z7426 u28 28),(R Z269 u38 38)⟩,⟨(R u26 Z1294 26),(R Z5055 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2263 u36 36),(R Z5838 u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3094 u28 28),Z6566,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4565 u36 36) u100 100),(R (R Z7687 u28 28) u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨(R u86 Z1534 86),Z5192,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6020,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6684 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4807,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1905 102),(R (R Z5470 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2635 113),Z6140,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z6838,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,Z7127,(R u65 Z65 65)⟩,⟨(R Z1021 u88 88),(R Z4965 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2142,Z5748,Z2142,Z2142⟩,⟨(R u113 Z2943 113),(R Z6464 u28 28),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4108 u76 76),(R Z7573 u28 28),(R u79 Z343 79)⟩,⟨Z1371,Z5101,Z1371,Z1371⟩,⟨Z2318,Z5856,Z2318,Z2318⟩,⟨(R Z3120 u128 128),(R Z6596 u118 118),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z587,(R Z4660 u106 106),Z7743,Z587⟩,⟨Z1606,(R Z5261 u106 106),Z1606,Z1606⟩,⟨(R Z2503 u128 128),(R Z6052 u70 70),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R u63 Z3270 63),(R Z6710 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4848,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1983,Z5504,Z1983,Z1983⟩,⟨Z2688,Z6168,Z2688,Z2688⟩,⟨Z3593,Z6882,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,Z7169,(R u65 Z129 65)⟩,⟨Z1167,(R Z5010 u76 76),Z1167,Z1167⟩,⟨Z2162,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2162,Z2162⟩,⟨Z2986,Z6500,Z2986,Z2986⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4328,(R Z7640 u28 28),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5143,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2348,Z5882,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z6624 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4736 u76 76),(R Z7810 u118 118),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5297 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6076 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z6746 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4867 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2027,(R Z5635 u106 106),Z2027,Z2027⟩,⟨(R u113 Z2743 113),Z6278,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R (R Z6975 u28 28) u70 70),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z3876,Z7359,Z194⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5036 u76 76) u106 106),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2236,(R Z5817 u106 106),Z2236,Z2236⟩,⟨(R u127 Z3045 127),Z6540,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4468,(R Z7664 u28 28),(R u65 Z449 65)⟩,⟨Z1497,Z5171,Z1497,Z1497⟩,⟨(R u102 Z2376 102),Z5990,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3213,Z6656,Z3213,Z3213⟩⟩,⟨⟨Z695,(R (R Z4758 u36 36) u100 100),Z695,Z695⟩,⟨Z1808,(R (R Z5444 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2575 113),Z6106,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,Z6788,Z3452,Z3452⟩⟩,⟨⟨Z936,Z4900,Z936,Z936⟩,⟨(R u102 Z2070 102),Z5685,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2834 127),Z6316,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3690,(R Z7056 u28 28),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,Z7064,(R u1 Z6 1)⟩,⟨Z943,(R Z4906 u76 76),Z943,Z943⟩,⟨Z2083,Z5700,Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6330,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3882,Z7385,(R u1 Z207 1)⟩,⟨(R u26 Z1242 26),(R (R Z5041 u76 76) u106 106),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2242,(R Z5822 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3057 127),Z6548,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4496,(R Z7670 u28 28),(R u26 Z465 26)⟩,⟨Z1504,(R Z5176 u106 106),Z1504,Z1504⟩,⟨Z2384,Z5998,Z2384,Z2384⟩,⟨(R (R Z3227 u118 118) u128 128),(R Z6667 u118 118),(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩,⟨⟨Z716,Z4766,Z716,Z716⟩,⟨(R Z1815 u100 100),(R (R Z5454 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6123 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z6818 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R Z7113 u28 28),(R u65 Z32 65)⟩,⟨(R u24 Z989 24),(R Z4934 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2128,Z5730,Z2128,Z2128⟩,⟨(R (R Z2906 u118 118) u128 128),Z6430,(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨Z300,Z4048,Z7445,Z300⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),Z5069,(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5843 u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3100,Z6572,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4584 u36 36) u100 100),Z7713,(R u15 Z529 15)⟩,⟨Z1542,Z5218,Z1542,Z1542⟩,⟨Z2465,Z6027,Z2465,Z2465⟩,⟨(R u127 Z3258 127),Z6692,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4827,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1952 102),Z5486,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2665,Z6150,Z2665,Z2665⟩,⟨Z3563,Z6851,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,Z7136,(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R Z4991 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2147,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2147,Z2147⟩,⟨(R u113 Z2955 113),(R Z6475 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4120 u76 76),Z7592,(R u24 Z356 24)⟩,⟨Z1390,(R Z5120 u106 106),Z1390,Z1390⟩,⟨Z2329,Z5861,Z2329,Z2329⟩,⟨(R u63 Z3126 63),Z6607,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z618,(R Z4668 u106 106),Z7754,Z618⟩,⟨(R Z1653 u88 88),(R (R (R Z5270 u36 36) u100 100) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2515 49),(R Z6060 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z6719 u28 28) u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),Z4855,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2003,(R Z5591 u106 106),Z2003,Z2003⟩,⟨(R Z2698 u100 100),(R Z6246 u28 28),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3615,(R Z6900 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z158,Z3856,Z7304,Z158⟩,⟨(R Z1180 u88 88),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2204,(R (R Z5777 u36 36) u100 100),Z2204,Z2204⟩,⟨(R (R Z3014 u90 90) u106 106),Z6515,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4356,(R Z7646 u28 28),(R u1 Z411 1)⟩,⟨Z1470,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1470,Z1470⟩,⟨Z2355,(R Z5955 u70 70),Z2355,Z2355⟩,⟨Z3188,Z6635,Z3188,Z3188⟩⟩,⟨⟨Z669,(R (R Z4744 u76 76) u106 106),Z7836,Z669⟩,⟨(R (R Z1735 u36 36) u38 38),Z5308,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6084 u70 70),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3373,Z6769,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4888 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,Z5649,Z2039,Z2039⟩,⟨Z2764,(R Z6288 u118 118),Z2764,Z2764⟩,⟨Z3651,(R (R Z6981 u28 28) u70 70),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,Z7071,(R u1 Z12 1)⟩,⟨Z951,(R (R Z4914 u76 76) u106 106),Z951,Z951⟩,⟨Z2090,Z5705,Z2090,Z2090⟩,⟨Z2855,(R Z6344 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3934 u36 36) u100 100),Z7391,(R u65 Z237 65)⟩,⟨Z1277,(R Z5047 u76 76),Z1277,Z1277⟩,⟨Z2248,Z5828,Z2248,Z2248⟩,⟨Z3071,Z6556,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4513 u36 36) u100 100),(R Z7674 u28 28),(R u26 Z475 26)⟩,⟨(R u26 Z1512 26),Z5183,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u102 Z2394 102),Z6008,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3235 63),Z6674,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4774 u36 36) u100 100),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1886,Z5461,Z1886,Z1886⟩,⟨(R u113 Z2621 113),Z6128,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,(R Z6824 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7117 u28 28),(R u1 Z37 1)⟩,⟨Z1004,(R Z4955 u76 76),Z1004,Z1004⟩,⟨(R Z2134 u106 106),(R Z5736 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),Z6448,(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4076 u76 76),(R Z7466 u118 118),(R u15 Z318 15)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R Z5092 u36 36) u100 100),(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R u26 (R Z1314 u18 18) 26) u28 28)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z5848 u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3107,Z6584,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z555 79),Z4632,Z7723,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5240 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,(R Z6032 u70 70),Z2478,Z2478⟩,⟨(R u127 Z3262 127),Z6700,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4836,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z5491 u106 106),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R Z2671 u36 36),Z6156,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3572,Z6871,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,Z7158,(R u65 Z115 65)⟩,⟨Z1063,(R Z4998 u76 76),Z1063,Z1063⟩,⟨Z2151,(R (R Z5765 u36 36) u100 100),Z2151,Z2151⟩,⟨Z2965,(R (R Z6488 u28 28) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z369 24),Z4144,Z7629,(R u24 Z369 24)⟩,⟨Z1427,Z5126,Z1427,Z1427⟩,⟨Z2340,Z5867,Z2340,Z2340⟩,⟨(R u63 Z3140 63),Z6612,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4680,Z7762,(R u15 Z622 15)⟩,⟨Z1659,(R (R Z5275 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2522 49),(R Z6066 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3321,Z6732,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4860 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2010,(R (R Z5611 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u49 Z2705 49),Z6255,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3620,(R Z6938 u70 70),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z173,Z3863,(R Z7335 u28 28),Z173⟩,⟨(R u24 Z1190 24),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2214,(R (R Z5782 u36 36) u100 100),Z2214,Z2214⟩,⟨Z3018,(R Z6528 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4432 u36 36) u100 100),(R (R Z7650 u28 28) u118 118),(R u1 Z426 1)⟩,⟨Z1480,(R (R Z5154 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2364,Z5966,Z2364,Z2364⟩,⟨Z3199,Z6643,Z3199,Z3199⟩⟩,⟨⟨Z688,(R Z4748 u76 76),Z7847,Z688⟩,⟨Z1765,Z5432,Z1765,Z1765⟩,⟨(R u49 Z2544 49),(R Z6091 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,Z6774,Z3420,Z3420⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z4893,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5660,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6300,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3666,(R Z6994 u70 70),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7100,(R u65 Z20 65)⟩,⟨(R Z965 u81 81),(R Z4919 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2104,(R (R Z5711 u36 36) u100 100),Z2104,Z2104⟩,⟨Z2870,(R Z6404 u28 28),Z2870,Z2870⟩⟩,⟨⟨Z249,Z4000,(R Z7397 u118 118),Z249⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5052 u76 76),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2255,Z5834,Z2255,Z2255⟩,⟨Z3088,(R Z6562 u118 118),Z3088,Z3088⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4544,(R (R Z7680 u28 28) u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨(R u86 Z1528 86),Z5189,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6016,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z6680,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4802,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2632 113),Z6135,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,Z6834,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,Z7123,(R u1 Z44 1)⟩,⟨(R u82 Z1011 82),(R Z4962 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2139,Z5744,Z2139,Z2139⟩,⟨(R u49 Z2926 49),(R Z6456 u28 28),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4096 u76 76) u106 106),(R Z7568 u28 28),(R u79 Z334 79)⟩,⟨(R Z1364 u28 28),Z5098,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2303,Z5853,Z2303,Z2303⟩,⟨Z3117,Z6592,Z3117,Z3117⟩⟩,⟨⟨Z574,(R Z4652 u106 106),Z7729,Z574⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5253,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2495,(R Z6042 u70 70),Z2495,Z2495⟩,⟨(R u63 Z3267 63),Z6706,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4845,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5499,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨Z2682,(R Z6164 u118 118),Z2682,Z2682⟩,⟨Z3579,Z6877,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,Z7164,(R u65 Z126 65)⟩,⟨Z1129,(R (R Z5005 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2155,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2155,Z2155⟩,⟨(R u26 Z2978 26),Z6494,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z397,Z4188,(R Z7636 u28 28),Z397⟩,⟨(R Z1442 u90 90),Z5137,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2344,Z5872,Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z6619,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4705,Z7788,(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5294 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6071 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z6739,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4864 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2022,(R (R Z5616 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u49 Z2719 49),Z6264,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R (R Z6971 u28 28) u70 70),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3873,Z7350,(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1200 24),(R Z5032 u76 76),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2224,(R (R Z5786 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u63 Z3036 63),Z6536,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4452,(R Z7661 u28 28),(R u65 Z441 65)⟩,⟨Z1494,Z5166,Z1494,Z1494⟩,⟨(R Z2372 u38 38),(R Z5982 u28 28),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3203,Z6651,Z3203,Z3203⟩⟩,⟨⟨Z692,Z4755,Z692,Z692⟩,⟨(R Z1788 u36 36),Z5440,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2569 113),(R (R Z6096 u70 70) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,Z6778,Z3437,Z3437⟩⟩,⟨⟨Z922,Z4897,Z922,Z922⟩,⟨(R u102 Z2059 102),(R (R Z5670 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z2814 63),Z6311,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3684,(R Z7017 u70 70),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7109 u28 28),(R u65 Z25 65)⟩,⟨Z970,(R (R (R Z4927 u36 36) u76 76) u100 100),Z970,Z970⟩,⟨Z2109,(R (R Z5715 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u24 Z2877 24),Z6416,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4024 u106 106),(R Z7427 u28 28),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1295 26),Z5058,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2266 u36 36),(R Z5839 u106 106),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R Z3095 u28 28),Z6567,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4568 u36 36) u100 100),Z7690,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u86 Z1535 86),Z5211,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6022 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6686,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4809,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1906 102),(R (R Z5471 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2636 113),Z6143,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3546,Z6841,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3765,Z7130,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1023,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1023,Z1023⟩,⟨Z2143,Z5749,Z2143,Z2143⟩,⟨(R u113 Z2946 113),(R Z6468 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4112 u76 76),(R Z7577 u28 28),(R u79 Z346 79)⟩,⟨Z1375,Z5115,Z1375,Z1375⟩,⟨Z2319,Z5857,Z2319,Z2319⟩,⟨(R Z3122 u128 128),Z6599,(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4661 u106 106),Z7749,(R Z588 u28 28)⟩,⟨(R u24 Z1620 24),Z5264,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R Z2504 u128 128),(R (R Z6054 u28 28) u70 70),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u63 Z3271 63),(R Z6711 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4849 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1989,Z5505,Z1989,Z1989⟩,⟨Z2691,Z6234,Z2691,Z2691⟩,⟨Z3595,(R (R Z6889 u28 28) u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,Z7171,(R u65 Z130 65)⟩,⟨Z1168,(R Z5011 u76 76),Z1168,Z1168⟩,⟨Z2191,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2191,Z2191⟩,⟨Z2992,Z6504,Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4332 u36 36) u100 100),(R (R Z7641 u28 28) u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨Z1447,Z5144,Z1447,Z1447⟩,⟨Z2349,Z5883,Z2349,Z2349⟩,⟨(R u127 Z3165 127),Z6627,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4738 u76 76),Z7822,(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5299,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6079 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,Z6747,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z792 79),(R Z4884 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2028,(R Z5636 u106 106),Z2028,Z2028⟩,⟨(R u113 Z2744 113),Z6280,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R (R Z6977 u28 28) u70 70),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3878,Z7361,(R u1 Z195 1)⟩,⟨(R u24 Z1207 24),(R (R Z5037 u76 76) u106 106),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2237,(R Z5818 u106 106),Z2237,Z2237⟩,⟨(R u127 Z3049 127),Z6543,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4476 u36 36) u100 100),(R (R Z7665 u28 28) u118 118),(R u65 Z450 65)⟩,⟨Z1499,(R Z5172 u106 106),Z1499,Z1499⟩,⟨Z2377,Z5991,Z2377,Z2377⟩,⟨Z3222,Z6659,Z3222,Z3222⟩⟩,⟨⟨Z696,(R Z4761 u106 106),Z696,Z696⟩,⟨Z1809,(R Z5447 u106 106),Z1809,Z1809⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6108,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3454,Z6790,Z3454,Z3454⟩⟩,⟨⟨Z937,Z4901,Z937,Z937⟩,⟨(R u102 Z2071 102),(R Z5690 u106 106),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2837 127),Z6320,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3691,Z7057,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33423 ok33423)
