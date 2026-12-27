import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s36884 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 9002956938666584981512) (lf 57349)) (node (lf 6509830169) (lf 1116999921649516590) (lf 972880879511109680) (lf 6509830169)) (node (lf 1035945575395639430) (lf 8265069172313467502620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098345) (lf 108858027065380) (lf 8121098345) (lf 8121098345))) (node (node (lf 92918464454791) (lf 3424585) (lf 81371108507668) (lf 92918464454791)) (node (lf 57728185999369) (lf 1080987066810892384) (lf 909835981346619448) (lf 57728185999369)) (node (lf 6510206993) (lf 8855274920576303972398) (lf 6510206993) (lf 6510206993)) (node (lf 1990771) (lf 972882534818578482) (lf 1990771) (lf 1990771))) (node (node (lf 79724190736521) (lf 3219847) (lf 8117477200926966628372) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 8855274904083629555728) (lf 990900776921169990) (lf 11289920813158002606098)) (node (lf 9076798002144061472918) (lf 8043744292016778559552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643491687329514818043960) (lf 1044946177043005514) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107127819) (lf 138549404860440) (lf 990902974870536228) (lf 6107127819)) (node (lf 35738222026781) (lf 1080963973643681816) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 945860934235734024) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 945830694041714696) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335431) (lf 3506473) (lf 666609717912698892) (lf 1335431)) (node (lf 1368227) (lf 927843788759089210) (lf 1098987168514752560) (lf 1368227)) (node (lf 5973254153) (lf 7600842277067709333544) (lf 5973254153) (lf 5973254153)) (node (lf 1117024664621465768) (lf 860280998456541222) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11476770955) (lf 3293523) (lf 846758097833033748) (lf 11476770955)) (node (lf 12550758539) (lf 837748699420622864) (lf 118754504278072) (lf 12550758539)) (node (lf 16309215443) (lf 8855446057362144362542) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 882810542942093372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 734172510832263184) (lf 882796790993436708) (lf 10403094675)) (node (lf 16376103090) (lf 8043744265628499492880) (lf 9003002018643323879512) (lf 16376103090)) (node (lf 16711950553) (lf 9298122896727891165262) (lf 16711950553) (lf 16711950553)) (node (lf 8389615731) (lf 990910671653404760) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569877) (lf 1116999920441557020) (lf 891803990382477350) (lf 51131384569877)) (node (lf 1548445) (lf 963883575726948376) (lf 1548445) (lf 1548445)) (node (lf 106994141370981130044981282) (lf 666609717040283660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 909801896485978120) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3277107) (lf 76973062094860) (lf 4630683653)) (node (lf 100617059377319) (lf 1008913531800387648) (lf 127550597431344) (lf 100617059377319)) (node (lf 15772278987) (lf 7600923341861002149928) (lf 15772278987) (lf 15772278987)) (node (lf 1639371844329750628) (lf 882810541734133802) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731940485) (lf 3408225) (lf 909808493555810324) (lf 9731940485)) (node (lf 61026184060967) (lf 8264843985735028801552) (lf 8560280145480326545468) (lf 61026184060967)) (node (lf 16443400389) (lf 7896134305132256542774) (lf 16443400389) (lf 16443400389)) (node (lf 16712114405) (lf 1004421477313478724) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243008891927830532) (lf 963859940119330832) (lf 7248150564) (lf 1243008891927830532)) (node (lf 1107989974220161174) (lf 819740897712504856) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 9150593984532266614870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889492573) (lf 1099005865245966440) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8117414157133615939732) (lf 927848736896958504) (lf 990883184735125542) (lf 8117414157133615939732)) (node (lf 96718788228421268288176160) (lf 1117015860944044056) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 81370236092436) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 972852292208754696) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 972854492574449676) (lf 11208302727)) (node (lf 57727112241189) (lf 1117005970372755534) (lf 891816085010481208) (lf 57727112241189)) (node (lf 5302214727) (lf 9150566937645734903848) (lf 5302214727) (lf 5302214727)) (node (lf 16040943791) (lf 122609103093808) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3342701) (lf 7453367392674450538516) (lf 13892722831)) (node (lf 35737416622097) (lf 7084333429808762830864) (lf 9002983993249698086980) (lf 35737416622097)) (node (lf 1098997070428668052) (lf 8855301948771138011194) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712130775) (lf 972886377539240006) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 95668450738200) (lf 1044938474622779428) (lf 14429642887)) (node (lf 1531963) (lf 1080956277062172696) (lf 1531963) (lf 1531963)) (node (lf 1843421) (lf 666607518017028104) (lf 1843421) (lf 1843421)) (node (lf 1056887) (lf 666607514862911496) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 864786796906020910) (lf 1044928579286925354) (lf 1269903)) (node (lf 1613893) (lf 8264925057125391384604) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1004423673115541524) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 7969876220142187741192) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548869) (lf 3260709) (lf 8560280116893024223240) (lf 548869)) (node (lf 10805813393) (lf 864791194952532022) (lf 891820483057057840) (lf 10805813393)) (node (lf 7047012421) (lf 8265123215508996046876) (lf 7047012421) (lf 7047012421)) (node (lf 108807751488355205487820840) (lf 115461539381284) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 756683911430455428) (lf 3260747) (lf 6936723450620822208532) (lf 756683911430455428)) (node (lf 11342758024) (lf 1135030262339436640) (lf 1044943972181000248) (lf 11342758024)) (node (lf 925713) (lf 8265006131814288850990) (lf 925713) (lf 925713)) (node (lf 7986896979) (lf 107764957872184) (lf 7986896979) (lf 7986896979))) (node (node (lf 79724123619464) (lf 3539325) (lf 8117513229723985657876) (lf 79724123619464)) (node (lf 16308953267) (lf 7896071233846752313360) (lf 1098987168515063878) (lf 16308953267)) (node (lf 66526963769431) (lf 8855419045659984740416) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 1099000918181838922) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698127515) (lf 783715955829489692) (lf 990910671452045348) (lf 14698127515)) (node (lf 12953559227) (lf 927843783054671896) (lf 12953559227) (lf 12953559227)) (node (lf 123709890961569) (lf 972852292678778888) (lf 123709890961569) (lf 123709890961569)) (node (lf 1958079) (lf 74774038741000) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3326251) (lf 882782497342259212) (lf 1597579)) (node (lf 1315106069458231330) (lf 981891933633462330) (lf 111057922768944) (lf 1315106069458231330)) (node (lf 860169) (lf 9150368779262130241576) (lf 860169) (lf 860169)) (node (lf 8255283307) (lf 122606687027238) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624369291) (lf 3539287) (lf 945837291111579668) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 981863889643962384) (lf 1098999263142838328) (lf 8633913991695749628042)) (node (lf 16309182611) (lf 9298239972726016966702) (lf 16309182611) (lf 16309182611)) (node (lf 13724936103172250681444) (lf 891820491177246788) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161207443) (lf 878294295977984016) (lf 882798990016725028) (lf 14161207443)) (node (lf 16376103060) (lf 9298122862643030704144) (lf 9003056064037875679324) (lf 16376103060)) (node (lf 51133398278171) (lf 9298140911126400680014) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255135803) (lf 118760074477656) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 783718705078321192) (lf 882796790993584166) (lf 85837127663781805736280084)) (node (lf 516155) (lf 1117005965339246616) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 105012756152332) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 1044909887320358920) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 891789696731381772) (lf 13221568645)) (node (lf 127005875314855) (lf 1116998271643877440) (lf 972875381952938034) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 9150449844055423057960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 972882534281707562) (lf 1957999) (lf 1957999))) (node (node (lf 10537246853) (lf 3539297) (lf 1044916484390191124) (lf 10537246853)) (node (lf 91277957943850287122137102) (lf 6420223621556246741008) (lf 7969885260326791331908) (lf 91277957943850287122137102)) (node (lf 16443482329) (lf 8265105215404137693238) (lf 16443482329) (lf 16443482329)) (node (lf 16980549861) (lf 1044957722250641476) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312389) (lf 1008895936393117712) (lf 103358120001572) (lf 10537312389)) (node (lf 35737953558553) (lf 981870486713761816) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 9150593986731289870426) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 5460866824533992112136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778273) (lf 1008913530189774888) (lf 882798990016839722) (lf 778273)) (node (lf 140750441922748) (lf 1135043453861691416) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 846758098034458644) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 1098953083654176776) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 1098955282677858316) (lf 11208417415)) (node (lf 31338833174537) (lf 1008923975214694486) (lf 990895278289027128) (lf 31338833174537)) (node (lf 100949364644899552838074382) (lf 9298167911833444024360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855513644349823500462) (lf 118753631862832) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3228021) (lf 8560172037099036901396) (lf 13892706439)) (node (lf 62126769446953) (lf 8264925050528321617936) (lf 9003056050843736145988) (lf 62126769446953)) (node (lf 48934106587207) (lf 9150566947541339553850) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 1044943978019749958) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 107214866432024) (lf 972885277557686308) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 864786790262095896) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304989) (lf 747672311309844488) (lf 15101304989) (lf 15101304989)) (node (lf 974943) (lf 7748299118475156291592) (lf 974943) (lf 974943))) (node (node (lf 1564823) (lf 927848737299611694) (lf 103358120001584) (lf 1564823)) (node (lf 1630279) (lf 7084369465202851627036) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1098983322371915796) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 9002893888271801679880) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 1098953083654602760) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 981891933365026870) (lf 1044942872669356080) (lf 15100813457)) (node (lf 581641) (lf 9150593952646429409308) (lf 581641) (lf 581641)) (node (lf 136905372803301) (lf 120959097602084) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3211601) (lf 747678909252026388) (lf 1138699)) (node (lf 15570641032) (lf 1135039058432458864) (lf 990902974870536248) (lf 15570641032)) (node (lf 63228026216531) (lf 8265069182209072152622) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 118760074313784) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 3539327) (lf 972858890620960788) (lf 1204243)) (node (lf 133602945163411) (lf 9150449830861283524624) (lf 9002983996548232970314) (lf 133602945163411)) (node (lf 66526426882073) (lf 9298167925027583557696) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185305) (lf 990907373118521426) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698111115) (lf 864780749122306076) (lf 1044956066809085988) (lf 14698111115)) (node (lf 16980091067) (lf 1116994970222805016) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564941984) (lf 1004423672310235144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 7969741112153366380552) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3178801) (lf 76973061996556) (lf 872488965)) (node (lf 1368103) (lf 1135009371618508858) (lf 1098993765584617520) (lf 1368103)) (node (lf 58829979639883) (lf 7896026211044618059816) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 909832139229970470) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3178845) (lf 81371108605972) (lf 9887580933094851559428)) (node (lf 1392780) (lf 1134986279256260624) (lf 7969876248729490063420) (lf 1392780)) (node (lf 8929206034056095482002) (lf 9297996782744185028662) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675407239156768868) (lf 909834883244310596) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 7748434236364146507923) (lf 819744752043212816) (lf 103358119936036) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 8855446040869469945872) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 9150666037728258162766) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 1099000919121363032) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230805) (lf 878301994170105896) (lf 7969876236634862157862) (lf 121506572230805)) (node (lf 1564859) (lf 1080981565829988376) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 945832893937762316) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 7305712368694143107080) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 882786900221427845) (lf 3277113) (lf 7305793435686459179020) (lf 882786900221427845)) (node (lf 8486322024707362447522) (lf 1135014321366990912) (lf 9002893911361545863218) (lf 8486322024707362447522)) (node (lf 14832672909) (lf 8855364989270316662824) (lf 14832672909) (lf 14832672909)) (node (lf 7449927759) (lf 105015306240048) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154255887) (lf 3309923) (lf 7305757411287486660628) (lf 3154255887)) (node (lf 855780147877691534) (lf 7600815242275805528080) (lf 9002902928456405270596) (lf 855780147877691534)) (node (lf 16443449493) (lf 9150593966940080570422) (lf 16443449493) (lf 16443449493)) (node (lf 8121147479) (lf 1098986074036666436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 1116982327450206224) (lf 115454224302116) (lf 1677910035)) (node (lf 66524279136281) (lf 1134992876326060056) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846489067548) (lf 9298276025712291807322) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114852675792886373586534460) (lf 6936606350433440595976) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778255) (lf 1116999921246863400) (lf 8117450191423830261802) (lf 778255)) (node (lf 565315) (lf 7600815248872875294748) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1004410478975811604) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 7748479262460251439112) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3195205) (lf 81367618846740) (lf 1122313)) (node (lf 26940786647049) (lf 1135024764781297750) (lf 891820483057057848) (lf 26940786647049)) (node (lf 999912930287337614) (lf 7084369475098456277038) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194609) (lf 134153237332016) (lf 7584194609) (lf 7584194609))) (node (node (lf 26939175854089) (lf 3252619) (lf 7748524305053594992660) (lf 26939175854089)) (node (lf 11216124835161333678120) (lf 7084369458605781860368) (lf 7969939304621831503942) (lf 11216124835161333678120)) (node (lf 103367511432038939215052822) (lf 9298239979323086733370) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926621122617) (lf 108858899685446) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 84626873552489231146975240) (lf 117658683621400) (lf 1098986069003108388) (lf 84626873552489231146975240)) (node (lf 103916399648923) (lf 1080959575597105176) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 74773166424072) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 747672307484622856) (lf 2105591) (lf 2105591))) (node (node (lf 8191210140627507527822) (lf 981891932828155950) (lf 115454224302128) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 7084387479601361141788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 105014769303588) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 891787500258377736) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 7231790286609372577804) (lf 1335429)) (node (lf 303139) (lf 1135007172595253302) (lf 972886377069330480) (lf 303139)) (node (lf 729157) (lf 9298275991627431346204) (lf 729157) (lf 729157)) (node (lf 1117024664621465828) (lf 7248535588) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033271307) (lf 3162451) (lf 8117333085738890510356) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 702640708586242064) (lf 115455969345592) (lf 10994736881380117200906)) (node (lf 12470512451469747699730) (lf 8265105211006091182126) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 127550328922168) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570224147) (lf 119859854393379) (lf 9003056024455457079316) (lf 5570224147)) (node (lf 16443220147) (lf 8265069165716397735952) (lf 972892975481421906) (lf 16443220147)) (node (lf 8120901657) (lf 8043744299713359953998) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521933528) (lf 1098993770618060882) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15944730714125) (lf 963877533110681628) (lf 1099005860212703268) (lf 15944730714125)) (node (lf 12953559197) (lf 1008911876090232856) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 105012488142856) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 74770549178376) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3326257) (lf 891789696731316236) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 963877535526600768) (lf 1098997064119550000) (lf 88858040197222780681601030)) (node (lf 12175256455500754599946) (lf 7084387486198430908456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 1004423674323501094) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206980094371930116) (lf 3293533) (lf 9002812830075578630164) (lf 1206980094371930116)) (node (lf 1433647) (lf 6862891436130552741904) (lf 9002893916859104002108) (lf 1433647)) (node (lf 14564352149) (lf 8265006136212335362102) (lf 14564352149) (lf 14564352149)) (node (lf 16980549875) (lf 1004418178778546244) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182728842672787832836) (lf 864780748316999696) (lf 115454224236580) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 9298239956233342550032) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 8855419057754612645974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 1098999263142862940) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 864783498371137576) (lf 945847188461338662) (lf 121508719763613)) (node (lf 35738222010417) (lf 1080983764853276696) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925283) (lf 1044957718492545036) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 882780298319167496) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 9002902897670079692812) (lf 4764803079)) (node (lf 1384489) (lf 1008919577168183374) (lf 9002983983354093436978) (lf 1384489)) (node (lf 14765605004) (lf 8855401018067335692328) (lf 14765605004) (lf 14765605004)) (node (lf 16175194343) (lf 107758515421232) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3195245) (lf 8117414150532183326740) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 9150341744470226436112) (lf 9002956971651933814852) (lf 8781505959233624260750)) (node (lf 16443285653) (lf 7600923351756606799930) (lf 16443285653) (lf 16443285653)) (node (lf 7986798647) (lf 1004413780866187334) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 89620666875928) (lf 7248216100) (lf 5838921751)) (node (lf 66524279021593) (lf 864783491727163416) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810651) (lf 9298276037806919712880) (lf 1810651) (lf 1810651)) (node (lf 1153060609606975676) (lf 8117197971152999383048) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319055) (lf 878301994572759086) (lf 8117477213021594533930) (lf 1319055)) (node (lf 1614019) (lf 9150341751067296202780) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 945837291984273428) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 846751503984590856) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1677860873) (lf 3342661) (lf 909808493555646484) (lf 1677860873)) (node (lf 57727112224777) (lf 1080983770423492698) (lf 990899676335603768) (lf 57727112224777)) (node (lf 794703) (lf 8855256906177794457646) (lf 794703) (lf 794703)) (node (lf 16175186152) (lf 860290894866645042) (lf 16175186152) (lf 16175186152))) (node (node (lf 3288473613) (lf 3449251) (lf 891794097328144404) (lf 3288473613)) (node (lf 1466419) (lf 9150404794865009737744) (lf 8117540278809540624454) (lf 1466419)) (node (lf 118211661586583) (lf 8265069192104676802624) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 1004418179181199434) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 123158389325848) (lf 1044943972181000228) (lf 1269787)) (node (lf 9224227824150620029082) (lf 864791188308672536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 882780300131205128) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 846751500763168776) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 1080971124630487086) (lf 7248216112) (lf 4362346525)) (node (lf 127008023044231) (lf 8265006121918684200988) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 105015977410596) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 8117477194329896861704) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 8117540244724680163336) (lf 90117)) (node (lf 4362346513) (lf 1135002774548742190) (lf 990895278289027120) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 8855364982673246896156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 122608834625572) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 92918464454789) (lf 3162443) (lf 1098959680723779604) (lf 92918464454789)) (node (lf 89464347790445215167578120) (lf 1080987068958376032) (lf 945864778902454328) (lf 89464347790445215167578120)) (node (lf 7583948817) (lf 9150422825756193669166) (lf 7583948817) (lf 7583948817)) (node (lf 8255348851) (lf 1044957721042681906) (lf 8255348851) (lf 8255348851))) (node (node (lf 88520417976457) (lf 3375485) (lf 909808495837659156) (lf 88520417976457)) (node (lf 11289920815357025861650) (lf 9150422809263519252496) (lf 9003002008747719229510) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 8265105220901695832128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 1044957722653294666) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107389979) (lf 138551552344088) (lf 972892974139195428) (lf 6107389979)) (node (lf 68723839311931) (lf 1116992771199516696) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321753) (lf 945830694914506760) (lf 6510321753) (lf 6510321753)) (node (lf 2023647) (lf 972852292208590856) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597575) (lf 3162411) (lf 9002677717688710758412) (lf 1597575)) (node (lf 1400995) (lf 927848738104918074) (lf 972888576092618800) (lf 1400995)) (node (lf 7046995977) (lf 7895990182247599030312) (lf 7046995977) (lf 7046995977)) (node (lf 1117024664621449384) (lf 105014500917286) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624254603) (lf 3342675) (lf 882786895388868628) (lf 13624254603)) (node (lf 15772115115) (lf 864770297587499024) (lf 1098997064119550008) (lf 15772115115)) (node (lf 14430134419) (lf 9150593962542034059310) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 972882535489667132) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 878287698908119056) (lf 972868784883023908) (lf 12013707411)) (node (lf 134153036513428) (lf 8265105194513416765456) (lf 1044953868054364248) (lf 134153036513428)) (node (lf 136354476007638) (lf 8265123242996786741326) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615723) (lf 1004423677678944344) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 1134996726765027356) (lf 972868784883105830) (lf 51131384569869)) (node (lf 2072765) (lf 981897974504865816) (lf 2072765) (lf 2072765)) (node (lf 1892581) (lf 105012755988492) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 945830694041813000) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 1098955282677366796) (lf 4630814725)) (node (lf 96218610196615) (lf 1080969474624847936) (lf 1099005860212703280) (lf 96218610196615)) (node (lf 13893197963) (lf 7896071247040891846696) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868458) (lf 882798991828877354) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537279629) (lf 3440993) (lf 945837291111645204) (lf 10537279629)) (node (lf 61026049777679) (lf 8855139796094808195088) (lf 990895279363031100) (lf 61026049777679)) (node (lf 14161584277) (lf 8265069186607118663734) (lf 14161584277) (lf 14161584277)) (node (lf 16712114405) (lf 990899682979577924) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 963877532305375248) (lf 134148203610148) (lf 10537312403)) (node (lf 1107989974220062870) (lf 837755296490422296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 9298167937122211463254) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1099005860212703327) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939724) (lf 963862690173468712) (lf 882798990016774186) (lf 8117414157133615939724)) (node (lf 96718788228421268019740704) (lf 1135030259721961496) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315726437) (lf 122605478903828) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 990866690986672136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 9002983962463372509196) (lf 13355786375)) (node (lf 31339370061863) (lf 1135020366734786638) (lf 909830483788398648) (lf 31339370061863)) (node (lf 7449731143) (lf 9298140890235679752232) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 115461539381296) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3285391) (lf 7748515297854340235284) (lf 11745222795)) (node (lf 62126769446959) (lf 7600842263873569800208) (lf 8560280149878373056580) (lf 62126769446959)) (node (lf 1098999269451923604) (lf 9150449853951027707962) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130743) (lf 1004421477447696454) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 107214061027352) (lf 891820483057057828) (lf 14429905047)) (node (lf 33539064487979) (lf 1116985074618007576) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980386013) (lf 1004384089891045384) (lf 16980386013) (lf 16980386013)) (node (lf 1056863) (lf 666607515399782408) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 864786790463569966) (lf 891810587452260400) (lf 1564827)) (node (lf 1459221259480481796) (lf 8855220867485170778140) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 1044916484390510612) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 8117450172732132589576) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 90119) (lf 3309861) (lf 990866692060708872) (lf 90119)) (node (lf 12953329821) (lf 878307492667850806) (lf 945863679390810160) (lf 12953329821)) (node (lf 4765294601) (lf 8855419025868775440412) (lf 4765294601) (lf 4765294601)) (node (lf 136905372803303) (lf 115455096930340) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92368171745412) (lf 3293515) (lf 7748380189865518874644) (lf 92368171745412)) (node (lf 15570641062) (lf 1135030264486920288) (lf 108858899480632) (lf 15570641062)) (node (lf 7584096273) (lf 8855301942174068244526) (lf 7584096273) (lf 7584096273)) (node (lf 8255332403) (lf 107758515421240) (lf 8255332403) (lf 8255332403))) (node (node (lf 87970662170764) (lf 3359103) (lf 945837292856688660) (lf 87970662170764)) (node (lf 12550824083) (lf 8043645186436697161744) (lf 7969939306820854759498) (lf 12550824083)) (node (lf 53332287348761) (lf 9150566950839874437184) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956283625) (lf 972892981051457618) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 878297595318222876) (lf 1044953867785797668) (lf 12550627475)) (node (lf 12953559227) (lf 981886979388424216) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564942040) (lf 1004421473286946824) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445859000902036996286) (lf 1098953083654012936) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3359023) (lf 945832893064970252) (lf 1335443)) (node (lf 10773348921001831055364) (lf 1008913531397734458) (lf 1098989367538040880) (lf 10773348921001831055364)) (node (lf 7047159817) (lf 9297942731852075089960) (lf 7047159817) (lf 7047159817)) (node (lf 7315742795) (lf 882796792805621798) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3359067) (lf 972858889278455828) (lf 13624500363)) (node (lf 12684976269) (lf 1008885487810838544) (lf 127550597431352) (lf 12684976269)) (node (lf 133605361377491) (lf 9298276001523035996206) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 891820484734795844) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 783715955024183312) (lf 972870983906312228) (lf 12013756563)) (node (lf 1499191) (lf 8265123208911926280208) (lf 1098999263142969436) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 8855446074954330406990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 118754504335448) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 783718698635870248) (lf 972868784883171366) (lf 85837127663781805736280076)) (node (lf 516151) (lf 1135020364117164056) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 882810539720867852) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 74774038839304) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 972854491232010252) (lf 10000375941)) (node (lf 100617059360903) (lf 1116998268757762112) (lf 1098976173398360114) (lf 100617059360903)) (node (lf 14832722117) (lf 9298023796645367906344) (lf 14832722117) (lf 14832722117)) (node (lf 7584211023) (lf 1044940128319766570) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155205) (lf 3162467) (lf 81371108671508) (lf 1155205)) (node (lf 91277957943849737030778894) (lf 6715371526736136437776) (lf 8117459212916736180292) (lf 91277957943849737030778894)) (node (lf 14832836757) (lf 8265123229802647207990) (lf 14832836757) (lf 14832836757)) (node (lf 2072821) (lf 107764958199876) (lf 2072821) (lf 2072821))) (node (node (lf 1286293) (lf 1008913528579162128) (lf 107756703383588) (lf 1286293)) (node (lf 66524816023607) (lf 1008892084880637976) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 9298167939321234718810) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 630578717038575624) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221199) (lf 1080956277062172707) (lf 972870983906426922) (lf 221199)) (node (lf 1153027620231151776) (lf 6420223628153316507676) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852630117) (lf 1004406080929234964) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 7231970428395444469768) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 747678904554389524) (lf 13355901063)) (node (lf 57728185999399) (lf 1008923977362178134) (lf 1044938474622779448) (lf 57728185999399)) (node (lf 131405532717255) (lf 9150666016837537234984) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 127556167467056) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3277173) (lf 882786898073387028) (lf 13892968591)) (node (lf 62125695639569) (lf 8855220860888101011472) (lf 1098986069003436100) (lf 62125695639569)) (node (lf 65426781003847) (lf 8855446063959214129210) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 1044943972181205062) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 105564055535640) (lf 990899676335603748) (lf 48929945329673)) (node (lf 94905178124558541550665754) (lf 927837185984806936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072797) (lf 1004393985495842824) (lf 2072797) (lf 2072797)) (node (lf 909407) (lf 7969660047360073564168) (lf 909407) (lf 909407))) (node (node (lf 1826967) (lf 963865988708352046) (lf 107756703383600) (lf 1826967)) (node (lf 5839118407) (lf 7600878299267658596380) (lf 5839118407) (lf 5839118407)) (node (lf 16577798375) (lf 1098959680724262932) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 7969885227341442498568) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 666609713080860684) (lf 1106053)) (node (lf 15101075617) (lf 1008913531129298998) (lf 107759387836464) (lf 15101075617)) (node (lf 7047159879) (lf 9298167905236374257692) (lf 7047159879) (lf 7047159879)) (node (lf 132506789388457) (lf 127556167467044) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1006739467) (lf 3260753) (lf 9002758786880050085908) (lf 1006739467)) (node (lf 1400875) (lf 1135039060579942512) (lf 111057922768952) (lf 1400875)) (node (lf 50033618214931) (lf 8855364992568851546158) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 118753631862840) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812111379) (lf 107212852977692) (lf 9002983966861419020308) (lf 1812111379)) (node (lf 133603213598867) (lf 9298023783451228373008) (lf 990902975944425546) (lf 133603213598867)) (node (lf 8120967257) (lf 9150666030031676768320) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812360920) (lf 1044950569250971730) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698373275) (lf 878307490923020316) (lf 120953527566372) (lf 14698373275)) (node (lf 12685107357) (lf 1135009369000722456) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564909216) (lf 1044940126038065160) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067553) (lf 8560036922513145774088) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 7969759128750899150860) (lf 1409359877)) (node (lf 30239724216359) (lf 1135014320964337722) (lf 990910671452045360) (lf 30239724216359)) (node (lf 50033081278475) (lf 8264961092519480180776) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 1004413778718703654) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206973497100812292) (lf 3195229) (lf 1098959680723877908) (lf 1206973497100812292)) (node (lf 12617859212) (lf 6198808649475800924176) (lf 8117450201319434911804) (lf 12617859212)) (node (lf 14832836819) (lf 7600923349557583544374) (lf 14832836819) (lf 14832836819)) (node (lf 16712114419) (lf 1004413780731969604) (lf 16712114419) (lf 16712114419))) (node (node (lf 1220629) (lf 878301992559493136) (lf 107756703318052) (lf 1220629)) (node (lf 65424633159703) (lf 9150593946049359642640) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 9298239990318203011150) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1044956066809110620) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 837761900606865448) (lf 8560172046994641551398) (lf 88521223348365)) (node (lf 1564855) (lf 1117010363385823256) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 972882532268441612) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 7969795155348894924808) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3359035) (lf 7969876222341210996748) (lf 1105927)) (node (lf 8486285992611741450374) (lf 963883583041880142) (lf 7969885250431186681906) (lf 8486285992611741450374)) (node (lf 14765605060) (lf 9150512894450206359592) (lf 14765605060) (lf 14765605060)) (node (lf 7449927727) (lf 12818251824) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301739535) (lf 3342691) (lf 7453331363877431509012) (lf 5301739535)) (node (lf 1071961176664260774) (lf 7895963147455695224848) (lf 7969903274725300846660) (lf 1071961176664260774)) (node (lf 16443482309) (lf 9150666024534118629430) (lf 16443482309) (lf 16443482309)) (node (lf 8121147447) (lf 1098986069003329604) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910023) (lf 1116999919636250640) (lf 118753161838628) (lf 1677910023)) (node (lf 35737953443865) (lf 783718697226534936) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305051) (lf 9150666047623862812768) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245757) (lf 7231754255613330292744) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614215221262) (lf 1134999476013858856) (lf 8560172049193664806954) (lf 86441664369572614215221262)) (node (lf 581699) (lf 8043537106642709839900) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 891817739512496148) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 7969840191345168711688) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1677795335) (lf 3227973) (lf 846758097832935444) (lf 1677795335)) (node (lf 57727649128485) (lf 1135024766928781398) (lf 909834881834975288) (lf 57727649128485)) (node (lf 1071978770998050958) (lf 7600878309163263246382) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584161841) (lf 134148203995184) (lf 7584161841) (lf 7584161841))) (node (node (lf 26939175837705) (lf 3375481) (lf 7969885233938512265236) (lf 26939175837705)) (node (lf 11216124826914795094032) (lf 7896026197850478526480) (lf 8117513257211776352326) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 9298276008120105762874) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 122608834936902) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054144109948558278664) (lf 117660831105048) (lf 945864778902454308) (lf 84628054144109948558278664)) (node (lf 102816351084699) (lf 1116988373152940056) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 105012487716872) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 765686706262540296) (lf 2105583) (lf 2105583))) (node (node (lf 1318945) (lf 1008901984982138926) (lf 118753161838640) (lf 1318945)) (node (lf 127008023109831) (lf 8264979100320919928860) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 12818186276) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 9002902895471056437256) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 7748299120674179547148) (lf 1597573)) (node (lf 319523) (lf 1135014320695902262) (lf 990900775847247920) (lf 319523)) (node (lf 860229) (lf 6715398561528040243240) (lf 860229) (lf 860229)) (node (lf 9150666052579048063144) (lf 14966161444) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5033517067) (lf 3195219) (lf 765693307761541140) (lf 5033517067)) (node (lf 12550791339) (lf 756683904919994384) (lf 1098993765584617528) (lf 12550791339)) (node (lf 12470512453668770955282) (lf 8855401021365870575662) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 127558314950712) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422773267) (lf 123158389325859) (lf 1098959680724369428) (lf 3422773267)) (node (lf 16443138197) (lf 8855364976076177129488) (lf 9002984000946279481426) (lf 16443138197)) (node (lf 15101272279) (lf 8265105228598277226574) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315186392) (lf 1098993765584724050) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 33537051025429) (lf 981891931620196380) (lf 134148204101668) (lf 33537051025429)) (node (lf 16980123837) (lf 1080969471201902616) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 74774039224328) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 846751500763267080) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 972854491231944716) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 981890282822516800) (lf 1044956066809086000) (lf 88859811120685952419553314)) (node (lf 12175328513094792527882) (lf 8264979106917989695528) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126030764498567338) (lf 1044957720237375526) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731940491) (lf 3342685) (lf 846758097833099284) (lf 9731940491)) (node (lf 26941189349415) (lf 7084252365015470014480) (lf 7969885255928744820796) (lf 26941189349415)) (node (lf 14832787653) (lf 8855301946572114755638) (lf 14832787653) (lf 14832787653)) (node (lf 2007283) (lf 972885277557686335) (lf 2007283) (lf 2007283))) (node (node (lf 1243008891927830546) (lf 878307490117713936) (lf 118753161773092) (lf 1243008891927830546)) (node (lf 135801968418983) (lf 9298275985030361579536) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 9150566962934502342742) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 127556167499880) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 864783491928686632) (lf 8117540261217354580006) (lf 121508719730837)) (node (lf 70922862534705) (lf 1117012562409111576) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990851) (lf 76973062479884) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 891787497708126216) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 7969903243938975268876) (lf 4765048839)) (node (lf 26940786663461) (lf 1008919579315667022) (lf 9003056040948131495986) (lf 26940786663461)) (node (lf 120959836651660) (lf 9150548923247225389096) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194319) (lf 122608700391472) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3244397) (lf 8560136008302017871892) (lf 9731956875)) (node (lf 35737416622121) (lf 9297915697060171284496) (lf 8117540277710028996676) (lf 35737416622121)) (node (lf 1098999269854691524) (lf 7896071256936496496698) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986667575) (lf 945864779774967878) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 107212852920344) (lf 134148203675684) (lf 12282159251)) (node (lf 11511056563710617518104) (lf 927833887449874456) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16980353243) (lf 107764958093380) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606779068) (lf 630578721870413832) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564833) (lf 837765199141748782) (lf 8117540263416377835562) (lf 1564833)) (node (lf 1630403) (lf 9297915703657241051164) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1004418175557320724) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 9002857859474782650376) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2751602697) (lf 3260743) (lf 945837291111481364) (lf 2751602697)) (node (lf 31339370061833) (lf 1117012567442522202) (lf 1044942872669356088) (lf 31339370061833)) (node (lf 925775) (lf 9150404811357684154414) (lf 925775) (lf 925775)) (node (lf 17181843694) (lf 882810542271004722) (lf 17181843694) (lf 17181843694))) (node (node (lf 3288473609) (lf 3506553) (lf 9002902902068126203924) (lf 3288473609)) (node (lf 32439284424723) (lf 9297978747454954586128) (lf 8560262136579375169606) (lf 32439284424723)) (node (lf 9076798002144061571270) (lf 8855365002464456196160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950943320) (lf 972888583004946506) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3959660571) (lf 131954482479128) (lf 108858899480612) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 927841584031383576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 891817738707189768) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 882780298319003656) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 1116988373152940067) (lf 134148203675696) (lf 6509830173)) (node (lf 1035945575865442498) (lf 8855301932278463594524) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 107764957872164) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 909801898767892488) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 8560262102494514708488) (lf 155653)) (node (lf 6509830161) (lf 1135014320159031342) (lf 1044938474622779440) (lf 6509830161)) (node (lf 581701) (lf 8043744272225569259548) (lf 581701) (lf 581701)) (node (lf 7584161833) (lf 111063492804644) (lf 7584161833) (lf 7584161833))) (node (node (lf 756683911430455428) (lf 3195211) (lf 747678905225494548) (lf 756683911430455428)) (node (lf 89464347826474012186542088) (lf 1117015863829921888) (lf 972886377069330488) (lf 89464347826474012186542088)) (node (lf 925793) (lf 7600923345159537033262) (lf 925793) (lf 925793)) (node (lf 7852679251) (lf 1098976173398679602) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 3391869) (lf 9002920916466635718676) (lf 720655664502898824)) (node (lf 12550856883) (lf 9297996761853464100880) (lf 1044943972449714246) (lf 12550856883)) (node (lf 1777753) (lf 8855401031261475225664) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 111057922941002) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361555) (lf 756694358065217564) (lf 990907372917112868) (lf 10537361555)) (node (lf 68723570860061) (lf 1135007169977434136) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537184) (lf 1004418174752014344) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 990866690986508296) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204363) (lf 3244331) (lf 76969035464716) (lf 1204363)) (node (lf 1466531) (lf 963872585778118714) (lf 990902974870536240) (lf 1466531)) (node (lf 860249) (lf 8264925063722461151272) (lf 860249) (lf 860249)) (node (lf 1925227) (lf 1004400584578973734) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3359063) (lf 891794094777827348) (lf 11476787339)) (node (lf 15771984011) (lf 927820693310210064) (lf 1044956066809086008) (lf 15771984011)) (node (lf 16309248211) (lf 9298167915131978907694) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867123) (lf 1098983325056270396) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161191059) (lf 756694357259911184) (lf 1044926379994693668) (lf 14161191059)) (node (lf 16376021140) (lf 8855401004873196158992) (lf 1098997064119713880) (lf 16376021140)) (node (lf 1794139) (lf 8855419053356566134862) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1044953867785855064) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 1135014318951071772) (lf 1044926379994775590) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 1008919572671741976) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 76972189581324) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 972852292208689160) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 9002812825677532119052) (lf 9463472261)) (node (lf 127005338443943) (lf 1080971125838446656) (lf 134148204101680) (lf 127005338443943)) (node (lf 15772377291) (lf 8265006128515753967656) (lf 15772377291) (lf 15772377291)) (node (lf 1639378441399517284) (lf 891817740988891178) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537279629) (lf 3490145) (lf 972858889278521364) (lf 10537279629)) (node (lf 91276186993368266130636814) (lf 9150287701274697891856) (lf 1044938474891575356) (lf 91276186993368266130636814)) (node (lf 16443400341) (lf 8855364996966898057270) (lf 16443400341) (lf 16443400341)) (node (lf 2040053) (lf 990899676537126980) (lf 2040053) (lf 2040053))) (node (node (lf 10537312403) (lf 981874338628845584) (lf 882803388063301668) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 864776894657298456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 9298239994716249522262) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 1099005867393450088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414155484147122316) (lf 963877533915988008) (lf 972870983906361386) (lf 8117414155484147122316)) (node (lf 141300197728417) (lf 1117024657037197336) (lf 141300197728417) (lf 141300197728417)) (node (lf 7852597349) (lf 105013292957716) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 1044909887320424456) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 990868891083964428) (lf 11208351879)) (node (lf 26940786663433) (lf 1135020368882270286) (lf 945859281344233528) (lf 26940786663433)) (node (lf 61028197556295) (lf 8855446054063609479208) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 115455096930352) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3482023) (lf 7969876226739257507860) (lf 13892706443)) (node (lf 62125695688721) (lf 7895990169053459496976) (lf 990899677409542212) (lf 62125695688721)) (node (lf 1098999269854576788) (lf 7896134307331279798330) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577880279) (lf 990900776048754758) (lf 16577880279) (lf 16577880279))) (node (node (lf 963870385950048390) (lf 107214597963800) (lf 909834881834975268) (lf 963870385950048390)) (node (lf 67623924949035) (lf 1134999473395925016) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304989) (lf 105012487553032) (lf 15101304989) (lf 15101304989)) (node (lf 1007735) (lf 6936642379230459625480) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 878307492130979886) (lf 972875381952888880) (lf 1826971)) (node (lf 1876165) (lf 9150368772665060474908) (lf 1876165) (lf 1876165)) (node (lf 7047274535) (lf 1044957719029415956) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 8560172030501967134728) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 1044909887589253128) (lf 155655)) (node (lf 15100813469) (lf 927841589735833654) (lf 972885277557686320) (lf 15100813469)) (node (lf 729159) (lf 9150566931048665137180) (lf 729159) (lf 729159)) (node (lf 132506789404841) (lf 118760074313764) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92368641532038) (lf 3342667) (lf 7969741118750436147220) (lf 92368641532038)) (node (lf 127554691580040) (lf 1117024657037197347) (lf 1098987168514752568) (lf 127554691580040)) (node (lf 1513271053890732048) (lf 9150449847353957941294) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 7718199347) (lf 108864469516344) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170760) (lf 3383707) (lf 9002956945263654748180) (lf 87970662170760)) (node (lf 16308986035) (lf 8265006115321614434320) (lf 8117540281008563880010) (lf 16308986035)) (node (lf 8120901719) (lf 8855446067257749012544) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283609) (lf 972892974609006674) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698111123) (lf 878301993364799516) (lf 118754504278052) (lf 14698111123)) (node (lf 1548475) (lf 1008908577555300376) (lf 1548475) (lf 1548475)) (node (lf 1013431976714764448) (lf 990896930509520904) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105473) (lf 747672308155727880) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 972854491231846412) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 1116994973108994106) (lf 972892974139195440) (lf 10773348921001831055364)) (node (lf 12101532535097922191368) (lf 7084369471799921393704) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7315742763) (lf 1004410480183771174) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3391835) (lf 990873288056373268) (lf 1155085)) (node (lf 12617859212) (lf 1080943082922508304) (lf 134148204101688) (lf 12617859212)) (node (lf 120410953375891) (lf 7084387493895012302902) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675405039932162148) (lf 1004411581708681284) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 14161240211) (lf 783705504496336912) (lf 97859890708516) (lf 14161240211)) (node (lf 31339772796967) (lf 9150566924451595370512) (lf 1099005860212736104) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 9150593980134220103758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 1098997069152944216) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 878297596123529256) (lf 1044926379994841126) (lf 86322065875085)) (node (lf 516143) (lf 981902372551442456) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 882782499154460684) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 1098953083654111240) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 1044912086343680012) (lf 13221601413)) (node (lf 127005875364007) (lf 1116999922857476160) (lf 7305793456577180106802) (lf 127005875364007)) (node (lf 13624713357) (lf 7896134297435675148328) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 1044957720505810986) (lf 7584210991) (lf 7584210991))) (node (node (lf 1286285) (lf 3228003) (lf 1098959680723943444) (lf 1286285)) (node (lf 96218744414351) (lf 6862945479326081286160) (lf 8560181070686570725444) (lf 96218744414351)) (node (lf 16443449541) (lf 9150566945342316298294) (lf 16443449541) (lf 16443449541)) (node (lf 2007269) (lf 107759388057668) (lf 2007269) (lf 2007269))) (node (node (lf 1220741) (lf 1080953530431176720) (lf 108856349229092) (lf 1220741)) (node (lf 31339772715033) (lf 1080949679992307736) (lf 31339772715033) (lf 31339772715033)) (node (lf 1567320846489067610) (lf 9150666044325327929434) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672658288700) (lf 630578717843881992) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778267) (lf 1080956280485314600) (lf 7748515309948968140842) (lf 778267)) (node (lf 140750441922720) (lf 6862945485923151052828) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315693637) (lf 882810540257738772) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 7305757404690416893960) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 765693303332306964) (lf 13356032135)) (node (lf 57727112241161) (lf 1080981571400237142) (lf 103361341259832) (lf 57727112241161)) (node (lf 113813078204559) (lf 9298239969427482083368) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194665) (lf 127550328922160) (lf 7584194665) (lf 7584194665))) (node (node (lf 1187857) (lf 3309941) (lf 9002893894868871446548) (lf 1187857)) (node (lf 62126769446929) (lf 9150368766067990708240) (lf 7969903275824812474438) (lf 62126769446929)) (node (lf 47834326425623) (lf 9298167921729048674362) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 1044957722384859206) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846101) (lf 107215269134360) (lf 1044942872669356068) (lf 48932092846101)) (node (lf 94905178124558541550600218) (lf 963865983540641816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810589) (lf 765686709819359240) (lf 1810589) (lf 1810589)) (node (lf 115457138689183988937637950) (lf 666607518889443336) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564815) (lf 963877534318641198) (lf 108856349229104) (lf 1564815)) (node (lf 6912925767) (lf 8264961085922410414108) (lf 6912925767) (lf 6912925767)) (node (lf 15638257863) (lf 105014500835364) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 8117459179931387346952) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 666609713886167052) (lf 1138821)) (node (lf 1008911880453062800) (lf 1080971125167358006) (lf 1098986069003108400) (lf 1008911880453062800)) (node (lf 5973270537) (lf 9150666010240467468316) (lf 5973270537) (lf 5973270537)) (node (lf 136904835899561) (lf 127550328922148) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812045835) (lf 3293521) (lf 7231889370199221420052) (lf 1812045835)) (node (lf 32438747488267) (lf 1135043456478969976) (lf 1098989367538040888) (lf 32438747488267)) (node (lf 12470512453668972421186) (lf 9150512897748741242926) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662515) (lf 122610042732600) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 95668450910254) (lf 990873289130475540) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 7896134284241535614992) (lf 9003002010946742485066) (lf 8929061901273685835922)) (node (lf 6510288921) (lf 9298239982621621616704) (lf 6510288921) (lf 6510288921)) (node (lf 1153058410315284712) (lf 1044957723190165586) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618171440365453450) (lf 927831143905607708) (lf 1098999263142838308) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 927847081589604376) (lf 16980091067) (lf 16980091067)) (node (lf 843877) (lf 1044909887320743944) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 765686707202113544) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 76969572433932) (lf 2483101701)) (node (lf 30239321546759) (lf 927847087293972544) (lf 1044953867785797680) (lf 30239321546759)) (node (lf 58829979607051) (lf 8855256902879259574312) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 1004418176765280294) (lf 16846250187) (lf 16846250187))) (node (node (lf 1206980094371930122) (lf 3244381) (lf 7969795161945964691476) (lf 1206980094371930122)) (node (lf 12617859212) (lf 6420169578360718196752) (lf 8560172059089269456956) (lf 12617859212)) (node (lf 14564352197) (lf 7896071254737473241142) (lf 14564352197) (lf 14564352197)) (node (lf 16712114419) (lf 945863686705791044) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944596496403) (lf 837759150552727568) (lf 108856349163556) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 9298167898639304491024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 9298276019115222040654) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1044957723861254236) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638229) (lf 878304193193394216) (lf 9002902911963730853926) (lf 103914654638229)) (node (lf 1564847) (lf 1135024762163740696) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 972854491702034444) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 9002812823478508863496) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 8560172032700990390284) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 981897979403911246) (lf 9002902918560800620594) (lf 8486322021408760414342)) (node (lf 120959836651660) (lf 9298086847040151207976) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449731119) (lf 105015977410608) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3211625) (lf 7748479269057321205780) (lf 5301723147)) (node (lf 1071961176664260750) (lf 8264898028930557345808) (lf 7969939303522319876164) (lf 1071961176664260750)) (node (lf 14832672917) (lf 9298239977124063477814) (lf 14832672917) (lf 14832672917)) (node (lf 7986896983) (lf 1099000917779185732) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691192343) (lf 1134996725959720976) (lf 120952453529636) (lf 3691192343)) (node (lf 66524816023593) (lf 819747494782369816) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305051) (lf 9298240000213807661152) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719037) (lf 7748263089678137262088) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319067) (lf 1135014319756378152) (lf 9002893906963499352106) (lf 1319067)) (node (lf 614467) (lf 8264898035527627112476) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1004411578487455764) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 8117414143935113560072) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1677795333) (lf 3260741) (lf 882786895388770324) (lf 1677795333)) (node (lf 31338833158153) (lf 1008926174237950042) (lf 945863679390810168) (lf 31338833158153)) (node (lf 1071978770998018190) (lf 7896026214343152943150) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541480) (lf 134155384815664) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140957193) (lf 3408249) (lf 8117459186528457113620) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 8264961079325340647440) (lf 945864780647383110) (lf 11216124835161333678096)) (node (lf 135804250415303) (lf 7896134310629814681664) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 1098987168514957382) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107210772) (lf 119859854393368) (lf 972886377069330468) (lf 84628054252200188107210772)) (node (lf 7010609527555859234970) (lf 1135002771930857496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 860290892048072712) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 74770012209160) (lf 2105567) (lf 2105567))) (node (node (lf 2214830105) (lf 1008913530592428078) (lf 120952453529648) (lf 2214830105)) (node (lf 118211393151111) (lf 8855274910680699322396) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 105015306240036) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 7748542312855034740744) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 7969660049559096819724) (lf 1138823)) (node (lf 352291) (lf 864793393975787578) (lf 1044943972181000240) (lf 352291)) (node (lf 565257) (lf 6862972514117985091624) (lf 565257) (lf 565257)) (node (lf 1080992019110461608) (lf 134153237332004) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9597722763) (lf 3227987) (lf 9002776801278559600660) (lf 9597722763)) (node (lf 11745452171) (lf 783705503086870544) (lf 990910671452045368) (lf 11745452171)) (node (lf 102158438020456222074355730) (lf 9150548926545760272430) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 7248535608) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 89619861536784) (lf 91262686642212) (lf 5570453523)) (node (lf 16443220117) (lf 9150512881256066826256) (lf 990907373990936658) (lf 16443220117)) (node (lf 16711885015) (lf 8855401038958056620110) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410180968664) (lf 1099000918718709842) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 33537050976269) (lf 1008913529384468508) (lf 91263223595046) (lf 33537050976269)) (node (lf 12953559197) (lf 1116998268757737496) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 1098983321566609416) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 882780298319101960) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3195187) (lf 990868890009862156) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 981891934036115520) (lf 120953527566384) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 8855274917277769089064) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 105014501408806) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3318163) (lf 882786895388934164) (lf 10537246859)) (node (lf 26941189349391) (lf 7600761199080276983824) (lf 8117477222917199183932) (lf 26941189349391)) (node (lf 16443482323) (lf 9150449851752004452406) (lf 16443482323) (lf 16443482323)) (node (lf 16980582645) (lf 972885284470063172) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243006692703223812) (lf 927831143100301328) (lf 120952453464100) (lf 1243006692703223812)) (node (lf 855784546461073558) (lf 756690501989793816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675162) (lf 9298140915524447191126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 127550597431391) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6936696433977169445004) (lf 878307491728326696) (lf 972868786225610790) (lf 6936696433977169445004)) (node (lf 96716463925156082222497824) (lf 1135026961187029016) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990819) (lf 1098955282677751820) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 909801896486043656) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 945832894810177548) (lf 9597689991)) (node (lf 31338833174565) (lf 1080977171206242382) (lf 1098976173398786098) (lf 31338833174565)) (node (lf 14765555852) (lf 8265123222106065813544) (lf 14765555852) (lf 14765555852)) (node (lf 16175194287) (lf 108864469516336) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3260781) (lf 846758101054357524) (lf 9731956871)) (node (lf 26941189333009) (lf 6715398548333900709904) (lf 8560262135479863541828) (lf 26941189333009)) (node (lf 990910679371776148) (lf 8043645209526441345082) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16712130803) (lf 1004418178912763974) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 92369915805720) (lf 882808885621522468) (lf 14429642899)) (node (lf 11511308765289750265880) (lf 963862685005709336) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853149) (lf 127556167467103) (lf 14832853149) (lf 14832853149)) (node (lf 1139548161054572732) (lf 9002641686692668473352) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1826977) (lf 878304193596047406) (lf 972870985248866346) (lf 1826977)) (node (lf 1663171) (lf 7084333436405832597532) (lf 1663171) (lf 1663171)) (node (lf 134155989721284) (lf 972882532805312532) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227925) (lf 7305793433487435923464) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2751668233) (lf 3342663) (lf 972858889278357524) (lf 2751668233)) (node (lf 57728186064937) (lf 1135026963804553306) (lf 107759387836472) (lf 57728186064937)) (node (lf 647185) (lf 7084387489496965791790) (lf 647185) (lf 647185)) (node (lf 140753663541480) (lf 1004411580500721714) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3288604689) (lf 3539321) (lf 7748542319452104507412) (lf 3288604689)) (node (lf 11289668611578869858322) (lf 7084387473004291375120) (lf 972886378411655238) (lf 11289668611578869858322)) (node (lf 8191327264458147414166) (lf 9150512907644345892928) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943288) (lf 972888576562495562) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107144219) (lf 136350381572120) (lf 1098987168514752548) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 981884780365135896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 1004411577682149384) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 891787497707962376) (lf 2056415) (lf 2056415))) (node (node (lf 2214797329) (lf 1116988376039227438) (lf 882808885621522480) (lf 2214797329)) (node (lf 963883583311200390) (lf 9150449837458353291292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 107758515421220) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473695) (lf 9002920909869565952008) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 972852293551194120) (lf 286725)) (node (lf 6510092321) (lf 837769597188259894) (lf 103361341259824) (lf 6510092321)) (node (lf 5973270597) (lf 8265105201110486532124) (lf 5973270597) (lf 5973270597)) (node (lf 8121032745) (lf 111057050353700) (lf 8121032745) (lf 8121032745))) (node (node (lf 79174032212100) (lf 3244363) (lf 747678905762365460) (lf 79174032212100)) (node (lf 128104447402121) (lf 1117015865977405536) (lf 990900775847247928) (lf 128104447402121)) (node (lf 794641) (lf 7896071250339426730030) (lf 794641) (lf 794641)) (node (lf 7852679219) (lf 105015977410616) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 3416479) (lf 7969939277134040809492) (lf 720655664502898824)) (node (lf 12282388627) (lf 7600923328666862616592) (lf 9003056051943247773766) (lf 12282388627)) (node (lf 6510288983) (lf 8265123235300205346880) (lf 6510288983) (lf 6510288983)) (node (lf 136905775554793) (lf 1098989367538212938) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550643867) (lf 878294296783290396) (lf 115455969345572) (lf 12550643867)) (node (lf 68723839311901) (lf 864793387331960856) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345474265) (lf 972882532000006152) (lf 141302345474265) (lf 141302345474265)) (node (lf 1958111) (lf 1044909887320260616) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3309867) (lf 76969572335628) (lf 1335435)) (node (lf 1315073083908046852) (lf 963877535123947578) (lf 1044946171204288560) (lf 1315073083908046852)) (node (lf 729097) (lf 8855220874082240544808) (lf 729097) (lf 729097)) (node (lf 7449976939) (lf 105014500982822) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 3424599) (lf 909808493555744788) (lf 11476885643)) (node (lf 102816082649227) (lf 963849490866044944) (lf 120953527566392) (lf 102816082649227)) (node (lf 14698569875) (lf 9150666020136072118318) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867109) (lf 1098981670956818492) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013723795) (lf 756683906732064784) (lf 93461709930532) (lf 12013723795)) (node (lf 134153036513428) (lf 9150548910053085855760) (lf 1044956067077619804) (lf 134153036513428)) (node (lf 51133398278219) (lf 9150566958536455831630) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 1044957723592818776) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127537679366701088780) (lf 783718697226534947) (lf 91266713255974) (lf 85837127537679366701088780)) (node (lf 532543) (lf 1080977167783411736) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 1004393985764278284) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 990866690986606600) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 882782497342423052) (lf 10000343173)) (node (lf 100616656707719) (lf 1116998268757737507) (lf 846774590507515954) (lf 100616656707719)) (node (lf 14698504331) (lf 8855301938875533361192) (lf 14698504331) (lf 14698504331)) (node (lf 1639378441600868452) (lf 1004411579963850794) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1187981) (lf 3514795) (lf 990873288056438804) (lf 1187981)) (node (lf 91277957943850287122169870) (lf 9297861653864642740240) (lf 7748524331441874059332) (lf 91277957943850287122169870)) (node (lf 14832836805) (lf 9150512902146787754038) (lf 14832836805) (lf 14832836805)) (node (lf 16980549861) (lf 1044942872669577284) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220755) (lf 981891930814890000) (lf 1098976173398310948) (lf 1220755)) (node (lf 35737953558569) (lf 927827290380009496) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 8855446081551400173658) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 134148204101727) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615890572) (lf 981891932425502760) (lf 990885382684278826) (lf 8117414157133615890572)) (node (lf 106115624304800) (lf 1135039055815114776) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258181) (lf 1004400583371014164) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 74774038904840) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 1044912086612508684) (lf 13355835527)) (node (lf 57727649128487) (lf 981902379597906006) (lf 972880879511109688) (lf 57727649128487)) (node (lf 43435743043599) (lf 9150593959243499175976) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 118760074313776) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3178869) (lf 8117450179329202356244) (lf 11745222791)) (node (lf 35737416572945) (lf 8043564121643404345360) (lf 1044942872938086468) (lf 35737416572945)) (node (lf 1761367) (lf 8265123232001670463546) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1004423676470984774) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 102265520603160) (lf 945863679390810148) (lf 31337759301653)) (node (lf 94902964506261946789871642) (lf 819750793317302296) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980386013) (lf 74773166325768) (lf 16980386013) (lf 16980386013)) (node (lf 1007711) (lf 7231790284410349322248) (lf 1007711) (lf 1007711))) (node (node (lf 1237135) (lf 927837191689322542) (lf 1098976173398310960) (lf 1237135)) (node (lf 1613957) (lf 6863008536317934354460) (lf 1613957) (lf 1613957)) (node (lf 6912794663) (lf 81371108990996) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 882780301003620360) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 9003056017858387312648) (lf 155659)) (node (lf 12953329809) (lf 927848737836482614) (lf 990899676335603760) (lf 12953329809)) (node (lf 860231) (lf 8855446047466539712540) (lf 860231) (lf 860231)) (node (lf 136904835915945) (lf 118753631862820) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92368641532036) (lf 3490127) (lf 8117315071340380995604) (lf 92368641532036)) (node (lf 127554691580040) (lf 1117024662070427760) (lf 972888576092618808) (lf 127554691580040)) (node (lf 1728595) (lf 9298023799943902789678) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 122608834625592) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662154376) (lf 3506559) (lf 8117540251321749930004) (lf 87970662154376)) (node (lf 16308920467) (lf 8855301925681393827856) (lf 972888577434910794) (lf 16308920467)) (node (lf 5973401625) (lf 9150593972437638709312) (lf 5973401625) (lf 5973401625)) (node (lf 136905641238745) (lf 1004421478253002834) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627467) (lf 878304192388087836) (lf 1098997064119549988) (lf 12550627467)) (node (lf 12685107357) (lf 1080966172666970136) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005191840) (lf 990866691188293640) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067577) (lf 747672308692598792) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3457327) (lf 990868890009763852) (lf 1089541)) (node (lf 1315106069256880132) (lf 1116999922454822970) (lf 115455969345584) (lf 1315106069256880132)) (node (lf 1663051) (lf 7600878305864728363048) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1004411579695415334) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559941) (lf 3490139) (lf 1044916484390125588) (lf 15944059559941)) (node (lf 1540266) (lf 1116971880478343184) (lf 7305793462074738245692) (lf 1540266)) (node (lf 133605092909203) (lf 8264979114614571089974) (lf 133605092909203) (lf 133605092909203)) (node (lf 1675407238955417700) (lf 909834889686761540) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14161436819) (lf 878297594512916496) (lf 3758489636) (lf 14161436819)) (node (lf 30239992635415) (lf 9298140877041540218896) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 9298167932724164952142) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 1098997064119607384) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186389) (lf 819747502097350696) (lf 91266713321510) (lf 103914386186389)) (node (lf 1581247) (lf 1008923970718318616) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1004411577950584844) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 7231925392399170682888) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221666949) (lf 3211577) (lf 1098955282677432332) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 1135012670153392192) (lf 7969876243231931924530) (lf 6715398561535624495238)) (node (lf 14832722061) (lf 8265069178910537269288) (lf 14832722061) (lf 14832722061)) (node (lf 7449960495) (lf 1098983323848310826) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171471) (lf 3260771) (lf 7231970434992514236436) (lf 1171471)) (node (lf 131403384971431) (lf 7084306408210998558736) (lf 891820485607211076) (lf 131403384971431)) (node (lf 14564237461) (lf 8855446061760190873654) (lf 14564237461) (lf 14564237461)) (node (lf 2023543) (lf 122608700719172) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 111055640920100) (lf 1237015)) (node (lf 66524279136297) (lf 1116978477548142616) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567305453124927516) (lf 9298239996915272777818) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672121417788) (lf 630578718380752904) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778263) (lf 1080971124227833896) (lf 7969876238833885413418) (lf 778263)) (node (lf 1597507) (lf 7084306414808068325404) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 882786897200971796) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 7453331357280361742344) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 81367081975828) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 1117010368419266646) (lf 1098981670956531768) (lf 31339370061861)) (node (lf 1071978770998051014) (lf 9298275998224501112872) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695729) (lf 14966161456) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1140973581) (lf 3342709) (lf 7453376399873705295892) (lf 1140973581)) (node (lf 11215908654132681310224) (lf 9297942718657935556624) (lf 9002920943954426413126) (lf 11215908654132681310224)) (node (lf 103367511432038939215151126) (lf 9150666026733141884986) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 108864469827654) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846089) (lf 113262784528408) (lf 107759387836452) (lf 48932092846089)) (node (lf 103916399648939) (lf 1008901980485435416) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 105012487651336) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 9002677715489687502856) (lf 2105595) (lf 2105595))) (node (node (lf 1826959) (lf 981880387217866798) (lf 111055640920112) (lf 1826959)) (node (lf 5839052807) (lf 8855256896282189807644) (lf 5839052807) (lf 5839052807)) (node (lf 15638257831) (lf 122606686879780) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 8560181037701221892104) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 666609714423037964) (lf 1204357)) (node (lf 1335331) (lf 1116999922186387510) (lf 945864778902454320) (lf 1335331)) (node (lf 7047012361) (lf 9298239962830412316700) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803241) (lf 12818677796) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3342673) (lf 7969759133148945661972) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 1135043458626453624) (lf 972892974139195448) (lf 10994736874783047434250)) (node (lf 12470404365078690807826) (lf 9298086850338686091310) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880275) (lf 120952655151160) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 107214597963811) (lf 9003001981259928535060) (lf 5570207763)) (node (lf 12685041813) (lf 8043708236831480463376) (lf 1044946171472969802) (lf 12685041813)) (node (lf 66526963769369) (lf 9298276011418640646208) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284696) (lf 115455969452114) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286173) (lf 927848736091652124) (lf 127550597431332) (lf 1286173)) (node (lf 1581245) (lf 981890277923356696) (lf 1581245) (lf 1581245)) (node (lf 876645) (lf 1044957718224109576) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 7231889363602151653384) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 882782497342357516) (lf 4630585349)) (node (lf 56628540153895) (lf 927848738507571264) (lf 118754504278064) (lf 56628540153895)) (node (lf 12175328519692063694914) (lf 9150404808059149271080) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 1004421475300212774) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206980094170578948) (lf 3277149) (lf 8117369114535909539860) (lf 1206980094170578948)) (node (lf 1540236) (lf 6715317483540607893520) (lf 882808888305942588) (lf 1540236)) (node (lf 16443449555) (lf 8043645207327418089526) (lf 16443449555) (lf 16443449555)) (node (lf 16980549875) (lf 945863680263340100) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944596496389) (lf 878304191582781456) (lf 111055640854564) (lf 15944596496389)) (node (lf 93696104730989123407757334) (lf 9150666003643397701648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 8265123247394833252438) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 120953527591004) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682645) (lf 864783491727163427) (lf 7969903258232626429990) (lf 121506840682645)) (node (lf 1581121) (lf 1008926169741606936) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1044912086343999500) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 846751500763332616) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 9002893890470824935436) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 981897981551394894) (lf 9002920932959310135346) (lf 8486322024707295297670)) (node (lf 13557596300) (lf 8265105207707556298792) (lf 13557596300) (lf 13557596300)) (node (lf 16175194347) (lf 107764957872176) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 3178861) (lf 7969840197942238478356) (lf 5301723143)) (node (lf 1071961176664227982) (lf 8855193839290336739344) (lf 945863681135755332) (lf 1071961176664227982)) (node (lf 16443482261) (lf 9298276005921082507318) (lf 16443482261) (lf 16443482261)) (node (lf 7986798679) (lf 909835989198389318) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838675991) (lf 1135014318145765392) (lf 127550328602660) (lf 5838675991)) (node (lf 66524816023577) (lf 837761893560287256) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 9298276029010826690656) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 7969624018563054534664) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319063) (lf 819750800632234030) (lf 9002902914162754109482) (lf 1319063)) (node (lf 680003) (lf 8855193845887406506012) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1004413777510744084) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 8560136001704948105224) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 891794094777729044) (lf 22541666230281)) (node (lf 57728185999397) (lf 1008926176385433690) (lf 972885277557686328) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 8264961095818015064110) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541480) (lf 105015306289202) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2214731789) (lf 3424633) (lf 8560181044298291658772) (lf 2214731789)) (node (lf 11216124835161333628944) (lf 8855256889685120040976) (lf 9002956972751445442630) (lf 11216124835161333628944)) (node (lf 119311441649815) (lf 8043708263219759530048) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 1099000917913403462) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210760) (lf 123156241842200) (lf 990900775847247908) (lf 84628054252200188107210760)) (node (lf 9224227824150620029098) (lf 837769590141796376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 882810539452432392) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 74770549080072) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 1080959579020197934) (lf 127550328602672) (lf 2214830097)) (node (lf 127007486173319) (lf 9150422815860589019164) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 12818251812) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 7969903241739952013320) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 8117234002149041668108) (lf 1204359)) (node (lf 417827) (lf 878307492936286266) (lf 108858899480624) (lf 417827)) (node (lf 7047159877) (lf 7084333443002902364200) (lf 7047159877) (lf 7047159877)) (node (lf 1117020816129425576) (lf 134148203995172) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10403029131) (lf 3277139) (lf 81367618945044) (lf 10403029131)) (node (lf 15772016811) (lf 819734300642705424) (lf 1044953867785797688) (lf 15772016811)) (node (lf 14698602707) (lf 9150566940944269787182) (lf 14698602707) (lf 14698602707)) (node (lf 16309182643) (lf 134153237332024) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 107212047581200) (lf 91263223513124) (lf 10134659219)) (node (lf 12617924756) (lf 9298086833846011674640) (lf 990910672525819992) (lf 12617924756)) (node (lf 136904298930391) (lf 9150548944137946316878) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056315) (lf 990910678095855704) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 1080971123422527516) (lf 882796790993518630) (lf 51129237020685)) (node (lf 16980123837) (lf 1135012667535654936) (lf 16980123837) (lf 16980123837)) (node (lf 942187) (lf 1098953083654496264) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 891787497708060680) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 1044912086343614476) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 1098999263142838320) (lf 88859811120682653817520134)) (node (lf 14698537163) (lf 9297996775047603634216) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 1099000915765919782) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155211) (lf 3375457) (lf 891794094777892884) (lf 1155211)) (node (lf 61026184060971) (lf 8043483056850111528976) (lf 8117513251714218213436) (lf 61026184060971)) (node (lf 14832787605) (lf 9298023804341949300790) (lf 14832787605) (lf 14832787605)) (node (lf 16980582645) (lf 972885278027612228) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243008891726479364) (lf 927848735286345744) (lf 127550328537124) (lf 1243008891726479364)) (node (lf 1107989974220161190) (lf 783712100156669976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 8855446079352376918102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 127558314983528) (lf 2072701) (lf 2072701))) (node (node (lf 8117288054694580748428) (lf 927833893154439208) (lf 9002983976757023670310) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 1080987063388209176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 105013292859412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 945830694041878536) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 8117540246923703418892) (lf 10134560903)) (node (lf 22542605918217) (lf 1080977173353726030) (lf 882808885621522488) (lf 22542605918217)) (node (lf 1695823) (lf 8855419032465845207080) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 122608834625584) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3309933) (lf 7305793440084505690132) (lf 11745239183)) (node (lf 62125695688745) (lf 6862972500923845558288) (lf 972885278900027460) (lf 62125695688745)) (node (lf 1098999269854691476) (lf 8265006138411358617658) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16712130791) (lf 972886383981690950) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 107213658325016) (lf 990895278289027108) (lf 12282159239)) (node (lf 11511308769138242289688) (lf 1008898681950502936) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14832853149) (lf 860268901815189512) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609204125884) (lf 666607514057605128) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269911) (lf 864786790262095907) (lf 9002983978956046925866) (lf 1269911)) (node (lf 1728707) (lf 7600842270470639566876) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 972858889748545556) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7748515291257270468616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79790579942186610048679940) (lf 3375433) (lf 990873288056274964) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 1135026965952036954) (lf 1098986069003108408) (lf 57727649128457)) (node (lf 7584096335) (lf 8264979110216524578862) (lf 7584096335) (lf 7584096335)) (node (lf 17181843688) (lf 945860937054306354) (lf 17181843688) (lf 17181843688))) (node (node (lf 82208726765350394861289480) (lf 3187075) (lf 7969903248337021779988) (lf 82208726765350394861289480)) (node (lf 11289920815357227327522) (lf 8264979093723850162192) (lf 8560280150977884684358) (lf 11289920815357227327522)) (node (lf 9076798002144061571222) (lf 9298086860234290741312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 1004421477716131914) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959644171) (lf 136352529055768) (lf 972888576092618788) (lf 3959644171)) (node (lf 1548349) (lf 1008906378532012056) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 1004413776705437704) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 909801896485879816) (lf 2056383) (lf 2056383))) (node (node (lf 4362346521) (lf 1116988373153112110) (lf 891816085010481200) (lf 4362346521)) (node (lf 1035941177349128326) (lf 8043708243428550230044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 108864469516324) (lf 8121032805) (lf 8121032805)) (node (lf 3490079) (lf 945830695786921992) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p36884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c4de542586b20d544b654198ee21de43ab4cbd997a5062a11c3df07b21382a10c7a30eb1507e5ce8381172127464e88a4d06a625faa0ec5710f3e161446d83c0a8370f7431c85be86f30ec41bc482990be20a265eccbd06a60d2461b4cbd98920d3465e541997062d8c1a38b9c810b006c0118084a82f018412a54158bee17cc3c5437785360dda180c21f0601504e1728c8ca8231cc41bc47c7917a1f1aa07c9c112de0d4c51b540d808e022aa05c34302be022aa04c3db0bda0ffaa03c2210bde0942a02c0d105910dee1d8837aa8070824061810a85af0ed416b540185a64ffe33286610b7d0f363d983cca7fb208c3e553fba7f63e6407a9034a7f703e407d8f4ea7f3427c7cc816b23e54fde01e83e2a7eb087404d829887c717341f14877917a21da9f9c117007e4dfc9f8d37502791f8645e87e08fc7217c3f153ef8b4a169c39e53438bf24d0a9f6c7b30b214fae3d9821307950b1e32683ad05ca034416353e981be042a9f3c7a707954f963ca83bea7c7025c9c548d58b9623529f0c5cf0c5a087404b938d052e208c40153df8ce23e729eec687022a04f4180810f0fb54f6e9d087a10f154f661ed857f0afa100a2c9c7b30b254f5e0b7816b217920ee04d8296821f23fc41d4109821e076408453d585be0ba457045938af2084c2c953d381c2041a9e8d3d10ba6173c97553d1a2de172c8b853cf825e12c219ac3ab06690c46016815b06220d02415c90d10554f360ed81ed020d4f2e46087ef920e1fba9dfc51726bd4e86396872b0b7d4e7e318866884a70884129534384424d0a9cac3af0f5a0f329c8c3af07994e3e0be852c88e715fc0758472a70f1ccc252853c91b721a4462c8c711891f16394818306d5071e2bd83b10e761e2a0e2c1c503aa071a3e1c5a1271e1912116c5c904591efe40289010f891eee32e867a8e3b170438e929f0bb2454c93b8219008608bc40587c310ee1c7494f85d924ee0f448a9804327291c763df8fc122a609e49e5939f251e1704950862b0456201c3dd88db0e3a4e1c31f471d8f7e3f048a982792796170438e92a10456201c3dd87cf273e4a3c9d092a30e864a749df8099272202ca9dcc219100608b238ec7bf27723f0238cc71d0ee21c629e5c03522a54f263d18756a73f1efc7e093a1254617049cf927722a64a8413c844b253a1d0c336822b278f190c9e2d3a9100d4f0e31e859f0d5d4eee452890d0fc94ee62119276a74f1d0c322538b806203d405947bf8f7e4a829c4c27304551efe8a987bf274217ec2ee938b27114e762d0938f91ae23fc465538b8c564e2a9c4c7bf251e028c82580ab239618b410c85c1271e4e2440352498cde19023dfd3a125464e9c2d585a922a64e7c93b8049005a49249ce87bea4931a143439297025e49223dfd1532776431401f93a1254608642e0822d10121efc47588070f76236c9cf927727724a829e0c7430d5d4efe228904aa77b03b404353bba2a64e8495193a70b5616a49cf9277009200b409192490d0e170495093bd277608a610c8228a77b4e748a9538d84324e329ddc80710121eec3df88db11d64ee63578743253a112c94793b78cda4ed63158640a73f454c02182190b824ecc43b87c310164e7a9d9c3d107c54ec63168640a75f1d1432153ad8c8a4eae43993a991e2236a9d3c063274b103c94253a38e8a1aba9d0c5db083649da9cfc22d273b09cc8f9539b8f7e23ac35753998dda058c1a0539788364a7a9cac5c107c54e4e10c822ea7131eec46d9388a72303cc8f9538fa2a64e3601d822ea7174a842ec929f0b82168c04883d50cda4e2c320934908754e2e014801d08be11841ff9284a71319049c3c66f23e54e1600e8015010d220e44188ff10054e0e2e8804107c54e0608b813ea6ff174c117537d8dda058c27f537b83f6074c2c287f7121a22fa9bcc3d70d0a045c24d5377827e4dd640487df91c61f7a9b9c88311fe1f2a9b8c7070e161e2a9b7c19f01714db60ab86d126d705dc9b4c70326cf1fac46388faa6cb196c33d536383b2075c16b878106854d8632e82d6a6bf0eac0aa86d3066e1c0c047c847121a23ca046c08f0026023233fc5790b25191e38487110f15190e32385970c8519e633c87730cfd4d763158644a6b711348105355800e00149aa411f8242047c0f85359907623fc47344738cce11ca9abc3b505a91d7e2bf866708ed1d763ae876f0ebd4d36004800326994d563438300a6a715fc239535191fe220a411c8ff10454d3e00380030c5a0a5a46ac7450c89227e3df889e8f731ee446a48418f7e21029a6c62b08754d2e44388f11139204640889011079222e4458826a693220c47f88d6a68f240440842d1876a0b42445c7c3111520fe3cb86fe901f23fc4074825907e23c441247d791ca1f5a9a2c15d02c200b20adc15f02b600b21e5c3af07954d0e0368254a68315ec21f8472a67f214c486890287830e9c1e0533d8102020c01652ab8ce619c4955533b8eea1dcc1ed83dd08ed4ce611080230b62095a115c21904554cde3bb876f030e0de299ad335148a24ec17289e4a66b4cd44fc82e1129d4b1617182ed15bd481e90386710cda4812903d2070ce64b1299ac2e305da24ba999c06500d207c2998c2e305da2bb27a4d3311e9200c401a90129e934cc47af803b1e914cc60198039007e3d2a997c207077d) (ReplayFast.packedGroup 6 0x7540ec94b4a99f1deca48415382a6054418088410f79533614994b182f60e14a5854cb82aa05da9f3c20f27cd53263ea88e0a98f1b943c546998d321e2aa62c77305ad52de0c394b6a987018c04354c18c6e0aa22abc72f0aae1d6aa5fc803272552f60bd8381035552ee1c387950781194e1c28652a9730a6c3b7877306f60784a4854b7853652d6a48877b06f552ce0bd94b18e4e0db2a57c7af0b2152b63d79400a9571e541e094a98e9e529e4718862a94b217c29554a38f464d92a50c4a70059527e0388231051952763d2856728ad030604180c1021151561df945502ed526e0ad8342a9331cec2a0549787d61b6c36cc15909e1194e393817b0752152c3c981fb0ae222fc46088530fde238c1b6836b035206ac3a7874d271e025c3168687022a190446b8823021e232c14b83010db2194c46754958f5e1584a2b549381be524614d9356a91f112422b548d8fea2422a45c2a90561522614982b0a90f037ca01548580c2094aa41c5ef04a552060ab8176a8ff159c2c85401841a5002a3ec5ed08dd51ee0be854928f31c9429654778b9e51d6a259473a78a1912a38c0c50412519aa37c43f08e551b60c9873b0a7d51ae063810aa8d307e43ce83c0a8cf038408554658f3e0f02a31c6c70ead51869e581aaa8bf05f40d5545d81be513aa2dc5d70c3d514e3cf9452a8b3031c22e5457842216423f3c7ef0fcd51563f58868a8a70d4c436545181be0a6ca27c65d26ad51063339356a87b17bca0b54278bb217b430f5425913e21d2a05c7250a55501647188c0879b0ebc1e654018ad21642414c82910014fce02e805f03e11ffe00887fea7db074c46853e58cb611d2475c72511d54f7689985d122854f563c993c18a9616129dfc15726f54e9e32e82d290bb2174464538f8e9a172c3a7431187660c429bdc57126f50b5611082d4a7130ecca05537f876a50029b7c21f27b94db6288936ca6c70884a1e535f80724dba997c35126bd32f62e593c093a3172c9d3491186a24efa487c3b128812436a1289d092170eb4a024377876a0dda483d4271979241617593d4920315e49f648ff874e4f9247cc21927e50f8e1e883e2907718bc41d48f18f6219ea475c573271d23960ed9362918f00fc9bf48bd8ba64e4a116c219045922be2e4938885fb087c17e42278432089a1e1c3a707850a6610e8298852f087414b433787560cda11fc21b047d08ee10d823a847b086c11e4239843608e2164c3ad05910b161d682c488770f5421d436987520da2165c3ad05950c0e10f830285ff087c17f486d874e4cba1dfc3a7077d0ef61d383bc89330f5c24c43f187a60fc224ac3d7092912761eb849c892f0f5c24b452d8ae614b23fdc86d0ff521ae436886a90bb21b442e484d90da21320e9c8c703a51fce46387f2911f231c447485f918e22ba3ecc8c70fb11fae46387ea9073217c41c480d90be20323eac85f0fa91f2642f87c8908b217c4224011917a004245cc8bd1171225645e88948fa722f43e948a1917a2282417c8e5105d207e472881e914f23e4453488191f22202471c907120922b648388ac90ab241c42a48cf921a233a3e0c90d0f8122ae48688aa914b24344524853921a214a423c90d108d234e47188ea916f238c45b485191c6214245ac8f11169221e4788886906b23c441a47cf91e21f3a448c9011121213e480884e9067240441948cb91fe232a3dbc8ff0f6d226647f88988edb24443b648d1921e1db2467c90b0ed9168646785a0919b23342d048cb91961682400c8d30b411ffe46885a083a71ffc0e947fd8ffa074a3fdc80103a51fde3fd81d28f831fdc0e940118f8200423dec7bd00211ede3db8010845f08642e5822e86cf0ea41b3436b87520daa1b6c3a906d914ae2b9852a89df15d427744f18aea13c2234c57708d110e61ea8438887b0f5421e443787aa10da24dc3d7093516162b88584a86f081ca1b43cd84260f32a0bc221282d506e111941aa8230ec4a0853f58c5e4fd2a26c20f27d14f3e34f93cea7070f449c1544b8b9e4e323e2c3a90f894e1e2bd9386a6c30ed49b042d3876a0b4a16cc3b505b111de2bf84768a7315ec29c444987ba1122238c57f08e111be2bf846e88eb15fc23a433f87660cfa1a1c3b306850d161d9834486fb0ec41be437587620dd212ac22104a90946110825084af088412b44b187be12c2127c221049d10061ed84008a0715f428145018afa140227fc57d09fd0cf61d9833c86830ecc1a04315844a0c52154c22305510ffe1ed83fe87f70f6c1fd43fd87b60ff227dc57d09f513f62be84fc87930ebc1e443c7875e0f1a2c7c5790b1d4d0632d93408a8315ec2a0453d8af614f229dc57b0a7514fe2bd853e8b1b15e42c6458b8af2162a2c8c5790b21100e1ed8402a6fb15f49be539987664e62a24c175288f230c3f4c8f90fd10b5612782550be60b52a22d1430e8644f23fcc7f903a5207647c881c909323e442454438cba19daa20c29b06e950fe3f088eca87b0194a1d8252880701b42fc8402a877039c071802ca87316c40118252a86f15c43cf8584a86b0ed406f9360a86707e41c0943182f606a2a17c0db03e11fd643687f4a83b081ca0e542d8bde187aa15c6590cae16faa14c8c311ef23e447b5427a84e50a45ac834b16a950a61ab83511859509e1ac834f06aa2de2a12d42512be)) (q (ReplayFast.packedGroup 6 0x104475455f39bda56ac2678edf1af70ecc6f683b5280e0a1cad58d7b081a361aaf8c7432b513b7e20884271dbd579e6f683b3076a501c14395ab1bfe3594af38dfb099e1054706558d9bda17bcac684cf0bb21e243bb87850cf6136438b8618abc71d24ad44e779d3e0c6c73b558dabe237b41d983b50bde095c00e940704b20a1c6fd8d771d12395c7688035063639ec113880b100e1f4c9d4831d1d420ee4af182b72b1a0ec41d780c72be603ec57e55f387620ed41b183851c820aa43128ecb0b9e1912ac6c3b1076a0ebc5f88bdd018e0d8c55d8e4105ca0aa4312958d1d95578e0cb95e3019a36aaaf1c0f32bc602d2af8c41d1bda0ecc1da9407050e56acaf7c4051af557b62da82a8abd71c3c30c55e9822e0ec41d98e27062a1a5478c55e788163592af2c115022e37d47138e08abc7025c04c8e412b963aba9fac3b3076a501c1438d732b56102c74648298c5e20a49fa55e18f721822aefc3b1076657760918314abb74d9c0ba55d991a61ab2aebc66f1cad575615482aeaba7028415455d1812e02caae7c5ad04ad573643c880d0459572e1d883b52b9318e405582a8ab8f00d41164e7f8d0e1a1474084b51cfd57164018228ab871f8409f55c18c5e10eaadfc035006636faadec5171a6d56ee08b95b98d0a1262acdc5c52b3556de2858d48ab6b144428b8b22964f2c9c557850b166556ce2bb80d903a556c654f834b15454dd608a9374ab371a1cacd55af9142202aad6c591098e19faad5c3b3076a38f62fc806d04ad388601f816926e937b66f68e3d0b9e3882ad4c5cf27264f149ae55a7808617549d98879101a4e4aad2c8031016201c9a887d3275210ec05984830c81565e04c9596ab4713ccad0c0630801567e04d862f0879567643b93b2ab371bcc356559990961fac0ba559790161f4c05b559590121aae46986aa837b06f422881c09c4f0ec41d98e23825e1a7c18a4e219bda389c711826f0452201c9d48e212b2538c60569488997f32fc1a88b9e9c4318b47188e208c7f4ea431f55938ce21902ac8c2272b1f1f3c05948258006001414c8825060556362e78640ab17344c1a88cbaa87f04f4a1f86acab13170c9244e3187620ed4312862b055202ac71847cf8f9e201aabed57d04554dd609e93750459561e320859b0c11561601f813d26ea08aaac1c5ed08015606346811d093155fe9c9957d8d5a55ee4698808aaf30ecc1da8061049d13be28884eeaaef0ea439388ceaa1707640f0950aaaeb211c43055718b5e0ffcab85573844608841695571895e140a34cc69d0d3155be65c848715e155b6393874eaad70c3c0988693064953ae016943b29d555a601f8226aacb1ebca2b4cdda6ae0b5c14f82450b7d336e3b8850085670acc2b08cde99b307649a942b389a6156435d86cd05662bf466c848b19c133662b68bf10d76287c50e86cd2856150c26484d3097a1b142ac82b315fa33740be8ce319b231f41d680d10cf61dc45c387990a2e4dec0a7815709fe336a66cc4d30ab21aec36682b315fa0dfc15b844f08e6120466c42b386fe031cab286790566115ca0d8639015617b422494ff0551559e2c294290e0955962428ce08f7f1efc115556383261cec29e54058f265012ab0c7ab0e2d037606d80dd005951fe3d2947eaabf05ec393836aaab7159caad555d84262402aadc7a5072a1d6aaacc20f2729555e2a581aa89df055c36884eeaaab48742059210aaa70be43518326aaa309d489f554faa9e55448ab827123ed554613f8279225d553e7cc8fc504e63dda42ec54b296621742c2484d909a2322aa6c15b005a0c1c1a0430b86160de2aa5c0c72899552625b8502aa8f083c1cb83c6aa371214a8d5545890a11e46015543890a353aa30c1fb02fa151ca308584aa830d440aa86d3066d54fe6a08bc10a1a2eba6a0c50f0a323502a9ec5150a262d3aa9ac5152a6954ee0b18502aa7315145a85537840205daa9ac5131767141c5d9412d8da21bfa094c12d025207c2a99cc3d18da52cc5eb55318092022aa97c49f09f554b600a801d011554ae10795298f624e421cdc39b27cd549e1cd83c89a63549c23e84891a61549e59b847b163954963d89364aa470624222853ea99701e4a655521979215145dd551f88f634b2a8ecd532a3711e469854ff8cce03ac23a415982b253fa42ac85510c551961039464aa33214c1b655178c465456599847d1a59188e24384791639188631085a30c45544e073824b05ad544624f84feaa03199ca80550f8e4a1d3aa76d4ed035106160238086828b06140a281beaa1b055c0e9550b819a06f2a84c1630a0150162c294050e99541e25884e2aa0b50ec16b54fda9fa127c3bc853caa070f7c1ee853aaa0303ac16b54ff8db60cd2a7ec49f0a7613fc2239344a9f710fca7b47e78fce0692a7cc1590db64fb2a7bc76f0ee653d629f94f383c24d4aa78c7270e4a33a2a77d3910ee21dcca71548da91a06aaa76c7f310b553ae14e9356a9cf0db4296d4e70a5953a61d488530f820dac0a782f90681539e42f885aa9cb078429f54e384820b5c0f38342a9c3127c9be54b98bf201b42005441871652e2413c0eb288100460088826a9bf0834a5753d3818a4f4aa6ed4050b09536e0f0810ca9b31fbc0d554d783260de2a6ac3c103561fcc43454d38f5e1eeaa68c7a30f7552e6a5c829b0796) (q (ReplayFast.packedGroup 6 0x211440042b3802237ec1598df68c8b0ec41d983af195a32c41c38be685673af4159435b8a4e126a159cdf50c8a36fc1598d5f065a1a0c70e887306b63822439c6871abe0cb41d983af023a0c04421810f1142239c24d86af0d5a1bdc1ab8e0d0296132c5f485491c211a0e6af832d098a13447048e0d0d1a047418088431142143c24c42b39b7e357c19682b3023a3824262835b9c3a1ddc0ed83b30f0a12fc25c8e110b22383438b86f70b063342159cdbf1b460d6c15986831c390ace6af832d0d0e0aca1adcd5f065a00043418e1d26aa20f49a3884f1be6098c11c835b05760ee46f882ab1bf11a0e26884191c1919166fa8da3018e368c6af832d0d0601146f98b790c8a21ca5bcc6831abe37cc131804100a6018c6ff85e7047e567440b487387660ed41d78b7916ce0b8454f46839abe37cc131823107663594144816916a90bc611d859d06010ace180959d108500461d883b305e23c646fd8da30022387418d8695063236fc18a8df71bf23ba400b801f056637c43418df31abe0ec41da83af05760ee463e8bdd070a1b2c64746839b7e37dc6fc82b31be2030c6fb8dbf1abe0ed41d786451be60aec1dc8b688c8b05a40438d64856701041d883af1dae385c6f9862507724ecc43c88730fc64ea409f864503420e141598e1080230bc46fd8f191b460044aef8dbf00820ec41d983150222389c70486851e821ab49c18e1710f2393c3f1813f027a07d43418df68023385c2da8ed71be2389c70486851abe18b4008800f2bca36fc18b8df90e8a1abc473882327460a5a008c5b51dae37c43168e271c121a140088dbf062e37e43a286af11d24ea446a40119c4e38243428ea511da1abc2da8ed71be20c3c2dd82251abe08c41da87431c2237dc6f98263057602fc00880451aca0a240b48b528023357c76b8df1057601041e8821b005a014c6c3809b002220ea9d1c2bb1be53d0675288ec9e77203c11e4f1985e237ec75ec5cd1c2d0bc66af82f10baa174c768831906363a247508dcd04ba00fc774956910161f8409e813f02da068475e84c91d853c0612d8e6a917b3a3445e8d5e9ddf4ecc754d3ab0c813666043828885e336641788d5f00863aa2774c1112bd11a0e3518e2705f20ec41d983af06a20d5c656817b09c6150c0d587ed10a60dacaaf86830d5d3b7e0f681db021536661788d991d193a9643b93829d1b010c74f4d999abe096c72942f185e236ac6cc8dcc9cef096c72b4da980ae05a403f4d999cae36a47208ed71d9618946af825b1b31393e34293a29b53357c72b825b007e389c75a822b1012234c40587e110062264411811704360a4c15d883b1d5e36a434293810d5e126c2a4844f1d8536a67688d8d86320aba178cd8d2bbe16d418b82f11b563b5c15742f19abe010c17888ef101a08ac45ec25b04ba394a178c0431abe0bc47548da885e30c5caef85a70b6a16bc18d82f91d1a1bbc76b88bd05e136761a5835716cd22f60218d9d11790bc60218d5f1e8239dc7528e4f04ba08ac40388350c3219ac73883b905760bc276bc3b1076a574a746c0431abe3a34754c25d1d3f36741154e8dabbe1a0417c86ad1ced37b637a86ac9b1b37b46c64e4b8d021ab26f6c0431abe09841168d9dab3a202a6c6cd5f04c208a440287b91d96575c6af85e504c217ec11887890eee0ebc3048d8d1da20c647508e890cee395c14583b9188d364e72082bb1cad363637a8e889b030264293843c9abf357c6c0840f1bda56ac7774d819abe37b4ad58d8d1b3a572c6c0862d1b25391640682289b03357c3368d810b9238126cecd811abe17246f695ab1b3a3b5c336862b1c0b08a46f4d3c50c8136366af8d811bda096413982791b1936762078d5e9b27103c7224d8daaf235ba6afcd811abe37b46c9957904b239ac79d85cf1b1a366611488072752564a6c9cd5f1b26357c6f695ab08223ba26c6c62d0c56392cae58f009b0f113c7024d819abe384c6f695ab081e37fa6bdc061030935de3e59351087535ce17282ed16d1357e6f695ab07660ed4a0382871abe37fc2088d649abf56346f683b3076a501c12c82871abe089c6f6958d07660ed4a038d770ba635cc2e785d5050e357cad5880b1bd236626b9c3b3076a501c1438d8d1ae535de1d98ded076a501c143958d1abe09646bb822a9abf00fcadf8d5e9aef35ecac68ded07660ed4a03828710161f8443b8e8d1abe00fc6ce8d5f1ae64ecc6bb84cd0982361c6c08dd382da374a746c41d1bda56346bd880b1b1a56fcad58de99d521f8476f84cd096a37a478c81691ba7045c09e4d8dab563a3474f93f51d1210542668e909af756341d98ded076a501c12c8d7b2b7e08acac68d7b101621dc6c68ded2b564e0c2058dd29b1b20244698d8d2bea35ea6c6c6a31bda17bc3c487770f0a17646c684c70e2e39fe33d86189b1b1a8cac68d8d064a389c26f4d8d876637b41da81e90bde095c00f95ab07621e1428284b50a06363437786ad0d020c5473f4d8d8eee076c2c885229af756346f683b3076a501c12c82871abe00fc11588031016202444c87e110ee234c9c18d771af612d42638d811b1a1a1408b93810d5e152424d558d876637b41da9407050e56acaf9958d2bde35daac6d58d2bce174c1d98ded076a501c12c80350456579c01a95f32b1a174c4058877276657d66f695ab1d53) (ReplayFast.packedGroup 6 0x100c75640d789261df408387750f061c4c2188eb31daa3b0437985c71c5a035c7608dc78af215f42bd8d3b1a92142c5dd40d78bca086c37985c507aa149c75c8d9101ae1a0470445c79d8215f42bf840308263ab2218c77d020e10c42e386f50de63a526e1c57d0afe38dc2018ee2886310c40834db98afa15fc71f84031ded171e2e38431883e3cc206bc5790afa15fc2188d2d1a3e142c06b4d918afa15ecac645c7807a171c9d9887511a6136c2e3857d0af6049472584b0892736442494d9780c650326c8c107099e3c8c21584131b2213b47734d418afa15fc2f285e31c72100c773477d820e1df46f08dd70132365c44c8dc30b9200ec6a0880b0fa621dc05b93b3034637446e584c10632376c6038dc69b2f200c6e18d418b924e32603c52717cd1df626c8493815a116a0f2c74926b9041e08381e51e4e0e962bc857d0d8a148a0f2c1e509263b220f2c107074a1e1c3ba84d30982133426c8f351e2a3c9c6f2816b1b2e13b477684e903ca113478186750a4e56720f2c10709823c542668f27074a13646f2816b1b2e13b477684e909a63cd42bc857d03ba07946dc81bf033e145460341079e8a1e1c3be87750af215ecaeb8ec9020e350479384511e6a12d478a844d1e063cfc3ab86750a4e1d0c726d5431a95350608395d71d923d143be87750af215f46a084511d35350628783a4820f575c7648f45074a041c7268f270a1e3d14aeb8ec9020e393479387830eea1c4cadb8d411e061df42bc857d08963a6e79a8f3f0eae160c3a18d429a8313b477683a51d363cd425d8f1509d211842be857f1a82347a74dc3a50a4e3c542618de502da3a6a726c4ed1dda36e42be81dd03ca15ec2bf84c7096a133c79a8f151bca06fc0cf8e4d1e06149c5ff83eb1809393625a8f15098e3cd42488e4d1e7e18b475e4107abae3b24aec87750f063c9c3898d971b720e940f785790afa077408380f5164d57666cb95d91e6a36e40f7857903ba07942bf84cf1bca06fc0cf810701ea2af423c8ac0abb30e9426384d51e4e05ac6f255d789263c9cadec7750af215f43c195b4a8531e642c294290e0556de1d287750af215f43c1857b1e4e1c4cade95b71a7556f62bc857d0af61444ade544982ae08042858793289216129ecc5790afa3a0e35686ef0a4538ee315889d113e221c43a843d00060f8a6ffc06327b12ef602b87b6975f18ac293843689db15f42bf957889d74e6c43a4493abae101c77644918af615fc233c0ab0c7211221d2c3a509223c9c26584c7096613246f28ec91e2a3d1408b80411bfe4e0a232c4ed09d6119c23293ec892314141d28baf0afa15fc74183d909aa134c25d8451089637947a28bbd1e2a36e479f8f0309220f5c24984e90072026431585cb1dda100c1fd83fd1c76177c029821b0ffd3a0e5d785072bb112462be857b09221a1c78a93cf1d055766aec87830a0a1dd43898baf0af214345e055d99d920e945d784bd1e2a13a477695d78afa15fc21083fd00c6365a06bc5790afe575a06ac0d501ae1edaaebcba50a122ea25dec5790af62edc5d787750f063c9c3898bbcab7f529c3a555218afa15ec6d74bbd8a122eea1d2c77d0eea0e943ab8bbc849309242df4bbd9e6a15e42bd8b4903ba07940a580cd037d0e9679a85790af60e943658b49969254845db854b177954862a3854917850e9674d8f3503ba07941d2814b03810e960f587830af60e9418c8399068254845be8b9706961b145dd55218af215eca908b9916fe0d2c3628bc0aa4315145cf8b8506961b14a9055b58e2a148a6ffcdff10f156ae68d847b1a7d569623c8d1cab3b15e42be857b0afe34dc69c847f1a312ebe3c387750cfa15fc2be8ba10af22ebc23f8bb09b1715e42be8d8b0a1a144c28c8bae9b173c9c2148d8a9a831bbc2bc857d0a2e3502ac9c0610115563609284b09b5f0f7c9e74da79b5e100c6d3557980c60ff23a8c7930ea154e636881570f360d5c1e188650fd2229c47b817729ab13c420b8702a9670e1c1c28b86a82318ac777c5cd1ddd1a2e345872706054fd6110828a87230e44a084b49969254e45a553f18f56515a593d5b5164d4e8e02d823ca6ab167c24d4f41a8963c6604c862b2b493ba609f8ed78fbe1f42761c219101a231a75ec9d111ba234c75ac6851979210e5f388a110853a9639785389d4303d405c4e778572393e15882b7071a0aa270ec099016510ee04c862b0875385ea598e118f2a21541df4e09abb216826ffc7e3027937e69f8944a9be31b243ac4dcd8dda54ea412c03b006a3d4a150c2a1031e0dd2178c11d06060bc49c94299904a166411488031046043c14c482585fe20944208809044d36ae11e82f3106a204a6d1d4252765364e12d822a85fb08ac11f934710090a6617f82fd0b3e003c14c48bd901621dc02185d5276508de11b82b30baa22f211bc2b30022357c73d8dab1b9a08dc6af8e77022a00fc6d18ed11b263a8411381151006202c08787e1060204fc34681a11d6a12f47614d93807e04546af8d930475368e2e9868704560c04178c10f100508ee1788803045616642ca8301102208ea178c80f021e0bc26c9c2ab1b2508de1968e88846b086c11a82370ffd361ea5d87c110c132c60fc94d497cf04745f34be98baa010c9c94be78d1a126a5bcd5b311a121ce43588fc908b234c46e46838606)))) (q (q (ReplayFast.packedGroup 6 0x1e2a19ac6d30669391e050809d26ad38fe0c4853c9c7308342c64e379c6e121c23e8d229c6f2cac23c8b169c6b01240434e338f021dec350942a9c5f16c42d486189c431ccc7104e2d80d60ff2714ce29083a10449644e299fd610147f04e2583be075c0df4e21831212ac2af853c9c37007c0ae957096372c6c70d847d091234aa70dcb1b163211ec5984e098c62112258dc487090a11e458d4e038be20ffa6ffc06703e137be12383429bcb09ec14095509bc311f467c4ddb88fa330a6e8cdd101ea03ec81d4dd19eae03e47d24dcb9ba2376c6e5840f1fc9376e6ed8dd1883a37426edcdcb1fb9375e202841b260d37562f2823c9ba74b3c96887432595374621484112599372e20d84051fdd370e6af82611e0136e66af825f04b635ba6d3c1ff02e93646a9d8163096e14024b9c5470b0925c64b889730b7d362e0fc820303fe2a62096c509025922d645a889c9b03081c0ff8bc09aff197c2df4d7d8aaa10fc6b5d4fb0b2207540ec853f0ef64d4a109c2130f66163a6b1c7730ef61d5a6a7c211021535060708bb3841e51aa3c1c20927a518be36287188bc707ec0d4459583f606aa2bdc1f9297913b606980d50f9602ca249c34b06922f02096c79902591246343830086b7045c1ad4403913212621ebc03f26ee08aa1d2c8a511e507ae29393551b01001e20780070afa15fc6b14007874a372c0f58db90d0a001c6b5803504f217242bc857d0856370c115880911a63a0a0f5c0071ad617ec0f5849309a210ac6e141eb800e35ac13c81eb1c42369a1d2c0071ad600d413c857d0af617ec1ef93cf08060e946dc84c5096e124c9ba816b1b850e962be857b07be4f3c20180071ad609e4ae3880911a6566c6e186870b924f620f5c117022a07ac6e5869f0805001e27680070836109475684cd1b8507ae2be857b0222045c2588dca800f07ac2d88db9074a13b400343a58afa15ec34286871b964f3c20140079c06086471780611b7217140f585b30b6216bc2d683a50bf612442f18007092616546c580471b22353c6e58ed907ae232c3178e47014200b40918d410805178e7018db90b8a00fc6d386f504ee55f2248c8e70b8a37b46d341eb9bfe380c0f584031b4e09dc2e482192a42372c1eb8dff074a17ec2488e4708363ab43c18d8b089a3b6431785e309260c6c6dc8685119657123c1cdff08363ab40f584031b4e09dc2e495211b9617ec003803b0456202c40487e111a6374c6e184cd1b721bd4457449183d6100c6ff8e2f00c208842fd8491000e124c6c580470246028401683d908363ab2248cdff09223b646d382770b9200fc115880b10ee178c9d98eac8bc707ac20195211b96369c01f82770b9208ac40587e11ba6370c6ff85e3099a1a146dc45e384ee172401f822b10060864a908dcb07ae0e945d941eb9bfe38bc03083a50f0e07bc0f5878305f2369c1a0825504ae096470193570b92178c6dc8d7d022a00fc115880b0fc235fc6e5868d1a83087c6a04d7f896e04f40b68dc29afb380c2e48259043e0e942fd8493098a372c3468d4189223b641ea822910062ece465862b1de5178e72f8da70f0e1dd42bc87830afe17ec35186f50e2a19f4339951c8b8f319423c8c508b2b09cc72f44038afa15fc2014431aaf608aa1d2c5e50bc637446e58da70bf62ecc6bf82770926001c6c583a51b8616542ce841f086211342e384d91b7235f447388ef1132203411580050936149c2288d409ba317ec5d984930bca178c1d28dc30986107c21844039cfa100c7124bb3874a178c2f28dc31b4e05b43c185fb0eea1c6c37c8579178215f45d94dcb8afa15fc71a84031db90e963ba85790afa1e0c2fd83a52b6935f62ca859d1bd935ae2be857f1afa100c6b54da78afa15fc74784031c51362e2be857f1b4d35fe2be857f1afd361603095309a9f15ec2bf80a30891035e06b8c168d531d0c3544a8d857636aa457c6850d59035e6a785471aa9001e0038491001302b4158400781ae124c0038a8d020e08642e4803b0efa202c43b84d50996002475988af1d9d2a3606b8493000e00ec08385c904323984737944b115f18ac25f84d509ae362a3bec03b115d002620f877c800f035c2498a8d020e00c401e84bf1b96001c6c284ed081e3b72003c4d50b8600f400480071d66396c218862b2492235c465868509ae3b526e5c4d51d9d2a365468e1a9b8f043c17f4a8d8926035c0838a8d09aa135c7848e751daa19bca084a8d820e035c24984d509962a343158eb3083e3bfa546c0d70926135408385c3097e2a3477c8e611d660f5c3378ea927ed2a363c186a30eea035c24984cb0e2613543c38677020e12fc1ea8a8d0cda5042546c5c31d7210c47608e5b0d0a1bcc924866f11ae2a344654d8b87aa200c405887727663ae476a84310d0a232a6bfc5e50bc6358e6f784031c051df69d98ec081af035c249c107081e375427684291ac5035e3be849301ae35fc6c584cf0986041c3ba87830e26372c2618dc70a4e10ac2098d8509da3b726e5c5790af615fc78785271a9211e46934d8b89261df406b8d7f0986041c2678dcb0de6041c6c584ed081e3b8a6e5c5790afa15ec7988f1d0a4e144c2868d369aff041c6bf84cf1dfd35fe21584131afe13b476c45c78afa15fc2f285e31c66100c76c40d78efa56f406b44318afa15fc2f285e31c5a) (ReplayFast.packedGroup 6 0x328ab53c47919f95a9604f809d03e15a8e56a847915a13c7603383fe98b7319c2838c5a91533c7445456a1a82a095ab4fc479146d536e0ea94da87230c141c8964783be0d02aa8d64709c1386e32c865b02123bcc3c0942b1c365a2406e9550ad3b1284291569b8ab214e2504d661141158a62fd9628ace3075cb38569986ae535299fd33f2ad95a5e0fa8b070aee1dcc3c085612c9a164458481d52c06055c9c388a90ff605f45854c758fca3b3a639cadd18e6584463a5695894250aab45c1932d155a4e2a3817d26f55a460388176ad1f1564ab1568d87be558c53f53cb8a964f2c76a55dbabb61c0ab45c559270d5a262508502ad0f0d441ab8cbaad0b022c022810a9e030c34780568392da0d4450556818f0237bc9cc81631c06591c281567f80e205cab3ec2110a4219fab3dc77b0f020c2435084b90649223e4478868acf317a430e5677811e02e27c8c2711f2159d63cd9634a9ab055c368851903fe1e6c1c388ff28aa219445388f729a9535e18694d6ace70d0419f815f04a513be45384ee837f079c0864145818a15b4084810b1d0605140df804701b959c60f3810aa73f1dec24f8dcd0a7217c421f939eacdf128427f566d83aa0f2ab35c5212cd31b14ab056678b6e19a2b32d4470b09597e28b82010da61e5c2a58585118623dcb2f5663830e0e3c18283789e2b1b2c78a56618442089419f565f8c021c0a30dc5e90c355976754838502f653b2b2dc5e90c31596636287169aff198c6bf56118a2207f4b08564d8a365932b2bc30d06f1595635a9560aca74d9c6d35635ac6a580ab28c77b0f02128435d86a0ac9f129429c564d8942592e27f84fb02c20ffab24c3df07b613eab23c22507be1a7c2df5645815a115aa77d4ef04822392b21c309068159061a580b8ac7f15542c8563d808a022ab1dc7730f021ad438a56378ee61e04b1b5639a53e09cc8a956378d6a1c5ab1ac6d1114a23cc38156338b9e08aa77fc22304423bfa382d3450a011c0638287610e0139d673a827b2a9d20a641482caac631c9c1b452e9896a140a6ebcdd725d2103c968561180f25842b17d5db0dfd58b61829398a9bb058c1a2475183ea1e3c2a5851729ba1d42b15c1550fd223dc0bb827f017158a6038828c986305540ab8c30ac4f08040fe8ad4a7974f2c2c25625862a0c92b11c06308e15886202916cac3f1fac47d80b8ac3b0c14193561b8aaa162ab0cc1d50a79585e3c087730e2958560aa95f8ac27145428c8d5299a70d5c1a48cd2ac23055cb0193bba77605dab07c54b070e21b2b06c1332c170dfc19456098ac2162ab03c2410515580e28c81572c0558160aa8334ac070fac278c6d109e14cbe3008519265d1efe3df807eac0311ec67c55ff88f632caafec6d306a21c0aa5dc6cd297557ee3a48745255157e628a879f28a957de15c82f31066201411455f5893e148aaf9c4e70a4557be28b87992bd305dc9b386feabcf03e47ad55e582c60d0aaefc62b1c09576628f871aabaf021c030828aa65f1e5c9974f3b9e76200aae3c01f010d571601a803b1eb518fe31f8806a69f18b432088d711c2208c406934f04554e8e2f393a2ab7b175c19455b78a324cbaadac1f92b670e1c47f559d915a218aacdc80f2b89563601d95752ba155f601d80b52aeb1f3c115557182fa5234a87555baab6401c7f884071fcd556eaad92cf082a4b7aaadc40b08424bf2441c8830879555e1ff80e705a13bb69ec806d1dd955460eb810aaa87148c2598502aa770dbc192553984fa548e1319124aa431e6ca2a551d86b22e6aa84c06904a953ae5b08c47069230d2a65c27b04c63dc2a5ecbb107d62e9aa2ac1ff28a952ee1f285dca96f017c2815463894600b29f2d3e527ef109c20c8f7aa7cb3e0c20e9168a7b301b412953d399f611e468653cf9f06099489153698da64da47674f458f3607fc7a253b7877e21cc3815391973621b45df4f158ef61dcc78a538d80d613dc2005377863217729bac0f920594d76369815527d93cfe8a58f3f1eed4926924935d1ef6101c7be535d882a10848b153558a360fea924cf8322d2102c8ba487f914a21fa8cbc31727313fbe20e8f889e8b5504aba83be9e7f102c8a64f358ee61e0436186150e293cc60198f7a9e4f084433f4f238ce619c48cb4f1d90d60efa46dc3eb09e104160f3810490db50dc46d886c9e2b158c3ab4f0f841e4e42784c7d31c3902e63698702816b02e400180b49e07018ca044f01830e0de277fc0df05a13be66238c6b06ae2d8277bc2cf0cd13bce03183fe9ddb199c7014ee7827e003c05b4ee3822a12426f8c77b0ee637c2702c5cf1c090bc634682f09bf300ec6fc482987aa20a276ed57329d533769ff8cdc862316ec1884ded8b8a37b2354c5cb0d5136a61348da89db31434a9c4ea180623a8276ac1fb2aad3b3e0fe94ca92e707ec4b94ec9807608aa760c03f04553af62e193b69d730eb4ad94eb3872652da756c56b28c524463cc89109cb70a1c72d4def82be37ba6c8c6ed1b21209602188249d530e14aaf4e9b8e62556a2afc55f2a4524060fc94ba87a30f449fb483b841e240210ec21d1075231e10c88c690db1e7c4364e8f81c24f92741c1d503c2042a73ec40f0836458a73ad54f04de09f47c34e6f812e18b414b4e61888603942384e5f8dda542272dc5d70e1e50b2725c5e90bd6)) (q (ReplayFast.packedGroup 6 0x5934553561f96065b045964ecf9d9e1e3cb0f5719a66214646b9570585da1e5c9b48c70a65f0b8c3cb8abb15e22c4c0fa8155265e02e415d88fb11e61fac423885302ea5814a58813305f25c1457e56e195c22bac55a8add15de5b843698387276d5c56b8a970fae322b92b7fd70f2dfd5c56b8d82e505c23412b88d715155d5c3eb8882ed2e1d5c6e64382ed19355bfeb7f8b30ae332c241718b24ae270eecb8997150a265c5e5cc82e116dd5c562898aaaae272dcc557570b99460b846874b73973a0b845b95413a662504cb8585132e2334341708ca0ae170bb417285131911504ea0996fd8a262cc2a09c5132dfd4cc6b7e93311a260b846535331a662504ab7ed6fd166d35ceb858d7315460b8c54e570f85ca3222b86c70301721b44579570b97362ab41708b70ae1311e458f57078ab212c42705705871a0c9ab81cde116195c06b8082ed05ca322428b8c8cae035bf428b96ff95d20b8c58656fda6622c42b7dcf83082245d2b7cc6d3276d5bde0eb8342adeb3f04b27c4112509535ea6b941a9fd73fac32d96c52a6a148c1dd87890ef61e1c3c0964f2d660a4415b82b10c260e5c1c68e29042a5724b678c1507b2007401280a5285611640f886bb09760594b79c3090d41593e7f5865b2d8a54d429183bb0f121dec3c387810cf2184c71483d9009a114405f844d2de60e5c1c6821505120884a1596d12db65a8400f806503e2593c0ca56f3817e0abc11196cf0ef61e043098e2907b250ac35d830d064e130c35049118ce624427f5d6f32d9254d42918feb29720a32b79d5350a4638a4b78d4b905115ab65998b3b0a962b121ddc3bb01865a2411196a787420ab2b44c0c3041205162b6814519830f6422e43bb87765254b5883bb0f02330406386792ce20a1c1a153918c2619e2660d6b101020eec32d8e0301da09643b996a119825ab4787828b0c26031cb599671056e0ac4b5c968906fe0e3414993912b925b3ca9a81f308ae1164048854309a612ec26a832505f25a9c5a08b7702f60d9c42d87f3035606a401c80b30fa21f4c3ef880b027a089c08b918296832d141a58b4096ef2e1c1a58b76adbb5a0c1a58964ad5b3304b5880812d420eec32d8e030cd603b412c96ad018e19e4b599671056e17ec30996b92d120dfca9a92a12096454c8d592850076173cabe805b0bce08ac4018807101e20d411f82f70da607e49db56c1871a535ab56c65b2d4f2f0423c8ba899831dcc7878cc0aa7f41f401d901c99830eec32d96a719820d441ab8cb908f232ca660d6b10776031cb598cc107b216a4040865b1c0659c4b44953e99835ac41dd96a7018e5acc33580ed04b2330417b8833100a5ab433c56af8f1e3442b56c0810cb6380c12c86132ce21464b5c904b22a64a8470dc03b2c653306063867903fe1e6cb59865b010601c42fd86132d824db470d8155199211e466056a7ad620eec32d96af2d4e0d24b564a17949a0d2450b56af818e5abcb6ac3dd07b2115ab60d6b3010601c430982b71c360dfca9a9454ad5f031cb5980810cb6380c04182592d5e07540eb86790c260ac470d942b2d7254d4a9f904b22a64a8401d85cf04563c64947844b01564e1c70456af818e59c415b82b1071a4e42b54d3452d1154fe2919535297749dc2029284a8cf121423d8ba485430e3418282a087771dcc78780c7077650be1d082b6a7231e243c396cf182a50ba677c21128cd0eee1dd80c705620adc1c696cf01b6353a66ac79d077d305605396ce8777031cb5996b10f020ac415b8633071a5b3c01480db2de20eecb6e96af0216075c1a19643050e52ec6bf43bbade20eec06382b1056e0e34b6780db005257241d1837f0c665accb5880710c921e04a9f845908ae042c2a181f303ae4e4460a8cd52c865abc1f28d7e982b5b8c36981552a4205dc6868ce11a2a1f942b8957690bb53a443043bb818e0adc1c683a306fe0ac414996a92d823054b6996d52de2344c6778d592c260eec42e56f1818e0ac415b838d2b9254fc22c84572d92131cb6b56afad5e19a42f9828aadab5aa4b6084852c265b52b77c671264d2a16542851512f95bb6021803f21c95bae2d985b90cd15ba63cd83beadcf2fe466f83851a21335665d8cd517de583c66756e581c211c26cec2e31b395b56b6a8d12adc71e643cd8d0ca76f1e6c9db56e185c607fc0fc8b3eadbf4a84337929eadbb334cb60958b97020d2c5cd4cd399a6562ab6dc0692d415b6625184fe9fd75b64214840f1fd55b66802841125f55b5e339867126455b56b548c152c1e3562b69c20703f608045a256d19bde55328eed1bd05764772b67c633055154feb6796a90a3254fab67c5150a265b02b66ce5f2a695b2e2eb965aad931764b2d56c7802a522ab62c5f107f504160eb8104ad835b045e256c39a2a2fec1c28ce0982b30545fe56c1973a0b8c5b956bf80da380aa9fcbbf17320b8c5b75535aa6a54fab5ec47917295aee1d186b928410c466f783108e0b592438256b9ad12148a0dfc1d7037d5a263c085032d120f7ca1556b785620adc1c982a8ad6b2e640fa8bf8aaa31a54aa856b384460ac2b58c0c7021130565f282e318295abe3c4877b0f0e1dcc725965b0b4a19a2b56ccc708f23342b53d6a71a1d5aae3bd87810b761a84254802caccf16c4b3356a18f121dec3c387732d415aa66a98d0f05c6) (q (ReplayFast.packedGroup 6 0x2b140bd8b110f3e0e1cb5696d30ae25ca455bc5852b6253a445f48a7871a0ada05cc0b9057b0564a1740b98ee62cfc0ac94d7077635cc75680b903fa0eec99881591402122465d878f1e8a5b0c55b8c8b19c20af442b885b114e23149e096ff2c1a150c2a48d09273e35f4b8a960319f558360fe817b0fe658329e0c78f0a2e4f027a2ca0103fa0d5c1708be319020e1c47f8f4510c1583607c81aa9d5b056475694d787460ada756c3bb1ae602e465a83bb1bc24cc4b708a0118ea3ab45878ac315d62c041ab88ff10aa0af2756c3bb1d5a31ec55d42bd82f61c9c1d486490f023aa4a5882f9057a4e641a09715029e527e2ba86d127d93ab61dd815926622804b708de11d5a527c15881592b9253362b08458a93f5bfcb80854b0b0a22fc7a2c2b110a65332756d2c515f931d655c8abb070a2bf205cc773167e0eec9988d730a320eec756837f266235cc5b680b9071a0e8c0fe83511e8a2adc3f594d7293e338463a956f908e214caa082bb2961535e24480b9877635cc998851901714cfe99f94b081730eec756837f074632d41c68d731bc24cc4b708b6d02b23d1455d8afd056205541a882930c660aa4a58801d10ae5a843f488f702ee58a405c549f99162f8c1c38f458da60d449db85fb02aa0d44a90949f1e893ab60ac82b696db2db475654d5a65e2c3458c8b3515ea2bfc0ff85770da60e0cabb88612dd14ce64a589f505c22902997c79b2d5d3c5606980d119213c0665c82e118ed2cceb858b329d9f1c14a9a4ab987060e1c55c4de183fe07d455d4cbb8fd60b846544cab871a0dea165c2930595056665581590cf132d6b8f8b12995732ac3b98b3e99570eec0ac878129ae0a4414580612d412db65b682ed2e4d2f965fe82e117c9327665582e11a2d32563bd96bb265e50aa63dc2e3156931c67e4840b24fd2dd62438de096db31c465d4b679e3a140a0acc77302b22cfe1cb83c895f70e34b124ab797f629261728bdc94031dec3c0838d13db0c14b2383788fd734541728c8e82b329243c081590c26196c55b87eb2cc23674579942b140227b423e8a3693db0b844b189e913da0d5cb0847eb956e056432d86570c2629242f485fb07761dec7678f011e2a2bec3f58b3f08fa2e5259fc5e90bf60b841018b6d167e2d9c5ba8c73870e2826369834b276d1fae57d87eb0a32196c504835108fa32ca504c1fd0cb61e0403c8c730f1e4db49b48a092e3a32d2639c47d19fd1fae1dd851905c20d5c32d87810fd631cc4eb971c95f7196c5b9971b05c22f9463d8cab0692055403c8795070e51542878c9c956f056432d86570c2629242f485fb07761dec3c08c95156e2a8c48f891d1e0250ac54c8d8b2d825aec558838715e62a8cad896f9153d2ade0ac8c950cb6184c52485e90bf60eec3c08519156e59846ce8af3285659d41ab893a95e71dcc3c0964303ae55bc33f4ab78cb6195c3bd8ecf1e023c5455b8af115c224e45838abb075650ac06c9696956f5cc428c865b0f021fac4988afb156e50aca6a964d15e51fae0ff879b02aa56dcb20823111f60a243f596909d9f008c99c94130511325632d86570c2617a41dd877b0f022c44557895315da2c744a883a703fe50ac780857701b25aec5628b3b070e1e54767960d0f8221841df8c952b6158360a781552c862be2767c17d02f6587a0acc5e90bf60eec3c09335266235cc30c932f02b23254b2f85192c1a5c141728eceac1b146417682e10f364da463c41598bd21864b6583bb266a29242fd8781192a4cc46b985192e621c7428d8158a65f0e8c6f84159a66235ccb9885192dc25c34b878f1511f61b440ab87eb2c1a2c3c5708159265e0be4b40c3a1064158360ff93b72c1a369ab3dc1330651597e1ab835118e2334aab7c6bb2cf529262f483bb0f0229246f794132ade196c6ce83ff0a4654d471483d9192955be1dd87811492535e99a8c94a82701140434c95acc202fc64a4d9d8bd2184c32b865b2d01325606596d094930eec524850528264cc46b98c951b3a5a1a64ac3bb2dfe121c64a54138a4617a4309865b28260a249c280451de6021c01180212d51504e32d82212d7e5b6cb5c4c958bd217ec1dd93312dfe325430c4ead95e25c9457b4c958ef61dcc0668ead2cbd29262f483bb04b2504c33586130cb65cb452494d7192a55bcb4a834b05c22d9ab4ac65b2d7a2e62ab7c35706a255ba64ac65b1929292632d86130bd21e04b8995350a325924b258a492d295cb61dd85e928265cb4ad8d72f2b625cc61ab835115e15cbe5888aaf06922be2b96c65b0c2619ac2f483bb04b25cb4a6b85192e25535e3bd92a122a63814315862d251e472c0518e092b920aaca6b572d8c462ccaa09d3311ae6504c30c871d19a636766ce835115e231c61728c70940329341708a00ae5715842295675928624fc49d89532cea247a524ca4905c227f2b94cb112d5a21b459957218a8621b2b70c79b0f2e2c3ab2fcd732dc25c845878abb15e2597c589572785c231e20acc7972e1a23cc423815915e25c961718adcae470fd40374ecf9a2a3b3c65d5721ae3e0b8cb078ac29e030e8478082aeae0b5c14645571f95de0b8c59c4f018446574c78085be96db196c3c0896312c250ac286964d16d9327632d878113fa280464e971dac9a50aa64acc9505c25c6e23e8cfc992b11f464a56c18a1a) (ReplayFast.packedGroup 6 0x46b2ba1c22105b15d0610183c0aad716ec2de956b00595cfe14485ef0c315cf632688ceae7716bc78e5739811201740318474adb747dcb6d912eae6f0fecb9ac40100ce4d4ab99c06301110bf61a482fcab6f181cadb57318d965cbe2b5875cae5b1dbc3bc8be4ae531afcb93c3a30eb95c9600e95d4ae3f1dec3b7867aae3b04cca1941078c1a184c9d04007800e041ab8dc7ab0cfd5c5e30b97138f5219f20a0c1172b0904ee0a0800502755c462f6861cae1f09c470d4bcd87062f32b82d70529d15c3689f840f22690c2e05595c9061600b25bfc353068e2dfab85cbcf18960e1461c56e78706305a5b9cb732dcd5a0e1679682ae0b5c041748bf91a22152468357019a8e35542a48c0ea9d33174944cc690a922f524fcd4e913f133e667c927b080a4a22b7ccc2905c631226d4c0331b513bde3198ef69bc307f46f0566f8dca59bab71c7972dc5549e3d39526ac871b9cb21560586a25812af2c6ed2bc94f662fc93d88abf1cdc2af44658aee1192276c09309d91a0e10f8682a9fb540ca7e415382aa054ab70c77b0ee60e8c3658758a96f018ca5b51a580825042776d1a504ba44fa2f9c5f31dd95b769c48343008a59c2b6dc26123395b1e8fb841b23d55b0620791ecad7f46c412e9168ad771e642c256b997ee1bdc37c9242ad6b005c00f808aad5f101490c56ad8bd2176430e56a9814e0dcc0958194ad2f0064010808aad2b018ca98569180c6380ab43c5f108d63bcab41c0612c8159d60ef853c8163067c09f800f016157061aa8bc099a357041a3835519a1597e2f98250ac9b0a6c65554e9a9d20b6c1748ca093f327e462253fd96c22d641718b52a7c730b460d82e318693bde2f98ef69cdf4f8c9fe8e6eac8f3f04b14c429253d5706687834f197144966228c330696319a7c9c5c708f612146274ed983fe3b6204dc09b2b811ffe02d87fe9f1b088c1574f7184ea3e32140c5d3248909e613c82811f0e3dc41358f7685030a0413b825d1f250a06b148fc484f309e4140826904ea449213cc279223e09b48ab427984f2097c8d656418be6094ab14c2611f1d4f769ee85d30baa4852b0fcfa904ee3dd2b06c8d32c031a14357556fac0255bc7ce5601aade10147cf556f882210749045555aa3638a2a8fcfa52346097c89d551b884e10647ce54e99a1a0b7c64449f998ca0b8c61249bd937a27e452282df13c927e617482db13f126f64e789ad05c626f2a6ad4d5083610a47ce54d59f5210749084df19be23ea47cf84091f3937c6aaa84170846482235cc77b0ee61d646f886b928553c061c08f0098b7316c286851318ad4f4e9e985130a2a2d8a9e9cb5f0a32319a9cfc34b16f548d67d2842924694cbe7d2841d24194ba683e816922a54876872816924ed3fae06394d68f9f1f3c1134f4588e210fc0ca4f15807e3d9a679c5cd27a1305660a9211080a48725bacb7519e53c060bd8cb099670d446594eadad0e2e6a6ced2e90a4533e620d840f24e133ceb6996b481731e6c05c83c297030d2c1ab8b8098ff1e042f8964b2d892bee2498afb06ae2dfa50bcc7f142d33b60be85470bc5335e9e984852c0132ee1ed8dca993b48d42079218992f48d420d920c99071e741e14c7fadba0d5cb414c15881e106c9044c13999e0d245df4bf7a3e648d437a923897cb1afc38a4bdf887e11c2124d66102c65794b21824896eb5b4c0ff81f916952dce5b98383070e2fca5b9cced0702304a5b5c0c708ad2cce2518522963b1c940be85490a552c0e0638d4e95ff0a6c1c682ae95f7124c6684af3aa36547c6a94ac5818e0ada55cc5051d9d285e50b897e956f2adc1c1838717ed2ade60c838119e52a8657d832894972f241a48cd68fd72ca41f58b1e877731d458942bd803e06520acc7890f0e18cc1548c15014a07c20a8ccbb05da1faa014c2bd02b2535c01440b990e61c02014c1592d6600a40ac80b902a24e4432c86570b7e0adc57980b90776195c1c6815905620aa49c2801d2d420a22014c029056e0ac41c696ce948f088c15649fb8076089a0a8c773167e054242ec05b047d05460a88a472e2e0544523885d0172196c78a89fb265e0eec0ac88a70cae19243c081fd1496337c5fc8cf9075205ec393857726ba3c046f78aa105225b1c0434a4b83fa3c541d3835705c22f8463f8c91070e05ec393857711fe21a443081d302aa53a463b4a478172054432d8a4714960b842408b94949712045b54a4793f602e40a8865b148e292a550c7811bde02e432b815907765b1c6ce80871fd5292e05c865b16e9291e28b835705c2291cb07848117bd291e2408c9690bb34441708ca482a327ec05c865b077619243c08b0302a22c345558ae9166a2b0457f8b191b160d5c55c94d502f61c9c2bb80d910ba23fa0a8cb0313f602e432d815907761e043cc96d302a22a8c54c8a9d15422ac45528ab901b25c44393817b0a9615c455b960e82a31e6433582590a2e5c2463a8a4715762b8417b8b0715fa4f042a583ad106203640bd8727117e4dec087940510a655bc0a884911d51291e28b835710da150c22c89ffab920ac24fdc0b90cd60eec59996d3158a2dcc5f28c9d0f26152c58189fb0a2a16124fdca4705c227fc4fd86531905291e5238a4b0ca6338a581c159114d2b161dd8b330172196c0ac8781155e2bb458e80d9114e2c0c28a8b3b0e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4c07080869ac3103c7554897885235e2258c0630ae615bc2ba857109e6568cabc85af087e11b469b84b10252005c6b04889808e530a2a7c0f91cd110de21288930ae615c479584371b76222444b8f0508963cdc26784b51bce3c5c0cf854f10e122262128f2b1112224a21bc4251e56224c21b88899112227c43884b51e2d10de2288f37089a3c142128f2b112615dc2b984370b3e133c25a8de71e2e36dc1ad4ddf8f56162a6e0c2b91c79125e1f284969b6f22644738ded1d3936c63158d9f269218f26aec4b51db522d62278eb0892f125c44948978aee15cc44b489b822a0cb424848718ae615d43428494892f16ac2d485c10b4615cc2b78575092e21c420e841b083210146ca8d5d1e4a3bac779938d00c656842798f130d0a125444f8875113603849d99383005e00f46f18db71bbe37aa44dc087005e4eca438c4970b4615cc2ba8ec7081e10a42128eab1af23afc03195a109e63adc3428871011a021c12c802f1bfa1254ad7822c90e3125c763840f1d5610a46bc84251d7e168cad084f31d6e1a142bb857101da396433988711136224424648718ae615d424a449790e23b3424b8eab081a3afc45a88031016201c9a888952752367c7588dc11b5a36c424486430e86381a6d8c5770ae236c26e0c5770ae236946d8cd9b0919369607c8e58916b3b346fe88c71b9e132c76284f909723ada27cc5730aea1a1424e88b5092912762b985711b49125e4388dfd09f23adc24e8dcf092e3b0c451449d90e213e475b8ecd1bfa17046d88d79006a12746d68dc100da38ac12f8d83a7721a142b985751b05381e2278ec4893b00d434285730aea03d4a258803101622643e9849d001e02ca6e0c0350d0a17040258e07297d36c63428ecd1bfa356c2d585a90ae615bc2ba8f0300c6011c6d88dad1c1e00b4088849d113a221c6cf8eb108da370408f4e0f80c602eca094e078b5616a42b9857526a222646cf849d1d620444700c0a3005936c634285730aea512c4018d839132125227cc8711d9a37f46ad85ab0b5217042d1856f09f2360c75f84271af2018c6d88dcf008e049401680911bbe36b401d944b1e32202c4038eb10fa64ea405580b31c8612249d84ddfad4a370608194129b6321c46fe8db1118d36f6050802c9b6321c46fe803f1d9a360c75f8807275236c47d986f71d1536c64388ecd0b82167c3208d9b8ce239626c1c5c10b4615cc2b884b909e6373cad094b9007e35e4715825f096608ac762880b0e86359e45c854c90e3170420e8419080a366c4388d891dc2383c78180431b623c349d980630b5616a4437887926a220346cf8efd118e377c0238125088600b26b0c211010d21c62b9857110e2359c0218db11b0612e46b0938310ea22dc2598da51b1d36c62b985751b6121c643895a71c0136c63428dbd07c536963a1854c90e3168c78195a109e6369470580430b465684279806307c621e4438880d112237046d88e1b118e0964a068dd89b83011404385770ae203b424686711cc9369603185ab0b5217042b9856f0aea1a1424a889f1c7621d49d9938307a200bc0218dc11b4a0acc70380a308da021c6f5c02d0206047a6cdc5c10b4615cc2ba8ef11c32366c79595a1008613cc78b8685276636f6a1284949b3f15dc2b9862b086d365e13b8ec0912f026421c4893912e37ac4498ed30082107420d8419080a367c7a18f2f1dea17b4ad084f31e36125c44f88752766175470f4893912e37ac4498d9f084e3cbc2b985711ce612d42638e851b79224e44b8deb112636f46cb8f2f1ce73d1c2bb8573089a12d47838f1b0c5610dc9a584969b2f224c6de88971bd601247a385770ae615c42068ef51ce61134783862b086e2234442880d11221234076973304b2387c458c5cf1d81224e44b8deb1162224c6cb4e859e723c6c0cf84970a9f22d42a74d979e8e15dc2b88e9e916315cc2b8889f116e125c78d84bb1e72067c2a744978ae615d408b8496912f3d1c6cb8ed3112e3c1c2bb85730c5610dc444889f2ee622c42b884d509863ce478d854d180e1d2474283171d4d5dce2bb857326a210dc3158f46aee30494016576f88ea346244bcd971da63d1c2bb8571089a36f444b8e9f9ce63a7c2464e738ce239ca74fc0f91ce5225e44b880d2896387a6cbcd972ede367a6cbce1f008617542028ef51b2e096474f576f883a109c76984cf1e5d5db634683009b8f1e9c1e4443d8c5610f26c9c5d51b250a6612e832d044e0a64401859f1b8d5dae1d986e30f154da628c9368ae2f1974b8b57698a3257f2bb1c06d2ec5336666c858caecf184430585beaecb1dcc23a5333a666095abb1c5f907fd5d863748500aaff16b42d2861ea9db101c7cf4fb38ba655fa7d8cfb31f62101c7d7469b82f653b4a5846978d361a5c3c5575fa81217b478e806d26c11a462f782548d1f1a44347878aaebb21541b4575b8f521eea74ac38719d93a4674a8e9103e15d6636f86dd0b7d5d5e36885110e055d562b1858aaea7079c23a53739c3a4dcc21d57518f5e19f2278c1570a2213c2ba7c643299202d227cc4f900d61002b6dc6e10a01309eba48c2715ae0b846234eedadb63bb413b826b22395d367258618ae975cfc3104c7198e24a32ba4d74905da0b8c5645749983e0b945675747a9720b5c33396c4ae8b55cc016943b00c20b5a8d6c25b04de) (ReplayFast.packedGroup 6 0x16fa6b5c5730ae215d469b8a750aee348c1ef84971ad535762b8857314ea15dc69185751a6e0f7c24b8d5d08ea35ae2508d7e9abb15c42b98a750aee348c2ba8d37011e125c0f397610a021e04372846f19cb11042df4c058f524d92591c46f08e21e0445ac1e70a051a9e23796e50cb62c8c2448d3e8a9f11bc238877b29c912c629c853b0ef653ca1fcc1932931023e45a84b10aee15d42b8808f07f2153c68d8d2f093e156e2ad8ea48a9f339428e8497096222d41fc808f0ae257d42a7935308de07841ed853b180a156c544454f87f222d4afa84b10ef65a6a1fcc8b50962141421b84970aee15cc2b785750ae234dc69184730a3a2edc6a4854f0d4e31749a987730ef61e2432d80292e9a39b2047c8b50962141421b84970aee15cc2b88ce507f2348c28e8bb71a92153c62e86a708e213cc04746a78ae215cc2bb8d2303b20384595848900f2351c6ae83572a52341a047c5710ae629d42bb8d2314ee14143b1847126a613d43bd865f1afe09243508ccb05f257f4047960487f3125c25888b519ca141421b88930aee15c46b58a5914b6147424f8ba51a5a153c35385590a7614e40ef8191031a1de4399850307f217b40168f131c2a00bc6c14d6b896233946b5935308de078427985590a7535ae2588ce50ef6127cb4d4ce58aea15c445a84b10aee346c2b98d37092e12949a9846f01c203a45918401091217b469f855929ee19da252c5750ae229a42bb8d1b0ae634dc535877b1afe1294b4d48b58a42158428d88b5096235ac258946d2aba146c28284370ed215dc0e485751a3e339467a8ba106ae4edc6ae838300f23484a4e8b14980b11bc9a984f307e607842a087338e661cdc2df47838cb64d4a27cc5d30e8e5802258c5770aea13e43c1843f086e12c46cd8c051a3e15c468d955d19ea141444987690392363c6908ba106ae4edc3a28f36980b15d42b885771a364fc45d08b15091201e46028d1c9b3715d42b885770f0610fc27c8d1b096210dc44985210aea15dc2b88d1b2aba33d428287690392347c6c78ba11a420d5c3a393b689f3146c27c8783087e15dc2b8851d1a5913e63c184b1086e366c7998437093e13e47894d9b892e1e0c28d84b1086e15c421f857707ba111452c88850a0a1d8c24f8ba50a9e313c1248cc306a24da46ae8d3d163201c409984e3089a04226c7c7a50e5e1d5a69ec7690392073c3b195da8f0712c445a851b096210dc3c18f33116a13e478984f3096a31ce77584051d8d13e621b889309f23cf23c1c5770ae615c46918d3d096222d42828437092e2edc6c785710ae635242a78c5d07ba15dc691844114ea22140e487631b36352c1248ccb06a24da46ae8b2b00e254943c18d0718e630222a7c07d0a9d366e2b885730aee528c6914d8f9a8e596c30c84890bda2cac6adc0e108e934f6258851d116930167998d8f0c2e023245ac4370ae615d42b88d372aba340445a8d392aca2c845d68c050a4234ea602c50506ae01e46ae48b58aea15cc2b88d372aba34042bb8d190a0a10dc3b481c9116a34ec2448bad16420d5ca4e93b71aba34f403883870f06301245ac5730ae215d469b93f109122c82258c5770ae615d42b884b1089e22d468c8d370b0e356c69c848919de2c826adc5730aea15dc9b28d18916b15dc2ba85710aaa10fc68d454f86b23572258c44b116a3b342278dad0ab215cc2b884b11b3610dc76384970aee15d428f86190c42177c2f685ef04b23aac715805b07e221f46fe880d1c3512c645a843708963b1c227855909620f7424b854f0a3e356c30f8da10cba00a472c4da18b0e19ea6adc5ed0c1a3aac2088d792a5a023474784488a9f10dc7638505092e224c2bb85730ae229d469188850cb636846ad85ed0c16153a6adc5710ae629d46ad85be9b4315dc2b985711a463b346d681cf0ec6185ca928d491a0e39649b280f90f462cac6a581090e8a2edc038835728a9356e6ad85730ade15c462e861f0e222edc34c8e8b27320d346654d9facb618642f684749b37366c6a34d5d8ed207240e7876326d522d625984cb116922de32d965a916b224c2e8844f116a21c444f887527064ecc01e8da0916b224c6ec938310f220344638e0a893b15dc2b98571093922ce20e8d94910b17ac37285be8a9f5d4caa144b1888a15dc2b985710882127628d8d22886f12c424e88b3086e106c2a78dad116a106c33685770ae2367c4428429112235e42468063008a4ef22a7c4b1093a22cc2a78893086e106c6fe841b116e132c6e748b7883610a46bc88b700c619b42bb8571118e202c44a93bd091922de20d866d0aee15c40238dcf118e202c44a8da5091912c624e84c70a9d12762a784b11126127425a8f110d0a21c444c88e71bda3a5a24ec8930b8a10dc3368743093a22dc45c88dd11da4f0a258c8b30a9e224c21b841b0cda17146ad8ec509f21d0c75b8db11d6210a42588d78916722cc2a78893086e106c2078eab1dca13e46ae48b38a9e106c20784c71d55153e44984370836153c6dd8db5116613e42128f0c9b77109475f4db58a9e10dc44984251e1a112c77e88712696367a459c4251e41153e212841b1d7e153c6da88b308a23c82459c893086e106c75f866d0b8a1d0c6d8844d1df9153e449843708363afc33685770ae212ec790849d116622442a7848c886f10dc20d8ecc9b6f)) (q (ReplayFast.packedGroup 6 0x12c42b985710f62351c244874a892f073437e81d10962023c35187670ae6073c3b185710e1a125c6a3474b9a822caa386c7a30f62352c3868d068dfb023c35187690ec61bfc21286fc8e1b1dbc47988f5108e238c3a5833586fe0e1c1c18c0919ce4cdcb3182f9066a332a24bc5730ae215d469b81cd0dde023c33584890c022cac0708f3d1ac2175c30c41d1896215cc2ba87af03a234e42448b2101c22c0a0e8c1d109621ebc0e686ef0ee2023c24b851b0ade1a9c1fb83f30c3115be28d84c109a62c5427f4497811e1a8c3b485730392073c3b185db0bae125c44b850500e257a45dc41d18a36074225ec08f0d461da40e487630cda19c443941d189621dc4b2484bd0ee615cc24b84890ac233642c6844103b208446b089450b7d073625881d10f6607342b741d189622cb425e8773011e15cc2b88a7714ea352438687a91a8e125c2448b2b01c235846729352839b2cb43b587670ae607340e887ab0f5e1e946a88d0b1a9a2eec1a48353199a31849cc95e52c5a0be4118824119d2327c1c1836b05c6216441782c88adf12c42b78b2d8ae615d42b88d370f5634ea2b7cb2d09621ddc3b9876f011e15cc2b785711a921c349b88e99084a3a4a596c4b10ae61eac3d78d4d0a3612245968cb78ac22eb6108858c96fb2eb41ab834b16f92eb65cb8351196d22de3a694a72dd122d645a8474897b1aec04744b1811e1aec25e8559096112f62588d01175a023c2b9856f0ae229dc53a84bd09a6132445b83f307ee125c6bf85bf1af21de43c286e126ca5d326bcc4ff03ce07a49a986350f1512c60478d011af20fcc6dd8bad0ae215cc2588a750d7629dc22086cd0b7d35e604786bb175a340425885730ae235e46dd8a7514ee023c6bf847503ce11042df86e92a925d826bccd79011d36ee04786bb175a12c46e785710ae629d453b8d7f1b75373e04785db08a536ee2b884b1175a15cc9a980e1165612249b28d468963340421f849f096136d621f94f49a0334045d685710aea15cc69b808f087e12c426084529a032eb42ba85710ae6156469b4bad8ac2162c28d858b0a0a5574a2b808f0d461da42b981c9039e1d8c2ba8d7d164234045d6852100f234ec1ab95e89b6315cc2ba8d0106ae2eb26cdc5ed2b4122ce20e84111d55225e44b88b31d8d21ce1e188730df935e62ed8d789b2b304c68648978836225a6c7cc6716be30cc6c4c3512bd135e62eb8c729ac3198c1f9847498e731cc20d8d60892f023c2ed85d707ef0fdc75f84251d8d0fde20d84191e4904160638454811f023c08283f72c36023c08283f7092e1dc46b5c5532a222c560eb858c892f023c1fb81050aee15d424b85530b1616343d782111a3a122458a449787ee35f40824437831a00b21fbc105011e125c2bb85750ae20fdc68d8a5914b610dc2ac849f1abb1ba4534c733095616fc2228538886f023c2b8857707ee10dc2ba8d1b2a5e0412255c4ab1ad510de2b8857707ee29642ba8d1b011e10dc5348d5d1ad71b94b254437820a023c21b86e90bda3c946c784271b2a01242ac951103be53f26aec5710aee0fdc52d8a590aea346c08284970e6616fc5348b23888a5a6a534c49f02090fde5918105093e0fda353c6a71d7e101477046a7881a106475544a58ee6196c38b965a87ef0414047843f0d4e0fdc6c785ed2b4234f21fbc105087e1a9c0478437092e0fdc79285ed09491a9e2ba85710d4d0fde082843f1646109c1fb84bb0a9d0fde082843f0aea15c45348b23086e125c1fb84a58802019c25243f787be198c2f683f726a63654072804929412c8e082843f164534f669e8ebf083a362269ec427083235e2252c4a526a52c8e0828559096122de27e84fb03ce21c63c08474820b125c0478d5d1ad615cc2b885751a6e4df466585771a4610dc4388d49116e137c27081050092112c59183f51b6e15cc2b88d490aee348c32d965b176e14647924105811e35746b585730ae210dc2ba8d3726fa332c4388d49116e023c6ae84e109be112c08248b78ae615c40998bb706a234f2082cd6b0ae615c44388d491aba023c2ba8d3726fa332c2bb8d23086e1d8c26f8451020a13fc3c0935301c22cac5db889386a24da2082c8710ae235ac2b985771a46125c0f3810526a622dc6cd4871811e35742b985710aea35ac69b86e109fe29d42bb8d2314ee21c44498db11b6a112c26f4db5809e110c9a24db18ae615c42ba8d6b1a6e15dc6918d5d011e1b8427f81e726a636b63b98716912715c46b585730832109c6ae808f0aea34dc3708bb709fe05849be8ccb09c235e402380872ab2341c1a48e8a90e335ac2b985711aba023c2ba8d370dc213fc3778a750aee348c53b88931e1a1a14438889d1132221c4738dad1d7e17443564dad8aee15cc1f393450122110c21c8efc9b4b52a41df4d3d8a3234f26d0c7a52ea935766ae8d6b811e125c2bb85730aea35ac2b0858b0b1a1dcc3d587af03ae08446cd86190bda5d84bb74d9b811e10dc7928d8f084e10341f38d9529863baa6c7c08f086e3c9420c8ec69b071b84ab04d6b811e07642b0858c9abb15dc2b985750ae234dc6918d5d07ea35ac072846d1b06363c06584569b1f15c42b98a750aea34dc1ef94629b0715c42b98a750aea34dc1ef83e728c535ae2bb85730ae2348c6b593530aea34dc6ae83f314ea0f7c24b84410942) (q (ReplayFast.packedGroup 6 0x242288db31c1a112c7948b191df50676706823b033a0794061800908a20ad20f2c1e5053200ec6d9429984763a8c0ce8e4906c6357c0f4877f03da1ddc0ed81e30eb63a44066839e83cb076c11d8ea3033a39241b18d5f03d207b40f18298833b08ec75180c30012357c1d883b52b923bec0ce803b1b663ca473385cf04b608a440393a908a2079478f419d876a0ec4ae48efb1e5218ac11d8ea30b9e578c9c98f1f1016201c3e993a9033a2354796419d8b9e030c00484511b6602640ce82f11bb908ee7068d5f03b6078c0f481ed04763a4412e832d063a3cb42e980c3001208a4401810f092204742618f0a847715ec7068ddd007e3ca41588115047515ee7068ddd007e030c0048d5f055639247338f2904b60aecb198803104608742268efa85330a6474842f1813218aca25947510161f4c05b8385098a0bc4785423b855636cc1da83b12b923bec6af81e903da076c0f18e0d1d22399c12e832d116608ea1cfc32d0c89030ead38e0c800f35c45e28d3b1a5a001c6b88bc51a7625fc4be80df1af24f9c0618b9d05d22d8c3648cdc86cf21541b340c39a72037c9ab8293073e34ec9f387590eba2e7438f87310e5e150c5c88bbb03060adc05680c3169e507c6b6857a873f35c45e2839f1a75001e6b88bc51a76001c1cfc7a7173a0bb47f58aae800f34ec3958d71178a34e41da8007155e0bb45ce839f079635743ac40079a72037c16b8231076a34ec39585a70b5e35c430c80070eb235e61d18d3a800f001c347457d8afa531a6b8d4d11a7535b6a8c87ec9ad316bc2d3861e9abb07743474d3b9a762f046ae8d65890e2aba6b0c0cd285d35766ae9487169d35766ae8d61178935765e48d5d173a0e1c69d8bc10a9634e406f935705261e4ca498b910ce24cfa6b0cbc91aba2e741c38d3b1782152c69c80df26ae0a4c6c0879329262e4439394b102f61a6c42d88530fe6217c481857b271e1d3401c8d290a562eec23c9341175135766ae954b155d357669d8bc11a72122c4788bc49a9b127cb474d4b8d320c5269dcd3d155e34e469d8d47178934ee1768d3a9a8f1ebc33d4d3b879a2e7269ccd39178234f469d8aae9a7b037c5814d3b8cba12245e24d398cba2f14333847f175134de1c682ac9a5b2abc1769527173934a63428117287d0dc61b883149a4b334c5e24d23808e5dc268fc3ab02aa1fea68dcd5f1aca09946f94d1983be0de2683c79502fa15246584d018f5a2cfa67ac7ad079133963d883c8873b1cd4b2b420b84160e741e3425f84ba097c7cc4cd99ee2467258cc5cf163108ce11995b6999b0474bb6476b85b61daa64fc6170cf1324630786150b7d31ce3bc8378981316cc2d5861897ff2e5423d8b9a974b17542e4927a96fb049427f4b2d86aa5472590cbc506a6344a58cc03b1e812c5e2d685a50c312c56111974294eb397c9ec95e4912f0ed43d7865d0f1521663718340852f1e6c0ab96532ead00462908718801329d47658dfb0b9e225c1578009046e004473d8e410c5a395c42c8d5f1d120cb41148803063a208c0878ed1052e003c2484009912e002253ace571abe098c744419d8072067405b48f58b9e37a470d48f39e12202a459c62b1c3600ec702880b05ca3c2244bce571abe37ec12d8ecb076a0ec4ae48eaf10e718ac3388e0490b3357c15d8e40908f1ea433d47ff8e1e516a3d9c1ff04062aaa3b5c347046646723b4c0c70cf62c6a3b3ced702791d8e10d87fe8e970a1c6c244318ba610c4b0046fd8d0a126a353c18d026115be79d822a897b1ec433b449da7b203acbb143c38a9607eca0241d180f205ca0e7c6c10d6616fa0e6d42b0cf9023e2ba85730aee07341e1808f093a3462047c1d10aaa557404741c986324e62047c3c30a0a07440e6808f0d461da42bb81c9039e1d8c2ba851b099a148468f8cf517420d5caf480711166225c1fbc5ed07f50f0e0e8808f07ee0f0c2aa84378b1a075426084368787023c1fb84d30aee07342b981d10b2633dc04786a30ece07243b1858d1c72162c1088ba317fe1eac3d787a5162e349c6928d2905da0d5c1c383c3097a56fa21bc53d0ede162a0c8c191086d12c60228e0083a312c40e885750ae215dc0e68d1b011e1a8c3b481c9039e1d8cbb1856f07ee141427984c90a3a2e9469686a7112e01c4af483512bca330a353c5770ae615c469195632ec6296c52c8f030bda1ccc30c853d0a72536cbaf8b191922572403c8d6d1ad20aec6b8456f8ae207342bb81d114b629642ba8d1b0ae6348c04784cd09a6127c1f38a6929fa1ba40ef9510896307442bb8571039a296c52c85751a3615cc691808f09620fdc26084d31aba54ba258c5050ae207342bb85751a36023c35187690392073c3b18ba5096234b42668d911166362466144b18ae207342bb85750a3a346a1fbc1cd1a7a0fdc78186a6892f52343a641d1811e175c2ed85a3039a31cc7798896839b12c40e6855929f507362588771011e15cc0e686ef03a2125c3d787b30dfa36c42b78b7d07ee34f4af2870d850e188237ec51b1b61125e2b88573096207340e885751a6e023c5db835706a2341c66587b12732351c18c848916560cd610783c683a307440e684b10ae615c424b83351a961e9c3d18d07097a351a19ac1cd0dfa23f443588f3108e0744258876f0ae607240e785710e1a341c19a96e88e1b) (ReplayFast.packedGroup 6 0x4d0424880070a5a0a149c995a71006201c087883505ea0efc432886910c2218c44088c510be214c471811b103623ac5c5881919d1206e5f9953d0859206647593c119cd14b65ba88211032206c40f88c510a6238c43383bf05ea20c4087811b19c62fc45c393c119bd001e9cc82f9000e0d641aa8b45170e2e5c754817b0e4e14b2003c00729e20d4c5fe8ce31a163aa40bd852c89230ae42488b8f17f2001c1a98d1697f30d641aa8b9e971f2dd4142881f17f2219c1df8b8f1a21124613793932b4e202c4048807112a234c41a93a905ea190c975848d0d62144c436411b8e4e58c41b6874d023612425fcc8211032207c462885310ce16141df8bf91a2252c466f4bf58b3e19025dcc3671d0219ec0e68367183e25f4bad866b0572018c046808b2c7a03b4023804905e620c441b8833113221dc402802f0f5e4f4c33c942d0bae089c2e084e7177213cc9d9907522e256ec8b34bb9a2d246341e8902c92fb52e4a80957886cf02346b681cd1e06209ca80943d0bda56843109399060e36f415b839706fe535ca1782f92c5a058c1498d890bf601c41f4897d18760d9c1748485104e0a4c5fc8d1119be1e44338946f2e0a4cfa5c7c515173d0d9e5ba8bf506ce2ee45c78515178d2ee628a8b4c971f141427f848f0a9614545c7872702f652c442d951110be14ac5dc4bf596ea2efc6868d5519d6303c1a98e1686cf2fd46788bc7182e34540bd836728a52fd67018bfb169a2fd4a2987272eb9380e3c9854b0b0a22fc464885310d652c45c7945319c130ee61d8b6118ca2f5c63695330a2a152c42d88c5286e311a61dce030a0a13fc2478e67187631a45ea8727296205ec42d951110be3174a74852a9ccf399c73d8e730a2a2d9273dc515167939ce3388e189ccf14545ab4e03890a30ec6348bd52962215c440842d0ce2569c28e918c9adb073404680df2e8e018c6d9934302c65d8c413808b009258f49cc829f1ada4ddc15b4de785da31126d9d5011c060b5a6c7c30510b135063618718983f073403195011c060b5c06f808c839b0734046439b9cce3192119c233068507360e680632c7a099e1cb82b6839b07342c082671ce64f4c031808b009258f46d982b706fe19e49fe8de7090a311c1ab972108b908ce2fa86ed2b410736031808b008e5a5cb1e8db304ce4f6403883db046639cc1cd957907fe168c2d795e5120e307c0e693fd1bce14649f18d41188211ec62341cd8f5e07326a0c1550da607fc3cd8e84983f241c6338c4516be4f4c619879b03fe1b4c0aa8e7b1b1d0e6e677867913f108ce1e682331a82313c23d952b18c908ce9ec8267079a0e6c60f82df1a8255e4a958bbf1aa635543c782332bca333a60fcdb327b2307c1e685c71849307e031808b008e58f413393d900e239cc6128c2916a6307c677879b0a320d5c0ff95792bca306c36981551d0b57a473dd4550d46582a739cdb327b2171a6f3d6f918d536ce13380632afe39ca5f2c7a117c902a605484489b1317d437095a08b8f3624a9c8db284cf3a1403185c701c2379c13397110b4a39ce045963d1cf5379e10796848a6714cc27142678b8e51c4031963d19de2dd44fc808b009239cc28293d904ce14749fe93d900c601c41f484011bce17d4b6e93e30db21214a75426784ce36246d9841b2a45171e73995790a3e55642e34e739d0a55647394e858f5219ec740c65b2d2139ce0318e73011601240818e6d0b8e3a042208b6a9d03022c73dc8a7047539ce0638e6d021603842e3c9f908f2335c2428c9305b6171a736c2112e3527364e689a905c626e2734c55929f9399e56a82e51849399628b815506a254da72cd60f1565395e4dc892505c226a2724cb5305ca2a6a703ce0705d60ba45514e4590da2b52721cb3905ce345269bc29b1a6d39061738d0c838b0e840e24e2b81f24072705ce0b16c1387e3b786a09c331e4c2a5933e9c2b1b0c2ee488fad86223c5fa838719e1223e1c096e688d3223c23446db95860b845f146d98db6055c9dd86d89c1f04bc9be4e0d853e0aba705caad05ce2e6a703ca9b16b20bb45b04e0182ba3772185d5c9071a0c2a6fec6e12db137ee8c586f5231d37ae22093529bcf316461182e31885378e61482e515b136f6111806307b601146de4ddd8dc213fa6ecc0f92ba1099e6ec912104ce45b26ecc27304b646ca411c5b51045373e4828dcf05ba0b6c5874dcf95d60b9c6454dbb8d0e0c0a6b6c3db044217e46b693429b67362488f826722ad36c6b8384e49b1309cc8d64d85a2ae1bcc8ad4d818cba00a26bccacf06962b2a6b8c2b701420aba33ec7710f0219f26b6d6430b7d357607c803b0132564269dc27d04de462a69cc51102ae4eec2784d2d81be0b5a5b1c0e10f0525f63d5851f1e4d22ce37694dc90470a7c9bf47318c225d62397c5af0b4e1862364c0470c8b0184143808a8af7090416b439f82f60e140d543638a9255c2178c65b07ea11d211dc015008a522a0f2c1e515b60bb462541e585d20bac589419d8b9e096c15d8671269d030e6af81e903da076c0f1819d1d02389c78580c31e3e0794751823b1bba0c6c7068e911e5a097427c85d305333914477423b9c1a06747408e271e16030c78f81e51d46068408b8d5f03d207b40ed81e3007e04fc3ef88091d220974ab441e5833a3a0471380c306320c5c26f40c38186)))) (q (q (ReplayFast.packedGroup 6 0x16ec2d485b70b62141c6034ce78f3e1e545454be797ce141c5f38d1919cd3a16070847697cf158468c8be714d53a063938725145139ee21292cc9ce70e9c1d6839913e9399e15b82b107160aa26d1c64b0c9a35b652d882113e934f617682e50732258a2b2c565132d34662b08bf18a0a2fc468c85150a322a1a68cc50517e225e4289897e99cf16ec2d485b70b62301a66fc56d0ad62692603c51512e12f9e2878978977307e40be81a894a31c943ca874c90ab21547544a3d808617546d18c06947328e41378263224528e689d825d2345243648689938dc60cfa41ec32d199a20f49a388308d9302b4b6a4435ac1a23720c3c18706e909de13b89c50046006c1ed808b04b210d45209174886b101413b43b9880a106c97d427787b245a452883df07b24b541dc811d0d1a45a410c83dd25a60f6c96483cf04ee5bb49c9880311322f9c24c83ed07de10d4465427787b209dc97084d7147109de1ef83d925aa0ee48b483dd25a60f6c96489c5079e174c40090e524ee264c11482772d7e1b2496e499387be0f6496a868d138a200c404810f11a633346f6832d25ba1b248d843b987b20f3c1ed92c907ba4b4c1ef92d522d2493c1dc92e1100243941ef83d925aa1a142e9831724ee264c35688ef101a28f4114499387b21bbc37a92dd132638ba400c6850ba6086401f88c7022e200c40688990932126c1f683ef100210d621a87b687730c641ec92b124ee2714011801b0772021a4c9c99324192e3e195823e94730f641ed8a39149b45a42029174947328e44e2802307b2006c1ee83df0116096452692d325aa149c26d84dd0636493c5f388a3101a08a4528c5cf25bd0ee69068335077129364e2801b0046022c522c259148317547464a3d84de483251cc3d907b64b6c20292f8946f1e4cb49499387b2264c9584a0b806a282a50fc62b1417173c6f4822a93cb1e4c9e549c587b20f6c714499399ca0ee61dc856892db27141f589c092770c1419f833d0ef2346242ed3cf04b63e423d3c3dd07be1dbc3d3853914fd21363bc876f0e2d20c62f3885c8ff7286c6e68a728313150c2a585450311171e2e38eec8edb551c2b4c5690a1629422b4c76d148a15a45208c172d3d1db62b48a410eda0f6c1ee847f1a791db6245893a8ad31db44c983d907ba15a422ac0cd08a91db61ec83dd0eda07dc5b5893a8edb213466f8a4d0f1e20c4673839913ca0eb45dc8b8f148225b43b6817b0ff525b62b98577147a35f451b484d909a20c41ef83dd143e0fe451e817d19be29343c78bb9073227941d68ce70ae61db43fdcd6d0ff625b47338a3892db0f6c1ef8dcd141605544b6483187ba0f7c3938830971f339c66f8a4d0f1e2ee41cc89e5075a0f741ef857103f6152c5c78585117e231446895771061339e1cc89e507b60f74324865508de28da66fcd6d19be29043c98ce7147a2e3c6858a39073227941d696931ccf055c4b64d6d873227941ed83dd01a2036449d8d3dadca28da673cd0b1472337c520854b0f260e644f283ad07b20f6c1ee83df07f2156450f85392a0605ec3bd81e108ee28dc06c86c509b625b428293be99bf14842b08ce8982f0f6c1ee8818909b07d44b643998732552c4268a45104228dc69e847f14812e1e14d82ad818e0ab2426c3992a96534c4264a6197e6305c4d2484d94822084b4f450b87b20f745c343998a1621346b6882105ea12244cf839927d6337c5414a5384162632285c84d171635b47338e730a1620841e68ce7072e2084529838514c2283ca7782f5010a270452f807705d63e6a530c3cd09020bd42418a8294a70f34a20882114a5142e73994411ada20841cb83cd1cf6142c529ca23090228aa285c155075607dc2a1882102f60e147408a5b0f26142c9bd80ef2795142e28b850b14c2342c5294e8182f605541d581f70aee034c3e081d30fda216c1cf94b1015a0a4c1564e7b872e2a2c2458ce5152539ce6b683cd05ea25e4245897a9ccf549c4264e1987b60f7c0aa81571426385e6e68a6a9adb35b41e6894a9adb35b44a78e038f621eea6b6c82108fe24fa688c8d10da61b444998dcd128506264918189128d342e28e8bf099e30f641ef814b09b9305e60b8a8a94f32a0c2a38a7899d718746e54ce987b20f7c36284da99cf2a2c2408a649877549c1cb8c3b14fd337e240848b14bd33064c68dcd133130ee1ee83df2a0614e40ea876f0795307e1c28e18982f151c53f4bf397e615242a58a7697e726742a2899a97e31b84b244bb987b60f7c36986d11416373451c484d909a24ec4108a3729a612045204b97860a0c825c7c51512d92e2e1ec83dd08a52e1e2b5845292fb03341ec83dd0ada1152433c3852ad9213649d8a451042120c51b455b87ba0f7c2ad48218cce2082418ca1f0e4a0fe451e482187b60f740758476903f207c17382db125d207e49482e11359206e1ed83dd0cb611da40cc65b08dd06260c495028ebf1dec23b452d8ee6164224ec0eb0ebd12460668cc086cf08049e0884d2c090bd61cb8ce4839b54ec194411b893a4d5a003c007039a0d9c33c975b284e018cb1e845c800f2ee40e68367183e1274a278293268625f4740832b2ec6117ca4882312eb619ac15c806300e20fa42a1808d01da351c5b18679280619eca6888f1011658f421785fb284e50b42eb8b750f1a00bc15b85c106fe) (q (ReplayFast.packedGroup 6 0x15a41bf8073034e230c3f483db07be373417a817f02ae03d40b9417f891629b2039c073066a33944a7407384261e4c2c288c50ae20f6c1ef8335125e0eb43268d1080af084c09680550a961e4c0fd858511821fbc08e807312ea05f402b891f02fe0e1c3b6417f84261e4c0fd81138d924f2a039c3d907ba0f7c1fc855912d2138c1c2817b026606a202bc6c904261e4ca3083870ad22cfc24587b112f5015608e83d907be0154089895a80ab04741ec83df00aa044c4d04055840204b43c9811d0b0215c410983d907b60f741ef80550fca1fa445288c30b0a150c271814b17e22fcc1fc95030a72153c4c781df0ef2265cabb850308c613c44cc4055825a04741ec83db07be01546e6805702261604109899902ae54dc03885231389015e1ab85690416015caa3892280af0e5c672848b133d015602a835114a6285a02ac2010f26084c1ec83df00ae138c2a18585118623dc02a8e650ada263202bc2130266052c0ba81551319015610087930ae2084c1e783d907be212402a807302fe055436996052bfa55040ba86ff043e04542e2826d0bca015c09980332702138c3ed8543101e043c46585851baa0b0c45f864f2aed05fe1ec83df131a044e0a5856d09c501ce34486a50dfd0156424821304020f641ed83df00aa05d40aa898d0296438c20590f080ab084c10087930ae20f3c1ec83df026600cc27185430b0a22fc4648055022604fc3ed810f02fe066c0c181810586245c03987b685871b4cb028dbb0dfd05fe1e783dd07be0fe42ae898f122626340bf8bbd2a81015645585430066084c1ee83df2816066c1fc855d131e2fc44c695770e06581468f95410586178408a805504da08f409f87e1102d066e10983d907b60f7c50895fd082e108c963412d9716337c1ee83df025a05f40bd8a7f07f228ca096c2131306080454b87991716150c2c288c311ee21243f4811d07b20f6c1ef819b026604d4a1183bf09ce373450d83512c0a3994bb485ff025a1a1c20b84230d5e4b1c20188e6877f1604291419b842608043cc85430b0a23043f788c30fd2066c0b985e300e20dfc4e284cb0651066e1ed83df02ae05543fd411d87b20f7408e856d08a9047608e8a9713061a8c10989a508ca1e64100857104260f6c1ef819b073215a450283ad077e23ec0968351143637345398157097a22fc3459693019e034406c895714ca4cec787468b875a29fc3d395031e1e05e44ab80d10f8112f63cc821312e630ea1dfc7990402084c1ed83dd07be23144b98a7f2a0614e42a7817903be1de45328eb90a06055c539412d8f32084c1ed83df0259066e3cc820104260f6c1ef8357033604b637f812d0da61fea0cdc21311f623f4462886b12e60efcb4683811465047635183d907ba29bc345811d10420e640cd84bd132e12040828922897b084c1ee83df070e583c2a58a3d06ae1c7c392853912e9066e1ee83df13420e1c2a58a3d0e3e1c9429c8a7a823b0474537868b0f261a8c2c0821307ba0f7c25e853914c2066c2b496d3286e230c46088c911ee238c4358701134229ec1c38a508e03084c380895b17e20d5c37f4701870e56cc528835712e9066e1ef83dd0a721e4c351857104261c841bf8b3f0ee21ec40cd897f12ea256c4b1897b0e4a25cc1c283ad0c9a22fc46786d10da627744b2419b8f620dfc1ef83dd0a720f643c98571042608042c288bf13160e140cd8701151e122c08289528e03084c1008585118623dc3d88771133604b438086ff0da627743008a1493bb0f6c1ef8dcd13da289a4cdc77106a2059c4cd89dd13da27624cdc77104260eb49bd80cf01b24cec51189ed141d262e4d0898b1336267c5f883ad0e4a5cf225ec6a30b021c7c3b78be72a06298451e84bd12b60e1c37dcb3f0ad112f6351871f147a0dfc3b787930ae2084c1008585118622fc47b84bd070e0f242b444bd8ef61c7c10989a113160eb45f886ff119e1bec1ab864d0bf615a425e899e97e30f6c1ef86d10da633025f3c77b0e3e1de43c9857107b60f741ef817903be0784281847717ce152c4ad89a1131626644cb8201075a055c368875097cf0f6c3bc83df03be140c0ea876f0e3e1a8c1098a3d16f215a4a1b83871186256c4d0899911ee0d5c0964b7986fe0f2a3a8c65516f11c861ec83dd07be28f438f87270e4a1c8429c8a2914f6266c4ba83890ea204d495992bd257e38ec24d4a6f823a15b409981c4823b1a2c08e89718296071606681c49087299c6e68a108d17084c232c4c904ed0476351858107be136c268846506fe0c644b88a61221242dc08e8a3d0e4a210c3454a3d84260f0ca02820112b525c63c9821307b60f741ef95030a72077c3bc871f0a060d041e18999131a256c4d081570da20d44100962e88cb1e4c2c083db07ba0f7c4b890d321a2372486a90d90a962fcc4ad95030a7208040bc81df03c21de438f877b0a0611dc4cc8465132d25c64b8858114c20f6487395a720fd25c61ee83df07f2540c29c81d50ede28f41c18970947b263c1c38971879615a226dc27704270f6c1ef850517ce084cb2484fd0ee2075c2c78bf084272f9c2828cf117ce14146038d1914d6084c2b485b70b6216a42dd897107b20f741ef899909b613746748a6f0d960c7418d835714e60e1c92f9263248e49a48a48a3d24c934665f3850519d2143c286897e980f) (ReplayFast.packedGroup 6 0xb2e16581d10046006c04383d907b6207c6f8418985960744011801b010e16a41ec85b107b60e3c30e8189137a37c21c7c0550f521bec0e882cb2872008c00d808700aa0f6c1ef834906a6207c4d88f9f1b9a0c8c4b681e710350b2e0e8882107320edc1a9940f08fa24a20e8c1d107320d2441082cb141e11f449942cb8046006c043829584820a22136c84f10090746011801b010e01540e8821f1a024cd210fc3d907b655ba0e8c0550c2e0a420e5c5690313340402a4113852a0d2408981891266072c2438a12839701540c480230426006c04385211389062614a834902260d4c22a89b100aa008c2d882570312285430b828a831304b423d8a0e8227074402a86e303120a541d383df07ba0fe41ed8d8f0722053c0f38113077e339c5008477127e500c1098a5714b65a4c4cb411380aa0a541a9818903a2087c371966b07be0f741fc811308f229da089c055060a264c12082311b1e077c0a786e307220e9c1b082130226255c497894b0a8a19541369437124622fc1c7882b05960dd2089c0550dc60e446738305132609041188d8f03ce053c1ef83dd07f20f6c6e6811303fe0e9c1b0846314d627d448d8a8b0caa1c94a01899d14c205f41c387c10ff21ff40e58903115a20bc36a86d7271e20a4475446380aa1b8c1c88ce703fe0f7c1ee83f90426118c2c2854309222982231c055060a363c0a781ff0426230c3f4838d04ee0354190870f026659fc148421f80aa0c144c98d8f03be053c371839107be0e9c1db83dd07f20d84109821f138e27543ca846508c62722232c5a907b216c400d83db29a6564c67541d180aa1b8c0c4829506a6084c07681d11b1e0c141c8814f03be264c120808513aa27142328521139111963ca83df07ba0fe44e383a70426118eb498987071e243a0e8c1d103120a540ff83bf0902015437183911b1e053c07683df07ba0fe41ed8dcd02260edc53b93391516118c4ce814b01a90efe02a82c58dc659aa0e8c189052a0d4c1df805507b60f746c781e708ca015418289930462363c0ef814f0dc60e441ef83dd07f20f6c6e6811303fe084c4f48a5714ca0b842318997071e0dd414982c5105a03543f4813303a1118e1d3817d1b0d0efe02a882108c5062614a8353069201540c48821077e034c5078463938209041828992877f0efc14a834906a606244998455871a2e1a201d71700a90efe14a834906a6062402a801b1b1e0c144c982411252564c0df418980aa0efc371840307220622201c0cf07b60f7406880d308ca27a20c4c055077e1b8c067840303121ea440d846301b211544e0446380aa1ea44d684558c2e1b1438a4189877e033c1ed83dd0312118c497845508cb280423b446380aa0efc371812d08aa59ac4fa445580aa1b8c06c966b14b5100e502895701b211545324189877e100c0c44455940204da0c4c0550dc6033c1db821307b60f7499a892f0312507406c837f127e1d7c4f64403871a2b121dfc9d901a20364499812d141d09b61098957146e09b2191c6e306850b0e3c98584852b15a41c48cf500a909b61ee83df128e0fe449b421fa87226d4182890c83970eb43a841a9adc219ea0d3c5770ea1066e3cb8601112505fe3c0850282a71e8c33d40558a16015209bc3db07ba3a1209ad4472d75041606f857a81ab0e34182831e80e70f6c4108e8f1379015602a80d500e625f44ce40d581aa158408240d58046006c043807301aa38bc1ec8cba822715d42b98a6681ab0354a4a94ad1245035660b847d0aca2e2a039c05500e6015c545407380aa015c4bc8a8700e6252c06a89f5025a296c06c8655022504b61ed83dd2dc90356039894b0f1e07d470c891b04260f3c1ed83dd07be20841cc8a5b070e0d5c08e85772a422194434886100e21fa43f9885f10a6369c09a8137025a2a0c6d18113039603543e5815314ee0fe42ac85391456540c3bc957703be140c3688a6a820b0f641ee810482a715244758e1d035504b61cc8387032e0f741ef945d05260424a5880ad14560fe4530945f14ed01ce70c821300e6044c6d18a83182e296c32a89f507320e1c1ab80792a4104761ab95b482271e3c0fa8e191ce60f6c1ee83df022629dc2ac95030a7205e40ef87790e3e140ca4f8a6a82271e3c0fa8e191ce60f6c1ef85730e4a05f40e9935d11a2284c3688e1680e7034c0688d6c80af15845c5405580ae04b402a811d00e6044c1cc85690426152c3c981fb0b0a22fc42981970ae20f3c0bf8a7b123227c41d6819b026604dc0d38e8114520e1475494b102f628f4343829502a60e5c3e0833501a2251a0d3c389034e28441b382f90645069e1c4961c8337084c2a5879303f6161446087ef11861fa41ed83df030228a40cd817528920554421419b87120d445cb8a1083030e14a18417f8426152c3c981fb0b0a23043f783d907ba0f7c2ac84e32a0614e4099817903aa1dbc5bc81a88227084c2a5879303f6161446087ef07b20f741ef960f06ae29ec1fc8559145e5c74271407380e60dfc3c9821303f605f40894073acf6084c2a5879303f6161446087ef1d2a33b42b4837f00e60cd44a9848b05ea2a3a039c2130a961e4c0fd858511821fbc676837f1d2a15a41cc872511861fa4039817f030205541a881748303122c6728a1482ff1e4c2a5817d042607ec2c288c10fde3a541cc8ced0e4a))) (q (ReplayFast.packedGroup 6 0x20ac43483ad01a2080c485833303a50cc63ca974112022482160c6d302aa0eb42b9818303a64d7442582c1066d0cbe2ba950c85f70894110899284f3008411080191b3106960eb83ca82e3055c3c983590da257bca9b87472cc9047608e81711dfe09e40d2848105f625320d2c1a50442088c9d38a5c82e305c408e82fb15023bfc13c432786ca0cbc19893ec85f7088411193a6851b1b3c1a2427982e204740d2828d04f22522146c171023a0694245848314b109e623f893c842f1584290858a83970e0cba041a581d6199c58a418783b214b20b8c11d1dfe55cc110950104464e9c16881d90ee619fc01085ab04420064290965b010e09e414689bf08fa249208ec223055e04741d18a02823b0dfc18f898907b627841c689db02f604744f9854b2d6602b40b88594823b04743d793652d66279c063847d1255060664f8d8082e31fd40c0411d82e2047411283a3064105c650183db13c2061c4c4838703f2047411284032b6621a43f98171064e04cc0d289db039627bc2a48bb8834b0f6c4f0838703f205ec0d280ad148d05c650181871312100c08e89f7071a276c1ed89e103f256cc43088531d5205ec43487f310ca1fa443583870f3a0e9c48a8225042e08841928181026627cca1981a50a9227bc6be89e712c215dc32595770d9e0cfc4eb82fb02aa0cc40b881d3223e00d4276440387b62784112822112c20d5c1a4840313f9061e08e82252d0104761ed89e107ba280c08e8387070626240c389da823b04744c4831f874208940a5831e8807264c4eb411d93ee0f7450186a307b627843ce81f9023a27bc0be85490e4a125c1fcc0ad2d6504761ed89e113ee0f7450186a30f3a16ac2d981cb13b61c9c08e874d121221ac48082e913524fd41efc6c50c3104760e589db0e4e0f6c4f081f90f3a0e9c2a589f31afa1b144f389fd0aee192c08e89d70da60d2c46788612b6504761ed89e1074e089411088b313d61b444678861023a25820c3c22504460e4c0c343dd87463e321edc3971f190f3e11283248587158429084de830307ec2a588c905861e4c4848225070e0f3c43487f3030204cc19286a314a21d344f787270396276a1e7c387044a0f3c4ed81cb13de294435183d9871a0c821e7c9012b6a0e1c112822110ce1c9c338874d13ee1bdc33c89fd0c2e264c4d4834713ad072e0c981ca83030e1c2a581fb03023a542f189db13de05e40e543bf83ea3aa42a5885b2cba23140b682c2874b1de43b883892cda0de21ccc3a106510e4636981550fd2212447b81752c0a1bfc0999552871f17bc143941686fb13cca5c42cb8a3a5b6a156d757074a13c213bc7810ee61c4a044c0490111084e71484190425087e2f387628427109c2068fdc842307ec0fc81f71619072e11282230e760df20dfc1f903ee24e20c4c54b0e9d04b66e78c268227058c37695431cbd02160b4816d1f4901ce7038e0a80af006c35986c119b9015606396708037084c13b80550a42006a011c6c50651006e00d848509120e3c4a5401b87b601cc096805509b601cc1ec870f004649fc00d90bd07b201cc1ef927507ba49cc1ed9271079e20048a5401b80aa006c30b84db0a422a0c011807307b2132c0a59279133e29e42a5855b1525008e02a801b0c2e015c50a84db00e6084c685852114da2a0c4bd8201080a107436c401b810a008c00d808b00e60f641ed8fb9080a3eea042c4110421015e02b8085139e25ec03980230b520f642d8801b07b6022c30e807d03123ee2042c057039601541ed83df1b9a06fc089832328722084042411383ce206c1ed83df1b9a0216042807307b6087c156895f125225b408942ad80e60f6c1738943123e0ab449f421f810a087a0dfc057037e0154191975b287106fe00d8023011606fa156c07d0559084603983d907b61074938412d87b233e2089c0791f75015e08982cb025a297c089805704210b2e089894f0226015c2438a82855b0fac7dd41899f7610247e2411380aa185c03983d907b633e2039c07300aa0f641ed82cb055a008c00d8391010e044c4bd83db07ba5b940c4439180e6087a165c3db0036008c045807307b255ba156c617182901ce0e58073055a044c173895e80e701cc16542ad80e6044c15682cb1a7a25ea165c113123d0ab6201811312c601cc08982e1123d01ce08982ad00e6257c16d896280e70ab4089807329a6257c174897a80e70edc1568073022625bc23c8978855b044c156882112de100c23d897a855b044c1ed896305c625ec747896f08f252544bc418988f625ba09bc38d0559044e0c496b103120154aac85690692008c00d808b05960a2c1cc8113026e581c50a87a9288504de02a80230b62095c37183910e2a1dcc3d4813714be084623c8a8282270e64165801b0046022c0c480552ab215a41a481132c0e534c50a411380aa062409682110f5615e4165801b0046022c089828b0462357c2dd85b70b62095c3718be507f2599c1df878a87f352540c4439980ae0e621dfd63f0e790e661c7818887231b1402a42cb8036008c045818900aa55642b483490c2e0a1c1658057071f0f6c1ee847b090a5b9452d42cb80aa285419181e705962c0c54142cb88f204b452f41d184be33620c4c1d103120b2c2b4835300f224a2165c2130046006c04389c500aa0b2c3888b3e859701541658d010ad1) (q (ReplayFast.packedGroup 6 0x228605381f0912f1b8c38a4885859e5b3a435c7810bea11541ff486790ce21ac0b7816b20e121ae7bb816d1ebd219e9748f82909f4554228914a8ffb173c11441dd83ba1ff2185c1dd0615191e0ee8646909707746a5484983ba5d32421c1dd2d491a5e0ee86968d1f0774347482f83ba4cca416c1dd2ed520ae0ee8e4a8d33077434c412983ba04a2414c1dd27e5208e0ee94148c970774325482183ba4dc208fc1dd023d1e2e0ee878a83e307740f8481b9bca39d4b0f481785b60b7458448018e3e1c5a3f8c1dd0ffa0ffa3ecc6710ae51f5e007800501651f1601d803920e11f06030828729051e1e9e293b48eeb512c01d958e8e0316bc2d3861c8b531a1c1968ee326b237b22bfc29f0b7915ee5558aa70a122aba0f5d351113207aa2bcc0c7011907be1968ccc83bb07743ba87870cf507760f7857903ba15fca358b1a8ae709c450545638bde1872299c5ad290913ae2a28bd2881300ec7d943f9887a0f7600786fc87b708a4404880711a64ea4357859f11a90f065638abf0a8a2b021decd2f08fa2cd21d2c56b0d7a50621b2c5310a650d169c886830cf50cc63c087730cc6197c0e78716865f370c2bd4327a9662d0c1c18b44858f1a2c3b141a5874a27b41a0876f03490a363d187010cf5072e17082e7184906feb3796c481ff17443a184eb07c503460df811d065e0f747c6822101a20e5c1c68a31143a1e5407f876b140d03fe7c6837f044a088445982fb144a259c51681570a2201dc1a9945481a306fc08e832f05ba03441ee8f8d06fe0e5c1d083270396268c4c8833110d21f6414683f901fd0a3603b895883970cbc7c6839707420c9c0df811d05ba03440e5828d07825acc05682c7073e1fc43eb80ff00ee25aa163c3650a9235f451d428dad6605ec1978f8d072e0e8419381bf023a0b741ee81cb06fe02b41a2828d1522196c33c93651a8e17ec3c687a9151232c454a858314120b1a1a2c0ad037e047419782dd01a23e341bf833110d21f6403d80fe865f0f740df82591f1a0dfc40d8955077a0e341d08331126a248443481f90fe65acc0568345073d0c9e10181f713210b1e1e08f8d071a16a41ab832e851b05ec101811d01a23e341bf83ad044a0884326879d28d221a4430882b10a6242c16383db14fa15cc3e2872903a60c9c467814f051a28621edcd7d09162a221e0cf8d072e0e8c52743458396152c4a485491afa251213cc7950782218c471886910be1c9c2a4856528f652ac9c793b52692026c21d933e837f09e44928f8d071a26cc1d089850746274c1cb834513722404430817b037e047406883ad011e10243e04345823a0ae440b43378da20c7e28693b685931b8438b41cb8396208c40041cb9f1a0e8c7c683a10592072c23e899483970b240e5847d14c5072e16483db08fa0b240fb811d01a2023c7c6837f075a28d4170833110d20e34510817b03a6053c0e584871a8e29620e5c1cb10c21e5408e822504421e0432483452aee0cdc50642c990420c7c2b1893d104625347c6838d1242255449c8795023a195449a82c9103606044144563927a20a47c6837f0ac63684a3f955d123a148428d81f3127225444a0879b2c060d5c454482988f22522411c48908f624f2199c49f09f90b260bd811d01b215dc7c6837f044a08840df8939078221a44308eb9105655dc0a782c90d9e0ccc1a2893090430edc1de481f8d8a0c9240bc8171cae0b6c49c44098812257240dc925023a0b6c1de41818302351a40bc11d05720b7472b4801929a11f452e47fd80d637fa3fdc0e900591fd61a596e88113018c04447d181e600d4479970e80030004006813c8f6f045c24d47b3a00e107496f47a79142237a3d2c5530a36163c0eb95108edb129c016430b8bde08842eb870b26e21a3c31b85bc8037006c185476380365412398c01b0e611d7e00d88228ea3006c691474f803632420e7c01b039d12c600d84b08e9b006c534473380361cca39dc01b1109064600d81908e43006cba241078036041a38fc01b2eb11c4e00d949a8e07006cbb346b980361ae2124c01b04911c0600d8c948dff006cb6846fb803635fa36cc01b1c651b5600d8edc81bb006c06e46c980363372360c01b2a991a2e00d93fe8d13006c9b14683803650aa327c01b26fd192e00d93da8bff006c9d0415b8036056a2f0c01b268916fe00d933c805b006c01645bd803616fa2ddc7430c8516de16782b08b674d7c3a187d10faa234c47085b18d5e167c4e845ab8d0e3eca1decf8d072e24e2197cf8d06fe04741d6822504420e8c1d08397143228c44d189551bc2293c459817b01a20ef4538832f10d116a67c683a31301165608a86870d0515ee6af8e1304d637da248c5a7092115a60fd89e483971e540e54403880627322b2c3871a0d097e12d825e895716bc255455d8a3635aa2adc0431b25155e4829748862316f418842178f56085a2a7c51d1bf914b66dc8d1a85e303a4178437182560dc2285c5c91b2d081e10387b289e315e444b44ed80360ae408e943a89b70eac9ae40b1807202c21a6c34d2c5512f62de96aa892316bcaa844838a1e58d2188c6e7062111fe1ab952088cb07d49e044638dba5952134c1d1223a44bc1348f7488ab03849a94409844a08840aa8157135e22cc4e14403823a0b6c16f8a4287971e942ab43659322152c51f433790c2) (ReplayFast.packedGroup 6 0x1bdca9a91e709f6089439d4703902a1c0c4a54815a47210349104703902a210446986f7227648cc91684f903de480418b91e4847b09643cf9085214a427c83790b30ba608f45d69565107612d485486850e06250443ec35106962ffa381d06f2166174c334c2990d5908f611e84b5081a42aa11ed06f2166174c1e985e700b6086c8568dc504b2176426f90a90d0a1c0c27385230dde183c30b87110d5a239c192880f1196089411e8625057216f433486988e071a142e9887b07e211ec381487b90fa21ec406889f12ad1e7e26684d90f3d256e3c287770e2d221e89a911d0bce221a4acc0872a6a017c27e495789322556002822a923747b48ce91f90436179c48d4801839e200248dd1fb123647d2441c62b1105251e06882870092021c9c2801f00ba1c8416887810bd25b243198521039e55821e2c0d1050e085cb2d8087003e1d8a188c9470aee160458d861701a23c0c2ec8049010e4e141e2894f062225343b887a315720ef4855923709aa13644a8d2330e8648e2188c5811636185c30680d10b7a12ac188953523e6121cad8494f8bb212d429194b70ee2253439d43c5a70a012404385770b022c6c30b80d11e061764a948ce5078a07544a6894f096a148c39d94b6929f17642c08b1b0c1a03442de8617095654d485584d5270e48cca938e370a8a0ef24a3c0d10aee3c0c2ec8049128e253c58d860d0c2e2544a948ce5078a4e140ea894d095616f4a9a90ab09aa130c9c39233245a38dc22489538a4e488a4a8cf030aee253c4a58b1b0c2e183414385d90092124e58d80d1010e4e1402f849306860c443b8894d0b79124eb8184931bb656c24a7c5771e0601242c98561042e162c04387710f5e37bc4a4894ba3e610348f649499a6256c42448b8119a62e6a3cfc79f2155251e0688577050e3c0c2ec8049099a133c26384b521664214852906f2152086c2f38947042e021c9c2801f129218642d785eb1bde2a824a4d0ad216618343d78591129a07542de93870892429c1fc90b0928f133c84f90a501a209642ec8b1b0c2e251cb81952919ca0f1429181d7129a1cec28149478ba654541a58941ab3620c22bbc57701192416879908d222243fc88991070bce086c49045a1a432468c2f385a08f3f10348524577aa6201740308945003a031c5d98b030aee1e7c482893c921f4e1c22449059296393c3d4894c8f3f15dc063953100ba2c0c5d98f0300be2434030879f099e136426189052a6a1bbc2069039242e488434284092269241651c91f28f3f429420690ab099a131c25a8523216642b48548323213e24ac3358703886a42c22bbd53100ba2c0c5d980212d123c0c02f890d00c217ec2bb8703214a250485584c70a462524487470380425a242fd84cf09aa251c3cf8c5716be313c28783eb243115dea98805d16060084b448bb316ea031c7418f0300be243403089450bf601c41f0890509aa130c4a3879f18d227e42bb8c57188a2d7c5ea9699270e14ec63384450e0524362ec82cb121a187c25a85eb0a052416a98805d16062ecc010968900c2017c78185fb120a251c3cf890f18ae2d7c627850f07d643ca4a6c6570cf5252eabf8e4e92931e7c24284790d7a1e846288d630cf5251eb7081532e5218824a2d3612d5a0b5a4a1c2e1184525064a08c570a2a2d724a0c50707d6313a49fd5c92ac6119a3b5d41d08f21dac2838ba0927b335c4fc82db05d211e4649493199ae24c41c38939926634cc2428d2e926f00e477480b4926b442c80d8b1921f9087e83e917522fe087c8c147f78bce24822bbc7f70aee313a499c47b08f23552498d54510fe24be23d8c0090ff2efc69f8d2b199e143c43f492b99ae2dfc1a98485297924a62878d42924b18d422443a5874a192a1dec3bd090e5c2229fc7330a7d10d62e58743086a16ea491c2dd05ce321a490c62b07aa172c342939d2769247e3a185bb108a1ac248ed2372076488c919913b247200ecaf8491ba3de0fe48f849198d0a0d6a2d9c5cb0b65233619682fe8b4348dc9169223234648cc2d092388ed7143c28a8c991992315c3b58d02910f450c89b9141223a44f489c85a184360fe62e5862b07aa149c34288cd0b42221c44f83f8843f1034315811707aa448c816918f013200e434285cb043d1d9e01c87671c39245e83e840d20ed24568139155033e41c20c7c18f031600b247ec5d91226012447e49138cb659e2487cc570a4601242ec86450a0a17ec1f080710e124e240468c3310fe313c747967911f921fe1f5949710fe10b2486d7612db62322482c90b00425a24030805f0bf60f84038808f0ad612ec2288559098e13f408581f3041e1e7c62787f708f64d84632479f88f2310462a8b5b189a2f443cf850f120a583c6298349064630ba3fbcbd5188a30945af8c4f18ae31741d3850f02ae03641f5817d085a22043fb490bad4611f42438c4e92133f4c20592ba920b07fc1ab82ad08224db2481c58d0b16075c66d48fd9ab65ce247dc8fb090a11ec56a8d5b189d23ee6328ad708f2356c62848f38c72088c3b887810bd61c7c73f44ab8e761c121c4c3fb0956119a0d2c30507120692475d41b08ad09e65d18b89168e09e45ca48d5893e2c8a153c2a7031e52d2464c5d90c3d22ce27682d88be701a403281f0823717cc08d93d8915b06b40f848a98a2e1e64afe93671cc9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x864094840d2356165c95041298ba64a1494585830ce21d0c9da854d1172237a001c1ef0aee096478180490252133c26a84d9098608f419a80030ba621cc1e9843d0d0a149c29d92fd0dee125447388ef113220344aa849a8a77149c217845908c2188c358853b0a7207543b7877b0b1a1da2358cd2714aa051c5d1835719ee0f3471b80bb0b7d188e42687030a72020405d814714aa00b221ed319081a4bd21e9d301081a4c7a001cf0300064c0c206932080070964001862325ed000e29383d30ce2173c9da88d711c24d44406843d000608aa1e9d309081a4c9219ac23d0252130c26a84cf03de15dc12c8f03066a0f4c2e982291012234c24a86f725f24bc43cf92fc892b1ab4358868525e61d0c97a43d3847a0cd409484c309aa133c0f78577050e09641e98495081a4c3a24ac5d30452200c4078899092a10348de91dd2745125623385252ac6572415c93a3237a46e434284e909290f4e2e986710ffa38144018809100e167c312862d101e234c9d486ad0b761bdc8dd930d23b64e8c05584670572558c1544335847a04a426184d903de15dc14382591e060f4c97b91b525de113482c930901f2386c0ce86711006202c19a91d687a704a426184d9099e0f4c311c40d26350f4e11e812909b2133c0f78577050e09642069311237e1134831932501f2386c0ce86711006202c8ef8335919623d211ec12909b2133c781823d1e0604a426784d507a63c0c09484cf098607bc19a917522e61bdc342917b0ce21aa442285ba866b04a426784c3066a04a426781ef081a1e7c8c645978bce0fe21e9d189081a45da19ac40d230508f68be840d231d04a60f78577050e09647818129047a133426384b50e060cd41e9907b21fa21cc88543d39e0615dc12c828703de08f426684c7096a04a4381833507a641fc83b906b210641e410d85e707f242021e9cf030aee096414381ef047a133426384b502521c0c19a83d2887311841eec73b0b2e188a1e9c21907a60f7488b9115211e440433887f687bb20ec482911b22061184293822910064d4444c83dd087124163388435220a11843e1d3b526922eba1e9d0f910e643ba19ac5d9089a0cd487890fb21ea1e7c87c433587a60cd483f906b210641ec84090130436016c2f386850ce2172c3a180f90b761f0c54688d711be41b4465c8990fa602ac3eb8310866b0f4c19a85df0bce18648479093211642442b7c66b08690cd641d856f2212407c01d83348adf15bc886910b203621063388e1b102b4f142dd456f9076205401d856e9077173c2e9911a902b408c810879f8ce210d22b7c335204640843a18430866b08ac40587d31006226410c80f901661f5c048831111961a1488d867111e90c462cf862509361494224423d8ade0c440f78577050e3c0c19a84d30896103411e43358aee04a4381856f0092124c19a879e89270f342c580870ee21ebc6f78948866b15dc14381ef025215bc381833500921764206908d2222067484b85cf04b22c6c3068d810cf61ec43d183bd0e92435c24984870a9655f4155901c8f3f1034887473b81f216e601d95750b71188e07c80991aee16e22b7c311025207bc2bb8f03009215bc87d84d31e0643cc87a85830e0643e433886230a1a14644ac858b12061ebc5d846239a62360433d87af2a2915be2bb81291e061c0c87983110d461bdc26f86230ac25452188c1290aee3c0c26084bb062243cc87a90fb20ee1c0c2e986f71a6219ac48f90f8862312ec26081ef0aee0a1c12c840d222641f4887908d0ba6016c2f3873b1c564074a9f8311045615bcabe880310160ae40d1880f0fa6435c41885b9065a43fc85a836f2b911cee226911110e643fa381c6170dfb085c58d46698bc213f2094c0c70252134c2668bad098215dc076828704b23c0cb3884fd122e0ac4362953521e64074a9f908d044e200c405880f0fa64e8c2dc80b3057243fc04886391c9d0cd6206907c86234074ac69096825303b40f7857704b20c4419a81290ba6031c22c82291006201c9d488990cd21bf4810958d21351bf633893b10b764262334c2230156119c2df85250222129c37e91092216168633885ba825303b40f78577050e0964781907f210241dc8358dbf0ce2086c02d85e7151a41b411185a12026040405d844d020616fc83c812907f241ea2d0c22301da096405684591b5602ac2338639057216fc2d082a88b7300ec70e43358aee0a1c8498f0321f6179c02d9083062203b40f78259223619c40ce909d1b56088c15c83350156119cae485bf0b43129cab143358aee09640f7911b0ce2420caef9104862315dc0f7828704b23c0c25d84510ac2131c225967109fa245c11e95350dde0c4420690fa8623174c2d08934847b4444338890483df15dc1438f0300920c4404081ef09aa114422590b120de405458c90a683df1e7c11e84cf03de468c20691a083df130c26782590bb20cd44a584cf098609642dc840d226a485c91085d30d0a1ab447388ef021e20340f7822b23c600ec1128123207202ec01645b9a27648e491685d30b431a143344335975a1bbc38183350b5a16e430c9689129a1dc43d184fb2a6a48648f992330b4220c41a8844516910cd64a583351062486437b9220866b2eb4195832d06a21cec91991e5044a048cb44802d062e02ec19a92012076068c5a0473b8dde) (ReplayFast.packedGroup 6 0x1334282805b000604cc781807100aa064c29183cd129256c40e28329071a19aca698d470f5e0604b8f837f0cae164472781f303aa113429e8887007e55a440393a902ce190c91784312489059e23e827902ce125423f8cb2843f1d2c00181330bb2012410f84c1047a4e143588329071a157211ec21f00b6012406396b308b208f404082b108ce02ac3b6423d818e5acc02d8bad01da012402a81290e96000c78185fb00e20f84a9883c52d6a54b4486805d0bd217ac3b187131766241c30588fb07a61e7c4959218843f016c001813309be04a478185d90092087c010805d047a113406680c7011a1c0c2498b1b12b2183417e8e372e3e10246c0923312a648b2204c08d0c1a23c435d85790b7a0a8c31d42fd8e6614e211ec05b0e96176422c82b10a9a119c2f4956305ae572210fc05509be022c04380c72d66116415882b70156119c2df83190d4d015602f8055010d016e781804909761144263805b09fa058429a405b8ed20f842ec80030e9604a426984bb08a21584263844b00b6185c33582591e0654d4099823d043e55a417e880310e63814407930b25da46dc82d93110b3e045c4188df906a2102202dc2b704b204cc78185fb00e22c6cb3884fd087a1e7c11e821f05fa0e5c66b846100b50bf68308d5d261d016e01f867110e6173c702930b25da46dc9888d290b36016c17e421f843e463211ec76b04791e7e0b694671762141c43f476ba44644ec58c92368ed31144b5984c70ada15842b584d30a8604a43a58f030bf6012403883e12a620f1400e805d00be17a42f59761128a1c4c3b4862116361c5c3d680ed19ae23ec1e98b7f12621daa3b4c129009254c400e874b08a25acc26383c50bd61c4c2f4860b11e2241a358c0d102b60d0c29d86238ee21e0433d45e785560ca22cbc0390fc21f4c7734579a70a021c10a8959003e017c061819503e115de40582268abb130471183248a7710f402f80868a1b4cc428697148a6b59c404344e999a6562c692449599fa0d24663446190fa11845c08eac88c357fc1ab847b16f510f619183430bd6186221dcb7f068e0fc6242847919890f4e49e88fa847b40ec206903883d72ba416d8b0c825307ac09482590af107ae09482592a621d2c02e8945004200740f5823d078b1764464861d0f522534400423d8b5a393a0f5d5310e96007c00e80030266012426684c7096a116421c85ad0b5e17ac22493892ac658920e3c51b1205064e28e85030ee21de43c087850cf62122094c23d03d6112c22681290d46000c0998f030bb25acc15880ab08ce18e447981932ce216fc74184a7270e137c29e85030e9e148c3b794568327000c09481eb089a112c15884670bb223cc11e86a30e9604cc78180490e06071c0ef81e1032614d428195c909be4d841e28522838f08f40f5844d08960ac423387032b961764479863901565acc0248f030bf601c49c385bd0c1a17a458d8d31079a251c2ae8087055220a4ab181c703e612d43c6894b1ae64db4b8a423d800604a40f5844d089654c421c8f0300be24342f4805d004202340768d4f11f6182c62d894f20964a842d9929c83d707ac094874b00063c0c11e83d3229e4a448f78437100e4ea42d0929287a70f4c88f91af10e646721e9c21b0bce0fc44018437081a0f4a21bc5d31d810fc62f3821b113210341e983f1096a4a8443991f287e31a8c48d88732532246495343d3a2b245548a983f9096a454211ed281087a47b20f5c1290e96000c78184bb08a2131c0f59281229a412458c928a83d707ac23083f107a608f21f8d15925324a848d785d30d0a13a402d85e710f60fc21e9c4610876223440688b107a504a63a580030bb204a4226844b092a130429d84370562153611184670c72506cab181cf270e572430c81e126c110de2268437088f119c1584437899a17a430685ad089611343a58447086e2c6c6968e4e8a771304225844d0e9654c400e805d128a10e42d684492ac627fa24ad15b255247ec82792ad01f2067c2e7957c887354c4010801d089611342ec88c90c3a1ea433d8e090d064e1c741808c8253000c09484d308a2456c956904f252a00fc0f7c5cf1e32386a094cf03025247b48fd84cd081a47ca094cf0302524a5494084cd03d71034947412980063c0c09481ef099a130421c914d25064a1c824803f022e026407c80b303d61f2a21cc461047a0f741e941efa51a456c21c904e8253000c78183e1087a11840f78129099a12d48ad92ad253619c42e787c28253103409484c1254507be42781ef254d10f68a6928b03df00fc3388a1e82531184206929725422ebc338935122a6173c46b93b480073c0c001812903de133c26c92a3081a4a320f7d0bf219a133420690c48253000c0f7857704b23c0c0948495087a135422590c0887b431c94384cf0879125624a90c120e2113480b88412195125626784950a761034940844d20922104945453ba51e11348258841254112561e9914c8253000c7818129229a41c426783d3881a454a094c00303de15dc12c8f030ba61cec09483d3099e1354943843d881a4a721e9d01708a2431a094c0031e0604a410c833509864a0c2069296866b431420690be8433133c25a90c2825315dc10c8003050e3c0c09484cf210e42fc2f383f9219504a62bb81ef00060a1c7818128847b103482541298a4e)) (q (ReplayFast.packedGroup 6 0x36c5b585551c1114fe1a0966102b50a0e4bf89348037031cb38828312ca006a216c2b1137e0aa2141c2830f52089400d86790cf618444dc42838a7e006c39e8e8f0cf2188c4ec93d928a2031c4f0873d0a7e3a3c00d865b0cf2188c47889d9046251c45ba93650f1a17ec0a9942707d203840848071000e52e415b837f13ba25fc9a094590a860a0c282937d091e24c41aa835328ca2f245dd94f1169e21a40be94a4850716144618881103a0a0cad3842c93c3031c39e94710a7e196c478815313a23a3c33c942705f2042400393d313ba24d4a2c8543283a2d6461c8bcf077e312a4eed1eb2b4e44ba4ecc5ed068657940af84008e7b031c39e49c984de3e924e0c357179d26fe158836f056d1cf629f801b2ce20424311867906861cf43e0945d13b20a745b584490ab251624bfc97f06a60d646874935988a319c1ab8b5e916f1e3c45b4713867a0d0c11286ea8a835984389453f818e006c33c89c1137d13de2a084bb0a7d12be20a92708037031cb5889c90cf2184c30689dd2d660ac400d8523095e3bcc27b9671032513de2918b33094216fc15285bc895f148c15882b72d660a1ca1a86130c1a2d8c747941b2b9202ac27b84f509e65c7c741836f0b7e1a8426889348037272415896b3050e50d40418081095e000c15896b32e3e3a0c00d44af81060204309860d16c63a3ca0d80ab0802188c2df84af138525de54285190a2625da1a5c35706962e123fbcafb0fed277664f89c886f70e5415443139f1a0c4c1bd49db825607c24e4c0c713925ac24ecc29f28b927264e482b68037006c22b49d79c3a53249da49d59abe09741318df2939319e44e4873d8006301439e49c9856219e41c79435139126ce4d98d5e936326c48f549d39f1a037213fd26b23d209fc7db49d193a25c2c1c38381187d27465ed8bcd179d27360fc89cc939f594434149cd8f2a36924e4c38d138f572422b49c5ad9e0074b50431385460c4c1bc49c38bc213fa31dc6830c7501be2f084f300dd270612094348eb71e8c3ad84c9284126fe08496710f82188c1a149bdad8247da4dcc3090d0515f62be878a936b07448978f7704ca447a12fc693026107460e8825f04e209bc7c749b39ca6096c6fb49b1a296096c8d4496f932e25ba4d2c9a523e5243e48785bc90bb2174a8f49afa262569c8fe49ada41a569c89d49a98a4612e46e647c38f861d1463849a59f8209c48a949a38286052401649a1881e3fca4c7c98f084e104495d491f863a0c6448f8858933f10448b1499da7b208ca411c5230dda367234bc419081a49c2204c6570cb2102231ac23104a2357c41143658f161a5c1b286348cfb19f438d481b9036553a1dcc99d07724b2420792dc933b10642068e7a93370104809499988324e5a424c15d1091265e20c840d24111efe01a87be932b1c54266871a8227044c291499193224c142148ff09323103c208900c931f3f342068fd2931b0d641a98bfc93173f9c4c0c411259d1cf64c080028c6b18d439e49898a3a0fea4a2c94525fa109c7f84945881a25124c3d6fb084e10347be498589aa11624c1ca4d081a10648b14981a84e23f24bfd5c1173125f632b81ce92f70074a044979864e2d424bacf75083a44ca4b9c411243d25beb57920c92db47ac20291ec92d701048374969884a48424b3cb990a32343a4b2c62306810a062e7828083531e8c0d4496383fa2b024b0c1552b3255024afc30b0e2d25762aa948e92b312cc22e495788ae11742aa846692ab11d4001463b8c7616f24a9c94f0511212625184fc8bab17442ea8cf323351d4e2eb87531091253e2f7882e81af035c2a585451815252e3c08dac8f971f2c7e349499c1e4e624a3c1470059251620890068f671ecc21384191fcd250693b841d1f8124f693e8fc708164a2a49acb33026124c62898515173924ae9d2929e923f0ce440f491bac262f142898bbe9233388c27149179cfa58848bc490d9c7a24169cc94b891e7110c9a948cb80ca09522ffc01d0bfd232603c8ad69163401c96f84232645223654d83491595221e28296cc8dd3208c12a45ff802617fa2bec57d0dd216f243fc42522d921f665f8d168fef32e43fb8d0e90f7080455145898a5e119a0dcc1b90b120852375c6eb0dce16f22bdcb270af509de0e78276909f18d43c54845839e0c9234ec69d0e7921064208fcd080a3f2a420c411083a4aba3fbc35117311f2e20e927c8f873edc92f840b24c11e7e7db841d24bd1db67ca841d23911daeaf285228ed3131c22c4759a092105c826474b83b25312390caf706922c3a353d72d0d4d1ae67c687a30d7219da353c6bf0f421d622ffc01f0e4115e628e94b88abb5c0c23c8b068a6b1de43b787148927000c2499500892f011c1944493850e000c00388fc88ff11349a94313862616f2230c27304e23f5a21ec049298510eead784368873083c0854409839e585a1e2c82304ad09e6091802c847b05f43928496843f0174b1141f38f4217fc3ab4191a70a1ac2094c1910a79016eb70864a8007000c04685d91e06087c25a80032a62017c0c9805d00b604a43a580ed018e2ecc58184590a4610e4191860b0bd2335c21d88fa8007087c25a805b0e96071400180c71d06116415884672ac614f4ae4877b1a59071605f845902cf02ac1584003809217643a581290d621c0c12c821f096a) (q (ReplayFast.packedGroup 6 0x559a4edc9db143e4d0c32e95131479290e06580bf0d8201b42a04a3f8196014250fce5f143d28f63608a3b804a1b5251cc65d0ec5289e8f58fb904ca46a240ac5cf102a08aa1fbc40107ee019c6f549798c56282a47ed73507ed0a9615286688c7f18fc1154327864e25e45cf838117251bae55b88fc86bf007c375426d86be09b4115497d8cf6182c4be894a810b4fe45138084946f052c1944a31aec628c2512c223144928d63bc86dd0c7528ce6bc8ad89427194c39b49c98c4a3812042d1f3010a42aa4d2c9a51392269413d8a1284d311d4074948283a309a44da81d1299528c6af283fb1c5a17d41a14a2f945e401420d8fe0945f10a420e92dc945b3e0c20b917494572a6c56c8357159d249605189248ab3138427285591b5d28a64c284568dd700740ca85f2867f1bac19f4a2782de05b47b04a258c66073a511c5d90ac52886b3994068c6718cc31b882085b3078416c4a1faa12140250ec5591b6928560ff8c82928f05344a34a139f4a09d489d49ff8a922caa4fcd37d268613ec27e85f72a1127de21084071f7527264e48f8293b729d412793d904a20584bb049d99f861d0c7e349678bb25c42498c93112cd273637d846e91fb23f467183851a2d14c622e84570a6224924ded2e32b4e46424dcc56108b926ce1c389cc933b067c2cb497f871a58724b4c3a32e6125768178583205923f655b8bfc914f10e49c9408b81160232440c66d2479022e063808a909f00b4093c12713b5208e3a283da8e2b4adc95c8743256502a622984750151100e3c287770e290936201824c8eeb1e043b989948ed739245b0439585620adc1ca95c88aff15fc64b45898b120ac2318c631109d09de318866304ed1ba6a338ba708f22efa361c40521ed17fe41686e88aff10644b4415988e211bca7f81d903ce0562299c38d13fd10e60218a128807181c4ec8d12849b27646234113914e572206ecbe91426089a045c9f701ba0234003824d054e044c21c84cd0092564c045805f06465ad4a9684cf2c2e2a8469685b51c9d093606e80072a5a0adc158838d08ae572431c94ff0e79037612680492b26044cb4a82a708721334b0b96b52d2e023406e88fd0b8e03b46a788fa87e70dcc1c7d5ed06290936a9688fd049a1dd472783f3071e540439e43f3822610e4126870913660234a9688fd0eea393c1da82b7071a535c15896972ce20c8c1f996830c8e4fbc22e853108ad0fce191964307a614cc11d43d3853e25fa126c1131c2a0adc1c682b12d2e0234b388c15049a4d0c22b96871a5a5722126c3232c865d8c4ce94b907e615fa119c3a30d4d056e37186c0822710e4119800711fa100c046952d2d6a0934483815b056e0ac4a6b838d0225056e02480dd02b626e2089c08d022633bc4ae83658b5a16944404113876654b447e852302261dac3da95e51b9a3644376845b00c21d441b2424d846610e404680ed11fa5ad420180072ce20934024808b01ba353c6ce87810bfe0f4a126c62119f108ce47e86212d6a5a5c04684392ce208ccb4a804901ba353c41189bc84670234b3888fd0c4210e4b6389072c86117422b8c15133a08cc126811b283613242ee44398d865a54153862f142a1b0c0249695054e23f404696972d6a10e44fc96d7142e24aa50dc74903465d3a50ac6c32d2a0a9c3178a149433112c9194a179df22cb45904a158d865a541538c9d13f3023436180492d2a0a9cb4b96b52b2603742e38d4f27a51dd62d685a50c391b0e4fc88fd0eea59e431086c3129525de0e7894a8eeb25dc3ba49f993ee023447e96710eea25dc3108e6d000e03b450b89f9149a09bc47d49f9800e1884b6d808d1cda356c50c8d2d142a27e250cc621000e5b6c36296b5071e564cb2180471b61285e00389ad8d2e52ea3bac08d01da285c4b780630116011c4d68419242640dc89990a30eea05b40078df8942f47cc20c91ea92bb11746a780db12b927f617589fc942b141c28a96bd17620ba45ae499b807a266a509c03b007e4062508c40f243d10e606e8438941f11d4506c7810ef61a8437d458988ae162422e4a0792ba11721e9cd5b07a528162e4957c925f55144978c0e94071eacb3e4403926a100a4fec2e9161927deaa3808c93d327ac4f449f5ad722fdc8fb86f323f527ce69d963893e30b9460d49ef93de0b7c1758aee93df2ce416e8ca893d727ac16f82eb15d927ae65382dd166d27a66f18c6a93cf1bec23a49e58d160b5a4dec90713792786a8986d48ed75a0c3b549d593aa474a4ecc6050c0231224eacdd920a926e66a788229367564c9c4497f849a16f24bbc007077123f600d808c911754fc01c902c843b0874445959e81af160406b43898b5e0e2202bc93500ad1d8eab987628ebf16943af429786ae0a5a124c6ed049112462da84908d9324d4364464f926a193a46ac9d513651cde0fd93d48a9f1cdc46a42a791fa000a071c0e3054d05760ae854e926b3bfc06842c18e520b020b8c50902e115d62ba94f88a2325dc55c41a7875a069a252c781094906263c98188852f144414b469b870a1a6a478d51b265d1b06b3086c091d70d64588431381420aacae9802d0317062c189463b8036034431d48818b6a23aa39ec457089216162ac845c86e30c941b8832884bf1a5412f401b8cf25ac400d87af26ca000c063801b2aca1ebc9b28d471a9e) (ReplayFast.packedGroup 6 0x281a3d2c00312ad163e2a9849f0f4a163c3bc961894d338f45348256971f07845bd41c3945a2e3c7c341b1a42a3eb4211924282931dc470f41438412070c0a18149036122063398880972b1da422b4b93972610a42078fec97274bfc208900893432e4c21489a097274c1c208900e971f10548bc49d39692146452741bb8ce65bba0d8c1bb13a606c25c5c5cf28e6386a4a9c95305212e265208fe68bab17549e84221844201b40164b87ac763cd437d4b858e1e18825c0ca650a0506de0db95830425170e95290c9033e4132140c2812282170c89f4b7f88f6330a516ca2d0856104c7be487b83e2049c1f94207840e21ea5aec20716ba07f45864b7b83ce04c40724a5383ea294a5bccc3d183a0b945664b6385460aba5aec20710f62e625adcb0b161a15145894b5394a250a2329c65308c92d4601f8a468947009425189c2968f0904a80487b840a21ea5a1d22b247e149c9184b41a89e232c1694b379f3a03d481b4b279b162d12591d39f17292c2616e8c8c831700940c582a89503205c572482390464832521cb2316111c863908aac892b2c9c24a43db8e8a0f6a1f9c0a707e5279649a89e484cb1eac13247398e72290a3afc9350ebd09e611282789313034400d8a808323064433c454d8bae1532189c22306250e461a8839085830d44160406f802601ba27bc73309ed1d562f689888ea71d543a9423d8a9208f21edc5cb07b505c610081708aeb0eac2ba4b3399a24492596c9cd08e20c3c0724a4f949e304460c854518192c9e1ab8cb2949f293c2a585471aa12c8e07d80f91eb129461008a508b5f16bc37396728a83544c12587810a812c161728afc94cb1dc4532488f862a038c12b434f86aa0d3c57843bb911e12241c0c3bb18ea2c141c08ac6830f11bc0c3847096434d4c238866308012c5634f812f162929261768a4894e711cc9ec8a72962b039437d935283cb07947218c6c96133e9c07a903c9507090c5414b0384861b5253bd76308e629da57dc6d504ad1d2e2c5874b0b192b062079050957f4e0c361c41b0d852ae600b95c6956f039423a4aa7a27a29049074a978942138254ac29d05a12a4e111846711e700b407288f28be317c4ad04a91ab2a08a2258c0e5096211c2205cfb1249e102c9294a8f806a01fa546c5a31c79193e327842129d9193e7ce84152411094e1af825282a3054465a45a3904e168a1fed74701ce03ac1fe45a38c9e5d8c2d19556951703d4ac64a898a36541a543c0fb01f23d4a542c1d70a050566ae4815889db3fa4079905685a313b41684a83859e1b52527ca4f1aad29fe1758a7e93e327c461a4a7f97c60b745eb4a7d85d60b746504a7b9b165ba253cc03700823d7a427c2311abe088c1668243053a213a53bd4b926fa38f2539c47108de03a4b20464f904e5d8c327973b05a129c62769356945f108420a924c836f06dc5174a6f901e2e3a536c487090a2b5a535c52309720fd428148d19792152c5a747fb8c9a2342072c0e50ff529a6032847494cf299c55941b7884e10642128fe4836306dc0d881f08afb1dc43bc87810af9299e56d8385159929963bc87810f0a15f2531c355169d297e589854b1575157e2af8e210b7928ae8cf88312411267e0ee81f10fe2039401648a180823bba052c0a511411ff632193c50ff9129e253899f1ef5129e202841d1ef9099637095d880eb19e403a84a70c2e148413248eb91d628aa083c1072791276e25789da894f0a2403a87af1ad215842c881d703aa26e422980a3149a188c33d971f26ca0d0c2f48e090ffe14f425c84a7154101d603a8a5f14c3006c06884092e2528d6afd92ad0e8e4a9a1c1cadb159e0e0c56646df8dbe28d2446c88d159d1e7e0b0879e864f274403e832694bf01d400d87a90c2e4d940e8890a94b701e45ac43d9861a0f62513c4051fe501d614482f500ea241caf2852304c9273e03c8b48936b032c36048239fc203cc82947cb803603444e7476d81ea40523adc169215901d603a86788d8f2b3c56a8e5915b501d63ad837f05ea1b1c00d807527f611742a189b50512208a03ac6c71282148caf2875b06fe17ec17a801b0cd60aac06689b505124e9c52d8b750f961db43168a5f051a289c03a8eee94bf2b3c56c8a091595289e07d8fb890473914567479f81d25c8a3adc2890d8e2504b8f875b14b61f2c3cf8a271f7217342028fbb0bda1ffc7e489b510463dda513c01b01f6107452f8a2709922b6c3a2927e94bf03ec00d841d144e497c93c874915b529765678ab3070e2b6a03ac04300ea3dda52dd1eb083a3e6252cc62d1ddd295e22e873d096622d252ad5b1090e1fda529c1f71555294610281fb1531293e2a48d4889d7152c27546c78a0a0a24132c2650cf11ade35b86c70b79250e4a18c4284cb0994526c7af2c11291e2e78de9272523ae523835311d5291e5518355155d1bae3758359064d290e1518caa93ef0c84aee832893b74a147e0840b24ed12be4fb84af1f710996132897d803603443d4897c84cb276c17a82650506006c4d284871455242648492b0851b2d641708b5284cb17ec4ed91f30e3a3f04950942d2356099414649dba7a654d40e8942d0bde17643118a1f13b64d0c0a68a4300a128f662482e118510a368f982f50036034414680fb15aa2b6454d8acf15b6583c3c9962715660e8493387490e8a)))) (q (q (ReplayFast.packedGroup 6 0x2d562149118951f22f433c49ff883a106c7b788bd2231233613990b2917b420c85988bd119a43b4003840521f522f614388cd21da42cc84988bd0ab5233601380030112096414390832a02424c866911b107608a440393a91006043c85990830b9e19c40ce93b50c824274882859f0c4a110cae4844d085a0d84466805893e3158429148cb83ce0d0446549c18bc22e024c4c0d72e010b56a2782d5151e095a4adc54b13fd057e0af833c8eff27045ec467f93e22b2a31ac7a90e2d0ace5fd8a49157507a605681e9056607a4197c8d51482002209bc1ed03b604da0f4c32f03d2133c4ad41e983d2076c26787770cfe030c3c284c3131114b63c487770cf50cbe296831d065d14b65e9852d018e1e243bb83b5075e394c33b812c865f0c6c5e9852d018e18d419783b10f0a0ebc06d8be5019a274231ac32f1abe0ecc1d78e871cf222341968b5500f202346ba452d818e18d40618bd307660c6c6af83b5075e1dfc2968bd5025a394c7288d6f065a05bc5aa4bd59abe08c426c80748eff2f4c045463597a61dfc3bb83b513ca133c38786350c412f4e12c80ad09b2002452082b2946b28d493792690e8649b25e8d5cf0551060e0c194e6979b504c5e2c06112652ef61fe94fe8b5f00743344377861216ba13fc9fd166109f6a67837684f709fc13e827b1fad2ecea7f8a688afb15f427d4b7f881a109c7cf41ef83de488a547c60d052126b630d85ef03a11f7e2f682ad8bae57aa09ec685022e1f7c4699601027a1ab43c7816905591296310942d00e90a9e2e9803504ea08aa02cc2a724b62ecc252805924a112961538a8e80b30164153925b08523ed41459694854f12947da82a7094a3ed419284cf084e4962252c325004e011c4d692510bb2133c00184a529862a46068804715722ada4d6c325004e011c20289ac8aef173c3c3855a80b3497402c925b17662a442bb9257228e479c02c925b04e63af446b8b7f11c115de2bb91e701f211348224a91952249422bbc05924b615dc5d9c40f24a915de2bb8fb500b2496c8f3925d0cde01848a382730b9217e420093992bee38f25bfd351101a5d8c116845f26992a4602c8a8f8836496a2bbc0590852496a02cd1e7228e2dfc822803b162e3ed41388577152249448f38b7f208a2c5c7da80f3228e09c43e38bb324aa0164547841524b2133c85c816924952ece44a87d323ce2dfc8228b171f6a03cc8a382712ec6117c92e970f1d4219c43ec8807091a18a4213883527520bdc321838707852a4658b8a9096ff2dfc208925500da17bc200832127320aac5464b7f9f6a2c5e143808a952310747da49e5804e02324d6d4c324a90a9e20e925081130224153499b9c3623d4402859b2bc1262627f9534892f125c043496d805a091c18a4635876618d403a48e5803650b404680748c7f173c31f47578eae2394396872b0e9d24ce145808a91cb14d43ab485594623732410c03b2b2e3b2234bc03b006a3d3230dc2590116206a298cd850df21bdc8cc44bd808e575c04542e3aa025d7a11cc5211bbd05de143950082eb1b8ca7141678726522a0a1c08b021104de045810c826b145c100813502e9036e1d783b3120d02564a5861a80b710e44cd405590aa2402013c08b01020154013800300b60384226816680b70ac4045808300aa1854013800301c2020411180c71d0659c402d851d099e366c4f38e612ad5016e02d8d9b08ea58dc4f3405b82ba59bc37d88f28057174c54840278116015406d8287003600ac78180c7004e12f402d81430dd2022c4b682e30ce2025482384052091025604a803d0076452a04ac095229a10148a5409583fe0e9c047825901da089c401880b101e1f4c059800b01220254049813706fe335443481d302aa08e48d7414381b6015401595590036335a02dc0db00aa00acaac801b19ae016c00d808b00aa00ac063967101b6009c76f8e8302ee24bc1cc83a1028505de00d802b1e06031c25e869701b6583ca6b89331a65016e25e805501160a1c063967106463b7c0158f030c2a183c06d8071003626246678bbf0d2e26b40aa81ff0e1205dcb44805b0fd2303c6aa88652b6912f6045828701b6015401580c72ce20c8caac83f180361ba466b834907e2006c374834916fe304a013cedf0c1e1c1c3858027039e18c422b40279dbe006c01389352dd614c441041379f1a0ca419081230b7d00ae063808b00aa185404080831dbe04dc012802b11ca279437d830f0979279602a81371ab605746cd48e580561c3c383870b11ca115434786310e9d2396015833082ff59bc59041378116020404181372d6600b20b3cb2108e2115443587730a3a596209bc08b00aa020404180271cc223cc6cd851d0661015602a81370176059c22b41378036000c2ec80e11b3d015600d8c090116020c58b80db018e3a0c02a85052a6a39a40bf8e4e80ab031c00d8b1700aa04dc14d8e4e895b132c22e4055818e006c58b8055291605fe00d8b1701160a1ca808003291d0156045808300aa031c00d8c09010200b458b828711ca12b415882a901be34b46d9817e91cb031c00d8b1701b6148ca4580c700361cbc06d808b050e037c4f293e9289a1c744728bb18fee12142744bafa4ee2e8e5209152974345545209278973f0aac4fb4b99a3d6290489740db9406031c677800300362c5c6a780db19de) (ReplayFast.packedGroup 6 0x6c068894d0d6d09a64848269082a101c7e54269a55e10847e64263a3fe10148fe42618cb653fc134425ba972057411041eda1ba41cc0f690db04b60984869862b162e3d943ec90a084c30984867844d056d096e84490a120e6096c13090cf056e4374839844d10e6434a0f6c1ed04c2433c562840f087a4342130c261083a3d941318061158a0a1c850800721a2101c86b8e5b092d098e1308263080a4342131c41d1eca422485090bb04c641cc2ad8803101e09acade85ed214241cc20e8f6521ba0abc15b8d711b7a09f431c90d30ce215da13ecf8d0b7a0aa439a818a84d7422415c950127463c0c868423780ea04b20f6c4291ec907a63628a3683c7196c2cd881883b71524392817d03f221a43f9885f177206aca3c852b022e1d9a0dec3ad0ff504de14d837503c209f2086c5311bf6454a085c80911a622ba06dc49516462ea2061c1f51bc22c9a004c00903da076c06d80c3021604343c4847f0189036e004877703b656b2061c0c31abe08c414580c31abe08c414480090f1207b421e89548187030c1da83af026e14b409640c39ca6030c73580db037a39c400487850eee1c5c2678dc50dde357c6f988d50ba610dc4018809021e234c4578e631c4e226c72841bd8d8a030c73580db801217646af82310f1207b43bb80db0512000c33d8d9e818700246af82310762076c0f183af0bf609ac0618e5103d208dc18c828b1caa06f44e886bf01b508de2fd80c31ca207a46e28e271cc639c42e286f5115e23bc406850b1be507a66af823106360a2c49740c38012030c26c8d5f065a09ac2fd8231076639c420186f5051630da061cd5f065a371406185a91ce1030e2fd80090eee0ecc3c284cd132a030c37c816d1705002600481e9046e17ec6af8231126608dc2fd8d5f04620ed41d7828f00ea4f340964237865e0adc0f4c0ad03d208da197c32f046e02b41d883b505625724b22823680130024ad38df2865f07a447e832f1272002420e84051ade222472e432f83d224e418b8d5f0f121ddc1d983b5075e0cbc6fa8df7065a19ec5b64939804e4f32497c40301b523f600495a71c25236e2f78a20919b009c04348a5914a402a45ec0f5208122b653289c2914b48f40799064911f067c80548838cf22b5a284c5092d7504f609e8498907703d407d904290434b049948745264d165e2cb88de8fd3323c62582dd16251ca621390e48aeb29cc58d44a3800a4e4a006d585001a1efa000c0010f7d01be00e806e85f70bec2ba41838e52060a04cc5cf0131005e00b84a28dcf1b9cb7947e58f5e4d922c7c51b0b1d016e1f0805a8ef30b3c4e2420796ba1604103476183f6294a1f9c12b07e5022601380888e8306cc0f488ac8323006c0c846b1804e1ac2054c1e10151064e0c984fc8dd30074447453b804e14ea372c225165912c602284b087ef17b41fb406f804201ba353c25914fd17d61a889608b93089458a459b8bda23f21e9c22307a5162621f84548aff16f4222863a8aeb1b8c37f45298a121cda280c01b121507d60fa81f703f22a8a27ac3570dd1111eb3b960487e313d41fe43c5804e04221c0c08b2d610deeaae84c70b250b2e37d8454828b009c2bf40c586f605140458081018e59c476f80c5004e24ccbb182cb07ca0e043b887790dca0f1406f86c887033674280437b818e2dac2c28446841f13fc27e85f507fd082625c84a11541051651880c7018a397c6e684b50b11031600d80c7018a551c1f886e919ae0d5c57986e3004e022cb38837b1b1e0d0415b82b1063257245ca8718818b01c400d86e90702083c66b85750a5208241bf8f8d018a05122bac1ff0a1e52043f488650fca22940ab95f928aa33543b088db1a5514a600d820f19ae0e0403886e903fe143ca4087e910ca24bcada89390a522bcc013837f0d4d031600d80710dd20e0410780c5125e15d45798cd703fe009c28794810fd22194ada8233127115d666b81ff0a51083e1079579004e4e542919535125514a6b718d39081e4db21c0d5ab090a56921bdd60707e10c4607a8fa884c3106c86d423f8702121c5b941cd856e0dec15840f78cc611bc2f685f9126503be331935303b211bc22a847301ee17b407740f78cc611bc2fc85ed051503be33c812d072e0f1c09640b7864a0734711405980b227fc8764059816e22f47b78bd5016e176407780f721f601642f6861d117a0a2407b857921f503de05b88bd08223dba077c0b7117a3dbc2ec80590c3217b420890fa816f446420790fb016e408c5aa8f6f0092031ca6140b796aa3dbc8418049223202dc12c82612b26424a05bc0b7220a446484185c90e7642ca05bd11b016e112c88b40b7a232420c46691190cda2d547b790830076012470d840f11ea200c405880721f618b43148627101e22643e988952752018c84e8643084a088c0558741222600b4088859f0b3612d488683110932126c22f84e70a921514294848d297202dc07780f72126002c2ba823e8607096404540998132386c441862b104215245c54059951e3dbc8598bd3204603cc018911b0cd6420c138883b2e1e200c4058807021e1f4c41a82f3057215ccac687d70166167c312909d01220aa41b089bf060601625eac42722252f4e8418a8f1ede42cc138883b006a08ac40393a9223619ac5e993b522092f4e5e9844d21d92f4e547841d1edd)) (q (ReplayFast.packedGroup 6 0x42042e9958d1d92426c40588070fa620d405982f301220ae409242a5a16249140d99140841f133c8c3910b033e1f3c05a4209a27203cc81541b5886e201c9d481b3036a03cc2dd922e836b10dc40488d320ba1d0c65e859f0c7d06ce21b880b0fc2200c44c843126f215249c041af886e2024469880b0fc2200c44c85d3022e1a14218849927025a6445741ad822e1a140d3d5f30931060625a805f0c2618342668181104e196cb8f801b01a2131c22c84410b7a1b9c534828883034d943d887e52e3e188c309860d0036060407594ff28de11cc9c6941b0d423584b54821503e10606309860d024b5c7c3118b950243506c31c842d0d41017e311818b050e184c30b801b270a2ae409080450d62017c29182090ff5017e00d81212826017c30993850c46062c30b860d01a20f343d787e50cf60d1400186570302049419483250742114c1c6869f13e206e42aa82bc824b006c068844f024a52ba0c0c01b270a034426594af08a604960ea890e8243185c00d93850562188c0908523024a06044ac84570ee60ac4311818b050e184c306941b0c72052421682e314ad060625a94b71c6904969b2867b0006195c39e41218fca1e92053c9bf0ab902963d78698813b00242678287013a1f94bb181812add027600486170c26183400d80d10996148c25c84d105ea027402580cd042a02940a380a706421b641c6812515f600741af89c1088a0bf2053c14700960c5c6b882af128e2a0c0328632814b012c12381632732156c13c409d8972148c26580d1056e0ac40528215232e05340a3838d1506095cae482fd06bd02665e08bc911a215142af8bba80130bd430982870c2e0024090860d013a52e4b7a81ad0482091c15882b704b2006c068866b0296535c18e838d128e572405381a71ba2006c06884d509ee293448e8099035e4c3482f91890fa24c7a0d7cb49149e0d5c5ad40999eae3fdc7c190070132400a0d6c009050e185c00d8dd12b61027615b812104b2006c068919705ea06b442496f52b62053418b809d0f96130c2d78afa82430adc15882f50036034409081ad095e2934261804f2a6a0a942be41ad803603440d641218036034409081ada9725d8c32d9197024b01b471e8367128d048600d8a4d110e295204ed2491482208a004c6170c260a1c30681ad00120484526801b29720964068866b2a6a0bd410a809d024a069eaad92491c0a290431592d2824b0194121845109b2130c17e835f071a0abc31983208243006c06880bf128d027622682128013184c143809d03ae07640908125014200249cc83171ae10496025801b01a200b4092820f13861e243c141218096006c068801d00da027e3118704813b06b40258613050e183400d80d1013a077c090809f044200b419984ab034e0d7a04ec04b003603442ca81af013a02842ad8163001106be2ca85e104f200b40f89399024a14b4075820e835b06cc0d685950036034405e89a2814b06bc0da83130b2a029414e825702c6148a189c1af036a16544d14193a9be064c291418b8fe21fe415b8045055e183425b84c91cb6133400d80d10bae5c7c22986390a9a540432d8313031619823fcc01b0ff24e142eb870f0fe20e8430680d10d760e341cb86830b7a351c40094129053290470292e49003007c10a85230a06153c0ca47fba96e504a3fcc4c9099a116c3f882b10c1a175c35d941a8fe3133438785d711c90fde2e893b2804300842ec85ed12ce509c3d4894b05920fdc40047ef949231ea3d0ca3d05ce2c223cbc33b05111e2e22089cc8f132994220820e8d17175c295861c8bef0cec2fb8255003e157226dc01b01a21a0a08ec2b9023a1a2a047c08f09b51e1604795768eef023c3fc41d3811e074a3b3c08f119d1d5e3ab896b22651d5e021803f214514fe13c853e8ea71e843ab473580be0612391c59504a91c6e465935711b51c5e2eb85310b7905060b481408da72414546458f8b1e1dc43b7847e84bb097452046cb8a3e360a0e5c1cb188a0b7464446b784e208aa319c069048e18ca11ec1f704791a666c0867a8d1f0e5c194466180c62ada326c5fb0b8d159e36585672e4d192e7b6888f1eb5105e7cc91f7082e47b216ac65b1b69002600482d4814b0024052457d801215f2323c00912a518ce004887a84a7002412946318012267a1afc00906bd17fe0048a248bfb002431941278012049a2f9c0090c61179600485fe8b8b00243a945a98012253a1d2c0090749165600485f28aef00243f841dd80120772185c009061515c600486468abb0024425455b8012210a298c0090d1d14b6004882e8a570024415450b80121a62281c0091051125e004864a823f002408f449580121e2a0f8c00903e111fea88849f2ce9105600d87a926ca085c1da4403959e11f462043b58aba121cb8143b3a57a4b0c8af887324050ec600482cf06150af600483b10a0607c415e83fe8763079c5b343af80120294154439f94da2b542448c64872719844bb437580121eac132851f12bd0d9e00a802503790a3e00a828e826f0e4c09b427d91821fbc45f885304fa0e7a197c71b0c2a2002147c025152906f65818762826b145c39b88c311ee193446288bf0a9615c43cb835106ce1b4c0aa89112bfa55dc41f81bd026a17942fe87230b29069e1c68b6282af055c0d3427d9c6252c2135c7a30c1a) (q (ReplayFast.packedGroup 6 0x132c12c866b0456200c403889927520004975805925b2045c29184e717ea1262000c61700be01bc26584b3099202f434c87af012209642ea822b100622640888807106a04a41f4866b0002438c87580fb05ee1a1407d822b10161f4c40188990bf621cc7d990e1001e139c14b958300a61efa007c499001e4e2c227901880030964115880b0fc2200c44c88090bf6048407d800102d249d2090c685022e04f2088cf671fbe06b47f4409184b2290405e971f0c46132425984cb00be184c306866b022210747c58f5f1f1201049c1941110f23dfc3ea844f012104462b6860d02524e3430b80bd0d321ebc3d88d81099212cc265806f00be184c00d80d12ebe0ff407582f1042a0442048c41d1f123d2c52c80f901663dcc0488120829302ac09041298c2e02f434c87af0f6201bc26484b30996017c12c81290036129c520812b076a05249638fdd21be23e401a81ae82930ed42088f671fbe00fc0d788f882574b442088fe882531a643d78d810c46049205ec06f00be02f4ab74125916a148a05ec56b0c1a01bc05e805f0c26185c0d985230ada006c259938d017a196c9b287b105e2132426580d1042a04442368b95147e078400d93650f62196cb8f80d111e62dec18785bd0c760aac151823f135d04469a981f1089e110402885bd11e604ac0a440bd8fca4d52037c4c7024a0134037801b01a211343c180e50222078c27384b5099a02f4267805f04b204a488a932b263a464c342843b093104a63358181032606348c09185232a18ac34284990b961e9c3204125825201be2638125017a017c03784cd089a0964335818103260a240c69763082245da0c9c66b227a25e4912418d806a173c2b9822b0c5618b4403931523b24ea49d782ab076506067c28fa710e63fe2037d71f098e02f402f861700de06347d3406f80be02f426384592e3e188c30986170c1a0604a0483fb1e3a5d7cbb1801d00de133409082b083035c7c0c0818d9b0211640e282b108ce18e472784b50a7a0f9c0c681bc8303104490d4125817a017c0928193096a06020c9c4c71149060605e861703021ec434c8192830302f40c08193898e48f20c0c0bd0c2e006c0528523098e4a9c42a95b0824b02f4267805f0c2e006c06884cd08a21134083971f096a48f4995900b222a4c4c29c931d01f61a6401983d508221a1408b87b10f5e4c0429183bd1c6e0ed4a04976309ce1c9406680532382126410d88a3113e1ef43e484331b5226cc55e40bd8c2e18340c080bd041204943d7851b0d320fec4b94125824a06040c981b5096a006c06885430d46041c0668543089a5c7c29c89ce817b06d425a8543089a5c7c29c801b01a2064c3518107030204943f289cf036a01342268623017908260c98743003603442a186a3020e0604092807908fa2eaa0dac4b5032604940c082090cd610d40da420981f622f20dac66b04b206041528033032604940da8208854b12d40c98181024a133c33582a5089a03ec85490b1214e1d0c2e5862b0a4e18f446f84871acd0a960c08125099e03ec3b64193824a060426682a5032603ec8a142a5889a20ea0c9c4b5099a060409284cf04b2064c07d82a4832713340c0812504b219ac07d897924550606267805f04b219ac2668181089a12d40c9835b00b23e2c7fe85cf06cf1e1c760435b8cd615bc7fa8f691f0218ac5a8419384b23db48088ffb1ffe1a141ad88a3101a10dc7c44181824a017c0c095e71f5506062668125099e017c3358193030212d48008f69033e165c2dd4181899e060408b8039033e04fc3f088ed1d6a03e47d641939eba12d421a8f54830303e47b04125899a185c02f84cf096a04941b385430c26183400d80d103020dec4ad8193089a0bf21bdc01b0c1a185c30984b501a2150c083805f099e04941bd8fab1ffe3db41898117126e3d6a1bdc18100be12d40928543099e006c06881070c26185c30687431f5a01648008313022e24dc7ae41938a86192c3a18f5d033e01620c0c01b01a2150c083861700be12d409283670c2618340c0831308b2064c1de418180be12d4092854300360344083861706ce3e8c1de936529f62cbc29381811f410d9e00d87af0fca159c34c867b1f56133428d8fad2d8a1d0c3f58f9e868b083c1e04181888611340c0412983261162092c4b50a86184c30b860d0036034409284cd020e04a49b283450a86133425a86130036034433d87bb129a1b640e2842c868b13342a1801b01a2113418982fd068a0d9c3a18b3b158e083c1bd851b16262ac476c8b2886cf006c5a184111c6e4d5491043458a86006ca5683448253006c0688543024a133408383e7096a184c30b860d0ee21ebc094844d06260bf410783c1017a0d161de8743168638da05ec0bd00be006c068878308e607840ec86ff0c8d04a61f384cd096a150c26784590252064e221818082531ebc3b9876f0ee2006c0688543020e184c30b860d03660d14094820f078238940c94345803a007c15881bd024106ce02f97630511049625a84cf00be049426685430c26185c30682590036034408382a5062606ca152d0b1245e00cc15241b3a06240848348f4903664172189c54300360344226869905fa1ebc15ec20f019a0f02107c95b165e151c59a4125899e184c30682590062083c2668125022e067c49b412584b20a94056866b00b2) (ReplayFast.packedGroup 6 0x2934a9a862307ce019c25d84a108b2506c15840678036034408340338c2e04840008a4d2a6a019c309860d0036034433582590c4600cc5cc91f902720f9c312862b056216f48f784a10156270a019c6230c2e04840008a4d2a6a006c06882590066290409d921321620f9c0b6813d0dee491426984c1038a270a09ecd65178104ee12c80670066290430b812100022934309860d0cd6173c09e803f02da3b04ac2880b022a1f8409d953504b2291c3fe82b7072e0e343128931049201545bb8b90827b2934a9a801b01a219ac851901507ce23d4312862b056216f485380ab0bc259ba019c001149a04840198419226504e681a91f911ea44ba083d64b1386110c08340678272185c000860d0c260484033801b01a22934a9a8623002e265c6de951a8273185c000860d0c260484033971f003603445269535027a113c09c413d8036034427284dd08a61a4c2de844112de3bcca8d4067803603442268451149a5c7ca9a8067027318ec2da84a12cde02742be4067ae3e2934a9a862308fe006c0688017009a02842f08511005a59bc03385bd129a1ec406682ab16c608540ca81f08243048400090ab246e19ac12c913b007e04e481d88f50c56488c09e9239102a286209ec001246e09640908139227640ec70d880b2156134c4ce9232827348dc89d85cf215619ac226836724450486000920d148a44ea089ca4122fe46348d2907c817b4dd41a29188813f078c2cd800325da10447fb40999482484a019c6130c2e006c01982870006012489781912a4a2952019c05f20de450400086130c2e183400d80d11eea00cc0b59535013e02f48a18099227a12ec2258623020f13ec04e84fe813354d404c87430a262f0a05ec4e70cd6134c260913d2272045c05e8b49032e04e43ed87dd11324ea4ac08499225a167c2cc83190c7a1d2489840bd8036034439982d50e99027e00d80d10ad609ac083405f80be024600080090511017e02f80010012184c30682590036034402395a1013e48dc8d191f3243202442cf86250c5618b42de9223238a4e1405e801f147257241b0830d23ca0cb4418881105fd02f602382790ea2479441e922c813f185ca9a40918cd648dc702913a80bf0004004861304b2006c068866b00be48dc89d8e050c4a18ac3169223238a02ac1448047095622b4031875080bf017c04884c3097e114a048c0910c1a000402f809d09fe1dc49b280091e060a2204ec1df03ae079c3c1857681230004004809102c2006c0c282888123052c00d80d10c2e000427e84c304b20ccc26284bf020e274c553405f8002006c068805f0096028c04f805f0146006c068804b0bc2000404883f50c462df4016409180be1134781951a80bf0004004805f05c601be08982b080bf0004309860d00360344158941b0c7212842be40059f6228bc20540018122017c0908fef013a024402f812114f20004309860d0036034433580bd1ddd000602f809102423fbc048841d027a185c335805f00de024409080010baa3e2c2dd88d711be226443b93b3270600147af84b90a463e0427395b8827b19ac02f80910242000409e8617014904f67ba9141228600dc2dd93ab07ed0006090809100be0004094c41d1f0904865228091812201bc04e90eb0c2e484c052916f04b2148c2738121096e4b5c08b81290b321264451880d2ad104a60378091024212dc96b809d21d645bc02f8fe704b2050493e41218c2e01bc0489213014a148c04e805f1fce000427184f313010276037805f01390246037805f0122027604e807482231d0c3fe40918242184c306806f0002114ca0d81110c2e0244052969d09c5048603781110baa0244000805f04b219ac09e88e1101a20e40948f7b225203ec09082f305764482090c06f0002096402f81110baa19ac09e88e1101a04a48b591710e86237446984530c26183400d80d1024216f434086ae827b4ec432191d50e864742090c62508821904bb188e1101a04a42534111800201bc22e8091022212dc26881208223185c088412180de19ac12c861700be00040488121055604f483a9167022e3dec8b580a500360c648a2868d0292190c46b88df11321f8424d813f0a4a03ec107414980de184c30b8319228a41d48b381170002017c7bd916b014a183400d80d10292228c3f1813f0a961524b8f80fb16561aec2bf413f80de017c7bd8033027d05268b3868d20ea045c0d3413d8b9e04a4401880711324ea49d886430c8247448e690950b3e045c3db854907ad0486000806f00be184c30682590036034433584b709a204842e78129100e4ea432080bd8c4a02f2094c22b1d8200d47b34121a2d63dec83a915d22ce00cc3a481a1022e190cae188de82231e8c34c40bd8d7616f2048c00100de017c12c866b241e44cc7ce85cf006a0244505822b0c5a201c8e193a90c861d2415591fc812301bc000845c80a720242cf939a800301bc26485d50966132c3358091000241d48b3917122de1a1408b805309ce126444e93a9017a4ed48b240bd817a19ac037809100be00047bd80fb04b2132c83a84b322ce045c26491710d0a014c2738499114620e417982b9113a4ea48b7860d2e3e188c2ea86132762113c0a4912880a702f430b86990f5e148a000c091099601bc02f8001001f00d478a40018122185c05e86990f5e01bc26485d50966))))) (q (q (q (ReplayFast.packedGroup 6 0x32b2049cad916220d1c57c4059827e42f4049901700b211348604059827e42f407a805904324314213840d1ec642fc013843c80b304fc85e80f5027a016426685d902820cd42f683de8283431407a813f217a000404484271ec504f609e90c70a4e123c217813f217a03d42ec86a30d0a137c865862b0b961d0c0a083cf05fa052c33580010c7a187c46e86ef0d55052e30e86190ea61484726414181ea024c80b813f217a177c2f781410436421a09ec13f217a024c228901681eb427c09f813d2179024e09f90bd012604f484f409381263d8c86580ad027e42f4044800320e2427c12c800108be173c07c84930ce2386cabe83dd1016065c8608895089610fc1ca848d01ae431a049d0710126173c8654093a13e09c407a80310d6e104439d880b100e1f4c44a88352752432c338938b1d42190432182f7084e024c31381f9070e583c47f8469091904fe09f841d1ec504fe84f83e1027e101412c8007217d05262f6813a8283114422690c707f2430209fd0bd148241c209ed0c92196109486284b52186133402c8425218a19cc2638435218d04ee15680010ffd00f638385f30e2d00de01e803700863d2a095c12b083a289a09cc28b1af60a42094cbf916ca0d5c6254121848e057a089d4d90eed043e30a870f141d041e0e581eb15a902f637e8d30816719cc3389066814b2b0c59c8b0f155a5a64592409f8ba61a1427c852711ce23bc44c880d0946126a04ec01b17de2d341a48bfa812316dc014406f8c22006c06886dd0e621b8c36f82a3173d01ae00089e480cf092c0ad405f80be108420f900c80bf4b9c2158fe680671ea4019801b01a2176c2268683098219d42cd8ddd0c160272019c5310d26196c63f401780360344341865b281201ac0df40098cf2000604880010066002430b801b01a2027c00b805f2a6a019c0528849147201bc22d84bf05124e1433440a58066005c000800905c601bc5144067829a00ca02fc0011499005e0008a4d0066012c04f80910002184c30686170036034412c953500be360405f85e12cde16f4312854f017e0334a9a804b0036034433581530c46019c3828017097e00b44e98063105204a48b5409f812200cc30680010c2e130c0278a4d2a6a188c03340918122000404f80330012184c30b82590512006c0239385149a02ca048c09105620adc30b80330002293402f8d81009e00240a3838d0ec65724514409f8f62185c34c80010b26017c019409185ea00cc0008091149a017a048c01b0c2e029405f8d810066012c00080090c260964048818500c6027c059cbaf0d62295204fca91000502460488033806602cc1f386170d321ec4311971f014a184c30680010036034404f9535002e019c25d84a1093e07142de85110bc2041c22680cd0c76085415181950c61027e01980b307ce185c34c87a3014a3604309860d0002006c0688259017a04e404f810f1ba22ae421e8ab6821f02f409d85cf000200cc12c860d0c26185c6c080a50d321e8c05981390c460f9c04f81130896110c220866b021e443c7608121100d043e05e86130c1a006c068803304b2000430b8d81014a1a643d180b30272027c31183e7022611042de844308965c7c50e810e8277184c306801b01a200cc12c80010c2e360405286990f4602cc05e8139013e188c1f38113088216f4221844b2e3e2874830931f01f2043e0878344813f188c0018f49013e0ac409d941b0712251209dc459128a12ecb2583fa813f000c6e883e70c46006c068866b0b9e08ac40588070fa64ea49da86410c4a16f409d813d08b2027c25d8066827b19ac2e7822b100e20d417982b927524ec440587d30036112c09e8815027e4d7cabe9097041e5a2cae4413fa0c640cc260893e827b476c208838925f104ee7fb8f6b1eae112c9af900282730f9c311866b089a044c001813907f625142e7809f276a18ac4708a0b101a3b047b54139800611441f386232e3e006c068866b00ce11fc25085bd0c4a04ec09c8e0501f6401a09dd31f1416400a09cc01b0579044e00d80d1027102f601980b307ce188c30b8d810002006c06880bd089a044c09cd35303c6005c0724113800202cc05e84512312463401986170d321e8c05286130c1a006c00183bd1f061d0c07d918f09820c4a05ec00120fa02cc01986130c1a19ac9ba902d007202f400182b10226506c1c48986822740b48c6845922fe134c4eb85cb231d02f6000907d205a00e40199375231a02cc30b86990f465c7c0528d810c26183400d80d108be28749b9917f0896110422180bd0b7a043e712966f177a5ada059c0330c2e1a643c680a50c261834000866b04b2044c2c2845708ba150c09e813b01664dd4816916907a200f4777887914b2189441c912b05e602ac73b40b38036034433584391482173c8298ebb21ca04e407c88f52b1a200c405957d0b3e18948e7810f0fa622540cc85bd08ce1f5c059849108be024c927848d26f656140aa8300827b115ca9a82b128361aec54b41138066185c31180a50c261834000801b01a219ac12c81132a6a005c05f80cb005a270c28882f109423bcc2de87b313924fda089c01b01a219ac09d8113089e139435d85bd0c4a381409e41138276044c09f887325a504fe0899168827b45a4450907c8277463452092de8273414c70d9168824320d473b82f2820f) (ReplayFast.packedGroup 6 0x1aa41d288ed166a22e40578550806300dc06b84cf0062109c8164191805e00dc06b84d5047100de01b88251ef600c4814410f888211da07bd4ff0562393c151804c805f035c01784b901ee03440c2808d00c601740308933021e0c5c15b40f7805e1474013819101ae00bc2688027037500be01780d701ee009c38c84d909ae117207bc0f701d2021a07bd4c301a211d407b87810ee61dec32d865f0cc60734197868a839b252ca6184748377585c6ad41a1837606820b3c0590f8a00fc81340f9978a38d206bc0d7061a1474290805b05b23d2426680f92c2e5c4c1658167032352e44994167860211d40748e3481f3016c16c80d7061a12d428e8f49099a00bc01387110e12000c2ec8645119a366c06893852a0201743b485f3085a283a06bc30f1e92016c16c800301120a1ca808001004e034401780d70a0a085c07c8039204a064422184410896399c4ae96fe81f3000c04482872a02000401380d1202641bc07c819108861104225843f056e07340b3834520fd035e282805b05b23d24017803f00760c3c01380890006034480a80010926085c0c8844326b61104225843f056e073473381670ce2407c06b96fe861f1414317430daa7e00fc44543019ab6031216cc439205200e483a422f8e8a4f1c11742d59eee569c7dc42bda68627849ec427dac9a0a6c16c4277aa6a148c0ad410384fa1cda080d3d92cbe11d205dc2d50176000c15b8bcd0176006c65b82ca81ef11c413b847481773e3415b80f7057a02ec1f28049089a114437d821f0202137c25484a101ca2c82080c44d043e1e0402484c3141a0c0409185f1096102ee15e80f7056e01247c684b507ca1134506821f0116021c08180bb02010af615b8049089a087c6db40f7856e01247c684cd09b213042ed844d043e0af407b95a1060221ac0434301938602ec3fd42ff83b25d9217bcd5b15210b8e2e7899a85ab133c26683288597031458d417f82fe0b2a15ec9cd08e21a4c34a8b8e8217042c21b418b83162e1215dc5d703190ab61488001054b1c3c135c5d72e95096e2f6818c84a709bc13a8f9a849315d42e3423f847e36542438720847f12242428af5161a0d24555412782b62664212927a820316fc08081268437087c71a415b82b63f048a991f3043603b401380c712664a7c4f9904b0efa28144058807112a20d49d492a12dbe24ac32182f72ec6583c22f848c843708fc10d9276847f08fc94f815b1f82103c21e9284847f056c7e0802701a2086c93b80890006012412c800123e6454c0c8844d08964a84825929d0b9e19c407c803b102a55f4951819f09b201620c8c19101de060432f89768437056c7e0808b04b22e8a0adc15b23e6086c950844d251e18ac3ec9152832306440c0421ba2a6412c018823f253e01c438e92a10b9e056c10d82591c36201c9d48a8b1e3210448e5928f250a17b40c685ff254647cc2d0844b253908fe2fd962884373f0438e89412c8e10449428967284e005c423421987ce28fa107c13f290508262f7818c823b04749ab41eb808629e20f1c041007e3cc20efc5530b1d074e2d685a50319072eaf28e22837f14ac0c641b5976a141c5e141b38a4255820d6ce3d07622a320d3c76f0b210686440923a833300fcaf1409394660d3c049418d8c3e000430c415980420ada0a9c0d100922ae40a9404da9fe0562010c04d089a00840b080010302063401380bb2dca096c144418d804205842268001030211cc02685d901a206443bd86fb03261a7c37386e502be38f41444161889a01342ec891302c211549a9859b284e03440c640218332069c01080030bb206b40d041afab62122427441ad80025cfa0ccc217034e00840d685010331069e01085d90bd2069c2ec80012cb606b60638702834f5ab430f801b042e242a0d0c199003619ec3d7890a8333259c31082170dfa03b447d419782a235cc5b6878f088d06460c8846e8327252c25a8a0c83234d4c2cd818d82ba03920c0c5d92d9251f430c406f80de11ec5e38d151ab23b646a2406f975633fc69a8ed91a4100862ec804d08a2113412c8089004201bc25a832908a217641e782590112113406680c7072e0e340e885ef285a288c17e82172eb60854129406f864a096426f81810b92031c58d81d100de50b2010c25901121764226804d099e130c0c080bf018e03444a3802102c219a458d806f285a54d442e406f80de18d20c0ca4d042e18820b0c91308dd057e226804d0006087c46641538bb20224001800101ca367a0a5c045056d05068a195a7242904fe09f80cb0cba04fc72381410002022c3dd87b10ee25d6c0a98fc10296056e20e9276829705043dd865d2eb600043b887b1027e391c0a9808b284e5bd209fc1410002022c3dd87b12eb6006c6e888eb1f8204fca13964e827f1c7409f414180021eec3d887af0ee25d6c32e801b0282509c0a583e702b6007451d415b81160344382857b27f6054e48395130d81052e3dd80012eb60504a1387af0ee2197400d80d11c8e013476741418002022c3dd87af0ee25d6c03a85ef02824d0c036814b053a26d4000808b00ea052cbad87bb0ee21ebc2f7814100da4d0c32e845d08ae0ff44fc8949097e14bc51f8a9282975d6c00087bb0ee21ebc04580750bde168c0a0ca1f2a6904fe00084a4827b05ec0e9885b06d903d61d583a70752)) (q (ReplayFast.packedGroup 6 0x6320c7c2910619047638386b50762232c08e418ba98212520bfc01904f105de0bb8f02800f001c9ec823682fb296c567416b8b160bfc2c6413b81c205fa081c1fb020504961d98c7d160a0ecc67040e98842056a064c00f272502e62c5858d0ee25bda054c60f0e0e1c2c00a82230bfa0cba019c16b00b1005625b84cd031600043ef870f0bae04ec0e9872f2cb613242f78125006653fc22e8453002a112436480a383c207640d3853c80671c3c0c580010bae05f401980a32662132426687df0152367c074845c81531c3c0c58001006634c4051c17d0316000401980a30192033415980cb017202a4b8a870f027617ac25b80d10a0a175c2fd86ff16da08340e084d1032e063c6cf420d8316000405c81250e1e074c2e28e9b2ba907060a88d730f1e5a641a8848305f9032605c870f03a6393a05cc0bf0549028e092851b014502a628d8124814704940c580010066034426485d70e1e596c0e984b7099a1f7c22e8453014602e4268820d280203243b78e3f015211240e08d9f06322e3a05cc18b00021324266845d08a6028c092870f03a60d9422480b90b8a0f2a05cc18b000200cc06884c9096e133422e845301461c3c0e983650892558c0be813b0bde1f7c28285d70d4617ec1dd80c306ee02e40d7833f0632098a1bbc2fd08f611f405243658316000401984c9099a117438787df0bae367c074c0e9282655ba17ecb07091233ea0bec13b0bd612dc0c580010fbe1c3c0be42a58992133422e4125827617ac25b818b00021f7c38780330bae596c0928b1a83c7078c83a418b8316175c38784cd094905265e782dd157500f6311871a8067006c01382a4802f05242668f99006604240a4836508b23f1c33893fb1e9e136402c8fc3033e02d43e6889101a2175c0ad8583081a12347dd845f0bda093c3858ddf007a005c58d40338292175c22684cd08a20334063815b1f860344260840d1f7617b412782fd0066377c35e831282933ee420c840502b605247dd436586ca0b521b3d5a71eed0d967cc8fc70ce24fec7a7844b14523ef402c803913ae172c2698fc886c70d9415843618dc6501a18ac6151a8106d60da851512510c065598ad50a962b6a12dc76114a2258a127c5d904b508f6396872b0e9e14d20fbc7170e160aea080d42d280e1ea41bb84db105901961278065020105f61e683970a462a141e341199b365bc2089cb4514c62cf2069c44d08dd02361c0839f0ace02342a18c6d022631640698c511afa317c2a4897117ad044e636808d0a86077c28d8c5f1c7215245eb40d3811a150c5b0955d042e285c18683812c222b5a046c11317ae034c04641138ac225c2069c96901a502361c0808d079a04b2046c381011a0c042b08fa681a70f346238c6d070e1e541d3838115ae07dc4e5836718be05f43928315047a0d8c0d587ed115651ec58e842f08e6314406983610232044a18ac56107022b5c056831486cf35f4628838108fa2b5a18ac08b148503de1b3890081bb2ae49c280d1010e1bfc072806310e102ae36e86a080b7016c73083d101ed016e02d80090755016e1e88dcb062a0b2c1ee83d10756245c12c80ab1b9630541458061030a037440587d300b60f3c1eb96a707be0ace1e082b287bf0eac12c83d1148215844ea8ac11bb2067c8e843dd92ae0b2a18ac3d1077202ac6e583df00c2061402d89170756096460a82271012234c40588770fa60f7412080870536052c18a845d09920c921efc28b07550f761e882b087af34041e683b90a460f442568b3f0ee20e5c1e381d72a921a3a1eac00901150f466e580ab17990f3e36183ce862b0e5c02d80ab1b962ae467c8319062a375c3408abf1bda27544ab823e879f437c20790e887831fbc36d43b3a58a32041708b008157031c22b82b1015603dc22b836501561cf21d5c08b1b950e961b28e4e872b00049ec80a087130e242438489177d0e26556848515550dee05b8a8c83bb006c48d4195832a07721b3d59d28f50d8634285cb12424ed432888d70ece226436b849886b71b8cb3442a1863224620c7c2f9171d03561c6830501aa0a84090804b031e31cc360434f976e0d2466542d98ee217da130c0130a8102860008260802b0054050405b80b60b62021c0350d6d003e021800e868f012446641df8a36077a1a2ca8909c90896112896c804b009437441c38a0a070a19ac65d16810cce5438b36865b248c54042c7926a0b1a0cbd3311ae62db41a8819686270d142448988861f1bac4e8430d8626319c1e6830d18920c3c189c31306190c3e63383b700362b6418794d30f410c3e00d94ad17b22b6423e8c531afa3184187856718dd0c4e00d848715b10c361c0830c861f2404434885f28f6159421780ad29990c36635848915b10c064648b608547094c7bc420f884e3ea2050c025014222ca101c4871a1907f610181fd173507361078074837744cc7ba8423227d00660098019002a251a0c8cacd18720bb461e40d78f56225a057c53708b500c60d686ca805f035c017803709b200bc01b80d70dde130c26a8031006a00ec7ae8f551eb21a14ae286a911d24ea42d08696806300bc01b80d7099e00c47c180af084a3e1a057c02f0212035c0178037099e064401889870bda17647c580d1005e3d2c01b80d709aa3e142678f830b06130c7c086850dde26147c4846b0e86) (q (ReplayFast.packedGroup 6 0xaca0f2c04903c913ce0248bcc84ff012413f443d809210f2275c0d1170107ce06881f2840f012410344e980922d4a26fc04916f10cb6024832c89bb012455c41518092054226dc0d1156d135e06888f289a701243b5439b80920e6a072c0d101c913160248a7a873f01241cf44bf81a2251a25ec04914cd12de02486c68963012452840938092024a257c049111912ae0248a5e8953012452e438380920e0a252c04911d5128e02489fc894301244f7449f809227aa24dc04913d110260688408837301240dc449780921c0a24ac0490a19124e02486fc89230124485448d8092205a198c0d106610846024821089070124b7e447f8092373a039c04900e511de068874e839f03440e7447181a21cca237c0d10e3d11b60248556825b0124096446b80922db2234c0492e29119e0248d7288c30124b7f445981a21bfa22ac0492825111e0249330888b034437d444380924e1221dc049163510e60248d30886b034424b443381a2178210ac049042910c60248aac885f012456f442b809224b2211c049124d021e0248086805b0344016442180922b4a207c049159110360248aca88170124559440180922b3a1ffc04916010fee0248afc87f3012456643f781a216f21fac04915cd0fa60248ab487bf012456e43dd80922bba1ebc04915c10f460248ae8879f012456843cb80922c7a1e2c04915c50f0e0248aa48783012458343b380922ac21d5c04916610e9e0248b0e8703012456a437780922a6a1b2c04915e90d860248ae486a3012454e434f80922bb219fc04915550bfe0248a9e85fb012455742ef80922b6a171c04915e10b2e0248aba85470124561428180922a62131c04915ed097e0248b3884a70124575424980922a8a11bc0491619088e0248b1083f7012459a41ed80922c4a0eec0491551067e0248b0a81a3012406841858446318c2758c5c830747ac89982751f39059e12a86ed0d81051629086208037006c25e413b8a1e056a098cd9b29720a2a08ec0630227006c0a5808681db018c070c01b030900ae0158f78818f031c2f7811c818f0d8446d402b9f6e094c0158a411f9500ae15b8fd91f3619c42e7844d1f9e4ed4470880d1f6e094c0158ec103d9031633c808c80573de415184cf1fa603147ea84d909863f6c7e886f70e861a1401540c588a2112c08940c188a6249422e40818a362932024c01b2d61009e92092430e8648ea00dc08b04b2031c024801b004e03b40408281018247e48fb9035225e47ec336803b0b7220548f7844b23e9030604080271266022c12c80c70092006c0768281018244fc812914322821bd433680c511ae237c46c88990fa61ee43eb86092e1a10942ce94b92276139c27984992271031633685bb1d7a44f422591368183012400d8027050224cc06382b706fe022c12c954701da03040629043248a55f470d840f0cda201c91082e311ea4ea4bb186ef0df218a43218cef0786098a062c0c10092006c01382810102022c12c80c701da1bd41148809100e201446993a90f720314820957d0b7248a4225923d033e22bc85884c3245d031633695868183012400d8027050202040458259018e03b49209243207e512c2dc8809100e489c46993a9089648ec3a185b08103009c063808b04b2012400d96c70102106c520913e810348448999215206e484c37a866d05c5012606382b7004e24cc0458081018259c474180c50092016c18e838d06320df4a5c85f90da604c40e4877915f503160a28049809213342698bad018a03842ed84c109b2009c04593f51d0659c449980810276110c22085bf115a097ca5c89e6828b006c0a2415da27e106c89940bb82ba02ec95a95a722c1057633c829103f6458423092048287048c11041139ea22c647e7410b97da11e45f54109822626343bf4105aa022c6a050c0a10c41036e06d847d2b61037e1488249073d02ce00f815d0801027600a83248107174c085401b81da006c16582b9290e037c06383c5021251340a18d4f056e020c12c80c506fe117ca808667104e11cc5de8237020a2a0c149842f0b1202cc04e845d0a86059c1798837112a12340c1886d0a0a049a0c1c15d09d1059e24292ab03ba060c1a740b385de20cc4028167016627ec791416797f633846868d090a8e060a04ec2cb018e042406f8d4f018a050c08282b706fe01c4a2683c5290e059c04e41dd890a4aac5c68349195d027604e848525562fb41a48b4a813b006c5a68c0f17de0274b0a41678596031c08480df1a9e03140a18083104e54045418105177a51341e28167090a4aac0ae87f682cf0b2c063810901be353c06284730896050c04188272a022a0c0828bbd04b251341e282b9003603b41798833100a077428e84e9099e24540b3822d0b85077600d815d03ba13a40ad42cb818e0adc17e80c70212006c17f8a0305950bfe17e80c72ce2050c08483c505fe0cfc22a844308820a2c21688591c790cfe6c487732d0e265422b42ff9ab61dd402d42fd85fa031c29942fd818e050c014810900361154a6682ca854b006429f41378ce2307a071ceb3026e038c073817f2a150416333810484c7006c686801b1aa60d5c5df42378cce524a111c525251213ac2a38bda841b540472742098c02181418641c3945a070c8c541fba40e02320e0c06d14ee0ffc2218220834f176410441978bb2) (ReplayFast.packedGroup 6 0x4b41058081025a023c04ad5270941023e1f483510402001424d851701020d6412986030f3204b4232854b118622fc274834d10a61d9436883df06c206949cc842f05f205ec1c2836a810302046128487081d0206207806927d602540964069810201a42078397025a023c61280958f5e043a047c08100d20e5c1d180af08da26ac4d380c7012a001404b830c80d30e5c04a80c7011e01a417083a309f5031e04083970742031a04ac39701020e3404a408f872e01a40028081061a0b9404682e1137626dc5ac8653020e1f942014069800a0204186839707420e8c034838106ee129428b84b680d302041cb812d0fca0f3c06c865508da13e42fd83a1018e0e3404a817b074602bc393840103f20014186879b06fe0ddc25284c5011e21944348861081a23dc75c80cf2eae053c36780690686146c9ec85ef143d02061cb800508fe11b41d0838d0746039c04082e70f422f7427d8c7d01d6041c078c7e508fa3212075c9e313be025e2898a128103039c1d1838d074211fc1bf800507d20f5c1ee842f069e10ac3cd83552b6a07e4393817b10ca21a44308863103a23143f9885311c652c475480eb0102041c2a584650e6e3b542f18189116e4e3c37980391cde025c08a93e10c5a1a949b78235050903ae1eb95b510d2231443081f9000a0d3c3cd83610da21e14324852907a25d442fd831e81cf0e8c1c683a1000a0b6c16e84fb02920fec111878f0e4e05ec073848d0da2033c45f80eb0422041c255850881d70b7416d847f0fca0f0416d81f502ae057a073c3a105b605241c682dd07f60e8c27d800504461e3c23f81f502be039c08387e50a36077c1e0819f01b20b0453a82e281cf0014111838d07f60e8c1d085170956040a067c727075a214c3b382bf2961031e5e58bcf05c2102a057cc4b18560b8417740959872307417083f880d3250c210400582a60014680812c80cf168c109403798860bb421040058d8a0012008c0370119001603381531a0201cc045800504660794b0b861b011a0044190832905f204cc00c8123057a278453886d505260a7c14d8069032227dc711855d01ea169c27587ab1862081c0f4872713a200dc015813d2cba03c4180401182a6001430d808d00ce340411981e52c2e14d41c683a1032200dc0579357052604dc0088094815f054c07380eb0bca1eac7c9406782a6340403980050466079438c96170a6a0a3c2e382d305ae09f40468293019e079c073819106460ea4393802306fe0e8401b80c3027a04dc0aa8c310a3e30ca011c32102fe0ca2002c00500460c5c157800500460c5c18d8153053a0a6c0bf82610e0227da011c067015e0aac01140af800a3634033808b0042209c0a985a30876148410940959bce0e02033c1531a02019c19483a303ca0dfc1cc8d37000a0be404580c300e602bc15885b705260b6404a80c702c60b9c6708bfb1a0206cc13f83bf27f5058e1ff83a70e4e0da41a98e10818f054c17582e905960fec09b81b304fd025668080c302a6023404a8036815f019c1cc8d010186022c0a98329074607941bf8d37000a0744046803729120256680815303221c9c04682f906d2214c4308137012a10041c088ff028a0d6c25740959a02054c04682ed188a05141ad8e230585019e0028319056d001640f8019000a175c35a80c7028e0b1a002c00506420aac0a388270032054c5388781036610ea002c01902a60ac415b8005053e0c742ec84cf012a21340a387630bde130c05583f6800b022c15b831d003200140a38763095a252a002c2b7063a0ac414e942f1a6e00646808067000900de20582ed179d00169a185b7006e054c37780af042a0514924800513b616ac13784af148213b2057d3430d2217bc391835f042615c426580ae82bf092416e8b6882a71ea43dd936502a6340420a82db05ce0f1423c821707a1054e3d49365042e1242087c47d0f764d94610408984060e9a001c089050e000ca8085d9087a0d1c0af81530886017430780c10b6a1acc23a842d032503061fb8445021d012e2258818807b107438a40018002279426780750bde00f438886110f76132c1ca810108e2030201ec4cf0996117400089e5099e01d4066804b0bde35a40e98015028e0bd434481eb0a4608540b18433007a08820b1c01d0ab6058c12a42218642148c0a3804b099609e4110845305e226a42248d4d13ed07ae00089e5099e01d42f7804b028e1a2417a80cd0352132c00a87af0a3652bc3dd94b903ae094401e8b9710820c9c18782d4807b17bc000831705562594a27965f0079078e16686c8801f07ac00781e284ff09fc2518e4081f3146c27240d181a20e4a024c04901f10e260248388820b012408240db8092036a06fc04901bd05f6024817c800f0124003414980920522092c0490249037602480dc8a230124b8c425b8092096a1dec049077907de06881f68437012410d430180920c0211ec0d104790c4e024831281ab034406a450f8092545a0c8c04903211436068878a8a0f03445c3419381a2064a0d7c049035d08fe024823e877701241dd450181a225da0a9c04902a502f602480bc8273012409c40a580920292083c049020d13fe024873488070124201432f81a20cba27ec0d11089030e02480c2876b01241da44fb80921fa227cc049110507d602481f489ef012433f42b38092)))) (q (q (ReplayFast.packedGroup 6 0x19e41ea807500d6045c00482f500962ccc243809280eb19e4035807500860adc1c682b107aa00240e981a70142520c14e81cd0bde01ac08b80090a46039c0b340a1803a092c154407585ea01ac004890700124d0c1ea866b002e01d440d811509f203cc20b407580124d0c02182b706fe50bca6b82f500d6045c2fd9407014204fc2828108809701ac03a824f07c2045c02180090cd6027c0e893d302b600542678f4909221044025928b229a4a3440a928680d71ea40358677081201ae60288470012045c248865d0ef601ac308810103a1045e3d79365022d012e127804a822f002404582170cf2074c3d780430f7619ec0008659032e281c4bd956e80fb100403e8248822b010c3ac410b8bda074c0fb40438012022c021410996ea0ed41de850f14120454b07810a8087010c3d4867b022e010c08480150c2200243bd865d0202008403a411780861ea433e897d008504265308043808619e4004812700ea17bc15d81171ac206a4056866b026e060c7ce92152266484c18680350de20bd41178109094a05f409491fd00f21d0c1c68f0116ad04de021841d026b569c7ba41178086049c4ee4043824e01d433c85ef0012000408b8043066a0aac14d8d6913ed010e004800100860024b8f86231c0613c414184870949010e00b812700ea0024000824b0cba391c33c8117027e0ae4335942d0b8204d479f82710086201c41a80fb05e504d600085a307e20aac1528328824f00241f286792e3e06340df81610f5e26b42484117802a04fa05ad73700b5027e00b809f016a045c08ed27d22960f5426e8443087647ac58b89b12a0246a40ce91c9023a01141558dbd09b6497c07585e900520f6c0e7927e823b10ec1b1820c822f027c00b80b507aa452c8f583cd01160a1c8d48117002a49f40ad819d239200541438561015226e43a5849505560474481411781160a1c8d4825923d649fc2b08ba1022e0ae40bb92712746204c9d485a124f9045e2b085fb022e04cc1e683d523d6119c11c8447005203840319271038e0bdc234927d07d60a5c3388cfa822f0f542b0823924fe022c14391a904b20f348f5914b00b203e4463872f09ba04c4234880324e20fbc1f68a6f154102d604f801723d649ec8a5827324fa19bc33c808d05162e9402d812701da0df4098805909ce3b0440393a91006226402c9275022e49f4ac4859f0931027e01d801680a71d0c029403b8006012200bcfc7026a3ddc00b803b1e9e04dc7e489d900a63f1a01dc03b0556027a01dc3671f7200ec7a780b5002e008205ac1351f8d00ee7bb8fc71f2a18b409b803b002e3f244ec947680773ddc01d8fc71f2a18b47e2866d148d027e09e8fc906ce3ee47e380b51f7a04dc7e1802b1eee066402c809f09863efa09ecfc7002e04d67e2866d018b0a4440d80c4816b00ac1b38fb9026a016422681371f863d3c0d183671f723f1c3a484cf02b6160c2a888bb0faa4fec05a413586ce3ee409a8fc5002e11347e48fc7026e3f0c7a793fb0b6504d601581371f860d9c7dc8fc70cda113409a8f4e826f0d9c7dc844b1f7a11447a78fc716323dda09ad3fb143504b61d186bf2e5d04566ed836480cb0e3403240eb8b4a03aa087c01d04c1041e3aa824e805300a400040f5870e076a078c6e106e903ae2da850c80a7173ca25805328ed039e0a6821881b31224242823681a3034412f847d1a650346244847b0795031e9ee9133242a3e74357957b054d02be27a8af2812f147408c4095842a5aa40f8408f9b3e10ea040c66501a101de121802280d335c40bf4065873a1ce41fb4007800a1882000c06500020b9416e808d0cf20014032800105ba0c34170806905ca0234672800716c601dc61681a9015e1e3c2fd8893051901de5008b97127617bc0fb400780d20abc6b8800503a60aa2000c06500d20014000830d0846001c1db93eb19ca0f246e3820b01020e6c180808d0ee21dbc20584d3026a145c27b89ed0206137a003c00500ee01a40968007002a27940ac81d300ea501ca418b972e49001e03b812d035200040348005011e35842548007049e263a003c069000e09a2047c3d50259000603282db011e0014111807700d2092425280010a32056a000c47f002a0004194408f80ee01a40028ce50c4101de034800500ee023c186849f19ca088a047c08f0e7e01dc0328069012a108c33c8401011a4fac1e4820b078e0e6c3b8876f0816134c0eb8465026a22fc27b885313da0d0426f84bd05f2557a04ac08f0f1e019403482df012a4fac672820b07560a8c258808b090610c4232827b11860e141a683ff034a098a04ac67908fd023e03b80690102023c23f86b903d9023e6728dc7094102061779527080101de1db867902590196047800500ee0d3c040806900ca33941eb835503520f741ea809527b217bc0d3893d05761f0a04ac3d503a101de045808103a2020403d808105ce019417a80771ac22f7203bc069011e1f04015808105ce0014032940705ea06a427d87a100ee0e1463e962d065a05c45b4408f8cf2019203bc08105ce01a403b93eb01e2019203bc06500d233940834065810201a409693eb00ca29f41e84065800a126c040808f05d62dc403b809518f212044548c9300ca193204ac081025a0254034808b011e02041758b7100ee00ac09681a5041632041c286a6811f) (q (ReplayFast.packedGroup 6 0x3ca062c0c7042e037c06282fd02c209246b080c3019a0774140838701ea24043fa818d00e60bfc5a380c881bf0f3419f8581018d033606381611afa032623d83c2818b25a41d940bd8c0e023a03cc87d0696292a03ac075072e35c203ac079167d00a602d80151305008695580c4802300840c08011004211340508473043601d2008c0cd08a255742b380210022113426685210a36060408080bd030e11cc07780292e6d02f605e80c90ce6029423e8153029a055cb4c8116804300540104011899a0084226801101be086c050410180d611cc0a8401189e6114422682ab019a133401385672aba0a440628001038e00440d086730ce20ae42a49317043a4782064c82101761d1c3a4932c816726444d08743172502be90686f7242902a62838194812f02bc1da40798ee21162017c02f29aa06040178115041e48d2017c02f11e2176403c821703b501e601788f10bb202a426a84d90086031c04b8fa512a2104403c92190bda093c0f9813d090a07ea04bc02f11e2176405484d50986013c26c80a100862dfc21385ed049e04040f980b3129606d40e0879f09ad024e00b842702b500be017956f0192014e28d8119028900be01785d903ee031a017c02b005e07bc049824f012e075a017c02f026a3e72017c1fd002a3eb428281f903ae041c021825900423dd47a6802f00a6002a0fec0152ade07e405094ff01d639840108e4e83f317640fbc52103b507be20890a502d247b2064c04329aa23c4ab78975005600542e780c9101621dc0f7841d0126060c851921511f2068c905837d051107be7d68f6127063e72049c41d0126428a0c0c4cd004d02a604280c680ff02cc0e0402f8142010c2258181005e1da489d81ef2075002e89e80430b9e3e9c01a822b10064d4422f91f50522002c03f92250136471c15580a880ff11340fb400ba27a173c7d380350456202c3e987c7207a290c213938b2466002c015875b00fd02a614482910bde44f402182af240602a41ed923e83ef107490740a981520aea047c20901190026004808e815f00240574145801205120f8c00904d50416004810481bf002406f4125801204920f6c0090a210236004808c83d700241894191801206420f4c00903f902260048088835f00240d741e5801208fa037c00900dd0606004818083b70024ba540bd801202f2052c0090149075e0048966839b002415941c7801207920e2c0090e5d06fe004824c836700245d84151801205420d4c0090ac5068e004839e833f002450b419d8012124a0ccc0090a75065e004870c80e70024039419580123bda0c9c00908d5063e0048468831b00242334189801211820bfc0092d9505f6004844682ef0024b2d4171801210e20b3c0090c39058e00487b482c30024218415f8012322a0acc00916e1055e0048cfa82a700245d3414f8012326a0a6c0091a39052600483a682870024689413f8012329a09ec00904bd04de004825282570024640412980123282093c00917c5045e0048c02822300245cd410980123412068c0091a2902c60048ca880d70024068402780920444084811723ee010c7d4803500d640fc2268451244e009cad4406ba4863ea4153880b0fa61f841888b1900d602c4913844b2475045e004881b0522045c04641098e3227d408441178cda010a08ac429084a3e92088d13f008619b402480c48213206c0c741019f5a1d0c7d340b1816242ba079c0090c41039e0ca802c818f00241c440a1801210ea04cc5cd275a0f8a049c16923d50046008800901262fec17382a281270bac17482ca8023002400840778012119c22385f508d501d6148800080570054267802b00ea25d2015c4cf095a0054267800704b200ac15584cb00ee00640e2828902861b4a03bc4a7025601dc520898b0ce2044203bc093083a10147f6402b899600241578007099e00540158cf50e5e074c01e829b29de27da01eccf51ae20abc00c95d327d612e4ab1852308660f1c1e4845303aa1dc43b7844914d609e41bc402b8056001e00480068057033400480150eba00f40a884cf00562d8c51a80d507b211dc0d7403d80ee0a22015c0090eba0eec01e802a80ef00546b8807681273f8c20892ca810701d400a94d501da016a03ac04b028101ae025806b1f5a133c20e921480d7136400a94d48097133c26584b90096569c02186a3241e482c3a18685018e47aa025c4b90996133c02185cb01160964520920f24161d0c34282990d5d010e01f80431f564504025808b04b2133c04c404b80863eac91b804b242601ac21e921e80d7010c7d592370096484c00184132481012e8fc804b234e09748a0404b80863eac20f808b050e4902021c03f083a484c21384cf246d00fe01f8fab0086109c91b4043807e3eac02184292481010e004803f1f5647e48a08275008642c400a85d9248a5d2c3778083096a48ba021d1f9007e3eac909914104ea290201fc08b007e48dc0219241009610f4209921e8097022c01f92370086490420f9212808709640018099228100fe01f8003009500fe0458259216249048a0803f2b9a4904021843d1421012e0218879101a42c49099141009600549228303086d012e8a090b100824904181822c8087484c8589383248a005420d9240801301ac08b804300120f5403a81d10096579462d82f50a4609dc6e884a48097) (ReplayFast.packedGroup 6 0x9c01c828700e20f3400a82bb0bda1584ad380b902d6013606d809e807b1c2426e8615050e000c23b85f308b601140cc8aa08073085c01c403b808a179c16840398606009c22184dd050e000c01d8329014254046808d61071a085401c804b0562011422a80e500c63d1428140398142252c01c8441019a08ec07384da80770c0c01384dd0c1e000c38380150e16073c2f980398142115c10f83310196135a01bc5c7004f009c1e681a2804f022c0848969061a0404013808b01e602f401c8037005d00e61d080e3070602ea01bc30d12d2040417780390a3201ec05e80f3004e0d5c0d181ff011a12a420588ff01760cdc5048861071a00dc20688530322146c72f94b10526168a01cc03916be0314245808c80730f340458073005d00ae01583cd0072057c24483d6805700f401c8c8900560e2c67a807916de0f440d280c8807300e403a80c48073013401c896909120f7201cc0550076013403e807500aa0d3c1ab804d00fe285443488630fe6238c6b083e900725a6402740399ac20fa41c3804d0f3a152407b85651772543c01c847b26e501fe02a834f1ac20fa403f851900aa0d3c1ab815a80ff0edc28d9699031d01f624483d080f3328c01dc9690075015601e805500eb1224026405587a2031429086c5058a1b2c1ef8361069204ea027c36103be0fd2026c04d009e3584093404f826e013c10b813f02b25a6428c8357029e146c0ad404d92d202c201ec485090e04da015c02b02b203141e6848b16dd00ae015803d2a4e0f34652403d9a020132015c20b079a096c01e8be11a0200aa01ec3cd1a0200ac651851900560f3401e805519460e140bd87910e4e009c1cb8267055e032c149807506da31dc1c8885680ab04dc027c487025100f62178489025500ee01d802b0079013601d802b2a4e00f624580b0807700ac4b483dc8057121c1a7802b07ae03141ab85172c1e35841f4402b818a1e4c6b083e9004e00ac232851711862cfc1cb8267072235c43b880cb08b20f7a019c475014100ae10282010189009e0008114804317f4157401b973a2d3c5e480551721004615c95c8801705bc01940038016176400181db05120422005c011034e15e401080112972002c9be81a700da38042f7894b07ce2bea005c02100360c94097869f154217642f7801b00420c940d3801129720b243d686e1129610d417c86cb0652000cbb181a90482009c25d800b02a206340c4851502b60e841c681cd077e0492005c32904b2021400583a11691009e00894e12971008600894b9034e06b4260937c802317640d481a70036008400a83250652009c00882b0804f00542f7836f009a03d40ca85708043008436281a68043069c4a5801b064a000c2ec81a9004205d43cb95610142034c73080eb085900860d3894b0bde2ecc0ce81a680371764010801b035100860018021051203ca010c4cf004213644a5804f028e085c013402180060a240eb401b8986013c26785ef034e01fc26781a709b2252c00d804f02460084013c4db0141008610b81a6803713642ec84cf034e213426180ab08ee06742f78441018212740f081d903ce21642d44005800a0f346808267072e004410584b90042009ca9383c9078e006c3b781d5099614f40c2808f1379009e09c8021800a0e5c13380111a02006406384cb03a60f240a38773037a00f200dc25900f2186a002c01b000a00ac148401b800a009c282813300e2038407684cb0886006c6b080c300420dfc18b838d024200ec0c681cd024a012c0c9817b0562055405687e702e500ee070806100761374221801905a20a7ca8082ab0e79008600a8443055e008402594ff021e27dc24b81c480970aa4a6096cf0ae2074a010c01506420abc15b972716c6035457f8373073a054423b81af14690016013807900f6012c002808b094a008203cc007004d012e17382ed0119009e03c801b09a201f403c8027009606c203ec07900fa009c0dd407d80f213340dd4079899600ac070805d09ba011c07684ff00f2028400a84cf08ba136c5ef87410106358c0f5913c80f300ac0218015099e25a44f2828709fe03841e6825908862e6429081d302822a9c3a18079067a0c1408783172ba901be017852112d201bc035807d0a360ff404481a7098e1334059408987fa25a4037806b00fa00443af828f098e12d41f284cd172a02cc0bb844901460b5a03ec07d011225a4037806b00b600542b080a5083a10446e940a592d20964290851b079a05c46b080a5094e19c45c4408992d201bc035848901f603f423e807d00b617ec290851b079a054c0b8814d02ae1e3c1ab936c80fb146c1fe406f8a362ef2016c011062e0be41c680cb017e01f41848307005a043c01fc089028200fc068874312d203e41a28d7d00dd034689e95a7241d02264b48125039a06340be815101f2138c754818f091e13bc42b407d862e0a8203dc07b01b2022203dc0d1020e01ec03e40d18222034208ac08b005d034608a80d10912088a08ac08b022a041c1ac8016822b034424480c48223022c084c005005d034610b8111029207a4045810700f625a40688143033e03cc0df878f0a324db4802851b0211041e20081018912023205ec6ef017903d611e863708e21a7202fc05f116103be1b8852c81bf14c435a8162819b10fc05040c998ee066c09440c799ea))) (q (ReplayFast.packedGroup 6 0x107c04f4017802e03a4034408588320252004c3250126021427080091c45009e30d802680ff030418380aa806f0a2c01b405d8572017201dc2b900fd00ae01d802a80970ae4025406b857201aa000c001288900a60008028818f0ae407740c58002070a061c175005503060f1802a817b0a5401540bb80020572040c081005502e6082802a80af015c01540b385720eba058c001021902be15c81cc81570ae45e840a78572191a052c5a30055028e15c81508143213c015409d8002260a04bc0011e7d0256000887e81270004433408fac0e00aa046c75f0055022e15c823a81130004b86408585720632041c2b9031101f615c817c80f700049f240798002129a03bc827005501be000914c80d300048a540678002455a032c2430055017e122802a80b70b34015404d853e00aa023c29d005500fe0009132806b00048c54033800244ea012c00122d1008e0009150803f000489e401d800244ba00dc001228500660009126802700048ad400d800244d2005c001226d0026120802a800f0004433832505f2006a000c001009a01bc013400180120a4414485ef0002001c19082af0bfe0aea003c0090512000400382ab0da6002c148400780120a2400c800d0026000c4128007002e000400f8a451f5e3f847f486870dee3eca00cc00d0017000c00580138002001404e400b8012084a003c007002600240008321051200342f781f1055e0c2c2fe8500800f001c00080090026002c15582890da6084a005c01307420e5c005800700120a2400c82b1003a090412182cf059a06f408f8215036e03c40d78092803b002c003801305620a4c0048289071a0004ae4845b003a2434aaa401d8a860e8c1c683a1072e04cc0a881cd024a07d434d4013800a002e0048001064a0a24009800b000e002402f801f2ab5002e000832500120a24009801d0016001c06285cf006a096400685ef03e2007c37781cf13b65554136862505da15ca005c00b02d2056a00fc00129724e6400481ad03e1007620e8013000e1ca2009c00900020ab419240018026000400180091036009a009c001000f000c0064001800e000400982590012206c007806f03a217bc6b882af003a0ec4a2d401d8012008c03695548027009c02d8001000e0024144824500261a542eb8e0d07ed004e0038329000e00040048289048601a2007c005002a0ca2006c009052100066b080070012003c000800d004e0ca40e8800527b25552007c009003a0a4414485ef0d2a175c1fb8007001e095c0128013003e2d8c112400f8012007418d800f0511007600380090512007401f8e3d07921dcc1e381d9079a00ca00ec007065204cc0048289046200fc00e80c304b2001c02381ed00ed00760048289052217bc12b8007065200140918315003a0abc02ec3f300ca0e3a01fc00706520024144824700d1003e1828007001228fc04180bf138e0ad2003c3170632001a006c009004e206c4d685d702cd001e003800d001e00241558a4104b2269403781d10236193a007c00700f6002400782271012214402e803f001a0aac1cb8067031900fe01f80171fc205b47b3406f801201e2003c00900de096440d8007005d01be013800d0bce01f400483a3072e0e841c6800d00de02fc51f82a101070cec22c406f8a8600240178505089e01fc413806f014101fe0a881cd024a040cb95818880fb0024144802680f700240c1807984e209bc00b405d8012009c144808523d6428c0579215241a23e41ae864f24160cac1bd405b80120a44013404d801200ba006c009001a096440d80072b4e060a006d5a70baa229c0268807106a002422b802f0666003433889bf05620044179400d8baa49f4875816900190136004800f00123e747f38f53100e20d440587d308ae4f7c6ec83331f2e0bcc4df8010807f4f5c90e4009807e0f3400440479482010c90a83db135d002600480e100c6110c0028303004e011c03882170ac229040b5858b0ee21164026403f8606002407080271482018c02e8061000a011c05080dd007e11d4075805b0f021dcc2f4811d167e0cbc0d7403f888610f410d80eb089a0832004c03f00120122039c073064901d627982b6807f002401f84f3137101ceb0b87ab01ae157201fc00909e600fa035c18902fa05440e681250a26152c081403f856e0e34a6b826705620024181802709ba110c0248933110a00fc0b1805501be01ac36681e280d70ac422183a480ab0ac444285dd064a029c28583d30676062a01fc2b1056e0e342218009126622140248303004e535c1338e15007e1c6406f81e3074900fe00480491c2a0ac415b838d088624cc44280610606009ca6b8267007e037c48f81e317a100fe00480490562110c499806106061374013942f04ce0c9401f8241059a013e2c2851d02ca025201fc3a5056100e62ac81cb09c100261818027000600242ea82291006203c01c81c503a6110c26e832505f20ca41bf82870d1e0e64550897f0746030c19595e51b36013c050806b02e2281c3c780ad008a00ec22c802b0d9e01540e68125019e05ec3f681ab0a8600fa02aca411455013ea80823b01b9002602780730bae00e41818027050e01d4af28d9b00aa025c075871303ce002203ac04f00e600e40d9805580aa0282039c3030006290408e405589ba0aec0bf85ed09b60e5c0a5404f8606) (q (ReplayFast.packedGroup 5 0xa2c00180050139001e003806d000200140708291000601ea003c00101da0a22000c00f0026000c000817f021600a2000c68f0026000c000800f064a0ca41cc838d0746001c0cb80388003002434780130006003c19485e707320e341d18001001601e4052805300d5002e19483a3071a0e6419285050006003c0cb800d00d600b4227800a801b1374015400b8a8600ea000c0030baa179c01f8757000200649d9886f26a200bc001803f089e002c04d840508be3c0c00640098d1e004c0018329071a00240288289056217bc00a81b908b90026007819706520e340e980030562115c2218011041a281c05c4001807e006c021801f0002005a003c0130006003c1448009003a006c01986f7000d0056192800f0026074c0e280a1018e0ce405940138522004c0248085006a106c01240138026133427984c908b9004e024801500260ee4347800f051602c4bb1807d00ee023c05b84e0802b012400a401781fe167c04c401589e60ca41d1828b00c21a3c0078443002a058c2c3845c802b0ac41458013001e02442ee8329071a0c9402a850b00fd004e01780bb087a0222007c111001e00840018069002600140ad8017080e0384031806e8027003c010800300d2004c20c815a80270084001800f00260a242bc80968027000c034801500261744388805900821bbc9d9887511a622bc35680230d0212cc01e4021801e00dc14880710092019c2bc8cf8801f3404022804f0006003c01080810186011c02582890062084a010c04f008a003c30a860f0006011c23183f70042013402b811280431b8c0109560808f011402381e4809b0a246e08212808f016c15b4045809e000c022804700960a2405e8079006300c408c404b809e1854143808d08de59aa023c3a1000608540258289017a011c5468078808f0a2403282ab008e12fc02682890c1e000c02880a109f9012e14380b8808b013c001804500960a2402e8dc100f10176025800300ba046403c405d83921b2a025c6150c1e137422182870096015c0708455056239dc02e85fd0649015e00180630a420272025c38d0dc6264c02d83192ac2012c158404587420e34096837f009e000c10a80450512015c05682ab00b62a34053956f042605e404180a3015e14142b4405780ae0ac202dc0bf01960bea022c04f088601140f240578022115a022c38d00060bec02283630115013e02780750521013e01b838d07420a4426e804900c213cc070808700e60ac40548093009a016c061805700be13f4027871881270ac40548291071a022c00885ad0c5e147405a4073852200dc03080e1009213741328073026200a2033c06702b6) (ReplayFast.packedGroup 1 0x2003c0798026800300240038001000a002c00780028017000400280c500920ee2001c003032e084a004c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36884 : (runProg 6 (evenMask 217) (s36884,get4 s36884 0) p36884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36884 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z6873,(R u1 Z3 1)⟩,⟨(R u15 Z765 15),Z4364,(R Z7517 u88 88),(R u15 Z765 15)⟩,⟨(R Z1815 u100 100),Z5168,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2664 36),(R Z6199 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z173,Z3654,(R (R Z7051 u82 82) u118 118),Z173⟩,⟨Z990,Z4710,(R Z7652 u92 92),Z990⟩,⟨(R u40 Z2039 40),Z5451,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2912,Z6430,Z2912,Z2912⟩⟩,⟨⟨Z380,Z3868,Z7148,Z380⟩,⟨(R Z1259 u26 26),Z4846,(R Z7792 u118 118),(R Z1259 u26 26)⟩,⟨Z2240,Z5738,Z2240,Z2240⟩,⟨Z3095,Z6618,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z633 15),(R Z4118 u76 76),(R Z7268 u82 82),(R u15 Z633 15)⟩,⟨Z1503,(R Z4988 u76 76),Z1503,Z1503⟩,⟨Z2454,Z6006,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z6758 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3514,(R Z6899 u118 118),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4482,(R Z7538 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1833 36),Z5214,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2698 u100 100),Z6234,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3704,(R Z7084 u88 88),(R u65 Z226 65)⟩,⟨(R u86 Z1057 86),(R Z4739 u76 76),(R (R Z7680 u92 92) u118 118),(R u86 Z1057 86)⟩,⟨(R u106 Z2112 106),Z5503,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2961,Z6494,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),Z3978,(R Z7178 u82 82),(R u65 Z437 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z4889,Z7845,(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u106 Z2280 106),Z5827,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3125 63),Z6675,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z690,Z4184,(R Z7311 u88 88),Z690⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5030 u76 76),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2524 49),Z6031,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R Z6798 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3559,(R (R Z6957 u88 88) u118 118),(R u1 Z44 1)⟩,⟨Z948,Z4540,(R (R Z7564 u88 88) u118 118),Z948⟩,⟨(R u102 Z1900 102),Z5260,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6310,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z285 86),Z3759,(R Z7110 u92 92),(R u86 Z285 86)⟩,⟨Z1136,Z4764,Z7727,Z1136⟩,⟨(R u106 Z2170 106),Z5626,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3005 106),Z6552,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4026,(R (R (R Z7213 u82 82) u88 88) u118 118),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1390 u92 92),(R Z4908 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2347,Z5858,Z2347,Z2347⟩,⟨Z3191,Z6706,Z3191,Z3191⟩⟩,⟨⟨Z720,Z4224,(R Z7393 u118 118),Z720⟩,⟨Z1630,(R Z5052 u76 76),Z1630,Z1630⟩,⟨Z2541,(R Z6103 u82 82),Z2541,Z2541⟩,⟨Z3325,(R Z6824 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R Z7029 u118 118),(R u65 Z117 65)⟩,⟨Z974,Z4644,(R Z7634 u92 92),Z974⟩,⟨(R u40 Z1978 40),Z5305,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2847 127),(R Z6372 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3817,Z7129,(R u79 Z335 79)⟩,⟨Z1190,Z4802,Z7762,Z1190⟩,⟨(R u106 Z2186 106),Z5660,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3050 127),Z6583,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4062 u76 76),(R Z7245 u82 82),(R u79 Z556 79)⟩,⟨Z1447,(R Z4934 u76 76),Z1447,Z1447⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5959,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3233 63),(R Z6734 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4326,(R Z7486 u118 118),(R u79 Z748 79)⟩,⟨Z1712,Z5098,Z1712,Z1712⟩,⟨(R u49 Z2595 49),Z6156,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,Z6843,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3493,Z6878,(R u1 Z7 1)⟩,⟨(R u79 Z786 79),Z4426,(R Z7522 u88 88),(R u79 Z786 79)⟩,⟨(R u36 Z1821 36),Z5183,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2669,(R Z6210 u82 82),Z2669,Z2669⟩⟩,⟨⟨(R Z190 u100 100),Z3666,Z7057,(R Z190 u100 100)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4718,(R Z7657 u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5460,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u49 Z2926 49),(R Z6454 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3879,Z7159,(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),Z4853,(R Z7796 u118 118),(R u90 Z1265 90)⟩,⟨Z2248,Z5744,Z2248,Z2248⟩,⟨Z3105,Z6628,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z648 79),Z4130,(R Z7283 u82 82),(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),(R Z4994 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2493,Z6011,Z2493,Z2493⟩,⟨(R u127 Z3261 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R Z6907 u82 82),(R u65 Z30 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4496,(R (R Z7544 u88 88) u118 118),(R (R Z886 u22 22) u26 26)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5220,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u49 Z2705 49),(R Z6248 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3724,(R Z7089 u88 88),(R u65 Z238 65)⟩,⟨Z1075,(R Z4746 u76 76),(R Z7684 u92 92),Z1075⟩,⟨(R u106 Z2119 106),Z5507,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2986 u42 42),Z6534,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z3984,(R Z7192 u82 82),(R u65 Z447 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z4893,Z7850,(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2302,Z5831,Z2302,Z2302⟩,⟨(R u63 Z3140 63),(R Z6682 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,Z4194,(R Z7333 u92 92),Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5034 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6054 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R Z6803 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R Z6973 u92 92),(R u65 Z65 65)⟩,⟨Z952,Z4546,(R Z7573 u92 92),Z952⟩,⟨Z1923,Z5266,Z1923,Z1923⟩,⟨Z2806,Z6330,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z291 102),Z3764,(R Z7115 u92 92),(R u102 Z291 102)⟩,⟨Z1154,Z4769,Z7736,Z1154⟩,⟨(R u106 Z2174 106),Z5639,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u90 Z3009 90),Z6560,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4034,(R (R Z7227 u82 82) u92 92),(R u90 Z502 90)⟩,⟨Z1400,(R Z4916 u76 76),Z1400,Z1400⟩,⟨Z2358,Z5864,Z2358,Z2358⟩,⟨Z3197,Z6713,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z730 15),Z4240,(R Z7424 u92 92),(R u15 Z730 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5056 u76 76),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2545 49),Z6125,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,(R Z6828 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R Z7036 u118 118),(R u65 Z128 65)⟩,⟨Z978,Z4678,(R Z7639 u92 92),Z978⟩,⟨Z2003,Z5309,Z2003,Z2003⟩,⟨Z2855,(R Z6383 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3845,Z7134,(R u79 Z344 79)⟩,⟨Z1200,Z4809,Z7767,Z1200⟩,⟨Z2191,Z5700,Z2191,Z2191⟩,⟨(R u127 Z3061 127),Z6590,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,(R Z4076 u76 76),(R Z7252 u82 82),Z579⟩,⟨Z1469,(R Z4955 u76 76),Z1469,Z1469⟩,⟨(R u102 Z2389 102),Z5967,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3242 63),Z6742,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4340,(R (R Z7501 u88 88) u92 92),(R u79 Z752 79)⟩,⟨Z1765,Z5116,Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6166,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,Z6847,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R Z6883 u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),Z4452,(R Z7528 u88 88),(R u79 Z793 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5188,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2684,(R Z6218 u82 82),Z2684,Z2684⟩⟩,⟨⟨Z194,Z3690,(R Z7066 u118 118),Z194⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4726,(R Z7663 u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2095,Z5484,Z2095,Z2095⟩,⟨(R u113 Z2943 113),(R Z6474 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3886,(R Z7165 u118 118),Z406⟩,⟨Z1277,Z4857,Z7811,Z1277⟩,⟨Z2252,Z5749,Z2252,Z2252⟩,⟨Z3114,Z6659,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z659 79),Z4146,(R Z7287 u82 82),(R u79 Z659 79)⟩,⟨(R u90 Z1533 90),(R Z5000 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2504 u104 104),Z6016,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3266 63),Z6774,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R (R Z6915 u82 82) u118 118),(R u1 Z36 1)⟩,⟨Z917,Z4510,(R Z7556 u88 88),Z917⟩,⟨Z1885,Z5241,Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6262,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3742,(R (R Z7093 u88 88) u118 118),(R Z269 u38 38)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4750 u76 76),Z7692,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2135,Z5597,Z2135,Z2135⟩,⟨(R (R Z2991 u26 26) u42 42),Z6539,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z455,Z3998,(R (R Z7204 u82 82) u88 88),Z455⟩,⟨Z1356,Z4898,Z1356,Z1356⟩,⟨Z2329,Z5835,Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z6688,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z704,Z4204,Z7357,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5044 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6079,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),Z6809,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3585,Z6992,(R Z87 u82 82)⟩,⟨Z965,Z4552,Z7596,Z965⟩,⟨(R u102 Z1968 102),Z5289,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2823 63),(R Z6350 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,Z7119,(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z4776,Z7740,(R Z1176 u88 88)⟩,⟨(R u106 Z2178 106),Z5648,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3024 63),Z6566,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4042,(R (R Z7232 u82 82) u92 92),(R u15 Z513 15)⟩,⟨Z1404,(R Z4920 u76 76),Z1404,Z1404⟩,⟨(R (R Z2374 u38 38) u42 42),Z5868,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3203,Z6720,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z739 15),Z4248,Z7449,(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5065,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,Z6833,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R (R Z7041 u82 82) u92 92),Z141⟩,⟨Z982,Z4690,(R Z7643 u92 92),Z982⟩,⟨(R Z2025 u104 104),Z5432,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2875 40),(R Z6398 u88 88),(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨Z359,Z3854,Z7139,Z359⟩,⟨(R Z1204 u22 22),Z4827,Z7782,(R Z1204 u22 22)⟩,⟨Z2214,Z5706,Z2214,Z2214⟩,⟨Z3084,(R Z6595 u118 118),Z3084,Z3084⟩⟩,⟨⟨Z586,(R Z4098 u76 76),(R Z7256 u82 82),Z586⟩,⟨Z1479,(R Z4963 u76 76),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6748 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4352,(R (R Z7506 u88 88) u92 92),(R u79 Z757 79)⟩,⟨Z1791,Z5127,Z1791,Z1791⟩,⟨(R u113 Z2632 113),(R Z6174 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,(R Z6854 u118 118),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,Z6891,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4466,(R Z7534 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5192,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R Z2694 u100 100),(R (R Z6227 u82 82) u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3697,Z7078,(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),(R Z4733 u76 76),(R (R Z7676 u92 92) u118 118),(R Z1048 u22 22)⟩,⟨(R Z2107 u42 42),Z5495,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2953 113),(R Z6483 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3954,Z7171,(R u1 Z421 1)⟩,⟨(R u90 Z1321 90),Z4879,(R Z7835 u118 118),(R u90 Z1321 90)⟩,⟨(R u36 Z2262 36),Z5823,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R Z3121 u92 92),Z6670,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z676,Z4168,(R Z7291 u82 82),Z676⟩,⟨(R u90 Z1538 90),(R Z5008 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2511 49),(R Z6022 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R (R Z6794 u88 88) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,(R Z6950 u88 88),(R u1 Z40 1)⟩,⟨Z938,Z4532,(R Z7560 u88 88),Z938⟩,⟨(R Z1893 u38 38),Z5247,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),Z6280,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3747,Z7106,(R (R Z273 u22 22) u38 38)⟩,⟨Z1129,Z4756,Z7696,Z1129⟩,⟨(R u106 Z2166 106),Z5604,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u90 Z2998 90),Z6548,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z481 u42 42),Z4006,(R (R Z7209 u82 82) u88 88),(R Z481 u42 42)⟩,⟨Z1381,Z4902,Z1381,Z1381⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6699,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,Z4210,(R Z7386 u118 118),Z713⟩,⟨Z1617,(R Z5048 u76 76),Z1617,Z1617⟩,⟨(R u113 Z2536 113),Z6092,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R Z6819 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,Z7008,(R u1 Z92 1)⟩,⟨Z970,Z4634,Z7626,Z970⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5300,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u127 Z2837 127),(R Z6363 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3811,Z7124,(R u15 Z320 15)⟩,⟨Z1181,Z4782,Z7758,Z1181⟩,⟨(R u106 Z2182 106),Z5655,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3036 63),Z6572,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4050 u76 76),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u15 Z531 15)⟩,⟨Z1414,(R Z4926 u76 76),Z1414,Z1414⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5872,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R Z3225 u118 118),Z6727,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),Z4320,Z7464,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5071,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6147,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z6837 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3641,(R Z7045 u82 82),(R u36 Z159 36)⟩,⟨Z986,Z4700,(R Z7648 u92 92),Z986⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5440,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6406,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u40 Z369 40),Z3861,(R Z7143 u118 118),(R u40 Z369 40)⟩,⟨Z1235,Z4836,Z7787,Z1235⟩,⟨Z2230,Z5728,Z2230,Z2230⟩,⟨Z3091,Z6608,Z3091,Z3091⟩⟩,⟨⟨Z618,(R Z4108 u76 76),(R Z7262 u82 82),Z618⟩,⟨Z1496,(R Z4980 u76 76),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5991,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6753 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4360,(R (R (R Z7510 u88 88) u92 92) u118 118),(R u15 Z761 15)⟩,⟨Z1811,Z5144,Z1811,Z1811⟩,⟨(R u113 Z2636 113),(R Z6190 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,Z6859,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z6874,(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4366,(R Z7518 u88 88),(R u15 Z766 15)⟩,⟨Z1817,Z5169,Z1817,Z1817⟩,⟨Z2665,(R Z6200 u82 82),Z2665,Z2665⟩⟩,⟨⟨Z179,Z3661,(R Z7052 u82 82),Z179⟩,⟨Z993,Z4712,(R Z7654 u92 92),Z993⟩,⟨(R u40 Z2040 40),Z5452,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2917 49),Z6440,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z390,Z3873,(R Z7150 u118 118),Z390⟩,⟨(R Z1260 u26 26),Z4847,Z7793,(R Z1260 u26 26)⟩,⟨Z2241,Z5739,Z2241,Z2241⟩,⟨Z3096,Z6620,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z634 15),(R Z4120 u76 76),(R Z7278 u82 82),(R u15 Z634 15)⟩,⟨Z1504,(R Z4989 u76 76),Z1504,Z1504⟩,⟨(R u40 Z2465 40),Z6007,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3258 127),(R Z6759 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,Z6900,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4484,(R Z7541 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1834 36),Z5216,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2699 u100 100),(R Z6238 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,(R Z7085 u88 88),(R u65 Z227 65)⟩,⟨(R u86 Z1058 86),(R Z4740 u76 76),(R Z7681 u92 92),(R u86 Z1058 86)⟩,⟨(R u106 Z2113 106),Z5504,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2965,Z6514,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z3980,(R Z7183 u82 82),(R u65 Z440 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z4890,(R Z7846 u118 118),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5828,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3126 63),Z6676,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z691,Z4186,(R Z7315 u88 88),Z691⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5031 u76 76),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2525 113),(R Z6034 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z6800 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R Z6958 u88 88),(R u1 Z45 1)⟩,⟨Z949,Z4542,(R Z7565 u88 88),Z949⟩,⟨(R u102 Z1901 102),Z5262,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6311,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z287 86),Z3760,(R Z7112 u92 92),(R u86 Z287 86)⟩,⟨Z1148,Z4765,(R Z7728 u118 118),Z1148⟩,⟨(R u106 Z2171 106),Z5628,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u90 Z3006 90),Z6554,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4028,(R (R Z7214 u82 82) u88 88),(R u90 Z491 90)⟩,⟨(R Z1392 u92 92),(R Z4909 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2348,Z5859,Z2348,Z2348⟩,⟨Z3194,Z6707,Z3194,Z3194⟩⟩,⟨⟨Z721,Z4230,(R Z7401 u88 88),Z721⟩,⟨Z1631,(R Z5053 u76 76),Z1631,Z1631⟩,⟨(R u49 Z2542 49),(R Z6104 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R Z6825 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7030,(R u65 Z118 65)⟩,⟨Z975,Z4646,(R Z7635 u92 92),Z975⟩,⟨(R u40 Z1983 40),Z5306,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2849 127),(R Z6378 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,Z7131,(R u79 Z340 79)⟩,⟨Z1191,Z4805,Z7763,Z1191⟩,⟨(R u106 Z2187 106),Z5661,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3051 127),Z6584,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4064 u76 76),(R Z7248 u82 82),(R u79 Z557 79)⟩,⟨Z1452,(R Z4935 u76 76),Z1452,Z1452⟩,⟨(R u106 Z2386 106),Z5960,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3235 63),(R Z6736 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4327,(R Z7492 u88 88),(R u79 Z749 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5099,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2597 49),Z6159,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z6844,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R Z6879 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z787 79),Z4428,(R Z7525 u88 88),(R u79 Z787 79)⟩,⟨(R u36 Z1822 36),Z5184,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2678,(R Z6211 u82 82),Z2678,Z2678⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3668,Z7062,(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4720,(R (R Z7658 u92 92) u118 118),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u40 Z2050 40),Z5461,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2930 49),(R Z6455 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3880,(R Z7161 u118 118),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),Z4854,Z7803,(R u90 Z1267 90)⟩,⟨Z2249,Z5745,Z2249,Z2249⟩,⟨Z3108,Z6654,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),Z4132,(R Z7284 u82 82),(R u79 Z656 79)⟩,⟨(R u86 Z1528 86),(R Z4997 u76 76),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2501 u104 104),Z6012,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3263 127),(R Z6763 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z6911 u82 82),(R u65 Z31 65)⟩,⟨(R Z887 u22 22),Z4500,(R Z7545 u88 88),(R Z887 u22 22)⟩,⟨(R u36 Z1838 36),Z5221,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2706 49),Z6255,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R Z7090 u88 88),(R u65 Z239 65)⟩,⟨(R u86 Z1110 86),(R Z4747 u76 76),(R (R Z7685 u92 92) u118 118),(R u86 Z1110 86)⟩,⟨Z2121,Z5508,Z2121,Z2121⟩,⟨(R Z2987 u26 26),Z6535,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z3990,(R Z7197 u82 82),(R u65 Z449 65)⟩,⟨Z1341,Z4894,(R Z7851 u118 118),Z1341⟩,⟨Z2318,Z5832,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6683 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,Z4195,(R Z7338 u92 92),Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5035 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z6062,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R (R Z6804 u88 88) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R Z6977 u92 92),(R u65 Z66 65)⟩,⟨Z960,Z4547,(R Z7577 u92 92),Z960⟩,⟨(R u102 Z1955 102),Z5267,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2814 63),Z6338,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3765,(R (R Z7116 u92 92) u118 118),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1155,Z4771,Z7737,Z1155⟩,⟨(R u106 Z2175 106),Z5643,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6562 u118 118),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4036,(R (R Z7228 u82 82) u92 92),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1401,(R Z4917 u76 76),Z1401,Z1401⟩,⟨Z2364,Z5865,Z2364,Z2364⟩,⟨Z3199,(R Z6714 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z732 15),Z4241,(R Z7429 u92 92),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),Z5058,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2546 49),Z6128,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,Z6829,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R Z7037 u82 82),(R u65 Z129 65)⟩,⟨Z979,Z4680,(R Z7640 u92 92),Z979⟩,⟨Z2015,Z5310,Z2015,Z2015⟩,⟨Z2859,(R Z6390 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R Z7135 u118 118),(R u79 Z346 79)⟩,⟨Z1201,Z4810,(R Z7768 u118 118),Z1201⟩,⟨Z2203,Z5702,Z2203,Z2203⟩,⟨(R u127 Z3062 127),Z6591,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z580,(R Z4078 u76 76),(R Z7253 u82 82),Z580⟩,⟨Z1470,(R Z4958 u76 76),Z1470,Z1470⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5968,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3244 63),Z6743,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4346,(R (R Z7502 u88 88) u92 92),(R u79 Z753 79)⟩,⟨(R u36 Z1770 36),Z5119,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2622 113),Z6167,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,Z6851,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R Z6884 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),Z4456,(R (R Z7529 u88 88) u118 118),(R u79 Z794 79)⟩,⟨(R u36 Z1826 36),Z5189,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2686,(R Z6222 u82 82),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z195 1),Z3692,Z7067,(R u1 Z195 1)⟩,⟨Z1023,Z4728,(R (R Z7665 u92 92) u118 118),Z1023⟩,⟨Z2096,Z5485,Z2096,Z2096⟩,⟨(R u113 Z2946 113),(R Z6475 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3902,Z7166,(R u1 Z411 1)⟩,⟨Z1280,Z4858,(R Z7813 u118 118),Z1280⟩,⟨(R u36 Z2259 36),Z5750,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3118,Z6663,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z660 79),Z4148,(R (R Z7288 u82 82) u118 118),(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),(R Z5001 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2505 u104 104),Z6018,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3267 63),Z6776,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,Z6941,(R u1 Z37 1)⟩,⟨Z922,Z4512,(R Z7557 u88 88),Z922⟩,⟨Z1886,Z5243,Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6264,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3743,(R Z7094 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z4751,Z7693,(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u106 Z2163 106),Z5600,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u106 Z2994 106),Z6540,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z459,Z4000,(R (R Z7205 u82 82) u88 88),Z459⟩,⟨Z1361,Z4899,Z1361,Z1361⟩,⟨Z2338,Z5836,Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6691,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,Z4206,Z7359,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5045 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6082,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),Z6813,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z6996,Z88⟩,⟨Z966,Z4628,Z7600,Z966⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5290,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u63 Z2824 63),(R (R Z6354 u88 88) u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,Z7120,(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z4778,Z7743,(R Z1177 u88 88)⟩,⟨(R u106 Z2179 106),Z5650,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3025 63),Z6567,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4044,(R (R Z7233 u82 82) u92 92),(R u15 Z517 15)⟩,⟨Z1411,(R Z4922 u76 76),Z1411,Z1411⟩,⟨(R u106 Z2375 106),Z5869,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3210,Z6721,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z741 15),Z4250,Z7450,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5068,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z6134,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z6834,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3635,(R Z7042 u82 82),(R u36 Z150 36)⟩,⟨Z983,Z4692,(R Z7644 u92 92),Z983⟩,⟨(R Z2027 u104 104),Z5435,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u40 Z2878 40),(R Z6399 u88 88),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z365,Z3858,Z7140,Z365⟩,⟨(R Z1205 u22 22),Z4832,Z7783,(R Z1205 u22 22)⟩,⟨Z2217,Z5707,Z2217,Z2217⟩,⟨Z3085,(R Z6596 u118 118),Z3085,Z3085⟩⟩,⟨⟨Z587,(R Z4100 u76 76),(R Z7259 u82 82),Z587⟩,⟨Z1490,(R Z4964 u76 76),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5982 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6749 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z758,Z4354,(R (R Z7507 u88 88) u92 92),Z758⟩,⟨Z1808,Z5134,Z1808,Z1808⟩,⟨(R u113 Z2633 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,Z6855,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,Z6895,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4468,(R Z7535 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5209,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2695,(R (R Z6228 u82 82) u118 118),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R Z7080 u118 118),(R u1 Z213 1)⟩,⟨(R u86 Z1051 86),(R Z4734 u76 76),(R Z7677 u92 92),(R u86 Z1051 86)⟩,⟨(R Z2108 u42 42),Z5496,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),(R Z6484 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3958,(R Z7172 u118 118),(R u1 Z423 1)⟩,⟨(R u90 Z1324 90),Z4880,Z7836,(R u90 Z1324 90)⟩,⟨(R u106 Z2269 106),Z5824,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3122 u92 92),Z6671,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z677,Z4172,(R (R Z7292 u82 82) u118 118),Z677⟩,⟨(R u90 Z1539 90),(R Z5009 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2514 49),(R Z6023 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R Z6795 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R Z6954 u88 88),(R u1 Z41 1)⟩,⟨Z939,Z4534,(R Z7561 u88 88),Z939⟩,⟨(R Z1894 u38 38),Z5254,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2750 u118 118),Z6284,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u102 Z277 102),Z3749,(R Z7107 u92 92),(R u102 Z277 102)⟩,⟨Z1130,Z4757,Z7700,Z1130⟩,⟨(R u106 Z2167 106),Z5605,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6549,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4008,(R (R Z7210 u82 82) u88 88),(R (R Z482 u26 26) u42 42)⟩,⟨Z1382,Z4903,Z1382,Z1382⟩,⟨Z2343,Z5855,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6702 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,Z4211,Z7388,Z716⟩,⟨Z1624,(R Z5049 u76 76),Z1624,Z1624⟩,⟨(R u113 Z2537 113),(R Z6095 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,(R Z6820 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,Z7011,(R u1 Z104 1)⟩,⟨Z971,Z4636,Z7631,Z971⟩,⟨(R (R u102 Z1975 102) u118 118),Z5301,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2840 127),(R Z6364 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3813,Z7125,(R u79 Z328 79)⟩,⟨Z1187,Z4783,Z7759,Z1187⟩,⟨(R u106 Z2183 106),Z5657,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 Z3037 63),Z6579,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4052 u76 76),(R (R Z7237 u82 82) u92 92),(R u79 Z550 79)⟩,⟨(R Z1415 u26 26),(R Z4929 u76 76),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u106 Z2380 106),Z5915,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3227 u118 118),(R Z6729 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4322,Z7479,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5072,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6148,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,Z6838,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3647,(R Z7047 u82 82),(R u36 Z160 36)⟩,⟨Z987,Z4704,(R Z7649 u92 92),Z987⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5441,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6410,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u40 Z372 40),Z3863,Z7144,(R u40 Z372 40)⟩,⟨Z1247,Z4837,Z7788,Z1247⟩,⟨Z2236,Z5729,Z2236,Z2236⟩,⟨Z3092,Z6610,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z621 15),(R Z4112 u76 76),(R (R Z7263 u82 82) u118 118),(R u15 Z621 15)⟩,⟨Z1497,(R Z4983 u76 76),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5994,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6754 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4361,(R (R Z7511 u88 88) u92 92),(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),Z5145,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2647,(R Z6194 u82 82),Z2647,Z2647⟩,⟨Z3463,(R Z6861 u118 118),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z6875,(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z4368,(R Z7519 u88 88),(R u15 Z767 15)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5178,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u36 Z2666 36),(R Z6202 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3663,(R Z7054 u88 88),(R Z188 u76 76)⟩,⟨Z994,Z4714,(R Z7655 u92 92),Z994⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5456,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u49 Z2920 49),Z6447,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3874,Z7151,(R Z400 u88 88)⟩,⟨(R u90 Z1262 90),Z4848,(R Z7794 u118 118),(R u90 Z1262 90)⟩,⟨Z2242,Z5740,Z2242,Z2242⟩,⟨Z3097,(R Z6623 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z645 79),Z4122,(R Z7279 u82 82),(R u79 Z645 79)⟩,⟨Z1510,(R Z4990 u76 76),Z1510,Z1510⟩,⟨Z2477,Z6008,Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R Z6760 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,(R (R Z6903 u82 82) u88 88),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4490,(R Z7542 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5218,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z2700,Z6244,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R Z7086 u88 88),(R u65 Z232 65)⟩,⟨(R u86 Z1059 86),(R Z4743 u76 76),(R Z7682 u92 92),(R u86 Z1059 86)⟩,⟨(R u106 Z2115 106),Z5505,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2966,Z6530,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z441 65),Z3982,(R Z7185 u82 82),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z4891,(R Z7848 u118 118),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2295,Z5829,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6679,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,Z4188,(R Z7317 u88 88),Z692⟩,⟨(R u90 Z1545 90),(R Z5032 u76 76),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2526 113),(R Z6035 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z6801 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,Z6970,(R u65 Z62 65)⟩,⟨Z950,Z4544,(R (R Z7566 u88 88) u118 118),Z950⟩,⟨(R u102 Z1905 102),Z5264,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6314,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3762,(R Z7113 u92 92),(R u102 Z288 102)⟩,⟨Z1150,Z4766,(R Z7730 u118 118),Z1150⟩,⟨(R u106 Z2172 106),Z5629,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6555,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4030,(R Z7217 u82 82),(R u106 Z492 106)⟩,⟨Z1393,(R Z4910 u76 76),Z1393,Z1393⟩,⟨Z2351,Z5861,Z2351,Z2351⟩,⟨Z3195,Z6708,Z3195,Z3195⟩⟩,⟨⟨Z722,Z4232,(R Z7406 u88 88),Z722⟩,⟨Z1648,(R Z5054 u76 76),Z1648,Z1648⟩,⟨(R u49 Z2543 49),(R Z6114 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z6826 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R Z7032 u118 118),(R u65 Z126 65)⟩,⟨Z976,Z4648,(R Z7637 u92 92),Z976⟩,⟨Z1989,Z5307,Z1989,Z1989⟩,⟨(R u127 Z2850 127),(R Z6379 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7132,(R u79 Z341 79)⟩,⟨Z1192,Z4807,(R Z7764 u118 118),Z1192⟩,⟨(R u106 Z2188 106),Z5681,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 Z3056 127),Z6587,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4072 u76 76),(R Z7249 u82 82),(R Z562 u76 76)⟩,⟨Z1465,(R Z4936 u76 76),Z1465,Z1465⟩,⟨(R u106 Z2387 106),(R Z5962 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3237 63),Z6737,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4328,(R Z7496 u88 88),(R u79 Z750 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5100,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2598 49),Z6160,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,Z6845,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R Z6881 u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),Z4438,(R Z7526 u88 88),(R u79 Z788 79)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z5185,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2680,(R Z6214 u82 82),Z2680,Z2680⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3670,Z7063,(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4721,(R Z7659 u92 92),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5462,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u49 Z2932 49),(R Z6458 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3881,Z7162,(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),Z4855,Z7808,(R u90 Z1268 90)⟩,⟨(R u36 Z2250 36),Z5747,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3109,Z6655,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z657 79),Z4140,(R (R Z7285 u82 82) u118 118),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z4998 u76 76),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2502 u104 104),Z6014,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3264,(R Z6765 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,(R Z6912 u82 82),(R u65 Z34 65)⟩,⟨(R Z888 u26 26),Z4506,(R Z7552 u88 88),(R Z888 u26 26)⟩,⟨(R u36 Z1842 36),Z5236,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u49 Z2707 49),Z6256,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3735,(R Z7091 u88 88),Z247⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4748 u76 76),(R (R Z7687 u92 92) u118 118),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2122,Z5587,Z2122,Z2122⟩,⟨(R (R Z2989 u26 26) u42 42),Z6536,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3991,(R (R Z7202 u82 82) u88 88),(R u65 Z450 65)⟩,⟨Z1343,Z4896,(R Z7852 u118 118),Z1343⟩,⟨Z2319,Z5833,Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6686,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z702,Z4196,(R Z7340 u92 92),Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5042 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6063,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R Z6805 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R Z6979 u92 92),(R u65 Z68 65)⟩,⟨Z961,Z4548,Z7588,Z961⟩,⟨(R u102 Z1957 102),Z5286,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),Z6340,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3769,(R Z7117 u92 92),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1167,Z4772,Z7738,Z1167⟩,⟨(R u106 Z2176 106),Z5645,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6563 u118 118),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4038,(R (R Z7229 u82 82) u92 92),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1402,(R Z4918 u76 76),Z1402,Z1402⟩,⟨(R (R Z2369 u38 38) u42 42),Z5866,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3200,(R Z6717 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z734 15),Z4242,Z7447,(R u15 Z734 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5061,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2547 49),Z6130,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3373,Z6830,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z7038 u82 82),(R u65 Z130 65)⟩,⟨Z980,Z4684,(R (R Z7641 u92 92) u118 118),Z980⟩,⟨Z2016,Z5311,Z2016,Z2016⟩,⟨(R u40 Z2871 40),(R Z6391 u88 88),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z353,Z3848,Z7136,Z353⟩,⟨Z1202,Z4811,Z7771,Z1202⟩,⟨Z2204,Z5704,Z2204,Z2204⟩,⟨(R u127 Z3063 127),Z6592,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z581,(R Z4080 u76 76),(R Z7254 u82 82),Z581⟩,⟨Z1471,(R Z4960 u76 76),Z1471,Z1471⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5971,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3247 63),(R Z6746 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4348,(R (R Z7503 u88 88) u92 92),(R u79 Z754 79)⟩,⟨(R u36 Z1773 36),Z5123,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2623 113),(R Z6170 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,Z6852,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R Z6887 u88 88),(R u65 Z20 65)⟩,⟨(R Z810 u76 76),Z4460,(R Z7530 u88 88),(R Z810 u76 76)⟩,⟨(R u36 Z1827 36),Z5190,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2688,(R Z6223 u82 82),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z199 1),Z3694,Z7072,(R u1 Z199 1)⟩,⟨Z1037,Z4730,(R Z7666 u92 92),Z1037⟩,⟨(R Z2104 u42 42),Z5486,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2947 113),(R Z6476 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3915,(R Z7168 u118 118),(R u1 Z414 1)⟩,⟨Z1287,Z4877,Z7814,Z1287⟩,⟨(R u36 Z2260 36),Z5751,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R Z3119 u92 92),Z6664,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z669,Z4158,(R Z7289 u82 82),Z669⟩,⟨(R u86 Z1535 86),(R Z5004 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2509 49),Z6019,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R Z6781 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R (R Z6947 u88 88) u92 92),(R u1 Z38 1)⟩,⟨Z925,Z4522,(R Z7558 u88 88),Z925⟩,⟨Z1891,Z5244,Z1891,Z1891⟩,⟨(R u113 Z2743 113),Z6272,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3745,Z7102,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z4753,Z7694,(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u106 Z2164 106),Z5602,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u90 Z2995 90),Z6546,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z460,Z4002,(R (R Z7206 u82 82) u88 88),Z460⟩,⟨Z1364,Z4900,Z1364,Z1364⟩,⟨Z2339,Z5837,Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6692,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z709,Z4208,Z7369,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5046 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6083,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3316,Z6817,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,Z6998,(R u1 Z89 1)⟩,⟨Z967,Z4630,Z7604,Z967⟩,⟨(R (R u102 Z1972 102) u104 104),Z5291,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2826 63),(R Z6358 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,Z7122,(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),Z4780,Z7754,(R Z1179 u88 88)⟩,⟨(R u106 Z2180 106),Z5651,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3030 63),Z6568,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4046,(R (R Z7234 u82 82) u92 92),(R u15 Z518 15)⟩,⟨Z1412,(R Z4924 u76 76),Z1412,Z1412⟩,⟨(R u102 Z2376 102),Z5870,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3216,Z6725,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z742 79),Z4252,Z7452,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5069,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6136,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,Z6835,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3637,(R Z7043 u82 82),(R u36 Z156 36)⟩,⟨Z984,Z4694,(R Z7646 u92 92),Z984⟩,⟨(R Z2028 u104 104),Z5437,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6400 u88 88),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u40 Z366 40),Z3859,Z7141,(R u40 Z366 40)⟩,⟨(R Z1206 u22 22),Z4834,(R Z7785 u118 118),(R Z1206 u22 22)⟩,⟨Z2223,Z5726,Z2223,Z2223⟩,⟨Z3086,Z6599,Z3086,Z3086⟩⟩,⟨⟨Z588,(R Z4104 u76 76),(R Z7260 u82 82),Z588⟩,⟨Z1494,(R Z4965 u76 76),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5986,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4356,(R (R Z7508 u88 88) u92 92),(R u15 Z759 15)⟩,⟨Z1809,Z5135,Z1809,Z1809⟩,⟨(R u113 Z2634 113),(R Z6182 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,Z6857,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,Z6896,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4470,(R Z7536 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5210,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R Z2696 u100 100),(R Z6230 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3701,Z7081,(R u65 Z221 65)⟩,⟨(R u86 Z1052 86),(R Z4736 u76 76),(R Z7678 u92 92),(R u86 Z1052 86)⟩,⟨Z2109,Z5497,Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R (R Z6487 u92 92) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3974 u76 76),(R (R Z7174 u82 82) u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1333 90),Z4881,(R Z7838 u118 118),(R u90 Z1333 90)⟩,⟨(R u106 Z2271 106),Z5825,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3123 u92 92),Z6672,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z688,Z4176,(R (R Z7308 u88 88) u92 92),Z688⟩,⟨(R u86 Z1540 86),(R Z5010 u76 76),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2515 49),Z6026,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R Z6796 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3555,(R Z6955 u88 88),(R u1 Z42 1)⟩,⟨Z940,Z4536,(R (R Z7562 u88 88) u118 118),Z940⟩,⟨(R Z1896 u38 38),Z5255,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6286 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3756,(R Z7108 u92 92),(R u102 Z282 102)⟩,⟨Z1132,Z4760,Z7708,Z1132⟩,⟨(R u106 Z2168 106),Z5606,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3003 106),Z6550,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4018,(R (R Z7211 u82 82) u88 88),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1388 u92 92),(R Z4904 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2344,Z5856,Z2344,Z2344⟩,⟨Z3175,(R Z6703 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z718,Z4212,(R Z7390 u118 118),Z718⟩,⟨Z1627,(R Z5050 u76 76),Z1627,Z1627⟩,⟨(R u113 Z2538 113),Z6099,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R Z6821 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z7025 u118 118),(R u65 Z115 65)⟩,⟨Z972,Z4638,(R Z7632 u118 118),Z972⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5303,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u127 Z2841 127),(R Z6366 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3814,(R Z7126 u118 118),(R u79 Z331 79)⟩,⟨Z1188,Z4800,Z7760,Z1188⟩,⟨(R u106 Z2184 106),Z5658,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u127 Z3045 127),Z6580,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4054 u76 76),(R Z7238 u82 82),(R u79 Z551 79)⟩,⟨(R Z1418 u26 26),(R Z4931 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u106 Z2381 106),Z5943,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3228 u118 118),Z6730,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),Z4324,(R Z7481 u118 118),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5091,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6150,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3415,Z6839,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3651,(R Z7048 u82 82),(R u36 Z161 36)⟩,⟨Z988,Z4706,(R (R Z7650 u92 92) u118 118),Z988⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5443,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6416,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z373 40),Z3864,Z7146,(R u40 Z373 40)⟩,⟨(R Z1256 u26 26),Z4838,(R Z7789 u118 118),(R Z1256 u26 26)⟩,⟨Z2237,Z5730,Z2237,Z2237⟩,⟨Z3093,Z6611,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z622 15),(R Z4114 u76 76),(R Z7264 u82 82),(R u15 Z622 15)⟩,⟨Z1499,(R Z4986 u76 76),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5996,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6755 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4362,(R Z7512 u88 88),(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),Z5146,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,(R Z6195 u82 82),Z2658,Z2658⟩,⟨Z3464,Z6862,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R Z6876 u118 118),(R u1 Z6 1)⟩,⟨(R u15 Z768 15),Z4422,(R (R Z7520 u88 88) u118 118),(R u15 Z768 15)⟩,⟨(R u36 Z1820 36),Z5179,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2667 36),(R Z6203 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3665,(R Z7056 u92 92),(R (R Z189 u76 76) u100 100)⟩,⟨Z1006,Z4716,(R Z7656 u92 92),Z1006⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5458,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u49 Z2921 49),(R Z6450 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3875,Z7158,(R Z401 u104 104)⟩,⟨(R u90 Z1264 90),Z4851,Z7795,(R u90 Z1264 90)⟩,⟨(R u36 Z2247 36),Z5743,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3099,Z6627,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z647 79),Z4124,(R (R Z7281 u82 82) u118 118),(R u79 Z647 79)⟩,⟨Z1516,(R Z4991 u76 76),Z1516,Z1516⟩,⟨Z2492,Z6010,Z2492,Z2492⟩,⟨(R u127 Z3260 127),(R Z6761 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R (R Z6905 u82 82) u92 92),(R u65 Z29 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4492,(R Z7543 u88 88),(R (R Z885 u22 22) u26 26)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5219,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u49 Z2701 49),(R Z6246 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R Z7087 u88 88),(R u65 Z237 65)⟩,⟨Z1063,(R Z4745 u76 76),(R (R Z7683 u92 92) u118 118),Z1063⟩,⟨(R u106 Z2116 106),Z5506,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2976,Z6531,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z446 65),Z3983,(R (R Z7188 u82 82) u88 88),(R u65 Z446 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4892,(R Z7849 u118 118),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2300,Z5830,Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z6680,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z693,Z4193,(R (R Z7318 u88 88) u118 118),Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5033 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z6040,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R Z6802 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z6972 u92 92),(R u65 Z63 65)⟩,⟨Z951,Z4545,(R Z7567 u92 92),Z951⟩,⟨(R u102 Z1906 102),Z5265,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6316,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3763,(R Z7114 u92 92),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1153,Z4767,Z7735,Z1153⟩,⟨(R u106 Z2173 106),Z5630,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z3008 106),Z6559,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4032,(R Z7226 u82 82),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1399,(R Z4913 u76 76),Z1399,Z1399⟩,⟨Z2352,Z5863,Z2352,Z2352⟩,⟨Z3196,(R Z6711 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z723,Z4236,(R Z7407 u88 88),Z723⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5055 u76 76),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2544 49),Z6120,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R (R Z6827 u92 92) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R Z7034 u118 118),(R u65 Z127 65)⟩,⟨Z977,Z4676,(R Z7638 u92 92),Z977⟩,⟨Z1990,Z5308,Z1990,Z1990⟩,⟨(R u127 Z2852 127),(R Z6382 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3842,Z7133,(R u79 Z343 79)⟩,⟨Z1199,Z4808,(R Z7766 u118 118),Z1199⟩,⟨Z2189,Z5698,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6588,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z568,(R Z4074 u76 76),(R Z7251 u82 82),Z568⟩,⟨Z1468,(R Z4953 u76 76),Z1468,Z1468⟩,⟨(R u102 Z2388 102),(R Z5963 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3239 63),Z6738,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4338,(R Z7500 u88 88),(R u79 Z751 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5115,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2610 49),(R Z6163 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R Z6846 u118 118),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z6882,(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z4440,(R Z7527 u88 88),(R u79 Z792 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5187,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2682,(R Z6215 u82 82),Z2682,Z2682⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3686,Z7064,(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4724,(R Z7662 u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2083,Z5463,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z6460 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3885,Z7163,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),Z4856,(R Z7810 u118 118),(R u90 Z1271 90)⟩,⟨(R u36 Z2251 36),Z5748,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3111,Z6656,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z658 79),Z4144,(R Z7286 u82 82),(R u79 Z658 79)⟩,⟨(R u90 Z1532 90),(R Z4999 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2503,Z6015,Z2503,Z2503⟩,⟨(R u63 Z3265 63),(R Z6767 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R Z6913 u82 82),Z35⟩,⟨(R (R Z889 u22 22) u26 26),Z4508,(R (R Z7555 u88 88) u118 118),(R (R Z889 u22 22) u26 26)⟩,⟨Z1871,Z5239,Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6260,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z258,Z3739,(R Z7092 u88 88),Z258⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4749 u76 76),Z7688,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2125,Z5594,Z2125,Z2125⟩,⟨(R (R Z2990 u26 26) u42 42),Z6538,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z3992,(R (R (R Z7203 u82 82) u88 88) u92 92),(R u65 Z452 65)⟩,⟨Z1355,Z4897,Z1355,Z1355⟩,⟨Z2326,Z5834,Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6687,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z703,Z4202,(R (R Z7341 u92 92) u118 118),Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5043 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6068,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),Z6808,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3582,(R Z6981 u92 92),(R u65 Z70 65)⟩,⟨Z964,Z4550,Z7592,Z964⟩,⟨(R u102 Z1959 102),Z5288,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2821 63),Z6346,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z300,Z3771,Z7118,Z300⟩,⟨Z1168,Z4773,(R Z7739 u118 118),Z1168⟩,⟨(R u106 Z2177 106),Z5647,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3018,(R Z6564 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4040,(R (R Z7230 u82 82) u92 92),Z512⟩,⟨Z1403,(R Z4919 u76 76),Z1403,Z1403⟩,⟨(R (R Z2370 u38 38) u42 42),Z5867,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3201,(R Z6719 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z737 15),Z4244,Z7448,(R u15 Z737 15)⟩,⟨Z1659,Z5062,Z1659,Z1659⟩,⟨(R u49 Z2548 49),Z6131,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z6831,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R (R Z7039 u82 82) u88 88),Z139⟩,⟨Z981,Z4688,(R Z7642 u92 92),Z981⟩,⟨(R Z2024 u104 104),Z5312,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2872,(R (R Z6396 u88 88) u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u40 Z357 40),Z3849,Z7137,(R u40 Z357 40)⟩,⟨(R Z1203 u22 22),Z4812,Z7775,(R Z1203 u22 22)⟩,⟨Z2212,Z5705,Z2212,Z2212⟩,⟨Z3071,(R Z6594 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z585,(R Z4092 u76 76),(R (R Z7255 u82 82) u118 118),Z585⟩,⟨Z1478,(R Z4962 u76 76),Z1478,Z1478⟩,⟨Z2401,(R Z5974 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z6747,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4350,(R (R Z7504 u88 88) u92 92),(R u79 Z755 79)⟩,⟨(R u36 Z1774 36),Z5124,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2624 113),(R Z6172 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,Z6853,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z6889 u92 92),(R u65 Z21 65)⟩,⟨Z811,Z4464,(R Z7533 u88 88),Z811⟩,⟨(R u36 Z1828 36),Z5191,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2691,(R (R Z6226 u82 82) u118 118),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z200 1),Z3696,Z7077,(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),Z4732,(R Z7673 u92 92),(R Z1046 u22 22)⟩,⟨(R Z2105 u42 42),Z5487,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2952 113),(R Z6479 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3922,Z7169,(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),Z4878,(R Z7815 u118 118),(R u90 Z1320 90)⟩,⟨Z2261,Z5752,Z2261,Z2261⟩,⟨(R Z3120 u92 92),(R Z6667 u118 118),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z671,Z4160,(R (R Z7290 u82 82) u118 118),Z671⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5007 u76 76),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2510 49),Z6020,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z6783,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R Z6949 u88 88),(R u1 Z39 1)⟩,⟨Z926,Z4524,(R (R Z7559 u88 88) u118 118),Z926⟩,⟨(R Z1892 u38 38),Z5245,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6276,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3746,Z7103,(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z4755,(R Z7695 u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u106 Z2165 106),Z5603,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2997 106),Z6547,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z470,Z4004,(R (R Z7207 u82 82) u88 88),Z470⟩,⟨Z1366,Z4901,Z1366,Z1366⟩,⟨Z2341,Z5853,Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R Z6695 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z710,Z4209,Z7372,Z710⟩,⟨Z1606,(R Z5047 u76 76),Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6091,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z6818 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,Z7000,(R u1 Z91 1)⟩,⟨Z969,Z4632,Z7611,Z969⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5299,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u127 Z2834 127),(R Z6362 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3810,Z7123,(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),Z4781,(R Z7757 u118 118),(R Z1180 u88 88)⟩,⟨(R u106 Z2181 106),Z5652,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3035 63),Z6570,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4048,(R (R Z7235 u82 82) u92 92),(R u15 Z519 15)⟩,⟨Z1413,(R Z4925 u76 76),Z1413,Z1413⟩,⟨Z2377,Z5871,Z2377,Z2377⟩,⟨(R Z3224 u118 118),Z6726,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4318,Z7460,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5070,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z6140,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,Z6836,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3639,(R Z7044 u82 82),Z158⟩,⟨Z985,Z4696,(R Z7647 u92 92),Z985⟩,⟨Z2029,Z5439,Z2029,Z2029⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6402 u92 92),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u40 Z368 40),Z3860,Z7142,(R u40 Z368 40)⟩,⟨(R Z1208 u22 22),Z4835,Z7786,(R Z1208 u22 22)⟩,⟨Z2224,Z5727,Z2224,Z2224⟩,⟨Z3087,Z6600,Z3087,Z3087⟩⟩,⟨⟨Z590,(R Z4106 u76 76),(R Z7261 u82 82),Z590⟩,⟨Z1495,(R Z4979 u76 76),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5990,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4358,(R (R Z7509 u88 88) u92 92),(R u15 Z760 15)⟩,⟨Z1810,Z5136,Z1810,Z1810⟩,⟨(R u113 Z2635 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,Z6858,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,Z6897,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4472,(R (R Z7537 u88 88) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1832 36),Z5211,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2697 u100 100),(R Z6231 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R (R Z7083 u88 88) u92 92),(R u65 Z225 65)⟩,⟨(R u86 Z1053 86),(R Z4738 u76 76),(R Z7679 u92 92),(R u86 Z1053 86)⟩,⟨(R u106 Z2110 106),Z5501,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2958 113),(R Z6490 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3976 u76 76),(R (R Z7176 u82 82) u92 92),(R u65 Z434 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z4882,(R Z7844 u118 118),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2274,Z5826,Z2274,Z2274⟩,⟨Z3124,Z6674,Z3124,Z3124⟩⟩,⟨⟨Z689,Z4180,(R Z7310 u88 88),Z689⟩,⟨(R u86 Z1541 86),(R Z5011 u76 76),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2518 49),Z6027,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z6797 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,(R Z6956 u88 88),(R u1 Z43 1)⟩,⟨Z941,Z4538,(R Z7563 u88 88),Z941⟩,⟨(R u102 Z1899 102),Z5257,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2775 u22 22),Z6292,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3758,(R Z7109 u92 92),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1133,Z4763,Z7719,Z1133⟩,⟨(R u106 Z2169 106),Z5607,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u90 Z3004 90),Z6551,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4020,(R (R Z7212 u82 82) u88 88),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1389 u92 92),(R Z4906 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨Z3177,(R Z6704 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z719,Z4222,Z7391,Z719⟩,⟨Z1629,(R Z5051 u76 76),Z1629,Z1629⟩,⟨(R u113 Z2540 113),(R Z6102 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z6823 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z7027,(R u65 Z116 65)⟩,⟨Z973,Z4640,(R Z7633 u92 92),Z973⟩,⟨Z1977,Z5304,Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z6368 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3816,Z7128,(R u79 Z334 79)⟩,⟨Z1189,Z4801,(R Z7761 u118 118),Z1189⟩,⟨(R u106 Z2185 106),Z5659,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 Z3049 127),Z6582,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4056 u76 76),(R Z7244 u82 82),(R u79 Z555 79)⟩,⟨(R Z1420 u26 26),(R Z4933 u76 76),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2383 102),Z5958,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3229 u118 118),(R Z6731 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4325,Z7482,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5094,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6151,Z2594,Z2594⟩,⟨Z3417,Z6842,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z162,Z3652,(R Z7049 u82 82),Z162⟩,⟨Z989,Z4708,(R Z7651 u92 92),Z989⟩,⟨(R u40 Z2038 40),Z5450,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6426,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z374,Z3866,Z7147,Z374⟩,⟨(R Z1257 u26 26),Z4845,Z7791,(R Z1257 u26 26)⟩,⟨Z2238,Z5731,Z2238,Z2238⟩,⟨Z3094,Z6612,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z632 15),(R Z4116 u76 76),(R Z7267 u82 82),(R u15 Z632 15)⟩,⟨Z1500,(R Z4987 u76 76),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6000,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6756 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4363,(R Z7513 u88 88),(R u15 Z764 15)⟩,⟨(R Z1814 u100 100),Z5167,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2661 36),(R Z6198 u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3465,(R Z6872 u118 118),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36884 ok36884)
