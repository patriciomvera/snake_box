import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s27094 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1134996725959720976) (lf 90117) (lf 90117)) (node (lf 127554691580040) (lf 1134999473395957800) (lf 127554691580040) (lf 127554691580040)) (node (lf 104576584825608357357895706) (lf 630578718380752904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 7453367404769078444074) (lf 8389615731) (lf 8389615731))) (node (node (lf 11476885643) (lf 138549404860460) (lf 11476885643) (lf 11476885643)) (node (lf 855784546461073558) (lf 117654187327532) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852597349) (lf 7453223273088327909388) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 1098986069003108408) (lf 8658067553) (lf 8658067553))) (node (node (lf 1499287) (lf 981897981551394894) (lf 1499287) (lf 1499287)) (node (lf 5839118407) (lf 1117024657037197408) (lf 5839118407) (lf 5839118407)) (node (lf 16846266603) (lf 882796790993436692) (lf 16846266603) (lf 16846266603)) (lf 3506479)) (node (node (lf 2214830097) (lf 9298023783451228373008) (lf 2214830097) (lf 2214830097)) (node (lf 5839151123) (lf 12819251250) (lf 5839151123) (lf 5839151123)) (node (lf 16846332147) (lf 129753378816036) (lf 16846332147) (lf 16846332147)) (lf 3178861))) (node (node (node (lf 7158066364012550996100) (lf 981874339434151964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 864783493874843688) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332555816989) (lf 747672308692598792) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 15838576696) (lf 2072701) (lf 2072701))) (node (node (lf 10537279629) (lf 1080959579020197934) (lf 10537279629) (lf 10537279629)) (node (lf 11585104751532957909018) (lf 963865984212058158) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547845) (lf 93467883945996) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075))) (node (node (lf 6107144219) (lf 1080983770423492698) (lf 6107144219) (lf 6107144219)) (node (lf 7047159817) (lf 12818939916) (lf 7047159817) (lf 7047159817)) (node (lf 13429788191944845590572) (lf 16375513108) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3350935)) (node (node (lf 1368227) (lf 8043537106642709839900) (lf 1368227) (lf 1368227)) (node (lf 5570600981) (lf 15571083368) (lf 5570600981) (lf 5570600981)) (node (lf 16980549875) (lf 7969939285930133831716) (lf 16980549875) (lf 16980549875)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 864783498371137576) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 9298275998224501112872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778327) (lf 891787497708126216) (lf 778327) (lf 778327)) (node (lf 17249050845) (lf 134153707094086) (lf 17249050845) (lf 17249050845))) (node (node (lf 13892706439) (lf 1116999922186387510) (lf 13892706439) (lf 13892706439)) (node (lf 1581213) (lf 1080966172667281466) (lf 1581213) (lf 1581213)) (node (lf 16577781927) (lf 129751768203276) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 7969939304621831503942) (lf 3490065) (lf 3490065))) (node (node (lf 10478164982626875818004) (lf 702640709660016656) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1810635) (lf 122608834625556) (lf 1810635) (lf 1810635)) (node (lf 7449731119) (lf 1098987168514752532) (lf 7449731119) (lf 7449731119)) (lf 3260747)) (node (node (lf 88859811120682653817520134) (lf 7084333436405832597532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215151126) (lf 1004418178778546244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 108862791794726) (lf 16712130743) (lf 16712130743)) (lf 10939293740))) (node (node (node (lf 9740061023700435124228) (lf 105564055535660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061901273685835922) (lf 927843783054671916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 738667307118788620) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 134155183489116) (lf 2105591) (lf 2105591))) (node (node (lf 1204243) (lf 927848738507571264) (lf 1204243) (lf 1204243)) (node (lf 1441222253865320480) (lf 9298276011418640646208) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 132506789388457) (lf 8560181039900245147660) (lf 132506789388457) (lf 132506789388457)) (lf 3309861)) (node (node (lf 778255) (lf 837748699420786704) (lf 778255) (lf 778255)) (node (lf 61028197556295) (lf 891802892548751396) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657386792662171752) (lf 93469494558756) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3318163)) (node (node (lf 31338833174537) (lf 981870487116922908) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510288983) (lf 990907379560972370) (lf 6510288983) (lf 6510288983)) (node (lf 113643491687329514818043960) (lf 8707809049979369701414) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 878304191582781456)))) (node (node (node (node (lf 1138821) (lf 107212853051420) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 783718700582027304) (lf 58827831894059) (lf 58827831894059)) (node (lf 138003542139083) (lf 8559919828922833928200) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332443) (lf 8707908131370195288106) (lf 8255332443) (lf 8255332443))) (node (node (lf 1155085) (lf 878301994572759086) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 119853210615852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 8707601870102859120652) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 1062958370958917688) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 1080977173353726030) (lf 12282159239) (lf 12282159239)) (node (lf 963883583311200390) (lf 738665112055087112) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 1098969576328445972) (lf 16846250187) (lf 16846250187)) (lf 3277107)) (node (node (lf 6509830161) (lf 9298140877041540218896) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 14966882372) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 972867685371543588) (lf 16577880243) (lf 16577880243)) (lf 3375473))) (node (node (node (lf 4630585349) (lf 1080953531236483100) (lf 4630585349) (lf 4630585349)) (node (lf 1351139264859291684) (lf 9150512894450206359592) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8389402717) (lf 8560054936911655288840) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025499227619436) (lf 115461874925636) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1140973579) (lf 1135002774548742190) (lf 1140973579) (lf 1140973579)) (node (lf 16845856947) (lf 963870382258569270) (lf 16845856947) (lf 16845856947)) (node (lf 1892455) (lf 7305676342096147333132) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 8117513256112264724548) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 131952334995552) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 91265840758804) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 120952453529620) (lf 16980484331) (lf 16980484331)) (lf 3473729)) (node (node (lf 10773096719422698307588) (lf 9297915703657241051164) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6241853461) (lf 16376127604) (lf 6241853461) (lf 6241853461)) (node (lf 16980549861) (lf 8560262117887677497380) (lf 16980549861) (lf 16980549861)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 107213658783784) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 927837185984806956) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 7969876220142187741192) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 134153975529546) (lf 1056891) (lf 1056891))) (node (node (lf 10035172900632860393480) (lf 878307492936286266) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138551351525532) (lf 8855365002464456196160) (lf 138551351525532) (lf 138551351525532)) (node (lf 66528037642343) (lf 7748434228663000907788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 8560280150977884684358) (lf 3293461) (lf 3293461))) (node (node (lf 10805813389) (lf 8855139796094808195088) (lf 10805813389) (lf 10805813389)) (node (lf 13624713357) (lf 115455096930324) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 990907372917112852) (lf 16175194287) (lf 16175194287)) (lf 3440975)) (node (node (lf 127005875314855) (lf 9150404801462079504412) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311441748119) (lf 1062957271447494724) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 127554489745446) (lf 16577781943) (lf 16577781943)) (lf 136352529055779))) (node (node (node (lf 11342520453) (lf 117660831105068) (lf 11342520453) (lf 11342520453)) (node (lf 16376021156) (lf 1080966172666970156) (lf 16376021156) (lf 16376021156)) (node (lf 1876131) (lf 801717702841499660) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 7748515314347014651954) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 981890282822516800) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 981902372954128470) (lf 581699) (lf 581699)) (node (lf 9150666052579048063144) (lf 8707854071681992327180) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309863)) (node (node (lf 1319055) (lf 1116971880478507024) (lf 1319055) (lf 1319055)) (node (lf 16040714443) (lf 990882084351082532) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107241) (lf 7748398213060121411620) (lf 132507192107241) (lf 132507192107241)) (lf 3473761)) (node (node (lf 57728185999397) (lf 1134992876326617116) (lf 57728185999397) (lf 57728185999397)) (node (lf 8120901719) (lf 1099000918718709842) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554777) (lf 97867943788586) (lf 136905775554777) (lf 136905775554777)) (lf 878307490117713936)))) (node (node (node (node (lf 1138823) (lf 878301993364799516) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 819747497601056808) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956933029675210) (lf 891787497707831304) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 118759201898546) (lf 16980599003) (lf 16980599003))) (node (node (lf 24740957888517) (lf 878307492130979886) (lf 24740957888517) (lf 24740957888517)) (node (lf 66524816023593) (lf 138546787385388) (lf 66524816023593) (lf 66524816023593)) (node (lf 6778560549) (lf 747674507715854348) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 1098993765584617528) (lf 17249050873) (lf 17249050873))) (node (node (lf 10738647176) (lf 981902379597906006) (lf 10738647176) (lf 10738647176)) (node (lf 7047012421) (lf 972852292678778888) (lf 7047012421) (lf 7047012421)) (node (lf 1941613) (lf 13153894420) (lf 1941613) (lf 1941613)) (lf 3211577)) (node (node (lf 1581217) (lf 9150666003643397701648) (lf 1581217) (lf 1581217)) (node (lf 8929206034056095482002) (lf 13556768842) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 7748515306650433257508) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 1135014318951071772) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 9298122875837170237480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12839492374438441861148) (lf 111059801817096) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067245789) (lf 129755526299716) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154239499) (lf 864791194952532022) (lf 3154239499) (lf 3154239499)) (node (lf 138001260109995) (lf 8855301948771138011194) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 9002776796880513089548) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 8560262135479863541828) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 138549404860512) (lf 12550627467) (lf 12550627467)) (node (lf 12175328519691862294538) (lf 1826836) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484325) (lf 945863679390810132) (lf 16980484325) (lf 16980484325)) (lf 3162439)) (node (node (lf 10773348923200854310916) (lf 864776894657429532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7852499013) (lf 1044932977064927282) (lf 7852499013) (lf 7852499013)) (node (lf 8121147479) (lf 93469628776486) (lf 8121147479) (lf 8121147479)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 1134999476013858856) (lf 13355835527) (lf 13355835527)) (node (lf 11289920813158002606098) (lf 837769590141796396) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12987084341976450695200) (lf 7969885227341442498568) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 129756465823826) (lf 1007735) (lf 1007735))) (node (node (lf 1224996691971768328) (lf 102265520914490) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 516143) (lf 981890278326222912) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 1062926485121597452) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 8117540285406610391122) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 6715371526736136437776) (lf 270363) (lf 270363)) (node (lf 1613965) (lf 127556167467028) (lf 1613965) (lf 1613965)) (node (lf 16040911023) (lf 1062968266563715092) (lf 16040911023) (lf 16040911023)) (lf 3408215)) (node (node (lf 8486322024707362447522) (lf 8855301932278463594524) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118211661586583) (lf 990900776048754758) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295481) (lf 882796790993584166) (lf 66528440295481) (lf 66528440295481)) (lf 878294295977984016))) (node (node (node (lf 2885787659) (lf 6442999852) (lf 2885787659) (lf 2885787659)) (node (lf 31339772698647) (lf 963875879145439276) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892515) (lf 1062926485121302540) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 8707836078174203740210) (lf 2023647) (lf 2023647))) (node (node (lf 14161436819) (lf 107215269396544) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 1117010363385905238) (lf 1630403) (lf 1630403)) (node (lf 1117024664621449384) (lf 11006148628) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3309867)) (node (node (lf 1269903) (lf 7084369458605781860368) (lf 1269903) (lf 1269903)) (node (lf 16040714383) (lf 12819152934) (lf 16040714383) (lf 16040714383)) (node (lf 17248952557) (lf 97867541135396) (lf 17248952557) (lf 17248952557)) (lf 3162467)) (node (node (lf 92919941079177) (lf 837761893560320040) (lf 92919941079177) (lf 92919941079177)) (node (lf 8120967257) (lf 1044956072647655516) (lf 8120967257) (lf 8120967257)) (node (lf 136905641238745) (lf 111062083518506) (lf 136905641238745) (lf 136905641238745)) (lf 963877532305375248)))) (node (node (node (node (lf 1204363) (lf 878307490923020316) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422562) (lf 837761896110571560) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9224371956382669815962) (lf 7969732104954111623176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 14093533240) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887652997286160605188) (lf 981880387217866798) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1531963) (lf 8855256906177794457646) (lf 1531963) (lf 1531963)) (node (lf 15638241445) (lf 7969741114352389636108) (lf 15638241445) (lf 15638241445)) (node (lf 17249018049) (lf 1062977062656868408) (lf 17249018049) (lf 17249018049))) (node (node (lf 118757994446984) (lf 1117010368419266646) (lf 118757994446984) (lf 118757994446984)) (node (lf 7047012361) (lf 76972189450252) (lf 7047012361) (lf 7047012361)) (node (lf 13429788193594314408036) (lf 14496235540) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391803)) (node (node (lf 319523) (lf 6715371533333206204444) (lf 319523) (lf 319523)) (node (lf 6241804357) (lf 14765514844) (lf 6241804357) (lf 6241804357)) (node (lf 8389599349) (lf 9002893903664964468772) (lf 8389599349) (lf 8389599349)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 107213658357800) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 1116985074618466344) (lf 131403384971431) (lf 131403384971431)) (node (lf 16980353181) (lf 127552476479496) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 118760544075846) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745239183) (lf 981891933365026870) (lf 11745239183) (lf 11745239183)) (node (lf 16980123835) (lf 963872581281824826) (lf 16980123835) (lf 16980123835)) (node (lf 15638257831) (lf 115458116829196) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 9003002007648207601732) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 1135039060579942512) (lf 1286173) (lf 1286173)) (node (lf 14698504331) (lf 14965735444) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 1062957271447273492) (lf 7584211047) (lf 7584211047)) (lf 3457353)) (node (node (lf 1368103) (lf 85768349777948) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 127550328922168) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8707628905994274553894) (lf 7986667575) (lf 7986667575)) (lf 3473791))) (node (node (node (lf 1122313) (lf 100066497314860) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 1080963973643681836) (lf 16308953267) (lf 16308953267)) (node (lf 942181) (lf 8117477194329896861704) (lf 942181) (lf 942181)) (node (lf 974943) (lf 129756868477016) (lf 974943) (lf 974943))) (node (node (lf 9731940489) (lf 1116999922454822970) (lf 9731940489) (lf 9731940489)) (node (lf 1564847) (lf 1116998268757999680) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 8560172032700990390284) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 8707908153360427843666) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 9150341744470226436112) (lf 221207) (lf 221207)) (node (lf 14832672909) (lf 134153237331988) (lf 14832672909) (lf 14832672909)) (node (lf 62129856946281) (lf 6272640672762163413028) (lf 62129856946281) (lf 62129856946281)) (lf 3359067)) (node (node (lf 1384489) (lf 8855364982673246896156) (lf 1384489) (lf 1384489)) (node (lf 9076798002144061571222) (lf 945866978798223434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024313) (lf 8560172046994641551398) (lf 70926621024313) (lf 70926621024313)) (lf 878297594512916496))) (node (node (node (lf 10403029131) (lf 131948912074796) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258007) (lf 1116998268757737516) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990851) (lf 90169349013516) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 945863679390810168) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838659603) (lf 1116999922857476160) (lf 5838659603) (lf 5838659603)) (node (lf 827461) (lf 1080983764853325914) (lf 827461) (lf 827461)) (node (lf 7315742763) (lf 1044925280483049492) (lf 7315742763) (lf 7315742763)) (lf 3506477)) (node (node (lf 1564823) (lf 8043645186436697161744) (lf 1564823) (lf 1564823)) (node (lf 1974417) (lf 1044926379995160614) (lf 1974417) (lf 1974417)) (node (lf 7852679219) (lf 115459727441956) (lf 7852679219) (lf 7852679219)) (lf 3178857)) (node (node (lf 92919873962120) (lf 981877083783659560) (lf 92919873962120) (lf 92919873962120)) (node (lf 51133398212635) (lf 1098999268176199772) (lf 51133398212635) (lf 51133398212635)) (node (lf 1121531563521933528) (lf 129753781469226) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 107212048171024))))) (node (node (node (node (node (lf 155659) (lf 1135014318145765392) (lf 155659) (lf 155659)) (node (lf 127554691563656) (lf 6715398561528040243240) (lf 127554691563656) (lf 127554691563656)) (node (lf 121510733439179) (lf 7231754255613330292744) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 8707746001783609655338) (lf 8389615723) (lf 8389615723))) (node (node (lf 13624369291) (lf 138546787147820) (lf 13624369291) (lf 13624369291)) (node (lf 1107989974220161190) (lf 1080981565829988396) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047258181) (lf 7748371178268217606156) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 909835981346619448) (lf 8658067521) (lf 8658067521))) (node (node (lf 1761431) (lf 113260637192270) (lf 1761431) (lf 1761431)) (node (lf 98531217821735768159698950) (lf 1135043453861691488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 945847186716147732) (lf 15906726059) (lf 15906726059)) (lf 3522863)) (node (node (lf 4362346525) (lf 927820694518611984) (lf 4362346525) (lf 4362346525)) (node (lf 7718264915) (lf 1564728) (lf 7718264915) (lf 7718264915)) (node (lf 16443662547) (lf 134151425392676) (lf 16443662547) (lf 16443662547)) (lf 3244397))) (node (node (node (lf 872488965) (lf 981891931620196380) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 8855301938875533361192) (lf 59926403964965) (lf 59926403964965)) (node (lf 8389369947) (lf 8560036922513145774088) (lf 8389369947) (lf 8389369947)) (node (lf 68727732019293) (lf 16375513144) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537246853) (lf 1080971124630487086) (lf 10537246853) (lf 10537246853)) (node (lf 11585104751532957843482) (lf 1080959575597514798) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547813) (lf 6567806579146423091212) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 9002902928456405270596) (lf 3219847) (lf 3219847))) (node (node (lf 6107389979) (lf 1117012567442522202) (lf 6107389979) (lf 6107389979)) (node (lf 1477229060987322376) (lf 9396019212) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 13429788193594314358828) (lf 107756703383572) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375425)) (node (node (lf 1400995) (lf 756690505747988508) (lf 1400995) (lf 1400995)) (node (lf 7852417045) (lf 15839256684) (lf 7852417045) (lf 7852417045)) (node (lf 139104933028069) (lf 8117513238520078680100) (lf 139104933028069) (lf 139104933028069)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 878307491728326696) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 819750793317302316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778319) (lf 972852292208754696) (lf 778319) (lf 778319)) (node (lf 16980549869) (lf 120959835799626) (lf 16980549869) (lf 16980549869))) (node (node (lf 13892968591) (lf 1135007172595253302) (lf 13892968591) (lf 13892968591)) (node (lf 2072769) (lf 1116994970223116346) (lf 2072769) (lf 2072769)) (node (lf 15503777959) (lf 134149814779916) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 8117540278809540624454) (lf 3522833) (lf 3522833))) (node (node (lf 10478164982626875817996) (lf 7084252365015470014480) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1941707) (lf 111057050353684) (lf 1941707) (lf 1941707)) (node (lf 16175194347) (lf 1062960569982205972) (lf 16175194347) (lf 16175194347)) (lf 3293515)) (node (node (lf 100617059377319) (lf 8855220867485170778140) (lf 100617059377319) (lf 100617059377319)) (node (lf 103367511432038939215052822) (lf 972885278027612228) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 111061815083046) (lf 16577880279) (lf 16577880279)) (lf 107214866432035))) (node (node (node (lf 9731907719) (lf 107215269134380) (lf 9731907719) (lf 9731907719)) (node (lf 1466533) (lf 963872580610506796) (lf 1466533) (lf 1466533)) (node (lf 1925349) (lf 747674506507747340) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 129757942218856) (lf 2105583) (lf 2105583))) (node (node (lf 3422724115) (lf 963875884313002048) (lf 3422724115) (lf 3422724115)) (node (lf 140750441922720) (lf 963883576398102606) (lf 140750441922720) (lf 140750441922720)) (node (lf 136904835899561) (lf 8707754992490189996044) (lf 136904835899561) (lf 136904835899561)) (lf 3326245)) (node (node (lf 86441664369572614215221262) (lf 864770297587662864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 909817291058266148) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 765702100364902436) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3375457)) (node (node (lf 57728185999399) (lf 9298140883638609985564) (lf 57728185999399) (lf 57728185999399)) (node (lf 729175) (lf 1044950569250971730) (lf 729175) (lf 729175)) (node (lf 113643749955258445145505848) (lf 9002956955159259398182) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 864770297587589136)))) (node (node (node (node (lf 1204357) (lf 783715955829489692) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 6863008542915004121128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003407855819) (lf 738665108095533064) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 107764085456946) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944059559947) (lf 837765199141748782) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737953558569) (lf 1135026961187029036) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693605) (lf 9002749775282748817420) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 1044946171204288568) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429905047) (lf 1117005970372755534) (lf 14429905047) (lf 14429905047)) (node (lf 1035941177349128326) (lf 12818907144) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 11408850964) (lf 16846250155) (lf 16846250155)) (lf 3309875)) (node (node (lf 6510092321) (lf 1080943082923098128) (lf 6510092321) (lf 6510092321)) (node (lf 981902380672499858) (lf 13289119814) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 1044925280483213348) (lf 16846315731) (lf 16846315731)) (lf 3408241))) (node (node (node (lf 1409392645) (lf 1080971123422527516) (lf 1409392645) (lf 1409392645)) (node (lf 1351139264859291660) (lf 9298086847040151207976) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 6510321693) (lf 9127264264) (lf 6510321693) (lf 6510321693)) (node (lf 14020102025499227619420) (lf 118760409858116) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1140973575) (lf 1135014320159031342) (lf 1140973575) (lf 1140973575)) (node (lf 12550758555) (lf 981884780768084022) (lf 12550758555) (lf 12550758555)) (node (lf 7047274567) (lf 8117333081340843999244) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 8707809066472044118084) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 131954482479200) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519692063694914) (lf 122606686879764) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091621) (lf 134148203675668) (lf 139104396091621) (lf 139104396091621)) (lf 3506497)) (node (node (lf 10773348923201055662114) (lf 783712100156801052) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7852466245) (lf 16375513183) (lf 7852466245) (lf 7852466245)) (node (lf 1135043461982863588) (lf 8707854084876131860516) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3441021))) (node (node (node (lf 11208302727) (lf 1080956277062172707) (lf 11208302727) (lf 11208302727)) (node (lf 32439284424723) (lf 95663954444332) (lf 32439284424723) (lf 32439284424723)) (node (lf 12987084341976450695256) (lf 8117450172732132589576) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056887) (lf 118761349382226) (lf 1056887) (lf 1056887))) (node (node (lf 1224988445433233416) (lf 927848738104918074) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 532543) (lf 9298086860234290741312) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 7969795157547918180364) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 9003002008747719229510) (lf 3391773) (lf 3391773))) (node (node (lf 14832378013) (lf 9150287701274697891856) (lf 14832378013) (lf 14832378013)) (node (lf 14832722061) (lf 122609640030228) (lf 14832722061) (lf 14832722061)) (node (lf 16040943823) (lf 1062964968028782612) (lf 16040943823) (lf 16040943823)) (lf 3457359)) (node (node (lf 100617059360903) (lf 7600923335263932383260) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804250415303) (lf 1099000917779185732) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 129753513033766) (lf 16577650871) (lf 16577650871)) (lf 734172510832263184))) (node (node (node (lf 11342585993) (lf 119857706909740) (lf 11342585993) (lf 11342585993)) (node (lf 1499191) (lf 1116994970222805036) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 882782497342128140) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 8707746006181656166450) (lf 2056431) (lf 2056431))) (node (node (lf 14161207443) (lf 981890277923381312) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 8855419057754612645974) (lf 614467) (lf 614467)) (node (lf 1080992019110461608) (lf 8707908114877520871436) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326247)) (node (node (lf 1564833) (lf 1134986279256424464) (lf 1564833) (lf 1564833)) (node (lf 13893197967) (lf 1044925280483532836) (lf 13893197967) (lf 13893197967)) (node (lf 16175194349) (lf 8117333094534983532580) (lf 16175194349) (lf 16175194349)) (lf 3490145)) (node (node (lf 57727112224777) (lf 9150666010240467468316) (lf 57727112224777) (lf 57727112224777)) (node (lf 794713) (lf 990910678095855704) (lf 794713) (lf 794713)) (node (lf 136905775456473) (lf 11408965674) (lf 136905775456473) (lf 136905775456473)) (lf 927831143100301328)))) (node (node (node (node (lf 1204359) (lf 837759151358033948) (lf 1204359) (lf 1204359)) (node (lf 129204361715851) (lf 8855256902879259574312) (lf 129204361715851) (lf 129204361715851)) (node (lf 8191345281055680184474) (lf 1044909887320129544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 127555295051826) (lf 16980598971) (lf 16980598971))) (node (node (lf 9887652990688889487364) (lf 927837191689322542) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1405158271937331240) (lf 1117024657037197356) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 15906709733) (lf 7231871351402665394188) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 1044953867785797688) (lf 17249050865) (lf 17249050865))) (node (node (lf 118757994446984) (lf 117658683703382) (lf 118757994446984) (lf 118757994446984)) (node (lf 4765294601) (lf 990866691188293640) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930667) (lf 13288128532) (lf 68727060930667) (lf 68727060930667)) (lf 3277113)) (node (node (lf 12953329809) (lf 9298275985030361579536) (lf 12953329809) (lf 12953329809)) (node (lf 5973368901) (lf 14094426194) (lf 5973368901) (lf 5973368901)) (node (lf 2007157) (lf 7969876235535350530084) (lf 2007157) (lf 2007157)) (lf 3506545))) (node (node (node (lf 4630683653) (lf 92361929850915) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 981877084186689576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980353243) (lf 115457848393736) (lf 16980353243) (lf 16980353243)) (node (lf 16980599029) (lf 134153572876356) (lf 16980599029) (lf 16980599029))) (node (node (lf 3154239495) (lf 878307492667850806) (lf 3154239495) (lf 3154239495)) (node (lf 9224227823600260169882) (lf 8043708259921224646714) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 9395699724) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 8707836088069808390212) (lf 3178765) (lf 3178765))) (node (node (lf 14698111115) (lf 138551552344160) (lf 14698111115) (lf 14698111115)) (node (lf 14698537163) (lf 122607492284436) (lf 14698537163) (lf 14698537163)) (node (lf 1135039063399416036) (lf 972885277557686292) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211591)) (node (node (lf 11342749829) (lf 927827290380140572) (lf 11342749829) (lf 11342749829)) (node (lf 6241689621) (lf 107758515421240) (lf 6241689621) (lf 6241689621)) (node (lf 8121147447) (lf 6567806593440074252326) (lf 8121147447) (lf 8121147447)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1135014319756378152) (lf 11208417415) (lf 11208417415)) (node (lf 11289920815357025861650) (lf 864791188308672556) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12987084341976450662432) (lf 8117459179931387346952) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 134154512400466) (lf 1007727) (lf 1007727))) (node (node (lf 79724190736521) (lf 107214866743354) (lf 79724190736521) (lf 79724190736521)) (node (lf 1581247) (lf 8855419045659984740416) (lf 1581247) (lf 1581247)) (node (lf 7584161833) (lf 7305793435686459179020) (lf 7584161833) (lf 7584161833)) (node (lf 3359007) (lf 8707836095766389784658) (lf 3359007) (lf 3359007))) (node (node (lf 270359) (lf 7084306408210998558736) (lf 270359) (lf 270359)) (node (lf 1941725) (lf 127550328922132) (lf 1941725) (lf 1941725)) (node (lf 16040714415) (lf 1098997064119549972) (lf 16040714415) (lf 16040714415)) (lf 3424599)) (node (node (lf 8486285992611741450374) (lf 9150449837458353291292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135804116066455) (lf 1044943972181205062) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 1062940778772758566) (lf 66528306077785) (lf 66528306077785)) (lf 89619861700624))) (node (node (node (lf 5033271307) (lf 13087014956) (lf 5033271307) (lf 5033271307)) (node (lf 65424767508519) (lf 981890277923356716) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990891) (lf 1098955282677137420) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 9003001997752602951730) (lf 2023615) (lf 2023615))) (node (node (lf 945853788618670227) (lf 1080969474624847936) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1663171) (lf 9150666042126304673878) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 882795691481792532) (lf 1925227) (lf 1925227)) (lf 3326251)) (node (node (lf 1564827) (lf 819734303461523472) (lf 1564827) (lf 1564827)) (node (lf 8781650092016033906830) (lf 882796792805621798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 11006312484) (lf 17248952553) (lf 17248952553)) (lf 3195235)) (node (node (lf 128104447402149) (lf 864783491727196200) (lf 128104447402149) (lf 128104447402149)) (node (lf 16711885015) (lf 1044956066809110620) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185305) (lf 118758665027626) (lf 141303956185305) (lf 141303956185305)) (lf 981874338628845584)))) (node (node (node (node (lf 1335435) (lf 927831143905607708) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 8855274917277769089064) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1810525) (lf 8117306057544056471560) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 14496235576) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731940491) (lf 981891932828155950) (lf 9731940491) (lf 9731940491)) (node (lf 32439015923739) (lf 864786792409727022) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443613413) (lf 8560036924712169029644) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 7453376426261984362564) (lf 17248952513) (lf 17248952513))) (node (node (lf 14496825480) (lf 1135024766928781398) (lf 14496825480) (lf 14496825480)) (node (lf 7047159877) (lf 122604941901836) (lf 7047159877) (lf 7047159877)) (node (lf 110016824881924623630630956) (lf 14764703764) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473723)) (node (node (lf 352291) (lf 6862945485923151052828) (lf 352291) (lf 352291)) (node (lf 7852499027) (lf 14764728412) (lf 7852499027) (lf 7852499027)) (node (lf 13724936103172250681444) (lf 7969885242734605287460) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 819747502097350696) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971407) (lf 1134999473396383784) (lf 131403384971407) (lf 131403384971407)) (node (lf 138553297944732) (lf 129751499767816) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719069) (lf 120959567364166) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745222795) (lf 100066497658934) (lf 11745222795) (lf 11745222795)) (node (lf 1532061) (lf 8855401027962940342330) (lf 1532061) (lf 1532061)) (node (lf 16040911047) (lf 118756651761676) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 8707908145663846449220) (lf 3375377) (lf 3375377))) (node (node (lf 18143888187405) (lf 1135043456478969976) (lf 18143888187405) (lf 18143888187405)) (node (lf 15772246155) (lf 107758515421204) (lf 15772246155) (lf 15772246155)) (node (lf 7584211023) (lf 1098986069003108372) (lf 7584211023) (lf 7584211023)) (lf 3162443)) (node (node (lf 30239724216359) (lf 1080949679992438812) (lf 30239724216359) (lf 30239724216359)) (node (lf 48934106587207) (lf 891820484734795844) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 97867675353126) (lf 16712130803) (lf 16712130803)) (lf 3506559))) (node (node (node (lf 22541129293831) (lf 107214597963820) (lf 22541129293831) (lf 22541129293831)) (node (lf 12550824083) (lf 1116992771199516716) (lf 12550824083) (lf 12550824083)) (node (lf 942183) (lf 8560262102494514708488) (lf 942183) (lf 942183)) (node (lf 909407) (lf 134154915053656) (lf 909407) (lf 909407))) (node (node (lf 10805715085) (lf 1135009371618508858) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 1135012667535917120) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 8707745985290935238668) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195173) (lf 8560280160873489334360) (lf 3195173) (lf 3195173))) (node (node (lf 221199) (lf 9297915697060171284496) (lf 221199) (lf 221199)) (node (lf 15906414733) (lf 134155384815636) (lf 15906414733) (lf 15906414733)) (node (lf 70926084186217) (lf 91270471270436) (lf 70926084186217) (lf 70926084186217)) (lf 3391835)) (node (node (lf 31338833174565) (lf 963856088607408156) (lf 31338833174565) (lf 31338833174565)) (node (lf 9076798002144061472918) (lf 972888576562495562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 8707745999584586399782) (lf 66527500640313) (lf 66527500640313)) (lf 819744752043212816))) (node (node (node (lf 11476770955) (lf 136350381572140) (lf 11476770955) (lf 11476770955)) (node (lf 65424633159703) (lf 113256140750892) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990819) (lf 738667308461096972) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 972885277557686328) (lf 2105473) (lf 2105473))) (node (node (lf 5838921751) (lf 1135012670153392192) (lf 5838921751) (lf 5838921751)) (node (lf 565253) (lf 1117012562409160794) (lf 565253) (lf 565253)) (node (lf 8255266891) (lf 1062939679260966932) (lf 8255266891) (lf 8255266891)) (lf 3359023)) (node (node (lf 1826967) (lf 864770299735310352) (lf 1826967) (lf 1826967)) (node (lf 16107815056) (lf 12819185706) (lf 16107815056) (lf 16107815056)) (node (lf 7986896947) (lf 118758262374436) (lf 7986896947) (lf 7986896947)) (lf 3211625)) (node (node (lf 127554691580068) (lf 92365419544616) (lf 127554691580068) (lf 127554691580068)) (node (lf 67626072694859) (lf 1062977062656868447) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315186392) (lf 134151828045866) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1080953530431176720))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 756694358065217564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7084333443002902364200) (lf 1400875) (lf 1400875)) (node (lf 138003542139091) (lf 7305541231908302716936) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 8707755008982864412714) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624500363) (lf 138551552344108) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161174) (lf 1117010363385823276) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7047258149) (lf 8117306059743079727116) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 990900775847247928) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 113262784675918) (lf 12282159251) (lf 12282159251)) (node (lf 127008023109831) (lf 9298276037806919712880) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 1044926379994693652) (lf 16040943819) (lf 16040943819)) (lf 3162419)) (node (node (lf 6509830173) (lf 963849491537641488) (lf 6509830173) (lf 6509830173)) (node (lf 120410953375891) (lf 13154902084) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 882795691481956388) (lf 16443662515) (lf 16443662515)) (lf 3342701))) (node (node (node (lf 1409359877) (lf 89620667432988) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 9150449844055423057960) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241869853) (lf 8707610875103090622472) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 108864805060676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 702640716170477700) (lf 1116988376039227438) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550824107) (lf 9150666020136072118318) (lf 12550824107) (lf 12550824107)) (node (lf 15369543845) (lf 765688906225369100) (lf 15369543845) (lf 15369543845)) (node (lf 3227907) (lf 9002920942854914785348) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 1135026963804553306) (lf 10537361555) (lf 10537361555)) (node (lf 1477237858288320520) (lf 990868890211549196) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 139104396091627) (lf 115454224302100) (lf 139104396091627) (lf 139104396091627)) (lf 3408193)) (node (node (lf 1466531) (lf 8855193845887406506012) (lf 1466531) (lf 1466531)) (node (lf 6241853509) (lf 15838576735) (lf 6241853509) (lf 6241853509)) (node (lf 16980582645) (lf 8707809048879858073636) (lf 16980582645) (lf 16980582645)) (lf 3375485))) (node (node (node (lf 4765048839) (lf 981877088682983464) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 837765192095219756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827035) (lf 1044909887320424456) (lf 1827035) (lf 1827035)) (node (lf 16980549853) (lf 127556905664586) (lf 16980549853) (lf 16980549853))) (node (node (lf 7600842263877932630150) (lf 1135014320695902262) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16980123805) (lf 9150666026733141884986) (lf 16980123805) (lf 16980123805)) (node (lf 9076870068535266164902) (lf 7231925394598193938444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 8560262136579375169606) (lf 3178773) (lf 3178773))) (node (node (lf 10537361549) (lf 8043483056850111528976) (lf 10537361549) (lf 10537361549)) (node (lf 1663117) (lf 122609103093780) (lf 1663117) (lf 1663117)) (node (lf 16175194343) (lf 1098989367538040852) (lf 16175194343) (lf 16175194343)) (lf 3342667)) (node (node (lf 127005338443943) (lf 9150368772665060474908) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311441748167) (lf 990899676537126980) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 115459861659686) (lf 16577880247) (lf 16577880247)) (lf 107215269134371))) (node (node (node (lf 11342520455) (lf 113260637044780) (lf 11342520455) (lf 11342520455)) (node (lf 2007219) (lf 981886979388424236) (lf 2007219) (lf 2007219)) (node (lf 1990885) (lf 765688905285664780) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 134155988795496) (lf 2105567) (lf 2105567))) (node (node (lf 5570207763) (lf 963877535526600768) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 981897974907617358) (lf 1597507) (lf 1597507)) (node (lf 136905372803241) (lf 9002956940865608237068) (lf 136905372803241) (lf 136905372803241)) (lf 3162407)) (node (node (lf 1319067) (lf 79171280011280) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339913230) (lf 945846088077295652) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 7231889378995314442276) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3408225)) (node (node (lf 57727112241161) (lf 1080949679992864796) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510288983) (lf 1062964968028889170) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955257345633878072) (lf 8707836071577133973542) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 864780748316999696)))) (node (node (node (node (lf 1335429) (lf 878297595318222876) (lf 1335429) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 7084369471799921393704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410684874907) (lf 9126969352) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 108863597101106) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944059559941) (lf 878304193596047406) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524816023607) (lf 131948912312364) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 6272640659568023879692) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 972892974139195448) (lf 8657969217) (lf 8657969217))) (node (node (lf 14563860617) (lf 1135020366734786638) (lf 14563860617) (lf 14563860617)) (node (lf 1035945575395639430) (lf 882780300131205128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 1062942977795899412) (lf 15772246187) (lf 15772246187)) (lf 3326259)) (node (node (lf 1319069) (lf 1116971880478933008) (lf 1319069) (lf 1319069)) (node (lf 1089988771729391762) (lf 13288333382) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 1062939679261130788) (lf 16846315699) (lf 16846315699)) (lf 3441009))) (node (node (node (lf 2483134469) (lf 1116999920441557020) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 963862685677174824) (lf 1433647) (lf 1433647)) (node (lf 68725987057693) (lf 107761266884616) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227553884) (lf 120959433146436) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3154255887) (lf 837769597188259894) (lf 3154255887) (lf 3154255887)) (node (lf 16845856939) (lf 1116992771199860790) (lf 16845856939) (lf 16845856939)) (node (lf 7047274535) (lf 8560054939110678544396) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 9002956971651933814852) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 136350381572192) (lf 12550627475) (lf 12550627475)) (node (lf 12175256455500754599946) (lf 1564692) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 891820483057057812) (lf 16175177957) (lf 16175177957)) (lf 3522881)) (node (node (lf 88255274378863047984037892) (lf 819740897712635932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973254165) (lf 16376389748) (lf 5973254165) (lf 5973254165)) (node (lf 2023543) (lf 8707908128071660404772) (lf 2023543) (lf 2023543)) (lf 3473789))) (node (node (node (lf 13355786375) (lf 1080956277062393896) (lf 13355786375) (lf 13355786375)) (node (lf 63225878470707) (lf 1116988373152940076) (lf 63225878470707) (lf 63225878470707)) (node (lf 12986944728738600517664) (lf 8560172030501967134728) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056879) (lf 120960372670546) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971784716) (lf 963877535123947578) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516155) (lf 963875879816708160) (lf 516155) (lf 516155)) (node (lf 62129454227497) (lf 891789696731381772) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473693) (lf 8707908146763358076998) (lf 3473693) (lf 3473693))) (node (node (lf 14832345229) (lf 9297861653864642740240) (lf 14832345229) (lf 14832345229)) (node (lf 1810629) (lf 118760074313748) (lf 1810629) (lf 1810629)) (node (lf 16040943791) (lf 1098993765584617492) (lf 16040943791) (lf 16040943791)) (lf 3490127)) (node (node (lf 127005875364007) (lf 8043645193033766928412) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311441649815) (lf 909835982755938374) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 134151559610406) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878287698908119056))) (node (node (node (lf 756683911430455428) (lf 119859854393388) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339772796967) (lf 1135009369000722476) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 945832893064839180) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 8707755013380910923826) (lf 2056383) (lf 2056383))) (node (node (lf 12013756563) (lf 981891934036115520) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 9150566962934502342742) (lf 680003) (lf 680003)) (node (lf 1117020816129425576) (lf 747687700647411732) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424553)) (node (node (lf 1826977) (lf 7084333429808762830864) (lf 1826977) (lf 1826977)) (node (lf 16040714439) (lf 1062939679261450276) (lf 16040714439) (lf 16040714439)) (node (lf 16175194345) (lf 8560054952304818077732) (lf 16175194345) (lf 16175194345)) (lf 3514795)) (node (node (lf 57728185999369) (lf 783718697226567720) (lf 57728185999369) (lf 57728185999369)) (node (lf 8120967257) (lf 1044953867785855064) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283625) (lf 107763548586026) (lf 141303956283625) (lf 141303956283625)) (lf 927848735286345744)))) (node (node (node (node (lf 1335431) (lf 878304192388087836) (lf 1335431) (lf 1335431)) (node (lf 129205167022219) (lf 9297978760649094119464) (lf 129205167022219) (lf 129205167022219)) (node (lf 9224371956933029675162) (lf 90169080578056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 13153894456) (lf 16846315739) (lf 16846315739))) (node (node (lf 9887652997286160605194) (lf 927848737299611694) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1405189058262908968) (lf 1135039055815114796) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 16443580645) (lf 7305658327697637818380) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 1044956066809086008) (lf 17249050817) (lf 17249050817))) (node (node (lf 14496825494) (lf 117660831187030) (lf 14496825494) (lf 14496825494)) (node (lf 7047159879) (lf 1044909887320743944) (lf 7047159879) (lf 7047159879)) (node (lf 68727060930661) (lf 13556596756) (lf 68727060930661) (lf 68727060930661)) (lf 3326265)) (node (node (lf 1335331) (lf 756690502258327580) (lf 1335331) (lf 1335331)) (node (lf 7852466259) (lf 14497079384) (lf 7852466259) (lf 7852466259)) (node (lf 8121131123) (lf 8560172045895129923620) (lf 8121131123) (lf 8121131123)) (lf 3539313))) (node (node (node (lf 4630814725) (lf 92369915838504) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 9298140890235679752232) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832853149) (lf 118756383326216) (lf 14832853149) (lf 14832853149)) (node (lf 16980599021) (lf 111063962566726) (lf 16980599021) (lf 16980599021))) (node (node (lf 5301985295) (lf 927848737836482614) (lf 5301985295) (lf 5301985295)) (node (lf 1581243) (lf 8855364999165921312826) (lf 1581243) (lf 1581243)) (node (lf 16577798375) (lf 107761535320076) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 9002983993249698086980) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 1117024662070427760) (lf 14698373275) (lf 14698373275)) (node (lf 15772278987) (lf 12818251796) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 990899676335603732) (lf 1957999) (lf 1957999)) (lf 3227975)) (node (node (lf 15369314469) (lf 963856087935975452) (lf 15369314469) (lf 15369314469)) (node (lf 7852498965) (lf 120959097602104) (lf 7852498965) (lf 7852498965)) (node (lf 7986896951) (lf 765703199876530214) (lf 7986896951) (lf 7986896951)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 95668450738220) (lf 13355901063) (lf 13355901063)) (node (lf 12550856883) (lf 927841584031383596) (lf 12550856883) (lf 12550856883)) (node (lf 843877) (lf 8560181037701221892104) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 120960775323736) (lf 1007711) (lf 1007711))) (node (node (lf 9731956873) (lf 1080966176089964602) (lf 9731956873) (lf 9731956873)) (node (lf 1564859) (lf 9298140903429819285568) (lf 1564859) (lf 1564859)) (node (lf 8121032745) (lf 7748515293456293724172) (lf 8121032745) (lf 8121032745)) (node (lf 3490079) (lf 9002984000946279481426) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 756683908678221840) (lf 270351) (lf 270351)) (node (lf 1810573) (lf 129755190755348) (lf 1810573) (lf 1810573)) (node (lf 8855513644349823500462) (lf 1098999263142838292) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473751)) (node (node (lf 8486322021408760414342) (lf 9298023790048298139676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798002144061571270) (lf 1062958370959122502) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 7305793449980110340134) (lf 66528306077753) (lf 66528306077753)) (lf 107212047745040))) (node (node (node (lf 5033517067) (lf 131948911886371) (lf 5033517067) (lf 5033517067)) (node (lf 30239992635415) (lf 105559559241772) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925315) (lf 6125057699778824273932) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 8707908135768241799218) (lf 1958111) (lf 1958111))) (node (node (lf 1243008891726479364) (lf 1080971125838446656) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1728707) (lf 9298239994716249522262) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 945846087204503572) (lf 8255283307) (lf 8255283307)) (lf 3375405)) (node (node (lf 1826971) (lf 9150404794865009737744) (lf 1826971) (lf 1826971)) (node (lf 1974479) (lf 972868785353195558) (lf 1974479) (lf 1974479)) (node (lf 1153054011731837160) (lf 107763145932836) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3309923)) (node (node (lf 128104447402121) (lf 927833887449907240) (lf 128104447402121) (lf 128104447402121)) (node (lf 16644776150) (lf 1062970471157170268) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315284712) (lf 120957688315946) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 981891930814890000)))) (node (node (node (node (lf 1597579) (lf 927848736091652124) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 9150422822457658785832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510321755) (lf 6272640657369000624136) (lf 6510321755) (lf 6510321755)) (node (lf 16846119099) (lf 14764703800) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537246859) (lf 95668451147822) (lf 10537246859) (lf 10537246859)) (node (lf 67623924949035) (lf 8855301942174068244526) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676933) (lf 8707610877302113878028) (lf 15906676933) (lf 15906676933)) (node (lf 1157563659344281792) (lf 7969885260326791331908) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1269787) (lf 119857706958938) (lf 1269787) (lf 1269787)) (node (lf 5973254153) (lf 860280996711710732) (lf 5973254153) (lf 5973254153)) (node (lf 13429734148749317144620) (lf 15570108436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506491)) (node (node (lf 417827) (lf 7084306414808068325404) (lf 417827) (lf 417827)) (node (lf 6241804309) (lf 14967079004) (lf 6241804309) (lf 6241804309)) (node (lf 139104933028083) (lf 8560181053094384680996) (lf 139104933028083) (lf 139104933028083)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 837761900606865448) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 9150666016837537234984) (lf 131403384938639) (lf 131403384938639)) (node (lf 794719) (lf 134149546344456) (lf 794719) (lf 794719)) (node (lf 17249050869) (lf 127556637229126) (lf 17249050869) (lf 17249050869))) (node (node (lf 13892706443) (lf 107214598307894) (lf 13892706443) (lf 13892706443)) (node (lf 2072763) (lf 8855419042361449857082) (lf 2072763) (lf 2072763)) (node (lf 16040911015) (lf 120955675049996) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 9003056050843736145988) (lf 3408145) (lf 3408145))) (node (node (lf 51129237020685) (lf 1135043458626453624) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 122608700391444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 972886377069330452) (lf 7584210991) (lf 7584210991)) (lf 3195211)) (node (node (lf 88859811120685952419553314) (lf 1116978477548273692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 65426781003847) (lf 909834883244310596) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 11140530214) (lf 16712130791) (lf 16712130791)) (lf 3539327))) (node (node (node (lf 1140924423) (lf 102265520603180) (lf 1140924423) (lf 1140924423)) (node (lf 16308986035) (lf 1135007169977434156) (lf 16308986035) (lf 16308986035)) (node (lf 942187) (lf 8560280116893024223240) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 127558113624156) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805715081) (lf 1135014320964337722) (lf 10805715081) (lf 10805715081)) (node (lf 1441187619047669792) (lf 9150666030031676768320) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 136904835915945) (lf 9002893890470824935436) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 9003002018643323879512) (lf 3227941) (lf 3227941))) (node (node (lf 778267) (lf 783705503087034384) (lf 778267) (lf 778267)) (node (lf 1062970471896088716) (lf 12819136548) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323242088) (lf 7231871364596804927524) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490139)) (node (node (lf 22542605918217) (lf 8855401011470265925660) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798001593970114710) (lf 990902975072010314) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 9002893904764476096550) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 878301992559493136))) (node (node (node (lf 11476787339) (lf 136352529055788) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 1117005965339246636) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929278100447367282850) (lf 7231862344203410636812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 990899676335603768) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237139) (lf 1135014321366990912) (lf 1237139) (lf 1237139)) (node (lf 125357547602052) (lf 1135026961187078234) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 1098968476816801812) (lf 7181262891) (lf 7181262891)) (lf 3408175)) (node (node (lf 8191210140627507527822) (lf 8855301925681393827856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 801734198536060970) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 120957285662756) (lf 7718199347) (lf 7718199347)) (lf 3260777)) (node (node (lf 1044928033423917192) (lf 1080956277062205480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 104576584825608357357961290) (lf 6124949611188743929864) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410180968664) (lf 801734195918815274) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 1080971122617221136))))) (node (node (node (node (node (lf 1106053) (lf 89620667007004) (lf 1106053) (lf 1106053)) (node (lf 32438747504683) (lf 7895990182247599030312) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510733439131) (lf 8117197971152999383048) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 8707854088174666743850) (lf 8389615675) (lf 8389615675))) (node (node (lf 7453250302387237781643) (lf 819750800632234030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220062870) (lf 1135024762163740716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852630117) (lf 8560027917512914272268) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 1044943972181000248) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 1080977171206242382) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575865442498) (lf 74773166194696) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 1062940778772611092) (lf 16040943787) (lf 16040943787)) (lf 3195187)) (node (node (lf 4362346513) (lf 981863890047156240) (lf 4362346513) (lf 4362346513)) (node (lf 133605092909203) (lf 13154115652) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 891802890870915108) (lf 16577880275) (lf 16577880275)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 107212853477404) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 9298023796645367906344) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718605853) (lf 93467615510536) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 111063828348996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1171471) (lf 1116999921649516590) (lf 1171471) (lf 1171471)) (node (lf 12550824091) (lf 864791190456238134) (lf 12550824091) (lf 12550824091)) (node (lf 9003074085041038983332) (lf 7231889365801174908940) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260675) (lf 7969939303522319876164) (lf 3260675) (lf 3260675))) (node (node (lf 10537361547) (lf 1135026965952036954) (lf 10537361547) (lf 10537361547)) (node (lf 1477237858288304136) (lf 90166329114644) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 16175177963) (lf 118753161838612) (lf 16175177963) (lf 16175177963)) (lf 3440961)) (node (node (lf 1351717) (lf 9150341751067296202780) (lf 1351717) (lf 1351717)) (node (lf 7852499033) (lf 16375513151) (lf 7852499033) (lf 7852499033)) (node (lf 16712114405) (lf 9002956954059747770404) (lf 16712114405) (lf 16712114405)) (lf 3391869))) (node (node (node (lf 9597689991) (lf 92369916264488) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 864786790262095916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827031) (lf 7305793433487435923464) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 129755928952906) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10035172900632860393480) (lf 864793393975787578) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 2072733) (lf 927847082797678656) (lf 2072733) (lf 2072733)) (node (lf 1908841) (lf 7305712370893166362636) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 9002983994349209714758) (lf 3195157) (lf 3195157))) (node (node (lf 14832345243) (lf 702640713149677584) (lf 14832345243) (lf 14832345243)) (node (lf 14832722117) (lf 115461539381268) (lf 14832722117) (lf 14832722117)) (node (lf 16175194319) (lf 972892974139195412) (lf 16175194319) (lf 16175194319)) (lf 3359055)) (node (node (lf 100616656707719) (lf 7084369465202851627036) (lf 100616656707719) (lf 100616656707719)) (node (lf 135804250415315) (lf 1044942872669577284) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 120957419880486) (lf 16577781975) (lf 16577781975)) (lf 117660831105059))) (node (node (node (lf 9731907717) (lf 113262784528428) (lf 9731907717) (lf 9731907717)) (node (lf 2007205) (lf 102261024309292) (lf 2007205) (lf 2007205)) (node (lf 1876163) (lf 9395404812) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 134156257230956) (lf 2105535) (lf 2105535))) (node (node (lf 5570453523) (lf 981890277923356707) (lf 5570453523) (lf 5570453523)) (node (lf 565315) (lf 9298239990318203011150) (lf 565315) (lf 565315)) (node (lf 1117024664621465828) (lf 8560262104693537964044) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3211559)) (node (node (lf 1319063) (lf 1080943082922672144) (lf 1319063) (lf 1319063)) (node (lf 13893198023) (lf 972867685841567780) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200706664) (lf 7305676355290286866468) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3440993)) (node (node (lf 31338833158153) (lf 1116978477548699676) (lf 31338833158153) (lf 31338833158153)) (node (lf 66526963769431) (lf 1098993765584617535) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554793) (lf 8707908129171172032550) (lf 136905775554793) (lf 136905775554793)) (lf 864770297789153296)))) (node (node (node (node (lf 1597573) (lf 819744752848519196) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 7896026211044618059816) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003407855771) (lf 882780298318872584) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599019) (lf 115460666966066) (lf 16980599019) (lf 16980599019))) (node (node (lf 24740957921293) (lf 864786796906020910) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524279136297) (lf 136347495694380) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564517) (lf 91268860657676) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 990907372917112888) (lf 8657838145) (lf 8657838145))) (node (node (lf 14563942537) (lf 1135020368882270286) (lf 14563942537) (lf 14563942537)) (node (lf 5973270597) (lf 909801897895477256) (lf 5973270597) (lf 5973270597)) (node (lf 9224444023324234301610) (lf 458772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178809)) (node (node (lf 1319057) (lf 1134986279256850448) (lf 1319057) (lf 1319057)) (node (lf 1089990970752647314) (lf 13557555274) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 7305793448880598712356) (lf 16309182643) (lf 16309182643)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 1134996726765027356) (lf 4630618117) (lf 4630618117)) (node (lf 11142112669538808283150) (lf 8855401018067335692328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8389369885) (lf 108860778528776) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245805) (lf 127556503011396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5301739535) (lf 878304194132918326) (lf 5301739535) (lf 5301739535)) (node (lf 102816351084699) (lf 864793389479493690) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986798631) (lf 8707628891700623392780) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 8117540277710028996676) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 136352529055840) (lf 14698111123) (lf 14698111123)) (node (lf 12175328513094792527882) (lf 778260) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517101) (lf 909834881834975252) (lf 16980517101) (lf 16980517101)) (lf 3547567)) (node (node (lf 10773348921001831055364) (lf 837755296490553372) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7852466197) (lf 882803389875388466) (lf 7852466197) (lf 7852466197)) (node (lf 8121147495) (lf 9003074047650059616292) (lf 8121147495) (lf 8121147495)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 1116985077504344104) (lf 11208351879) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 1135002771930857516) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 106390194929471084095537184) (lf 7748524298456525225992) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 127557442535506) (lf 1056863) (lf 1056863))) (node (node (lf 1224996691971784712) (lf 981891933633462330) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516151) (lf 9298122889031309770816) (lf 516151) (lf 516151)) (node (lf 8121098345) (lf 1044912086343680012) (lf 8121098345) (lf 8121098345)) (node (lf 3490077) (lf 9003002010946742485066) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489084556) (lf 756683905188560912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1941701) (lf 120952655151124) (lf 1941701) (lf 1941701)) (node (lf 16040911055) (lf 1044953867785797652) (lf 16040911055) (lf 16040911055)) (lf 3359063)) (node (node (lf 6715398561535624495238) (lf 864776896805077020) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 135804116164807) (lf 1004418178912763974) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 8707664934791293583398) (lf 2039929) (lf 2039929)) (lf 756694357259911184))) (node (node (node (lf 1138699) (lf 10939531308) (lf 1138699) (lf 1138699)) (node (lf 31339772796951) (lf 927847081589604396) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892547) (lf 1044912086343385100) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 8707809056576439468082) (lf 2023663) (lf 2023663))) (node (node (lf 14161240211) (lf 105564055797824) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 1080981565830070358) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465768) (lf 765702099425329172) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162411)) (node (node (lf 1269911) (lf 8855220860888101011472) (lf 1269911) (lf 1269911)) (node (lf 13893165199) (lf 765703202493775910) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 9002776810074652622884) (lf 16175177961) (lf 16175177961)) (lf 3539297)) (node (node (lf 10920940888539839889416) (lf 819747494782402600) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 991321) (lf 1062968266563772504) (lf 991321) (lf 991321)) (node (lf 141303956283609) (lf 108863060230186) (lf 141303956283609) (lf 141303956283609)) (lf 963859940119330832)))) (node (node (node (node (lf 1597575) (lf 864780749122306076) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 7084387486198430908456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9224371956933029609626) (lf 7231862342004387381256) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 13288128568) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887652997285959254020) (lf 963877534318641198) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1405189058732695592) (lf 1135043453861691436) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 15638241477) (lf 7748380185467472363532) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 1098999263142838328) (lf 17249018097) (lf 17249018097))) (node (node (lf 14496743560) (lf 1080981571400237142) (lf 14496743560) (lf 14496743560)) (node (lf 5973270537) (lf 1062924286098661384) (lf 5973270537) (lf 5973270537)) (node (lf 68727060930605) (lf 14093533204) (lf 68727060930605) (lf 68727060930605)) (lf 3359035)) (node (node (lf 303139) (lf 6420223628153316507676) (lf 303139) (lf 303139)) (node (lf 5973368853) (lf 14496292952) (lf 5973368853) (lf 5973368853)) (node (lf 68727597867109) (lf 8707745998485074772004) (lf 68727597867109) (lf 68727597867109)) (lf 3277173))) (node (node (node (lf 9463472261) (lf 92363473387560) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 1080956277062631464) (lf 96218744414351) (lf 96218744414351)) (node (lf 139103053766813) (lf 120955406614536) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599005) (lf 115462009143366) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731956875) (lf 981884785264377910) (lf 9731956875) (lf 9731956875)) (node (lf 12953542813) (lf 8043744288718243676218) (lf 12953542813) (lf 12953542813)) (node (lf 15638257863) (lf 108861046964236) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 8560280149878373056580) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 1135039058432458864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13893197963) (lf 6375800852) (lf 13893197963) (lf 13893197963)) (node (lf 7584211051) (lf 1044942872669356052) (lf 7584211051) (lf 7584211051)) (lf 3424585)) (node (node (lf 1026913085091496068) (lf 981870486713892892) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7852302357) (lf 120952655151160) (lf 7852302357) (lf 7852302357)) (node (lf 7986798647) (lf 8560054953404329705510) (lf 7986798647) (lf 7986798647)) (lf 3441023))) (node (node (node (lf 13356032135) (lf 95662008287276) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 100062001020972) (lf 12282388627) (lf 12282388627)) (node (lf 876645) (lf 9002902895471056437256) (lf 876645) (lf 876645)) (node (lf 974959) (lf 127557845188696) (lf 974959) (lf 974959))) (node (node (lf 88520417976457) (lf 1080971125435793466) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564855) (lf 1080969471202164800) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820840) (lf 7969876222341210996748) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522847) (lf 9003002015344788996178) (lf 3522847) (lf 3522847))) (node (node (lf 778273) (lf 8855193839290336739344) (lf 778273) (lf 778273)) (node (lf 1941645) (lf 129749620613140) (lf 1941645) (lf 1941645)) (node (lf 1974385) (lf 1062977062656868372) (lf 1974385) (lf 1974385)) (lf 3539287)) (node (node (lf 8486322024707295297670) (lf 927827291588378652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191327264458147414166) (lf 1099000917913403462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 7748515307749944885286) (lf 66528305946681) (lf 66528305946681)) (lf 783715955024183312))) (node (node (node (lf 9597722763) (lf 131952334995500) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 1080969471201902636) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925283) (lf 6272631652368769122316) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 891820483057057848) (lf 1958079) (lf 1958079))) (node (node (lf 1237015) (lf 1116998271643877440) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 9298276023513268551766) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 972867685371379732) (lf 7315742795) (lf 7315742795)) (lf 3457325)) (node (node (lf 1237135) (lf 7896071233846752313360) (lf 1237135) (lf 1237135)) (node (lf 1695889) (lf 990883183862710310) (lf 1695889) (lf 1695889)) (node (lf 1990771) (lf 108862657576996) (lf 1990771) (lf 1990771)) (lf 3342691)) (node (node (lf 128104447385737) (lf 963862685005742120) (lf 128104447385737) (lf 128104447385737)) (node (lf 1794139) (lf 1062970465587028060) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284696) (lf 127554758180906) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 89619862126608)))) (node (node (node (node (lf 1597587) (lf 963877533110681628) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 7600923341861002149928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057755) (lf 91268592222216) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 15570108472) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731940485) (lf 107214061436974) (lf 9731940485) (lf 9731940485)) (node (lf 11584834533905444192282) (lf 9298023799943902789678) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15906676901) (lf 9002758782482003574796) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 8117459212916736180292) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 119859854442586) (lf 3959660571) (lf 3959660571)) (node (lf 7046995977) (lf 765688908842614796) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314407980) (lf 15838576660) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522875)) (node (node (lf 1351843) (lf 7895963154052764991516) (lf 1351843) (lf 1351843)) (node (lf 7852417093) (lf 15570821224) (lf 7852417093) (lf 7852417093)) (node (lf 16712114419) (lf 8707755005684329529380) (lf 16712114419) (lf 16712114419)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 878304193193394216) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 9298239969427482083368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778331) (lf 882780298319167496) (lf 778331) (lf 778331)) (node (lf 17249050861) (lf 129755660517446) (lf 17249050861) (lf 17249050861))) (node (node (lf 11745222791) (lf 1080971125167358006) (lf 11745222791) (lf 11745222791)) (node (lf 16980074653) (lf 9150566947541339553850) (lf 16980074653) (lf 16980074653)) (node (lf 16577781959) (lf 127552744914956) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 9003074065242245660740) (lf 3457297) (lf 3457297))) (node (node (lf 10477894764999764770828) (lf 6198808649475800924176) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663173) (lf 108858027065364) (lf 1663173) (lf 1663173)) (node (lf 7449927727) (lf 1044943972181000212) (lf 7449927727) (lf 7449927727)) (lf 3244363)) (node (node (lf 88859811084653856798556166) (lf 1134992876326191132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103366625961301253300994070) (lf 945863680263340100) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130775) (lf 107763280150566) (lf 16712130775) (lf 16712130775)) (lf 89619861889040))) (node (node (node (lf 2751602697) (lf 107214866432044) (lf 2751602697) (lf 2751602697)) (node (lf 133603213598867) (lf 864793387331960876) (lf 133603213598867) (lf 133603213598867)) (node (lf 106994141370981130044981282) (lf 8707908112678497615880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 129757136912476) (lf 2105595) (lf 2105595))) (node (node (lf 720655664502898824) (lf 927847087293972544) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11806492703664705568800) (lf 9298239982621621616704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803301) (lf 7969885229540465754124) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 9003074085033454960744) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 819734300642869264) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 882795693293994020) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 8707610890496253411364) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277149)) (node (node (lf 57727112241189) (lf 9150548916650155622428) (lf 57727112241189) (lf 57727112241189)) (node (lf 1777753) (lf 1044946171204460618) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 8707755006783841157158) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 837759150552727568))) (node (node (node (lf 13624270987) (lf 138546786959395) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418983) (lf 1135020364117164076) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 7305649320498383061004) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 1044942872669356088) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237127) (lf 963883583041880142) (lf 1237127) (lf 1237127)) (node (lf 1630279) (lf 9150666044325327929434) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 11140382740) (lf 16040960235) (lf 16040960235)) (lf 3457327)) (node (node (lf 1318945) (lf 9150449830861283524624) (lf 1318945) (lf 1318945)) (node (lf 6107619411) (lf 93464864161834) (lf 6107619411) (lf 6107619411)) (node (lf 16577896691) (lf 127554355527716) (lf 16577896691) (lf 16577896691)) (lf 3342697)) (node (node (lf 1044928033423917192) (lf 1116985074618040360) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 104576584825608357357961242) (lf 76974940848136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 1062942977796014122) (lf 2056315) (lf 2056315)) (lf 1116999919636250640))))))
set_option maxRecDepth 524288 in
private def p27094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cde3ce87368f2f1ea43d3475b8f521d6a38cc7a90e311dce3da87728d571ed435547598f6a1d623a7c7b50e9d1d1e3da87468e2f1ed438b47878f0e1e5a3afc7870ebd1c4e3c387128e7f1e6439f46b58f321ad2388c7a30e211dc63d087708d3f1e8434f465d8f7219723d9c7bd0cb91dde3dd865c8eeb1edc32e47738f66197222fc77308bd1dc63b8845e8daf1ddc22f46d58eea117a0b1c6d502c51b4e36b81628d571b4c0b140058d560012353c6a700091a9635280048d3f1a7c002429f859a0a7a150c2cd05410a8e16682a287ff10fc1ff43c188820f021dfc441077d0f0e22083c286cb110c1b2432d85d60cb2198c2eb06610cae175832a889f10f4227444b887a112a226c43d0899351e0c58d469f3f07c47cf42fd85de0bf27bcc1a11ef13e060d18f809f5b06247a84ee18d1e3b827a5c58f1e953c662458f189e6b0b3479a4f0b85b23c2a120c2d90481091e16c824686e711241b942178346085a10dc1a3043508660d1821888231114208433d85e60cf2141c2d705050a1e16b828685130b5c144438985ea0e22159c2d5056507560d081d483a306840e841d78342075a10ec1a304393ba603e8ee887230bd41c8438b85ea0e2a0e7c1a1039d0c36178830c87bb111c1ee43db888e0f6a1ecc44707b10a0616b8280850b0b5c1424261834a098210fc1a3043d0c2e178830a860f0bc4183430985e20c221c7c2f5071d0f5622383d487af111c1eb4419888a106220ac4450829104e2228412882f111420b4f7785ea3dda7b6c1a31ed93c562238f149e2f0b5c78b4fab8f521e9c3154243839e075425e82428ddb1e743764fa98a9215d2684cd011a113e9e26084b90be93e96292852b08f908f633c823d02f93e8e05f80bb00413a9e237801703a5375e16b85c102020a126a3c43d0d1e113a681cd03072a0ebc1d58d309a07340c1d1839f1a65340e6a383b71d4d0e3617a838c9a03340468183b71bad34061d1839f1a013e862158f829f3f067c01c8f7908c206da7cec11f02813aa61d18ea89eb704cc05b817c82a71a1c2208f9b06fe1d643ad87b50f521d8c3a88f5b02a60f02368c72f0da13e0e0c58f829f37048c305837f07fd3e660c7811088a710f422942fd80760bf27cbc44707e93e5625c84ec9f2715142a1847c9f230b5c08082809f1f1d9c3cdc79d0f353e3621e81850856113a274c4b909d13e2e2528f609f13355475c83a11dad378e33086690c8d0e362c7838c9bbb111c7798f790b8e0f6a684cd091bc60e846ee4f879c6634841d08e52871b03c41c64f85884a10ac57d4f83887a1a3c2278f371ddd3e06179850d08f93dfe0b2816f02211bce27c807108be082c3bb87210de53df60b6817b02213dee7ba8f79809607527bbc445088e0e227bac4c1097a19e2128c19d04a13dce0c681109b470ecc1d08da29e631a4c7984f7185ea0e3208cc18f02313dbe08082869c030bc425b830a8df7068425c81d08d5f380437d457b815a08ca257c4af0af609dc22f81c10d5e1dda7b6c50d010a0872122c2d904893dae1208ec58aa2153423e420d833601c41064eb19d8a3ac418c8e9c9d8b0c7c1898ec49ed3263404789e69ecf19a432f85fa9ecb19fc31546ad85d613f4356819b00ea08327b1c16502de0462364c7610d913d8602081b69ebf11ac236861e9ebb118c232861e9de7130c7794f5b87da113a7acc53d05a202b41184f578f4e1ea43c54f558d020b86165818b05c13d4e29e85170ac53d4621e868b08a13d3e24584f9033601c478c820b0dde1b627a6cf3f0d2219e2382c7a10e09046e08d848f09163afa08dcd97090e366208bc11702ce046a7a5c0f107213d2624c81b69dc30b2c7704f47807a06da7a2c7231e871ed437d4f418eca1b2e3d486ca9e7f183c306847c836f067c0db41d38342074a779c1a11de50b8e16982e29e7b04842004f3b8a7a159279cc43d03163b842288f378e561dae3b6876a9e6b182c09182a09e670b5430d8f318a8619e2797c44505aa187433c4f2d8172064c06f4f2188be3c842904f2b890a06ba794c08108e211bc235821f025a00822fec0d900d917e62fe86610bf13c9e34986469e4b1e0c36e4f238c4a1482790c7810f421dc278cc197005a3c6278fc4f70a393c760c681149e370aac0be47838f321e0a06bc14901ae029278cc22703613c5e2e5810b05091cee39d87a10db13c562e5810b07b13c4e06787a70f521af2788c73b0f421aca787c5e70bda19e2786c16902ce091433782869e171524122452380f6029228fc5eb0be619e222bc52308ae147a784c4f70a413c1e16c82429e0b11242a983728dd7040408846af8d5e1baa781c65d0aca1ecc700c7b50f111cc63d0873a8d431a8439846ef8f421bba3bdc10302f91c5635787148e6713e427b8e008e131c3c14a46a38d461dea354c6a90e111c1e35187328dcf1b9c3d187068d5b0cbc35686f09e03148477fc73b0f421e023a1c67f0ac908fe16c823e8d5b1ab43a146e58f421b9277ec2ef05f93bee3b486bf8f221afa77cc109020a008277bc0ff01fa008277ac0ad019d3bce02b81d49de31c5c3da87a49ddf0b2c1704eed811e031a6fccca1044e37e2775cc791b0208946b04ee9834208dc10b4ee7844e330a772c3b107323a42628c311063e0c6c62841ad832e06b2771c04f00a605f2770c18b05bd) (q (ReplayFast.packedGroup 6 0x32fa579c4d11f8d2bb609082a293bf3db41ef90751ef211ac10e80810832277c1f883e515da107c57b49df87e20f944ef8af315ee2afc54281850a2e404286bcd7b1cb2089c65d50d582160f72869c60520213b9e6c18ee71ccd43462d885dea19f03bc075817ca19b286c51f90491349432e2698324a193047c15150c783260b8a55ec6070c0a2af2862c69b05c5430e783866305c5430661d83131c7d42fe2138330a17b0b54094817ca1771a2c28b90b98c0a107c3164fed83161c8c7f650b784422d7285ac1271ff702f47fd50b3840e4062858c2070c16048c7f682a3215f1c6439250ad8a06086a7a2cf45046142ae0c58fec8deb081c11586f50dee3d0c39482310c9a3bba854c08f18f1416e305903489e31dcc82d44ef89de118427850a7815e0604852d04d21473bec06650a1806e029284fc043038142262a99088a13b142c10e509b8c0a18b27b2c4291ec942660828280a12f1d2c3b4509582160f6a7b2cf651f5e3eb2849c10307b53c362148f0ca123113c847cfaf0c5540463409010a11b3e8c122508b85ea0bcc20950898186091281ac2071eb240d415143398672421e0998416a077045c0348ef702291d2681d8748a10b03ec2dc8f52a10704bc0be4abf8c0e181455f508185c641fe330866320fd1b463688142a06b1c6437e4f0d8a2e1a047d690350ed2194c786507d8386090411f866f20f941fe0e1824520fb05dc143507b8986015c1864fbd81863ef283ccfaf089d41de25f830ca0071844801507582020452839c18b1fc11ec610d82170a1a1ec2838c75b0ec941be777814320db1b3c395506b815e0332354c10307b91a9e35486a6a0d31abc2b15067824a049c010506587fe0e54313505b8f12158a7dcc4d300be3ee23c2c53d015a1d8c3b48f430d7e1e3c7ac905b01991ae635c8784a0c7412c7d650618b8619e282fc54106c516262c48678a0bb1504118505b844a158a82cc6a30db5415e395876b08a5415601780969e9f02b429e8f4ea0a71a0c7775051830214fc826504f815a0332826c42d0d021142825c7690f1e1afc3b18f43015a14f479d857b03ca033a824c11f0c0e0a8a823c503043141162508efc8ef7111c3bd50438d064106777862d207f1e5c39247398e721da281ec207054540ee3a983c2a07304ac80150379fa6158a81ac68b1f623eb280dc68d203540ce11f82450a9a0872818cefb08a540be7a186baa05b01ac0c79023205705dc0885029816a0d927f3c42d1fcd409e30e84189fcf06140478fad1fce1da40ad86bf019940961f283010f0316e407d83c28a7f181c08f82cd085a1a040c2843d0ec61d9438b86cb0f2e0a8c1508141028618b431586f300e213e42bc80e30a3a1e0437787050ee2082c12885b70a7e1dca811c06b031e037a810c1010509407e056901d9dde3fc4066425f8c2e04b412f82b2a0373fdc3ca85628f6304d420b46d18da21ec280cc1230c160a8a80bc1dd018d40560a186cd0199404e02581d2a0233ec4228500f8972074a806cff11ddd402e0958416a013017c06750078c0a1002802c7210f5d400e1998416a003122c1138f191fff3c942904fe7830a3f9a7fec18d029d3fae7f583629ff70cdc0434fcf8c0e1ed429e82070f123d0c38b8fcf04613fe61998567826a187420b45618ace19342b04ff783063fd63468eee9fe73bbc0678ff18d821caa7f7c0b91e0d3fb63478eee9fd70ca41ae4fe9827a34727f3cfad1fcb3d040a14fe381723efa7f0c68f1dde3cdc2284fdf892a13b27eec78f0ac93f6e08f81429fb3184420b4fd78a760c041b24fd58c923bba3cac72d0f293f4e7e184529fa30c041924fcf82b60a8a7e6c04900d93f2e09086051f930dfc1ff4fc78a7615927e2c4511f871dac3c94fc18d86033a7dfc5491e0d3ef62a98f069f77340c7c34fb9819e1b0c2b246cd8d7e1b327dbc4991f293ed630283fe9eaf3d5c3164fb3889e3ec63168faf8f2e1d927cdcfad1ef73bec0674f6f83ca35fa7b5c6ab0ec50126023804902f91b5600286d49eb706441714f5382c61dda7a7c0cd0ac61b0e36187949e7b02bc0674f398d0210b42274f31873e3442795cbff187608946134f23997e398c1128df69e1b1e3c2b14eed8a9209026eec71f0edd1bce31584870c5908f616c823c8337066c37942438342090a0a9c5b102a51ef616b8f6e895f066425747bb85b23daa3dcc1a11ef51ede0d08ddc8f6b19fc7a947a9890e3c8a3d3c2cb1e711e8e0c08eec8f4311147ad479d887e3e6a3ccc60f1e611ab603a86ac8af70b442bd4791844e3d3a3b6c43f1e791d860b58f0c8ebb065c79540d7806e035a2fec0370bf9093e0ce824e8353065c0d4423185a208c2105c19b04151cbe0c38ef488a310f422841c1833207020dec199037906fe0cc81be84670b44119422f85a208ba197c2eb065d08d61688234835f065c0d741ab832e06aa0d8c1970361094e0ce825285bf0b2c16f42dd85960b72181c2e90605100621f840086c7110c1b143fd887e0ff2369c72f0da51cb6397872c8e3f1cbc38f47038e5e1c0a361c72f0d85058e3b681628d9f1db4367474d8eda1d32390c76d0eb91b063b686c08dc71c8437146b98e421ae2386c7210e1900163b080048d6f1d8435b478f8f221e3a3a5c7910e951ce63c887388dff1e4437f46f78f221bda3a9c79d0ea5) (ReplayFast.packedGroup 6 0x3f743944beb8b063dda5f0c2f51e952ed6026830897171a0c302904096e306840cf81fa96b31a5c2fd4b55a19e3dc20dfc045037d2d463718f18969b18442084b4780e6024a59ac12b08310cbe03984f7065d083627c822504191b9e2e590d48ab701cc27b8f01065d146e28d8b8488ab123c2bc81af04a21c1436c41bd8ab61b640d7845908aa094437381bc8ab71b943828b8a8a372d745b88b211702124401a834921f6146c2ad83b307620e641d28b5116b22d1c5a684950b0617c42d586210c862cd45aa81db044613e47ff81ae8ab743ec28d834905aa0b5c1698b2d07420eb41db855b17f22fc45f08beb092a160c2f885ab058e190c5da8bf504da088c5288a53135a296c14d81830d1241ba2adc3ad07422e7c5c990f71729146e59683b3076e146c0a68b988a370d240ef8491006a06bc36e878305aa0b5c16982c90c422ea43228643176a2fd4136822309f2146c5288a53135a156c14d90ff830641ba87dc4a516f543c624880350361439e13682948f3f13e4290470d8e5a1e7a36bc2530e1a1b5a85fc68905bd3c262318b8f88e616aa5c5c1bd08b7116c1284b71965a2e148668b1d87422e4a585c22703590d6e792851c86932c741a8834921f643c45b881d903d62c2a1a4d0fb0692440c8788485035a1b6437086dd0e621adc3c1835b06922c7488190f121f61214590833f069a2e3c5cc8f0909ee42fa1adcba3069e2c721a4cb1d05ee43c45b88b8b06920d6a5c5cb7121e643c41108b7a96173f1c5854b1d970a43ec5b890e70cdb0c445c5435b96e243cc8788b1d044643fa1a4c35b069219b487f5103a1e200b401a8b2106a22e12880c073065d43ee87d8b9ea1e343ec5ae8b9f16e243c48738b8b06322c2a378c6f10d6e424287fcb7121e62e145d18b7b06b6088459050fd8b063dc287dc2d716e20b6437d81f52185087e239821ea1f317c427350f784d2436e24a864521b543d600381b6a1e70b5416b82d921c708648718216a1e307c47e350ef83ae012c10150ed88060e2282cd05909ad19b633682d50cee0b5c16c90ed08d6143c0eb8011042d43b616a82d9044608645bd50eb85aa0b642868085043d43a624781aea1cf0b5c16c90e58986015c0eb50e388d600440eb50e1891606c47928f08a17f01cc85f8096a0db41b40a050df80e61e1a27ec04d061901d603a84fd0661437603980968f0f1b8435b80968b371b7c3c3859aa1b717c486cc5830b55433616a82d7219303c42c78260a18705e40b58110894b0b5416c905e808301042528efca08f0b5416c90468d731ae404b509180e2025a835c4971df9417e03d8216a03b0f147f8c4b706193f9625082fc9fa3125c17e4fc785ae0b64796c04b039d3b6e16686070ee53b0e0c3901c870f11b41858386960b068c0d08240870f0e1c1ee4b038d363d6a57fc69709ca15d22c4c58d0b1118b6303862c95ef00c40d44af58b620fa42ee4755816a417a3a7c6610cde15d23a5c0af0eaa1d3c3a5876306ca193455a4aed826a187420a4aeb8d024242093c127024a2b9e033806300412b167f882de9587047c30382a0957f1a0420f8450957b1a3c55a4ab7831241aa55ac18908a507be10390488327064c05c81ef2185279e216814293b338f41898e2e83df07bc0d1807b13b2064c05c89e705c6198415a821d08d611d455a8ab7000e1bb255dc1e71afd2ade37581d4956b00dc0258a2b1ef129fe53f8e2095671a641714a7f9b0207a47314a659856387c0f58d7294573be401082570509279e15a903293b3064c0f7807b056a087403584750346027c376cef702210e460c2812108423f9422741ef8172408c0c980b91e5a430c16182d3218e19ec330865f0cc6199434c869b048a13bc0f782c1056a0e44025820500ce1bb44ec817d0202040c08680fd1ef23e7c230846b08da14cc13082690b2628ac5808b03151e145c4f34a2b94562a344fd8a8114ae133c1f4828f1d2528ae86b8a2b1462176c530ccbf044e35fa518ccb3044e35ca515ce630bb638824f3cac31606279c303811f05463bc431449eb899e28da0f7cf2d218e02e433182450326430c1c881ee93bf3b0c75783111db50e4616981930cca433c17a804b0cc2068c16082b50722019c01087a1020604044ef8f708723433c02589d902fa040c080839113bf11b47bc41ef86ee3cb486386990d3613bc05c8663048a012c332865f0cc219ec0c990c305860b4c03382c1056a1bb44ec817d0206012c4ec817d02023de423584610a663e7c08681b913be07bc86b89dd93ba2a2c21089be93bb107c21689b693b3020410e813708d603b481081d48ddb3db40d18419010204bc10e8475004107be22587650f2e1d8c38b87670e6e081402c81ef0dda27ac19289dd060228ac3168517156a43244ec4a2b8c0e181455949dd93ba181c3028ab693bb18b428b8abb15d62bb44ee49eb945618b428b90cd09aa2b1457f8aed13d528ae55f84cf15791bb622587650f2e1d8c38b87670e6e081402c86ed14560c0419182f71462181c3028a6494633db4316851108760d72515c9b320922982376ca63209226d20f7c7670e6e1bb40f78a01152e2a1c53f84d11fa11bb63b187170ece1cdc8668b0515ea2b9c26a8fd083df07bc26984cf148107be3b38737064a07bc5158301146107be3b4878f0ece1bb40f78561044e))) (q (q (ReplayFast.packedGroup 6 0x114c79b90aa8abf1a342af521f8cc619bc90ec5a50be9486e2d285f6a4331e547fa5041a3aa41027eed1d5021646548e48fdca42f1814090842707fd37768268ddd209148560b78177010e3bda909c59907da10a45755211808a07024c4c4211311480e3449202939b107c4e6520f8316114a906c7970c4d482e10181fb00ca075a8c7d18f08a14826078838ea40f01441ee470d8b660a343865199808a4662902c1892205480e33e8adaa01710b480547398e720c92386c6890e19071e0e38a2a8aab0ddc2aa5201892a473a8ffc4bb060d037e0b380dea3ef27542108ad48aab19dc33586750cc6453c8e784630aa92aa62d98aa89d9319dc33586750cc647da75bcec906263ada8d1c07900ee05f278dc03f014908ee33b8675047208ec8d143c38cee19d48f490791e350146028830a82bf16c4180815f078547f6283821aa3f702040be51f99f863ac28fbcf7503ad47d61338646a3e7098c15951f1896612f410051ef8012086a8f6c1a3034a23a48c288c6a3d7131c0fe51af885a46bc4f345e1a2e217828f4c5070431479e0c2811f234e377414f51e5807a148a60bc4bb182d478618091e108a5478e25984eaa3c3425c81451d9a3b2045a8efc1a1033e07e2524c0ad14910efe18083bea3bb0a14141810903a5476e2978646a3b3040c1fa51d789fe14ca8eac1a1034a0a0a8e9cedb0c0e47463d2862aa39f12cc27351378a9e44da6a5c67d0b32177a69ccd4b072634e212cc1c304b14736267809484b3096414151cb85ea0bc41ea5081a102070c3b0487d90f621f423e487390de21cc23e51c984b20a1204ac28d0129471e12c9020a38b182c09183fea2f70f8c1f78a848c97133c8bd45e5834606848b745e18bca192c2f051c382060fcc1ed51c18256053a8dfc607237b166431551bb830a250a8dcc433082d448e891844ca0f301f410d4749816a03ec3a4500ba0f218b23a4c3010b721d2221bc43720151a963528096a36f0a9410c51b58d0e114a8d9c2551e2d0a260858288a36303ec1e041fd80b207f28d7cf41089d448e7a091229a9f0ad4130826894d30ad45344d3d8d0210a422747498e920d92699cd331a7a0c446a751ad838607ea8d5c1851fb546a620b8411025e3dc28d3c68b08a53ac6345844a82bf057c1b24c499d6231228d2c3572045468e819817ca34309a412d82c8a33f0abc0be455d8d161574229519d81da05f28cdc46908ce1bb28ccc4b10605465e09a812d071d46560858286a32700d40d7519187de16642f2518f9df603220dfc4b1037d3fae3b5874d0896114c20d81551fd51b4609086d121351cee39d8330a31b0c2c05f823ea2d7314402b916aa317106421d5189854a09a2509ca23051a284a029c05303a9460603c9180a2071a1c88151878866191a8c2c1350565314602b81d28e1b0b7c38685e29893316c6288c48a06705c4819823ea30701541e6830ca0df001c8375181828a029282bc18b20ad305e1b6805706151ce639c8452804b009460b503385560204819517f855608728bec18b07e2415a8bdc4d513f9037e0bb80dea0af1a3c82b8ee0a2f30d54323517780320292881c3f12206114a04cc1c30f7902562d985e2800302640008094a2eb013470051739f1e114a8b8c79b0f1945be05c823e8abb1da43c7855ca2cb45944fe516d809a0c2a8b5c553228145a61bb8554a2cf0db48a05165899e27fa8b1c0110435458611c821885db049407940e785da039a5aacbeb16a9066e112819aa24f107489350d3883e434a8afca611cc5279e0c289e6a03f061c80f415387ce054a3dccfc70f7145162599144a273061489c5135831244d2894c42122512c2e0168b0aa2bb00c40d7515b832204428acc187209d3f860c48fe09f9710947e5420b844a082a8a8c1f522a1071e08481c6a2af060c829504d830a4132801c433200540e621a9038a27b00e489e515582520aca105c07109f2082a8a9d033042d42562e59094a2a312542f88f94a29f12cc25a8678832f065c34f86d90351439e0ed90e6a29b01ec03b8f06a297114484b8364a2930154184438782de059c0a741078026041c1c351478a0a0cf28a2c4ff092611f28a1c435071d450625d830aa27f01440be41c7838e0a1a55dc1ed157544f60fb8f48a277068417884c31e7d44e6210844ea1a30f9c86851378a9611f289ac0ad21463eb23d3c68f0f4d44ce28b867f0ac544c6057853b06c9147619784f706be444c28e512f80f60872896c6630cd6191a3d0c18f0f422b9c841c445210544ae34c8f5aa2530484891512787c21e74838844c828306140a0512583122afa891c1850285434634390d0a24315e4128511f88d608620f8c1f100d944760d8911b8dc21b2407a4be19e0e075a599c07b043515f65a58be11665039e073857d0dad446609c86210875445e281821ca22b062c34782df1e6e351a889c55706f543ee223844521f544460058efca21f02bc0c49031a062033a886c5030a65442e7e18562a213128417e8f7ca20f121401681b0a20b07a43ae47758bba1e6c3ba51039f1e178a87dc38b1eee002c2328efca1ef0214286833ca1ab191421d506f8022029282ec447088a2f82820c285050e09647eec1c908f93d2e05a905c9e8b061435a84509e0314bc2ba4bf9816a15047a24bf58d163eb435acfc30ac91a9635a86a497e3) (ReplayFast.packedGroup 6 0xf6a961c53d015a3ee2921c03f20d530d69218c351cae0c7c71552c19cb639841d28e32a487490c190831b18594a2e0818114a4b34a2c92c81e903c6356a95fc39b1a414af618391ff257712fc33c52b9a29e139a931d26309dd4a961898e3287d30fa495252b7a0f609142a991fea56b0e1c08a4b05960a00847d1804b04894ace0d08246a5633db412352af830e1e522f0c4cf0bc23522956c2f305de0d72955c1871ddd4aa62678f3aa54f133c29e917115e91abe29e82330d5e35263428d48a54b14ec34284cf0aca1e343c987532549446e018911b035d4a963a6815e971f126c5c78532a4c707e425c84e6a4bb11b42734d659aca498c92e500da01a0342951c46d00a14a869428e2d1cc20edc68d5299a52a4a6468b83b31c514a7e230846b0a654a2e70f928b1ae545c68b88564a53b0134036529b9c5a0c7c61b529987320e74688466d970a19b45cf52979c9e38bc1d08d1ca52b38b472683a11a351b460c0808f0da14a4e335865f0ae9469634291a4a523134c2b2528f89be136479f528d9e961d543a68700a50f136c2708f3ea4db12dc2754f458d163d12734c0e501c639a27f4cfe9197d493e11c81d2a4731a2c3408adea40728cc51d84271345268621589a0a393134c2b051c7997e08846fb50b1831642c20a9c41d02a54656248926ca2d7144492751698d0e480a8b0c5c5239109662e28258a05315048144e178a0e4582083c5c3020d2c2e2458b0a9a6b17148e344378c2210da628c5cb23291b5e2618c508aab067436b440d9c3e385c70a40db8aaa103469a80db0ada13ba06dd28d01b619ac331916b081a4a3c06d440d81b610347e8840d0ada036c89e855509de16941f987b984d219de1c68f308ceb48e48d3440da51a036c335866322d6036c033810d031e155433b866b0cea198c337840d04c606dc142846108c61ee406a817d20660de48b4440d81b604349438063031e487c94686770cea0354206817ca4b337240ed8d7e881b459c33783770d521034077925906b945ae7f2834d0c8d12f625e916aa51b4a342aa914701b60d3c947c06322ce48b2946c555228e487c06d8eeb0cee19d433780d501ba0434031817d247603b40d291670d520bd42c787a1071d48ee3218268a28f15a491d440d8cde020c8a3840d0d51385e1888e16a517077c6de4d63844e358a944c687089d175e91385d70bb63992943c0d901b53bae01c92869bf33bac9418df9044233026b2d25d07560eb46904ca7994e089c1128d64994f329c1118c7c9c1336b47048ceaa4bf01348a041d38096074a7c3c083081a04da6d3c3a319a933f67c38da719f93e1e1cf83b719e93cc692f8f311f0d4a1e24f81b6a50b4a1469083b11a214a161da83b31c6549fe72e8e3b062238b260ecc1d19a1442e93f828b05222ab2758c68b22163ac27e2c4bd03a137fe3458fc50ac530a66158e1f03ca36f2259c4b3093213aa06dc0db01bd30766b1822518f5302661481e318392ff660481e317f9317e4f989ff051a27ba612cdff18be078c6124dff83da07846f34cd19b1a33441108dfea5073bac1118df8a5030f1407947958f2a3fd293fcad9051e2a9a93eca2114220a3451c5279831649e293dca210306268a93cc185133949de70f8e15063e30aa602cc05062230223cac795245149d61db8d1c934310744d046d5808a1b527cccef71f3149ce6918d2b073e3492938c291051e294a937c1e7183d308e2478e66984330840f481db184530866108c44a4db12242418daca4d7121424584911d75074e25e81d2a4d3399c1db8d1e9843077c6104e91a4d20edc1d08e90a4d33a041d18e789b4f0e846d352678446342a932cdf304463962931ce5b076e346292ece331c560ebc6884f6f9ede30e492e8c149edf49847b78d5aa4c307ac0ee8dc894cb299455dcabb187207a460a525f9f0e0e8c1db8e28a4bb07ac0ef8c1e9b33364467983a31b31496e61d9233982a088c61340db86ae19ac33180db06aa191c2d29232a47712cc24984ea985f276461c8c2f062230b24ecc9d906320c7c71246a98d520fd290dd07313e547d62d485a11f25284e5098a3c909f211c42783ed108e21047d088049c7330d471583131c7138261108e089a6b198c337921a8aab01ac2aa80df81be3e622aac06b0aaa34d41aa91f48aab34d4335866324b615542a48d3506aa48ea2aacd350cd6198c2aa925b8b4a45e22aac5550405496621992510b1e0e3a2aac3790aa93ffe1138ffea413163c90452578062303a92ac48b035d494e0c79232a4a31914134524f8912046a926c4e5243d492e70a8e17062630aa860d0c11c6148b69169249a49238f41878e2ea4930c5418d8e24a48f06d4922c5a9094d490e61c831d1c5d49066bf8df70446398a91dc66b0cc6191c8fa923aa47f37b41118d74a47b35dc1118deea477480410151f58cd6198c8fa52398d161ad25f8c68d17e23fda91bc11f21fd48d60cf81b3004148ce8ec8110a4631c6c37f8f4aa45f433c1c551f1840e3d2a8d2d1a7099e1ad26a4c4cf0ac934d68f880b923491d5e6a4839f1a691c7e38f8756a3e314bc27f806b23e245a2916ce571c720c4471542df8d1a0b7a554c5b1155148ae65f85d5198511560718454a4531a342b14f319e62345a913ce1b1cae175472d52258626338281bc68b206d488e0c592218d1e)) (q (ReplayFast.packedGroup 6 0x3d129c4c2f505e6409c3fa86050586200a9c3c68707e2112a9c2c7cd21161fd29b9c38105824dca9c1d383125e1a2c49a53838d0a1a1c49553738702007400780a526e54dfe40886e7103d4dd600e84750cd6184c10e8f06969b0bcc17a8b4ca6e70bbc179835d003a11d49b982b5043a43140b48fbea6e7119c23a82c30a651b462178429104d0e063688549070142e608183d69ed70bc417a85b30b6222cc37388e49dbb4bc42df88b311ca0f8407d8f6b08992bfe0c4937508991b461c088f105e60bbc9b987e90da20d7400e800f014a2bfc16388fc95ff422c47680891da223840c480af0d02107c302918f00be210c57f937e8da30624288852f10c623f43408edd0eca1e5c3688819211642e447646d1885a1b4276ed04d157e3b729c0d08b11d94dce1a993728da3062434084510eca1b2c17982f525b61b44808811d11da17fc20c52d9886a23b42cc92d8a6e73b4447087e911e206240579373087210d447e88ed157e1da435f80cf26e60e043f4938100be2bfc4215381887223f447887e9031210d4476860526ff484c47c537388364dca9bec2f507e20f949bdc8f926f34cdc472537788360fac226537390323b4447087e9070223c40c4801d001e218c052808f26e62bfc47c868708a24dd63b486bf156d4dce3f48017001e210c036805f17fd469647c83c187e246921c0ced106f503e607c838107814dc6476930385e60bd43089302a6df10d48454ed18aa63b42812c8c90c0a409c4764edd91da422c40c474b860240941f2874a9da30bc417980c306e53abe17782f51da23abc1cf8edca6db0bd499b536b85ea0fac1f783e3125e4cdc48a5369840e4d8a9b3c68f1e6f2af479b92aaa6cb19a4354508b8256422a74fc3191d3d4d8e55b902f1e953c160618f0499b7118423684d919b54d862e082831f4e47728e8c75923a14d7e2c58388a17b063485e535d86ce0d728e0c18d23814d6e0919006a6b30dd4976535787d60fbc51c5355a286053a901c10307e604524d0c9a12405450684491410489102e33c840b26a14d4e2d385f8a6a34b941c7534f897e172c27e534d8d16133c1f88738a6970fc426a8738a02310b40c29010a6930ddc5da5347897e16fc27e534587e62ed29a1c54724bd13fe27f85010cf14d0633082e2a33f3b1423e85031e0d09f613e919ea67f08dc15945918cbe16426d0c5a7094d33de6c98da1074233da935c583071d465603e807f0a1d365e33786630bf5168e93591951b2e11fc6ca459d8b3a168c23e533d866a143a99dc5bf07b125464a9828d12a12846510828d14214ce60c89074a66f040c2df83f307b1425e05783e51fae425c96750cba34e1d9c39b90caa36b06248da53358a5e4cce3498fa8a6630b3c2d987768de3040402942898b960a22201c40324110836378820ca65f399c66182251bf54cb60c886eaa6570d9c8a453298bd20fd2251c4a3036d4c9e1b392eca64b137c2dd52c988da1194273506183aa1bec0278f06a01b070c12249e78b821ef2379c187011e40322dbc44720c116d6236846509d90a9e2c4826082ab1c5c2168607023e412476d862d0de6279c2da85b70335034615382608197032c0aa80d08e4f1a1439387290f361e3c96485e2a6470ea41d38d208b2f165c28a8626a6431a0c090842721fd10062289071080147ee10b807d23f54c7e0ed81dd185549be9378dbca63b16942fc52b38a7a1ad634586b5259d49ce3458785259d467620283889d233a449394fdfa4121b9a76fc48503553b4e33781d3050d3b0626e84e308f93a3633483dc9cf71224241848d1dbd349e73d8e8d0742349a74ecec11d393ace0d192b29c070b5c082919d0b820a1212bc2570501336e7c98574994f329c7018d970442336a755c48b06b62c2a6a8c5f11fbd34e669c8d511d660e847694d399a720eb41cb8eaa8e9315043a453058b4a4c12763c28b037636f236ac1990da93b06763839f1d8104be09780f2a6371a6c2ba53198dae030c9765317885a06145755315a59e3cdc16f475b88461e723a8c75b0ea1154616c85510cf14c4e1328f16a62312dc183530782664c1a85fc1f509dd40fe315903f217d4c3e26785dca61b2f941d08bc8a61712dc27e5309892a16aa58bcbc91fca2c5a983c12f00414c1634885f6a04f04d4813530388661042980c6150c3211f28edc69323b54bfe25a85c308f900f601e80a4807f00fc77e52fd878a2f3297dc4f706563bfc28c432d888610fc196432b888610fc27b832aa5f307a48ae432d80e60cb208cc06302314bde29d842b1e894bd61f992c49fc310b47f041f18072012c0f852f38b3a168c89b52f185ae170433c52ef8d1a4b0a976c05725d93b8e26f84d908f9339e2df85f499bf3b8c0eb4cd799ae337c1888ce6a5db130c18552eb8b8e0f6a84ec2ad21394b869708240a5d311ac23184eca5cf004405d81d51e154b962c585870cf14b8e2e186790b160f72970c0bb04394b7e70084b700a2015c7854ef19de20a8a96ec5810afe19e296dc181011e050a96cc6050846189a96bc541037615ea96ac49309cd16ee2de85bb08f94b4e346872f0d863cea968c6971f4a16ec2ce85f4958b061c5624b47968e3c441974ac5958a033a967c68b15694b363488646a5971a1455a87670ed21e6c3c785dd2593195c2b252c787a2015418652c58b7e) (ReplayFast.packedGroup 6 0x46920a0c377019103360648391004623f41b180fb112202d42a0802311fa23c4064837910b623d4288868b10c6081c8348230819323c401188fd041a2d344768141011203ec06488f511221fa40568189226a033421086bb10323d0c7ac8863040e0d8a106c1410112032447a87e901f6224420d913511e1050647880c911ea1fa407d8891041a106c89a802311fa050421988ec82831fa407d80c911ea0624448853d083637fc0a0868b1f5a1e140118bf508fe156c3b18f430af612b47ac84f90eb223f43e282e508723c8440c86090ed90d8e15f88c8841b1fa40c480fb1122032447a853d255a14449be903682831fa40c480c911ea1a2c07d88910a7a02b420d8fad17ea452c3b486bf0632033a064c0fb11221fa4056802311fa0b4417882f50d26219c0a0841b087210cc40c88ed11e20604090843f041a0dd447093770ec61da43b587470d561afc1b2836301ee0c04472844707ba16b4334866f1dba23e4343877707f60324047886281930bbc17a80c906263352106c3550283008c47e852f0fd22d3495688ed011223c41ba8189083a23840a0937d10320484891414181121fa401188fd01f6224443182bf26c6081c4644023828220643c5843500460e44459862711e21a0407d889105ea02d410688f50b3223e49be844b0ec61d1c7eb9378841b0de4011c8ed116623c434087e9031211443b1882b116623c434087e9031211443b486bf0ec61c5c7a180fb112202b41ca8627090e10f40a0886905a20b9447a853d0a2e144c89a904b1eb2033c3b9857b0046010c2578f3504191e2e1ca878b116723c40a088190836107c9c0482b91e21fa40c480fb11221a0421e886905a20bd4433877306ea16b47b588e115d623e48f093788c4f23c434088690c4e1fa40c4908f08a1189e1ca851111e21a0421e886901f6224416882ef05ea189c1bc88f50a7a20ac1bb88e126fa112c7f587630eee1d1c7b58fd726f51e2e28888f10d0203ec44892ad0112189c3f480ad0312428c22846278282028440c439591e2050440c878b211623b420f88670d0210f443480fb11220b4445987770ee61dac39087a508a2112c3138151072a0ffa459c8f1028220643c5908b11da107c34088690b5a2bac7d8844a8f17219c3c588f511e21a0421e8141103221a407d889105a20bd420d843511da340496c862711f2164c75887630eb21dcc9bc85ad0d2e03ec2dc875b1166232412a85f509ca4d82758c41b11e21a043c588f508a206241bc87e89a03106c43388f10d0210f443480fb11220b443d787a50ed61dcc22585ad15d70f7c1f091cb11c91e2e4788aeb083603ec448853d0d02050440c8869086a23b42b18dff1d621e4c3c581510e421e5c8324aeb8aae23c40a08819211623b420f8aeb0c42050440c846708ea0bbc17980a10a660d72575c0fb112214f43f481891bfd05060a088f090d30bcc17a860720490506433814111f219f47b580fb11220b4417982f5087a0614216937d089e1d8c3b587771db64092433c0fb112214f42a088f506ea2382415c0fb112202b405a87e907230ddc470414191e210b40c2868101f6005c177846f05e60bd41c890271192047c303936d11ca0f842278aeb0ec61d9438b86cb1586050412483a3076e375c73c81d7116609b4680439191e20bd44769379032710b40c2868107c23f2c838844e81f70e4407d882b032623f443388c90c0e21a447a881910c6145c80888f090cf0e4407d882b032623f443488f50cfe0bd4179902711da206421388630a2e426c3d7876b209a23c2421c2a510710e4616188431056206407d80b926ea022447882f305ea0de41aa88f508221a2c9be839111d9210e478882b103210ac0c28ed111c203ec05c837911ea14ec3458f510ed21e3c81188f52522210a415c0fb06f203ec0c9886310ce23f447a85171da2238429d846708ea14cc415841b11e20fac758486986f203ea433c0fb003a11d415f821d01b63fba42dc2ef05e6028421c835c9057028495647dd814a37e21c0c0af0a763ee207dc38105860e0407d937308363b4442d881d10620644862882b0a76202433f91330f161e5c15a87dd1029216e160838081f70e049b990bb01f520e60c8810126820a120aac2f105ea246c9c48f5a81f705540c08ed108f2119c23a846f05e20bd49988867110a110c05788392102216c1678873209a1d8c80486ab01ee03ec7ad8869271319841ee500985e60bd4090811f10da409c42f483982aa4cc4442847908ce11d4237887310723b4443380af030241343b486bf20114cc65818155011e04e400e800f014a060420d8ed108ce11d429993311982145c48780af019a1afc3b48fad12654cc604789091272429c49550bb85860e02366c6cd22511f5645e86e712291f362d6877282ab1fe40aa87fd0d36007423a82b5043a3efc0b482e282ab0b043e6818508361a2c22887630eca1d643cb81550ffe1f5499887e105ea0bcc81387f521760ae440153318d16106c17a87dd100610cc3fa879d266e1fc23eec5170c591f463ee86e70fe1055699887e1059a1a2c20d82c10f9a061476887ed08a21d943cb86cb0ed61d8c29d8443045a0b949c587d121021f740aa85b310061ddc219860b0fe94cc6345841b05821f340c28ed10fda11443b5853b08864e249c587d121024cc43ee538b89a2)))) (q (q (q (ReplayFast.packedGroup 6 0x113c3b1876f0e5a17442ff860b124e10640b7878b00460e540aa83b907e91e2e066801f05c224cc0c2936b0d0e0e4422787630ede1cb42e885ff05e60bd43058927083205bc0b282f11dc20a3446281150dce0fd22e8c7170d0e10f41b2811f059a1dcc2b188ab01f63b8414682a305222314102907d10a5158e2a0853d121e0dd449c4391885624ca170c1390da2007c066859926d619f4303862b0f4a1c5c98b813905320b8416d82c885c303ec23c846708ea11bc44f81ef10e5007e98180cd05c2007c48f886d0d0e0dd4480839106f21fd21c8d36b156a1d8c3b78f430e5a4aac07d91f11135007e1708299003e005c00e837506f20e4407d8023018a0b4c1628d53026e0fd40c8877a8723158c1bc87f90a5e1a4c066936b05e20bd40c3878b07ea1aa4373866f117a0e443864563858e107406681530d0e0dd4297860b087e1a4c166936b05e20bd43e68d93103a207c37388110ac603ec40685410ba1158e3438d470ece1d8c3cd8773012a14d41c842e1819a0bc417a82e1125624840a9841d122e1b9c45f80c926d61f1a170d3830ac6247c17088230f9b03249b58fa085c334049b5920f0ede1cb417045af8992132c7904563a7060b34066843f0c16158c3ea88ed0ee61e242d746d386fe46c22d7c8ed1a91158e9c180cd26d6158c2d783770da614ec29e889502a6107407d88b50f8f0a3488a46d3a706182c21f82cd26d61074225882d0ec517463b98eb48b5f182c21f82cd019a054c20e87d10b6616bc3b98763270d16be29d853d0fda3b443ec45638246182c1668189224e03349b592cf0ec61d640c4843f0c42107420083ff07061b4c3e385630b661dcc29d853d11fe3b4444b4563a6d64b3c3b4878f0ec6062417288a70ee6158c5fa85af09ee132c2e88f21262a419407d88888da74dac967876f0ec6062417882f50f9a229c3b985ad07ba03dc36980ad015e1ffa453c53b0a7a1ffe45a8ed111111f369b592cf0ece1e6c8e680c88c1314ec2a088a2877f0bc417a85b10b662442066c92f087a1f343b180cd270624d430487ff077e20b63b985ad02b34dac17882f502b10efe1df8923125e10749b58eb1077e248c30588d90c0a0ae449e47ff85960b4407d88a68f9b24bc1df8923083a03349c187c9a6d6112a1dfc3bf26de20b21dfc92f260624f417a82f3204e236430382cd019a24d43049383087a4dac1788f8d0ec61dcc2d681598d521e2a066c92f0f924dac17282f305ea155c0ac90272606236449e8681077e10d441681851f1a047c3b1900b235e1c5c0669048877f24bc0ac9303127a10a423c84670b560bd4179936b05e210449b28eae82b30dd448587ff01f6229c2a082d112460efc49e8605125e1a040ac841d26d611e423385ab1d5e10f417882f508961aa43e687628fff0efc49e892f26d63cdc1bc87fe877f05644978923083a0dd4485936b05de0bcc297835d06f2022457f87fe82b3248c0ac80c9125e10749b58f8282b324bc491841d06ea242c9b5847908ce16ac49e843b0c0a0de43ff88c1224a24643b3876306fe1d4c3ac83ff02b20efa629c6811a8e3ebc84d48c185e20bd437388c10c0a24bc20e87ff224a1d8c3ac8c5307fe048c15d88d898a724bc8928763059e18143408375121624bc21e936b05de0bc417982f5072a314c1d183a11d4a3a8c1b087730b5a1aa2629d36b072a0dd4485892f087a0bbc17882f305ea314c35485ad0ee60d84697839f1a89314e17782f11a820e7c6964c4b9896314c1888c5ca15f13541479204a1471a1c89c508f859a0b4444650718d0a4a9a836c3111a210d9617882f50b620d92834cdeb1ae6088c7105065831249ca812c2f305ea1dcc76d860511e940266f58d73044232ca7f7c1891ef50d8e1b18f829e6f1a0479b4feb85e60bd43b98edb0c0a2234813889a9faf01ac6174fb1921e3b444554f6b82d21baa79dc0fb004622ac5818f3b12713b762a091e09dab0a348be4eb58ec6112a758cf830045392e2698f3a9c730ad401148678242219a3bac7d515d64dac47684cf0ee91f5617882f50b6216cc3ea48e5815e02b44724df386f2235a45ac2f105ea22d437388fe8fa30bc417a87d09b371a1c9b582f105ea177c86883658b660d92444c2f105ea222437388969b270bc417a85b10b664dfa6a9d36b0f15244648886e71171340e90687649a030b140114cd589ca07fa5a6c68f0d0624ca575c2cb05a203ec44f48fd86ee241447cc301205123d648f902711a523c6346856491db14ec29e88e5920a3b4444f48e182de0452464d06d255522ce29e890891231814341862a90d342bc5614867811e43fa415c82b1af5218e9328d7a90b7209c37987f8905737cc1108cba82eb05d433c48198922464a141c5c105051fa63f48d928f171e2c17a8e4b074234623f4cd9b062236a23e2c5cf21cd1e2e1778e2a8f0b44ac011476d804e122c1ad81ac8d571a048d7462785de0bc471c46098a7a14ec4858ed1114d144e334865f0bed0fee2589210872b0bbc17a8d031d6a354c1d08ed48723131c2ba4365918a1b9c48d4363883610b420f9384841b14449414141811e413a066c2250a7d03261618023804623f49b880fb1122050447080b50a8223c40668819030a4df421e80c905a20bc417a8121084211343b1874720521aac18080f711ca0de41ee88f50b7e) (ReplayFast.packedGroup 6 0x117e1df836102aa0b945a6801f26d60bd499b845f1266200c48d8939212e41947d8445f82aa4dac22f92230ff1117e0aa936b25561cac394876b0f1e2af449588ed22650efe172815526d611e4233847508de117a1b0c3bf06c1117e439888508523e0a1dfc01f09ca0bbc1788fd686c30b940aa936b06c20d8e911893286c305549b5836106c61fe21b0c01f09ca05541728b4d26d60bbc178818725561cac3b586c1157a23944ec80ce85e7145c86042e5877e0bcc00f869102aa4dac17a82e50ffa1fe499b84e506ea14bc0c5868f0fe21fb476e8fa90fb10b9600f82ef05e201ac1b0801f05ea4cdc1bb82f302aa4dac495890905ca245c0c5868f1dba228a1dfc155030e0bcc9b583bf244224aa1dfc52f003e13941dcc691249a15d21b0c4e5185d0bce1798155030e4dac910836086cb0dcc1bd436191ca05540c3868d2606247c1b080591fe50d8600f82f5266e24541bf82ef05e20bd46198e37062638a2179c15f0ff201ac172889f003e0bd499b891511da055417782f1185e131c47887930e9a23f2172d36b00d6189c00f869105de0bc405c9375204630bc1ab85f122f1057e0aa936b24450566050902c82ab1e1400f41538d22487207dc08f01cf081c65040cda63e49ba064c72f205e15ea05ac7110db5008e77d872e803f039c07d80b506ee008c981801f019a4dac4698815119e232c85187670ec61d4c3cd8747019237cc00f88d3019a1a1c9b5853b239a057c0aa40e781ce03ee163802281cf039c0118827003e20549818823083a4dac15c8eb081cf039c01193030192106c0118153019a1a249b58f830ff2219c48f40e780460074177800f05e6039c29780a506b9039e1bd8ed1016a007c066936b11a6235c3f08609111902d615e8023804624cc011801f05e60bd405a842311e902d606685990cfa008c1df8443003e4dac17982f511a62bac3ea9027123e181431587ab0f4a1e6c8128d4b0a82227c07d828d052222f4424825503863e42011d36b0ba210a40118f8301f5008e066868726d6174421483b90ece1e6c0ac847908ce16ac1b282e50bba008c165826b0ed60efc00f82f305ea02d4813825501ce0aec21d40e788860bbc17882f305ea3ae47658ed71d9e39cc24184ab06c2067407384fb0eed02d60c5936b02aa3b74446402386ca4dac06685d108520ee43b3879b00460b946a5402380460bd41b2936b019a174421483b90ece1e6c0ac868708f2119c2d5801f05de0b942ee80b51d4e117c0f18d0888bf0ad441f40b586ca0b9401181d9160602d2172c2f105ea1b9c00f80cd0b5a16c4466823584aa408205ac36504d60a4c066868726d6174421483b90ece1e6c0ac85dd077e0d7c2b1836504d61d8c3a38f430ed6110c23c84670b560bcc17a870f0e221b9439882e5204e117c7f58777016a1d54814860500ea0fec11a445f85ea0b445f3889b06fe2222172c01f019a0b943e1908f11ae1ddc26584c90c06180422f4365a6d603342e8842907721da43c787670f36007c1b288af0b66352c14680fb0046223458188d70f6a217a1b2d36b019a174421483b90ece1e6c2ef85b306ca352a2efc2f505e6409c9b580cd0ba210a41dc87650f2e056434385df117117460ac80cd26d60bd4179801f11ba409c493841d07721d9c3cd8d9b05e20d9446286e70ba10d961468e3882b34dac066859905ea0bcc00f88dd204e249c20e83b90ed21e3c23c84670b560bbc178815906f2200c2e886e7118a0d942ea8e908ba30efc23c84670b564dac17782f105ea246c1fa83011d390d961b292050d0e0a3479d4159a6d6033417a82f3003e23748138927083a0ee43b187470ece1e6c3a98687077e0d7c178893906f614ec0af891b02b21b9c33090c7118a473401143bf819a0efc2cc890f0da224ca1dfc01f019a0bcc17a85d1077e234c57587d512660dd4813867d1256247c47684cf087e181478143bf8ba20efc368ced1019a4dac455837706ea200c49c8609899e4aca1dfc0cd0d0e1744768936b05e60bd421483b90ece1da43cd878f0c120dd43689027077e4c3c49046d1803e033446b92a9111918269b580cd08520ee43b287970d0e177e302862a8ba3007c066936b05e60bd448788cb120a19f48138429077224043b286051f550ee6343844a85c316cc14685de82ab0bc417a88cd0dce22ba0a9c01f057a217a00fc01f02aa03340a988270b321b4433e860705c2484c315815182a23bc2170c155019a054c413839501f620341038808803f054c1dc908b05c2247c211801e85c303340a9867d0c0e4dac2cc842905c10ee620d8435019a054c1dc801e8ac7182445988948773106c30385990cfa4dac170c62b05c21eba1cac6070316484a00fc153019a1664303847908ce007c2d582ef05e21f5448f843f02460e541ff9007077224ac1ba89050ac60d8475183a11a81158e33e8607059a1dcc3d291be8773166433e8774872b166433e860723a10e4636987510eb50b863b5844a82a7055400f80cd05e20bd441882e10dce246c499815326de249a170c01f02aa20c49b7801f1266007c493843f118a055441882e1019a0d941668687083a0e443b1876f0ee60e5439680fb051a3b821cac56311550e4634387c885c30bcc17a85ff0c162cd4493415588f2119c00f85ab019a4dac17982f505c20e444998687030a)) (q (ReplayFast.packedGroup 6 0x13940fe842908a107f60cf81a10ed21afc0fe8f3c858b23c441482c5058223ca162c929120e0b1449b88d5885241ca162c29d058a0afc47988d510ee42ac1038bf891e30a743fd8929120e23c449b88fd11e6240691190ab0e561b043a6872f11ff0c5c81448fd853a0ae443b88d511eb023c9b448f1a14e023c43b48ed861e3382472cfcf0fbd23767e788d091b3015489f48d7811e3b0a469c8a5029d0216042850d043503060608020919f06247cd48cd8aea232e33786630be9231623e879909cd23061f09222917f3f046a4415589720552313c4bb25750076313801c801f003c8cf459d801e167245ec00f19b522e6007908c916b003c99248b3801e3b02457c00f260122ae00792fe9153003c98348a7801e2c12452c00f20cd228e00792869143003c947489f801e4b422ddc00f0b75227600792f29137003c7714899801e3e6244bc00f23e9225600792149127003c8204891801e3f72447c00f2469071e00781c68ddb003c376488d801e44da3d0c00f0f41222e00791449113003c5734127801e049a443c00f145522160078ec490db003c81d4867801e3e9242fc00f1f251eee00787ba90b7003c7a64855801e3cfa429c00f1df121260078ef68043003c010447d801e11f241fc4cf15e9115e31284568d4f1a9c890483185862202416c60310b12076268872690230a7410388ad103a0aec09a82b5101e22dc40888b0904f088c1138c8c903f31d440f8d5e904731d440fc2251ab1207645682bd1185155607185790aa920566dc8221193920460c18427264208945c5480d833e068c60e417582e605d23f0c1850fc11aae0c286aa901714f447848098b6642ba401c18725dd0f0e9308c20847708ec1e1458b8b1646723ffc5492019034607680d08ffb18448dc4257890a4be208cc0ff0231041608282568ff31a3c91c47f580f642723f8c00f045a0a747d147ed8312463a3f0c68120150f0e28383c287cb0f9476e47dd8cfa46423ecc58316a902563448094819b03346ad8d7303c230523ebc2c110c11f562978df88fa3122428c47cd9ac236c40ee806d184d1f26091905a8dff067c0d18d608cbb067c0d0925884f31c0437f816304f21972316c8c7023e205a0a8c6070d0618b40a890428f8f1f2421687c68f93208420f88248f8f109c48e47c38bfe181430391ec84f71c8c7a1872b05a202b40c3857b04f6058a3c5c6832556455c3e5436185420d841514283834a068414147859df645623bac18320851d6e409808f0fbd1d4623484af88e213aa1b0c209095d0a761b081a1034645bc14e471b82064bd2368c19f0036068c00687dc853b0d84368871b06f509de14e827504ee3d4a38dc1a103463bb2388c68325551c3e0578ac48de7374c74c81df1b191b560d281a322a91b4e369891d084a2092369c42b083a2082368c0c30aa63aca313c7510f390e462dc839086c31b44313880b10aa0d84447837906ea1f5c44e8893011e1a3c0578ec28da3189c40586d510aa0d84447819f034622847fb87290f1e1b44449853b041a48a2368c85506c2223c313880b11421b4436a86d306ee1f5a369cff70e521e3c346819f03461bcc1908df90a221582368c89d0da60d84910888e8c4f0b1c36886d50c4e2264373c4352381189e454862711520d84373888e8da30d8436846e78da61b9c2888b8a8dcf215436a819f034637e2368c6d1026a0b2236ac361111e227436a86cb0e4a42aa36ac6d5113a202c0449129113204d4445842b23551b561638361111e02843eb808911521a0c955872b0d82227455b889306ea21543eb8f0d11411b4e1b0888f03162272368c8a911320d84447889d083e41ca313c41f1139180e0d281a11f211806213889086c306940d083611f22221a1b0d12b114a064486288a10d0a0d8415a888b058622a430388550a2e18a43d2871708d211dc29982c11c420ad444581a110162b0c1368dca86c3164c0d2819f04d104d609a83608bbf1a2456245d1830a10b4944402380462af2115c1230c160a8c11586f70e3516c625c81f51ef1158e1e2907a8abf17a42f7867889f715ac2b892dc89974d3c3de44838a923b4a23ccd7b072e35e223acd192646346a237c5bd0989119e01d806c88bf003c30b861b1dc50efe25886d4877b1094217842b15f90d8e0c28183030225ea1b0c1a50346187415942f5830606043f242f182ee0452177c3191ced007e66783111999003e177800f05e2103400f8d530be2003c17782f51d210c0639482dc85cb31041888c4485970c4c18f8e8682bf04047b9415583ea13aa00ec5b90da5005e2b78c2e801f0c040af836105960b940aa801f002e007423a800f10922d3414588bd1bae279c08082551d4e08747f1806d0ff23dcc02f885a8603057c16582e502aa007c00b801d08ea0bbc00782f105ea4cdc4248915051622f42d289e7057a3a9c10e8ed11fc6241403687f90602017c6238c57073e313a1b0c47908ce11d42378872859711e4233847508de0b2c0af887285970b2c1b1846705ca11bc275815f02aa007c424828b117a0bce2e081528597119c17284750c4214cc0af81550d06119c23784eb0596007c17882f5109224ac99b84d311da145c48a8ed90abe2fec7668789077a4092172c46708ea0bbc17882e506c214cc1df845f06c6057c495806b05e50d8e0aa936b06c5) (ReplayFast.packedGroup 6 0xaf43ef811f05861f4c14f829d040e1f940c182d1034a06840d181430fb6058c6d98b7d04e1058e14e82d10342068c118826f02c508c60d081a316de09b45bf414381ce07bc40082c70f960af43ef811f05861f4c14f87e503060a7416881a503420a2414087ef01ee11040b140e783de0a7405681430036003413b82c3057a0b1c052827501ce201c4098207086e4aac3918f430e2e08c48598653104240f408e9002886f0b1c34788248467081c05687010e561b4a073c6fd03de09dc16182bd058e006c00680a504ea09e414e80ad08f611a423b847101ce217408f84370e021c7439592ab05ba19243268689054208cc43e826d0506216221bc2c3058e09e40a186c106ea21dc3468ff70e521e3c14e853d015a067c0d0856523d6033a073c6fd03de09dc16182bd058e006c00680a504ea039c35e84370e551af685588d0886f0a7405686c10f4601648ef40e7811e09dc163801b001a029414e81a301cd09d613c829d015a0b440d281a1034607f43168817118e023c103829f163e328c646816304ea03dc14088b084f3061c0c0881684ef07bc13b8187030223ec160882e84ef07bc44086fd08d211dc13b88db026a0aec15a8437124a20bc440808f11f60a7405686bd0f46016438c872b0d9e09e238cc19f03424aac3448cd512751af6492882f1102023c35e86cb04f344a4498427783de22040a18279023e20bc160837504ed1b4e118864d255509de47d893704ee3fd213cc29d040e02b414f8279087a24c213cc29d05a206940d0816301ee09e414088c284f306840d1827904df09bc13a8db4853f0a7410387010e3a09ee1188653207909e614e82d1034a06840d1829f1b661c74138c16304e237f213bc93104f6488a0fec83110c107be0a1829d06ea07f43fd87f70a7a07bc0c587950a2e1f4a0fec62103fa06240c3818104f21b4a0fec29d015a18840cf846908ee068c13b89290d0214cc43b870310520b0447981fd203d1c0e04790a484ef19fc14e853d015a0b4423d846908ee11c43818873078210f443e828310b21c64380871d0e563d641198ff510c20b0415a880710ba047c13b8ac28e330a74056876b0d822ad406783df00b2045a381c46908ee1884299867f053a067c0d1851703fa3d3a37ec835053a06940d081a30c0620ec37e8805057620f41038db11bd209b46f546fd8c0620ec3818851106a1f3c14e81a5003606840d1800d0272023c05286fd056a20f41038ca3191a09b46524703906a1f3c14e801b0346003415e82c7107a029407d88048dfb04e4310884105924c8409a88448dab0a743e781bb0fb51b4e0c488ee8da318448c346cd844a36ba21bc5330da10fe60c0808f202909ee13d829c8573063495a427984f224a215bc68b0ac90a6e05688ce8287444c0a141ef853a1f940f787cb209a1da43c787b50fa509ee39587290d821e3c3978321101509e614e8931104a0adc46e886e83fb02246fc41ef853a0adc47287d282870a7413c80ad03de07f414d8143031209ec40d8817244642ac39586c10e9a23fc067427b83120a7413d82bf011e413c35f87690e52413485588fb118e184c8f6427b884209ec839886082870a7443788d1104a023c09a8181209e247435e81210d961b4c0a1429b84f207bc0fe829d053621bc4688825011e04d415c8181209e247449886bd02421f1c162c6cb25b50a6e00d81fd001a029413c81ef033e068c0c4829b100e204c09a82b9104220bc10690d28537062414e829b057e023c82786bf0ed2413416282c311b50b1609a82b912490afe42e813510d50a6e13d82b510b909ee0c4829d011e1b34827427983de07f43e587f70fbe04d43f98421056a41cc3f241ef803607f400680a5053a0afc14d827b04f221bc4128207246207ba13cc29d032a09e410388070f82414213cc29d1e9609e438042bf83fa0a743e587eb0fee1f4c0c2811f040e3d2c38086fd0ed61c6481e86490856114214dc1fd053a0a6c481886f104a081c0c0808f1e9640bc827429b853a02b400d81fd001a029414d82bf1036237c432868f11ad0afe14e82bf1202218215fc29d040e4d8c7a5808f1e863fb440b429b853a0b0c13d882f11ea220213dc29d0346206c07d886483fb0b040fe4279853a1a040c4876b0d821d3455a88ff1e7907f6162829d03fa1fac3fb87e5215641cc395874d0eaa0ca413c8429100109e614e82bf086e1f7c3e990b10fe507f614e81fd04f209ec4988903057e23444378207251a3d2c19486fd086e1c64859891c84f70a740cf81a30d1e407c044827b121a1f54432427b92020a7213cc29d11be23ec15f88c710c2081c9468f4b06521bf421b8719216623a20fec29d034a06840fe827903121a0446a88df11620a241f288e284f30a740d281a111de240c45d868305124aac489872b0e9a23e20fec29d05a207f447789030d06110c2a0901f25561cac39187250d821d347a187970e5e1d547a592d700b2211c13c88d10daa04d443785ff123a08943b9909b07f209ea13cc19f03423b6c2d98cd5125907f646a8189053a237c0fe88c7026a21844748abf21a61d8c3b48f430d7e3d2c1128ab683fb0a742a087c30d02062421e80ad05a206940d081a30e0623dc0fe884103764b5c6d88dbb053609e2381c29d0a821f0c340843d05a216cc3d9870323e221820fec6810312))) (q (q (ReplayFast.packedGroup 6 0x1dd6849917a835322bc20841978f0e06a2022c045032d1d6e91e8e3e8eaf35f46fa82231cbd1d56247915c8e7728c471047258a0646da38cc22709ee3aaa385c4f70e751bfe6bb8def044232da36ac6d50dfe338c1108e048dff088c1138ca8867b142419e440f881e05d237ec9e709da12d43de46e9915e105a22fc2d508be067236acc7f1b3e08946b346d39ad632141128daa8d9f04c4096802087a70f4c83b46bd8a7a3522069c18d024e05f4069814e8d4f05a4815469f85ae04040be46838d2e13947d440b7817a02dc1bd46798d0e062402f934a8ce30b64081818d0ef6044403488a48ccb063c05c817c8c9b0abc0be462d8072128a313c5bf07e617da222c4450c4e35341d88d308c4f0e641cd8d3a888b1d5c6aa427d81ba03540808dd702fa1e84222827d024e020409b4601810205f22c0c5ab0b1215fc2c0856d0ae606722c4d25d0b5515f624581aa827f04fc46c455f827e189a2a8c13f118913ee09f84fa8a3f04fc2af44ff827e13fa205c13f081512c609f935088f704fc85e427d827e09f222cc13f0a3d112609f91fa854f04fc1534447827e1542222c13f1c0510de09f922e860304fc97142fb827e4ae217ac13f23450b7609f92e4857f04fc96e429f827e4af2144c13f19bd09e609f8fcc84ef04fc9784275827e453a138c13f0b1109be09f90ce809304fc024423d827e08f212cc13f0f31094609f8f74849704fc42d4209827e3c3a0f7c13f1e65067609f867882fb04fc0be417b8cfa46f20a8c2a504aa2f820a1c2bd0b5504fe09f81430892111c7be8bb503de19943388b3117420c447cb85f517d60e845e7413f82863df409f81510892111c5da81ef05f605ec5eb83b7168105ee5d681ef05ce3df40bd84470ce2111422483b7073e2ce458d8b4b041241747bb838b033a0a1423980e1003216c419e8b2b168a011413680730d4d08ce02581f5201d07be0f78b88846311b423284ea845f12c43b84209888e11142be41fd8a763d120a8c15106aa2e720f7c151069a2e720cac49b03290776111879e837712e427541958a06190c299416d8dc620620a8c151073a2cc20a8c15117d606540b68bc0832b44240a8416d87662d2a0b1c41d084610944f4852f13c905460a883b5073a0ecc5f490fb179505465ad839b07622d2c87d8b3c828705b40bd8114827f17c47cb41358852107454540fb802201b2073c66f0cc6153c2a580c7801a17da058d1ad038609640d981b5020a221445c40918b7246c200dc5270a5a11f200ac5290a6216ea006c5a70b3e11f2002c0b1000a039c0cf801b0342068c0068091002a031c15a82c1102602943ad80fb2151005600281d9002a067c0d081a3001a1f32063c091000a0a740cf81a1018e08846ad81bb0c062042063c091016200140cf801b0342068c00680c70576029463c80fb991e076c80440c7853a068446386031d8e22b2048c0b101ce0244440885d057e0aec15a880704f2218421381210d061e2c464872b0e4a1c843cb8fb507461802058c1a3053a001407380b10036003409c80a501f6024414c82c90342031c0dd912b1b7a0a3c43d40c783460a7407380b10036003409c80a501f620b2058c005053a067c0d081a30162031c1038db11ac2076c6f540c78fae201a058c00501ce04fc14e80ad030e04d404480c70d7e1b0439482330e2202c209fc29d033e068c02c81430376077409f4143833e06849378d5a826b001414e81a1034604d46d882071d8e20b209ac005053a067c0d181bb026a04fe6b08207105904d6002829d0376039c0c3809103b60b74391871705320b6c164829d033e068c301882d1186081c10690b302a222dc20d91c081cf039c0488801053a067c00d81a3001a1f4c10387df026a0aec15a87f30f9602943f28605084e08343ba40e7800a07640d081a3027d02460488005053a06840d182bd058e201c40982071b6206ec301880e812300140cf801b0342003409c82c3057a029417a8091023e18b43ef885d0eb6039c8548c8f0d7e076c1804091800a076414e81a103460af404887d30fbe081c09fcdb10c061b52048c62105860af404886c1003604e400680a5000a0a740cf81a1034602b407380fb027e058c0a18d5a82c7188405887231e860a7405681a102c608bc2bd82090a7a400443b852f1b95058e14e8143837620b209fcc79202e323a073c29d015a006c09c800d014a00140cf81a110ba1d6c85487a303ba323a048c01b027200340528005053a067c0d0872b012202b405890a9011e0a7c64788c703b60b72058c1fd05ba0a2c41640918e561c7414e87d30fca02443ef4005853a07bc073880105860af416387e50fbe1f2c3e98183023e001438e872b01233f5481e400581ce07bc40082bd0fbe1b3c04880050496180c3ed409181ce07bc40087d3053a0af43ef8207034a068c6f44005832a039c0f788010fa60b1c3e581a3033e06943df801b001a029416187e503060a7415e87df040e047c0a180b3016204fc04880050e161ba434f86d90342058c11890e9035e1164128826f19a209b46dc426f81ce07bc40087d3053a0af43ef82070346190c6fd423181ce07bc40087d3053a0af43ef82070dfd058e0cf81a1034614441138d59101a09b422d81c0827f31dc651813f0062038c91d869f195e1b6492a414381ce07bc40082c70f96) (ReplayFast.packedGroup 6 0x3e2f2800e916308dc45841dd89160772170c68905c120fe342883e9123172c44847bb8bca1eea50eca1d170519960c28f3885b30b64332401b80362d761bc80048bcb179400245258a5614941bc800508f909460dc825096b711048424af38d0a2bca2cbc6850b2d2d561138eaa910f47544434b4d99e2342c1108c66969735d47188227196915e66788d1f044e319a0cdc57903352cf659e8d23072e39e2479c379000a23ca5a2cdbf03b635d259ec393075a3492570c0d104d103ee00480fa945745a43408ae090df0e744378eac8cfb19f481f48b5967a3a12076c0ed02f9031e26c8697116a031a50ec34903b62d724e9c6970be9271e4e9828f138d285e08190930ce628aa505ca1714160a3450e48f390be23ca435cf8910d63aa42224b4184de12c2433c6811a0611422dbc52b0d26219c42a85b6877313945b8889f07712cf61888e9481bb037406a817c90c321840ce48bd8d2e22f259cc5491f892cd613482bd04c104a6095812891af0fac1f78a8e82eb415c54741738ea60242094c17302ea04a446b4b3184de0e3a444c12d11111dd61ef8774965749c453c828b14b52ac616a8ab086970d2c2874b219b123a4c0f58c42963f172c1fa4937914a24da44fc89f0b7a054a3e0c5430a8a1f0258dc1b903a209461a482508e93292c52b8a810e9229ea582c42315112ac636787b4946b22a420941639562058c2148a3495ff49e493d485382de021c4294af5871a3eea575c49b0b552b9e3408fb2958b0aec797843a8ebb41643ae4abf846a0b224d4c42b085226a2558c163077a2782545ca21147228644d18689246d042e2e5810b23aa458423e4a31857e16aa515c30125d611f2513c5c70989077e6e88d8503be39fa50ac1e303d235720e9c54903a5278e70a8e1d073238624eccd83044237ea4ceccb51aea08846f64999934e2664146899c939b10744f14815902a357a49ec46108d647bc0db493b8446089c65649399fca17d249bc6cf059124d6230846d0b5524ce2858218877f01cc17483be9263142c0ce492f8bd61a5c0d184a508be1164285912e925b1a5c45e874f0aea17d4495c543001924a664382251ad91f1e51d9223144d04fe09f87c702f90a7e3ea8ce7053d249e5908ba3044e2d72492c2d5054a08241344923860e0c2423090f491b3098c46c464d85ae1932490cda903da3062326c10b0c9a3c5a48fca15144e0a34520491d99a224741128d62923b31ec1118ca49237098c1424919a47e38c248bc75b218248fc1899232922b4b9c10c4913997e32d41888cb6922330546bb83131ae9243e6bf8d77062235d2484d0471211243668e906d1a25242e97581d692132dec85b8b20920f37b465a82251c611bb60cf86ec895312a425684ab06163702482cdeb1c4208946594903806633c2480c48b184523fe872837291fb171481048fba3e60b2247cc08122fd02ee16c82450482116405d909c91ef44f408b42899efe1bac144415184d2054416448f58032085a479c50f08f923c6040821c91df124c46d489989323d1a2f1c6850bc5186e8ef8617813e026c44c448d891a12448b58dae85f7125431982fa85670acc30b861a851312e414448ed89264b5494f863f0c6a0bea474c2550591239633786630bed219616a819d03df07bc4324805900a1122471c6931e01237e21689cc91bb081c558488f911e0b2246dc4ff0a65231628588c491b318748c248d789fe187a468c6930ae9223e13182b3026204b444748cd8a6214a42e248c988ee11a429948c79e2e41ea462c2ad0431230e16e8f7091771a5c46648b9827e0c32320c6370c8122c68798169116122de8d48388916341e42358288915b121488d48a7886a3d72440c5c5033921f602781d48faf00443eb487390e6301418f922490f711b47b848778d2209da439ccd319b20c64601486f87661112435c445076e3e22432c61708f91f5e00387d690c316dc2e3847c8e3f1c7c048485d92e60a344bd485b883e314a42cc85919a60c5466c4859863623b2428c8511b1e0c546ca485186360c3c6ce484788462b42422c10707e9210620e842915a920f62ce88ca907743b4287461b8c3611f212fc25f056618741c4483187420edc672482f85ba20b61378f70905331ac639839f18d91906320819c904b20941d983b51d01209673e83b71d2d20861d88d289037157c18545c98b9234dc60983131a7d17262e4831f062230422e4cc0f063234b22e2c5c90b8a11f220bc8a9082d205e23982608a1314240ce4813845a0a74152821110230034134480f8b6e3e02406cd851b160c446c3447b845a0a7411b820f08f52016155817c900318d431f819c8b1b163430f47fb86ea0c2a2a6c6a704890f4e2a682bb0439015602a83d28fef01f406247f3861245b41e68f2902f91fbe1e283088fd70c4474447e58b7617d2376c1b30dd91f7e24f910c8fb706e41a4827104fe13fc23e47d78026229a3eac6690cbe17d23e9c04d25da45023e7c18d0ef51f362dd824a88f7212423d47cb8c720afa3e3c3cd06111f0e1ba83068f83003446547bf96b217e424d85ba8f6b043c086817c8f6722940be47a38f46322423f8c868f4712142458cea8f3332ec18a8cb685eb2154323425b85aa096c17a80208f2b212478e478b949a29e44b48023151d1e1e4b1895f051a25a220ac8a90829)) (q (ReplayFast.packedGroup 6 0x27ec4f687851579180630092768d5722bc20c41e5822e0794861818d1efe1a9c3bd83f48bff20a44188da719b90bd64e3899883cb079429782f503ca17fc3498379000a4a4c2ba88971e4d17fe17a86f705ea08040f2841b022e0f7c17a885506f22c0c15e85ff0d551be6523902914dd1bde3a787bc8d5732145459279089a1d943658a0b235626622ffcf6f0ba3099c6544229885e268a0f2c2f50402045c1ef8b0310360de400292770ba214b429382ef18be0794642893c83cb080462f8511022e0f7c7b781e5138e023c7bf82288ba30bd458192770402045c1ef881b06f21d3c3de8c5f0d56079488589c70f96023c2169223130108a60d3878710ba17441148205123e23ec2ff86f7129a250c42d89448def061437b842d13111bde7c18ae71301174637b87290df21dac42e90ab12fe26042e88942938f271c148828b1391321662f8951011e266248fc2c90c3a247a42ec85d13191c0e0c48702923f3dfc47d46ab86f2045c4cc8951190a247c1ef808f0d551f2e0f287cb05920a947c8910b1f06271c0478971051e25fa40dc3571035215617a927690370bd410090c306f241bc17a88550d260dd4949881b185d2156581811707be0de404482f506ea21543a787bd24ee329449ec91f0d5726644a8927d06c61c0c0ad86aa90ab0bd47b78f4708c21fec61746fd8d0e45cc34385dc8603040c1804145828a354217ac2f523b23dca17ac5730ade2c0c30086a71e160bd437e82631f22099c24c811721863dfc49e8854995f29d4547828d14ad215642a8c5e927b18041bc85730ade2c0c3538f0b05ea1bf4133826319523e4424c811721863dfc49e885589b63c2c2b7856d0ae60de40028caf10aa06741fa8ccf878e3cc2657c379000a0b2443282b30cd202141ae8caf07e924f624c84ed12a2266425b893d011e3cac65b8313196932be1e3918a8dfb045c1ef90c3019a07e497486fd092a09a48db8df919451bf637e84ed18be09d44628df885eb0de4837856f06ea38041aa86a71e16045c1ef8f7f160615cc0028caf093222648f284db04ce098c15982f5059132be06681f925d232bc48b8ca28c03045c6878e150742386492583c506ea4c4204ac09513590bbe2e287bc80fb01f430042e5801645da051c0a3013a2122165c2ef05960b92666c8a31e4d32ee1e3840a872327bc50089f113f20e444fb4c2586f20014496413f86ea04fa44fc379000a227a3e5cc2503ca08943e54b218b7a2c8230fc2b10c3d292679e8a49019d32ce4fd905713e532be5998cad810a0d72654cc9d17ae078461e83b7181930fe61b8e3b062638b2604ccbf063e2ffa412cd1f1a1608946334821904a348c4108d2a894b1294498912e9337258c82b896485df39fc1778c3e90a705dc42947cb981207b40f08db68a4b1f2c317855f0a49265e4cb8207133532964fd894f13ea26548538a00994727cc91189fa901f43ac4074a03851a280a1adc48b06b606c2650c2dd0711327661681e11b7d32461ba8c32991f3e5437e4c5f9656317a646c4d3152502d614b80b5035d322e26c892b11c932262b784ee8c3f142c30f4c33a5da30ca623c321188d015602a8372990b27ec4ff89f31daa27ba641c103212a4bac0ea4c7f861a4adc8b14c7b896e0dca627c1a3189d28b61f583e314591d2e1ba89fb13de27dc4a7874b13e931ce1ba92de92a325444ac4c6d9ad2320c1128da498d7154c78280c32561317629f866498b727ec4fe89f525ee26525a0cb4102f930ce6288307229212fc1434bfd8aa62ff2590c5bf06191fee1bc906f0ff52486590892103d230ca5fec0c3048d07960f28bfd03da078464d4c57a1923cbc9044c5389724182627cc010019311624b81ba9887477437d4c41987630541138bfe8d9b322c3668d6e9803141c285820883cb333c60081e519210abe15781369867079c62d43d584923c5a029cf151de60f541eb84c100a5309e28b85609847125c93649cd877a10a44e647e188e61f824f5c9eb1471052e0a5830c898b15241bc80050a4e006c2e281cd0989301667e8d9890df2a9c5688acd003a2aba435c9b9023e299a428cbcb0361052e7af855e8293052c0a3817c828b18cc13a40ed829205140be40e981d203b2222c86b088a0ed443747e990a21fa2333c6730cce17d25b7cb6f1809308624d84ff0c5e14ca5a0c40f168130767f48e5c98330a946fc4c138d2217d2608ce1b1c2a14261d68d0e8a0b14142844b7b96f600cc0178c66981f22147694bcb806a2f2a5b7c4d516de2b72602cb6f1445300e34887e491030b5c4404bf99ee23eea5f0cbe117d738bc93a8e6484c30edc596421f855e087c1304b89971207a494b4be98a16147a5f3cfbd1eda3c125b8c03516e12f860f18bd79b7e33fc1db8dcc979f11ac23184ea91d323a41344bcb805a00c46354bc1809a459a5d6ce231747343c1db8e149743127417e4b9d99fe36fc1d08dc49717385468783a11c312e266ba8d79074233c21d3d2c1074e38ac1d88e54874f0eac1d38e2c88f311e46784b7fa64611d41d78e608fc3119429945d78fc226522e9c5d7244e387c2e98e228fc327ec50087e113e12df6442824496f732d40158d1096e300bc63c4b6f89a6133c51248a78576229a121ce150636387a05ccfc700963cb405c824281b7036c400445f8d2e117a178c16905e1) (ReplayFast.packedGroup 6 0x45ec72b419388c2075492c935721ae386c0c982c318bd199e04d922c8ca3026c08b461b933e281c4cc8a2e8bc7157c18644af9f1e178a130c261175111de0208268886f2dbc43088f084fb23246fc40b9923a22240f181e9103d026e04d806b00ce063c06a80b9227a18b47c581b708ca10dc1f9866704f910de04d83f500d6019c05c81b708ca03540cf8f8b0c5a44f40868f31078a19b406dc18f0f422cc205cc09b01aa0434035818f06f202e47e884ef0be208c41f980db1f8e09f64168f3081b7279c06d8b2d03fb2e14098c3b71751036e57080dc8173026c06a810d00d6019c031818f03fa0fcc89580db026206847e38ab10f4202e421b827d08ee2e245c544778b8244ac7f28c1311d109f64f989fb13ee27c44fc818b224d04c61ef925913e626547d089fa81b7026c0fe912b01b2043445e80dd08ee068409880b904fa17046fc80db157d11de04d81fd24b2019c06c810d117a03742468379095e068c23b8469034a37e491d8532895f043406c88bd07e60354035818f0f4210dc798861b21aa12ba30dc5a5134107f604d806b03fa186c1698fc70ca1186e1bb861a8ca30de43258add18be387a30dc09b06f201ac0fe864b07ea043432880dd01aa186a328c37924b2316a0fec09b07ea04340fe90c70cc20b0c03380d9117a037424680d5031e0de41bb865103424bb409887a107ba02e490488388ca322f481988051bf20d4c5c792a083fb0ddc04d806701b2043445e80dd091a0fd406a806b031e0de40fe861b83424bb409887a10172185e7ef8f1683fb0fd41ef925915ba185c2068a1305ea23ec7d0842b143e2dbc0fe4617917a1f4c8b683c50ca23cc46fc8643126912361a78efd1bf2118c47c409ba4a60fcc06f8351091a026c44c89228137123430b809b01bd185e24680df14ca186c41a86168c37037c1a8925307e630bc05f89c708d62ccc1ab891924b60c7c92044afa5421f6494a448d8c36037a214d2ed185d027e573842b085226fa04dc18f06f2026c04f8617233612ba08dc48d02352bb652e828f152d2b9e548842f13712b8e2f884ee832728044fd899513ee064c4fc4add98a2279c1fa4ac584ca0aca545c28d14dd297e54684cf151d282e09f83dc88e303fc995830d08e22252240ce7b09023af42438eba890311fc2408ebe93d7347418f8c0c92470ddc4918c2e939b459c61749c9a0f630ba4e3c377060d26a60c781148c97192c8b249a383b63762325c64b191905be0b7835c8cbf41ec1238bfd23fd03a6334865f1841020616b869f01d2020240bd07b03fd0a961528817236d24ee32e8834855f1214240847f1b5d020604082ae92532bb47b6821d0c321042393c4cf0e4d218626a84d310c123c682b89ea91133824494893b1c11087e0be80e9043d0b664ff89fb07e2328a05cc06b1e5a3de405c82d908d623c2098c1311111266629e8bf0932705dc07980bc818303044c64989844632c246fc8df23ed25c68e38d7e929b29c45298a73003a297a4a2cfbf10fa090248bc11f122d0e564b0896512c625ac1ca896888ab38cc6888e0b08aa35d2173c2e705d23a6a49ec43d0882110c5714229935208a451d41d784a2075a497c0f302ca04521c9c39319e9249e1788fbe8b7716ec4e948a786a60d0c20946378c6e229a144c2330511087e040821e8bcb17945be425f871a097a058c5e50161247e3458e4a9213027485a48bd9212249a458c17111611fce23888bc8ca301343f943618ca20d8213ec27d13cd0bee31e82fa8513430c14443d387a647f212dc1a504b51f6e0d287da8b0312542c04917859e2d6a47dd10b24f9097e077825e86cb27341b247718a6e14e43b848538b8a214a0cbc02d032d22ae52390571495003e94f87e1001d227e7728e8091270f1c355485390a6224a430cb0120ae2b7209fc661027d217653284e90199216e0c491ba90ab04042e28892908f0a4414789708d5b37d43568e4288cf012c233447596fe11d472d83b51ca9013e7798f05009d20c67268d1b074639822cdce41062239921e4c3c9078e2d020d5c59b035520a605685de903739049528c3c8f97302465a4601a1ca3ef430040bfa56e02fc06183088f874a6c72e46018c024bb4230918c8f0b22ac849474b948228e421689a6805300a40198c0a8ce70d0c78246019f7a4bb43dd92a3047d073e3f88f06809f1b5c0e78fc5009e0dca2e8c4cf259503062168992817b02f406043ef87d60fbc1f18af0853f040c1ec8661053d108e4238ada86cb27a421189e085ab0d0c1b2429f8cd219bc43041e58312412a0b7c0ef1f0d058e640807518ed04fe334866f0ce6218205dc0bb03ca045c300889f02c62c0c164818d1ee605bc0bb8179027e30ba0b1c0bb0c0208041bc835703ca0ad416a889f022e0fcc1ef85d1000a1f0434b8557194630bc14f82bb05aa17a4133851f1e5e2b14156935f02c62d344ce83a11c990a7e1ba829e8c03079405d8c248ba318042e880cc817715bc0f284e5022e17c41f986970ada02ec7a490c30016230c79840bb960615b43c281e509ca045c2f583f307be137c26c89e706f2001406680bb0496249c65140bb8bd60de4002845f09be136427280bb08b2249c3a540bb87be22bc1c88df9017624ca3c2c1e509ca045c1f983df09b20de404488990ada1f0c58180cd125e3bb448b89f3129e))))) (q (q (q (ReplayFast.packedGroup 6 0xf5e1ec83d7097e0c2a491d3531df9234e0c688d28d87033c36182b68c3f29d4548861f14cd242e4d18d9491e309a48c490c88e9b12643a648ef80c6253a385c06312b9036e0398b0b0e1613dc113841d084e036a464c03b00d9227e22c8116913b1f5c036489986823c1237fc99d12e20c4437f487783f609449054869963a2cb2430c0410b991f6e78b87db18a1217e2498c8e850b05dc142887c909f473c63d84e685034394485410982120a021cdc39b113e3a5a1cdc39b1d1e0e7c73e439b9dca0e6c73c483f813a008241cc6970bed20d66be8cbd044e397a09ac135160a2a4240fc47d100f072417747a189264a7c3d084e68fff480424a858310bd0e961d283b3075a39521d2cd19074a346a170c2e119ed1f4e031800501451ae678f80730d711e862f985eb11dd097e1c4825f08e641e23c0ca1503bd0e3e454838e8ee71afc77a43318d0e0fc402f9030812f3c6437086b70db21cc401684f700e60cc4800809707ee44623a8c4a1007d1d360f981ba8e2312dc350c49521f11a7e2778f9501751a6e031929c8cdb07d4333c04b0bf9197e025806c8107020c3da465d806e460407d80d704f117ee303901086071a84181456991424a4a2a3c65f1e09150e01b80d904f114ae323849d0c1e1834459449d8faa191a20ec02d21be170a1f4c02d004e2ffa1f2c69b1f5101560bb8054874f127424d839386a60e9a170c2e1075a0e4a170cd91072e33ca167c495033a228c51841c382423f220acd08906f502564dc83eb0129049e0e187ff020a3dac03487f0812b02544dd8b03024d02560ac82c3059e26b44df8063128206248d3876f0e5a1d8c7a1868b087a0fa44da85cb18a20f940dc809505c2026432b857b135502564df82cf135a0fa44da91b3135e181c3458063128206248d3876f0e5a0f940c88f1704920b5c04a89bd0ec61c5c4ca904b0cda26ac4d980c3054204743bd43e9937e02544de8063128206248d387670f36166441f42e1856a42044d7865d1db50b3e4df8095137a018c4a08189234e1d9c3cd8063128206242cc921305c2181c4d882b5135d025603189410312469c3b7872d0d16025495589b0812b0b0c03189410312469c3b187590ede1cb404a89ad0ece1d4c4df82b5135e181c4df8191059e1d64345843d135e480c4da85b90f021dcc17f853d0a7626ac4d98f0506520ccc4db89dd26b5025604a912b07c902566eb809510ee184c30889af136e482420e879d266e26d21f2c9b100c6250438889be815f21dc306860f11660bca04ac0af137a02541f889b8812b26e41f289bb0a9226ac2a389b306f2250405789bd0a6a19bc3438ab5221e1d9c3b1879b1e861d1c2bd9029160606e418c89b10f7a02521f2c0af137a14d43378d490f261dac3a680631282199c1f49131136a0bfc84983df259e26e2057c9b9100e02bc20d83e51376027c2a285430cd6198c2ce92cd0a5615a43f243e580c625040c486630a6a19bc40383e507d619d426385fb0bea0fcc44e89b5212e26ca1f2c09f015f018c4a086630a6a19bc40380af13762fd42638d970bea0fcc4da90971366153c2a5800c815f02bc347912b136102be03189410a8e26cc05785491356062429a866f07ca452c4da82ff238519b63458fd315e5199e4d98547137614d44dc81890781197629e89aa8ca31a1c3408a968c5b3194638822318c1187e4349156891f486440541ab891e06aa2c4c4950b11186e09e81968bc33fc440b400980220024036c06300d917360f981f70175170e01681ac8b6f16dc2a982bd23d116de1ba910c8b2317c42c045878686013a246c00b002601b223fc56b0b6d008e5218a530046257a23cc047018911c61e28a26860b0c141ed433d863a0cf2234c34f185d10261e383bb82e2264a19ec30f18a90b4e9348e3084fb38cc61e831f1cc907f6330859083271a1c0c941c18a7a17820cfc50b0435064e3458a92831f195c8814175918a08ec0ce41599372049e91189b081bf05d453c40dd8ffa4a7c37440d584e2187c0ce40d393d63442050c48708fe399204dc4ad038101ae368833d0c8d019e1e784bf0b0e1732031c06302f2063c08a809b01420eec03583df00c60b4c5968067143a22f465140678c5a01040fe40638136028406980630136063c1bc875104622f3c27780df00ce035409380dd1ffa1ed434f85b103260aec1638495001a179c2f691e30bca067410c8f5f08122252069c1590135018e04d80a107760354035806700c6026c0c7837901a60aec163819f024e1ed406e869f0ef648b427e8ef32282447c238419f8346067c13e893a81a7026c17e834d08d20e1c06943bb81be028404d415581fa045208ccb3d1a4d036e2458fff1615026e04d80db02f226a206dc09b031e0de4328806700d6036406a8119098e3f4427782310ea2173c06d930b105a3d2424684950bce17b40aa91e30bca06746108b7b08f230445ce8d3903b6495436f8713052e439c132861b1c1e38341dd8e10891b19440358119013603541bc84ef032701ac0c783790ea208c406d882d1fa23eea06dc10301b64cea08cc09b031e4a2c32893490ca20354035809b0232040c9629093217219842e190c701b6197442741198ca2035406c806b00ce026c08c818f06f2199c020834f1dfa0d3419f846508d2128441685f9146a064c34f848d0c96) (q (ReplayFast.packedGroup 6 0x2f6450f8be494872f5450f8bcc8ebf121c5848b6716ca0c642c18f71078a2d823a0cbdf17f6287c0208b6a88632e1c19f8b8716462e441a68041069e2e942438443087e10f41978a1f0e822c9c5b4875f027a10c41d4862107a62d9a51ac4950ae6082413a84ec94630cb478890dc93371cd439f832a8a0314041044487890e266c5188a35069a2c9251ac48714622c641da8baa94630d444cd4a2786562ef250fc443065e2d443a24487890e266e5c38bab076e2cba3d8c44308824662243c4870f6201041a6844316d23c6436c8731065e266a243cbab07620ed43d88bab0c4a121c5c3833f0082110c5938b43044e156a3d8c7b1174928761e283671279266e19f8bdc8f630d3c3d88b8691572f1c18c8b0c8f632eac1d883531735020e1978eff0f6101fe03f80828bbf317c4cd8cb31156037c02f80ad0bbe294c4048a74942b175482c9104942700c488e49f99a5a0c5469b49eb80c6001403480650f65279e031800506de01343d9433d9892279c18d833c93cf279c18b83151899279e6238ea093bb44f413449d391663d9a4e3c1031e3926fe58d82e8937b0fc4911441580420e1420a49bb8a16147a41ec83d0f9926e628b8dfe936f12dc3ba490b9062242c95f8d16844b18b4112822719dd26d60e28234936702540c1818112c5242e418839d076a394a3c0cd210baa34720efc1df0f02242a498c93103b607a46f341318262076c0f48c9a926336b40f18d5e8263321c0f18c74810b04c404247a182621e82041c131010501f6098807c8a8704c42a142cf82620b3a32ec1310cb911fe098847e82eb04c40ba45e38262178a06ac13101a9087e098821e879304c41e4429f82620a7a292c1310a490c060988300923704c4650441f8262107a0a2c1310289052e098814a918704c446148ed8262313a46dc131180105260988148917304c446d40e9826203a2416c131105903b609880ec8a0b04c428248018262200244ec13114611906098864085f704c417d489b826222e23dac1310f6920be09888ec8f9f04c43e747cd82621f322c0c1310b01157e098855e8aa304c42a844fb826213ea28fc1310a3d13fe09884fe881704c420544b1826212c222cc13108b111260988448854f04c415342dd82620b7215fc131057d1dee09890828c2304c43bd4275826209d2138c13104e109be098826e809304c40244209826208220cec131033905f6098817c8b2304c441745898be216222bfc1310d26184413a4507809a17f2223c5b526110f4e0988590834701ec0d18f090436018c1e98f1b23ca41bc85085070b5643642bf8203088d15fe08b857f259231cc35443bda1aa4a541b2c3bd06c9141e031807b07a642848f28f1b03463c2410d849504061254031906f088f045c3538935088e075498983f4888f450461743d383463c2415d912e834704c403d81a3088e063405182bb07a604545f4821c888f018c03d90a1022e17bc2f48131088e141c498444780f6068c10d800d0fea111a42ac039113917962168185209a3d047ed4259a0be32b2125c177240d08d697085e4839b44ac0988dd70b82040448d82651a6a018c00281cd02be23a4609823504b2226a11ac9e71bae09942e08101123607340af88e90d223e9c08b83f3071a304c69a8235188a3cc211ac13100c6001427188b30496152c1bd41cd9bae17040808265046a279c031800500960734119815313a617e416483f3071a26cc03487b3016e21524d9c4671e6107366eb85c104ca08d403181cd13a617e41f980bf17ce0dea0e6cdd704ca26cc34b8627039926ce2e08099046a018c5e780fb043a3ef42ce41cd8b8202647e889e7039a375c080826500c6001434b848309be09dc457935f1e6126c61998f04913f04c444f41ef8cd207ba0c7c3c1099e063a097c385025d1ece098818d0f651f6609883c50fb126be01d869a900b04c411d824510090ba692c81d91f160ba24d6c29122f909e60988063021e09e24ccc137117b0ccc1b9459d80c60dea274c88d06f50ba6274803904ce0764274806317c20ba228dc2f11e1513a62748c2903da07846e444e9983e30e40f18c2888ef04c424985ed0bce137427f859d11b50f6656282c8869307cc27442d782620f62130c06500d21b3a0bcc48b090a398a0b5c5d51a4104c6098817902d609847f2811084c309845c08b2d219a2e4c1d18ba884c3092409890c308ee3f94098cb8504c22cb416b8b8504ce04c216bcb850112146c1a48b8303c6131c0dc82d703f622f459683a1172643345c0826d13dd21a603280690041146e5cf8b2d170a0edc1d98ba910d2266486d8b9884c3146c13382609357038c07a49a98972310a4d1c3c521f9267e1aa92a0933b0d741ba90f693332e141d68b9485d34a74206422f85d208ba4cad1330a2e19fc7ab406b80d60d72042c085089224cc8f480550339264e178824492bf11b469a81d48cbf00ec32f495d80c607c24a0c013001601b23dfc56f0f7d2156141894081b7122c06d47b189123c7a2e3c60310a9070e21281c28a8f030c2a34305833e1ec2176c0fd05d90156337805485d7171c18242e785d60b9a42dc18b00c6216a492c2ad124921760ec885c8a4b32ec46141458c7a0512262c52d0989108e4208422883f1a4c29243fd8c0a107c1fe49418b82071a49dc00509ca1f021ecc07d0435) (ReplayFast.packedGroup 6 0xd40188d1083d706340a7838702e227ac7bf416d8d2214aa089c387031a044c0a7817113d505862b4827682bb4024077c9710baa276491540ed80c6259206ec0ed0591036624a82bf08f901e617c8b9706d201e41bb8487092a12dc2f884e701de01e41bc800506ee12dc243849501ba110c21f843d068a0dd40d48ae480f3036406e807903e2036403c815d17a501e603c816d02c22f8c1d08b5282c305740b6407982da01e40b081eb063e2daa0f5c2f902c201e402c81eb1242158c1e141eb82da01e40f5831f177107ae0b6807905f2121c0f589a3086107ae0b6807905f203c440c86df063e1c4c5f68bb10ac603bc3e28b7882db01e402c8161090e11041ed833d06d22f1c5af8bb3178a07ac0b68bbf078a268c2b1838d03fe2dcc84c8baf04da283a0b6c39d067103be1b484870b060f144d18a1d0712004c0778fd9126a0c320aec31f00f301e40ae8369176e0ecc59b415d80f205741b48b1307662c1a0aec0790912058417c815d16ce07a40b682f901ba0d145ed832b06590576244807902c203641cc8b3f0912058406c8079073203741d9815c873303742438369068a043c1ab8125073214046d14399969e0e645a4450184ae1b6439883b317ba0cac5fb448980f20da45f983b316a501e60b0848709123f945af80790e8a2cec5d986e304ae2f1a244c0dd090e1d445864431863e2fb2205c8c70c010f6e17c80dd06a22f0a17ccb2f075a0be21bbc0d917190be619e8b8683e30d445dd415d86aa2f4206cc1f102ba036417c831117d90cb61ab8bee85f30c3c0f8c15d01b20cf45e383151785057606c833d01ba05745e180790e7a1c1c3d88b73062e19b4586415d81ba0d1417c80d902ba1cd439f830f17de0cac5ed415d898e036418987b1061e05720abc88b092a4b54280847c81b3055c17c80dd06aa03645fb83b316ad036606e835502ae0c4c24380d907a618841bb848903e20cb43d887350e7e0cac5ee83b316850cb65bb83b3165107c624385f1092a454425c8b0f09ce155c97d4157890e03642f882f9092a0cf45e480790e8a1cf437187070f622dcc8a88f9503e62c340ec8b5f004e495206cc0dd01b20d5c19e83da81b3037420580d906ee0cf40ab8bc7177a266c3d88b73176607c45af8b3b04ae1b64398807882af037420580d906ee0c442448bdf06561d1439e86e30e0e055c3d88b79009607c42fe832d16d5102e205831106262c52205c33d11550f6e5588bc886ef0d1406e407981ba0d5c1a28a27179101de03b80790f690dae33382e886d30d5406e433d86a2037219cc0dd06a22cea0abc3110f62121c19c815716a50ce61898b06865b07648ae42f986ae03720aec0dd16222dd43368bec82af45445944125878a2ed41b787d881bb10fc21e80dd024a27842218ae516460ddc4c3808f15110376597815701ba0d4c1a0843105ee2c8c243930d07422f6450f826716c9055e06e843306a60d040928431090e110c220843d06fa055c4ed89d713d22b9c1ba89e506d20eb419e858906d5055e06e848706a60d04591815716862d5c50f8267164d055e24380dd08660d4c1a084311646110c21e83ad02ae24f4573806313060dec047855701062f6c1e983c517be0c445e6415788620eb459182f901ba10cc1a983410836196c32a843d06ee0dd40b08157011e263c4ca898a82af106c0ae815682c3099c243415d880e10c417b8b23090e214456286d90b121cc41968bdf0e820c7c5e68b0f06de1ed20abcb23086200bc24385930caa110c0ab81610c9e2d8c5b38b6d168e16242ad8b6b0c560c7c78940dd81ba0de40928b23088610f41ba89d71306023c53d40dd824a10c417b848707b6102c7fc833306ee0d74002849b01d2037419c841102e2445c2c1888d06e614cc0ae83cf171e22e434c82c882bb19540ae8441087a2ae44c28aef0a8e40d45504533893618e4294855f08f9102e1ed81251646110c21e89d7011e018c4c143db80c610c417b8487088210f41ed837b06660d7424d8a8101d210442c1864315d614cc2df869909fd0f6e21882f70cb6110c21e8a7b151a29d44b2833306ba14449574125890e290c1bb8375000a049424d834306a60f6c09580dc87b7121c09286430a22290c1ba85930cb6195421f864f087a2be457e86290f5a1e3c8998a88824b290c1ba813908620bdc243843f088210f40928341086a10e45748af915fa0da41d683a1067a0f4c1b58bfb261a0c441e28bd486d72c8c218802f0a2e28c45ef8bd90e824bf219ecb23086200bc5f7833d17b50da65918431005e2d0c5ab833d8a2e28c2092ca4306ee00141ba843105ee121c32d843f02ae0584327843d070e0d741b5836706661d7c19a8af9130e3ee4519812507b604fc24a89eb0679049621f8a43087a0ccc1ba8af90ebe0d9c1b58369070e121c2c9865b0cb2193c1ef87cf024a102c2ee8afa881716fc2f7840b07b92b9e21882f7090e2d5c98683ad070a2fbc4d183d317aa2ac61888bfa948710fc21e84430dce2b922eec4cf22e217720b6c16d0e891d7e21f8441087a24f41998ae88e830c44218cb23170e10c4243833f069e1d047f2875f16862d5c50f8041164d1d7e1a684870942010477e800b0ebe2f745b48a1f17ed1d7e24383a9073a1d7c55885831ee22b141e28a4306322c5c50f8b0e958b2f6c50f8bee9563))) (q (q (ReplayFast.packedGroup 6 0x2c0c08182870bbd139e22c827508b50896112862d19f60884686401380263dc215fc0e90c720afc299428b92a2211c145445b89da009c27342b1988a033213fc6e50e0a116c84f41698ae6009c0b48499035a3e5428d416982d209a401381ad0a9212547ca899282d305a408b85b10a3505a62a48027035a045c004810125d204540b487611f7e09fc0ce82b1043906b628084d9035a170441c88ed124d06b628080270a920de400281ad0b62264a280c6971f52149c1bc80050f7d13de0c486c289e30fcc7b844e5904e2052145c95912fe0a2c4ba44e180c6252226dc4db1fca388a26dc34d1a1e13061da8e1c894b197c174448f80c60014230846b100d122635080271aa107be0138a34835b1a5c26f84d9113e25140f7850b0359115e62881c90fb510fe1db8e2e887b399c2ea8e6288530dd421444318d1e28aa13dc6310c760672103c11f040e09ea212d02f1e791076450845882cb0594470440f8a6214a441e43dd8a06210c10e43d791320dea1e9c3131a250cee8fc82b6864b29d42478a4a86032a349118a7684e319040b642538602094c138430184a60d5c45d425386a2009c2b6830104a63c2c0b881690a8602ea129c35709b2009c333889f0cd2094c0e6887c86030d441bc8027039a1bec32e80ba84ef0d5c45d827186f200141ab87f30d2e24ac2ba42598bea1f542e08b1a84a71a5c1bc80050a923ea4783845f094908561d28d11075238aa0ffc037253907de3cc8cbe835b245410e4107808e0dca068cfd1022d009e2708027020e03440138e2b1aca0e94322843c820f0bf408b40d1820e3f4406841078b9a2c0c27084db004e15bc27281ad020603440fa806500d204540b28169031a3c2c0fb801906ea0f5c08380f103fe35940a1925104b20e9446b80d7194d07fe2c08d6483ef0de4002802103ee0014849878521721984334866f067612c428787fd042a0b220fbc37522d906b627283ee81a3045c013c1ad004e07dc06885cd09c213942b784db03b20de400285570ae615b406c825303fe0ecc67841ff8aae07642b784e503ee009c0d684db06f200142b6857301b213cc15f88190dba07fc3c193090c421f42129c4f31afa397c40c86dd0f064a543e8862121b106b60fb80d12541009e068856f004e38c2022c30107e9009e0fb80d10b9a011427084e509b607642ab8e2d1aea30b4245802704e209dc192876d035a13e41298dec864b07642b780d10b9a07dc7168d75008a30b4013827104ee122c27084e509b624640d7825386f235d424580050aae1b6436e87050f06094c28c8621059f436494c42539a221174279847d225e16142c182991c1639a412942779c660ed4688427181a217346ba8045185a009c24581f71c5a15bc26d81d906f200142ab8b4b0eda06b42b9856d09e61b7406c878308ae38ca120c02724ad07de0fb84e507ea040c0228f731efe10ec1bc800509b6138445785730ada0d04449819c83ef13941fa80d106f2001434988a30ada1914667819c835309a415d82a681a3034402281d90aae06a41a68351067e01040fb8c1b180e1c6462c41f78ade20d40ec85571c8613dc3b68d7c83530d342b780d11cbd041688881f681a3106c27084db06f2001412084e1248615bc1bc8005083603442c98ccd09b60cfc0d481eb06c9034620d83df09c213942b784db06f2001426380d11a421d4408288610ada15e42b9833f07a60b3c0d483f5058e0b0c2d685cb136610c413b842b1f0a10943868aaa81a313849218efd001603440828271073a32e2138c1050ada15bc138886109b607641bc80050aae15cc06c84f316aa0e746bc4271873a3942068c41b09c2136c1bc80050ae615b40fb80d084971ef43c342419dfa002c2b9856d03ef149446184b10dd20f1c207410589c23bf400584e506f2001487e87ff21b20f1c17c40d18836242a046ce23076e343a045c0f104d101160a281f706f200147e8806900ca011403b8355004209a40788444808b0194034856f028a07dc7e8811b0ada15cc0fa84e109b607641bc80050aae09a4138847d09e6022c06884890f6a130407080f1011a011409c88d3068217fc6028b55142610746a140c587ba0dbc125408d89ca0fd2045c10d021e01940348379000a1ef4093810504aa19a4224802100fe23ca022c56d0ae605140fb826904e22c0c03280691fa207d4270856f09b60de40028c5101a21ed424489b3012a13048d088a3199a106c1ba814503ee09a426d856f09c215cc2b6806900ca07d4628827101a21ed426080f100323f442448b0300b20f7c27281d906f2131c8ba80c5048210fc4078787195e0b9c22685ff0ece02340458737008a0c92260c379000a09c423e8021054e07bc8ca404581c203c460280451a1112260fb856f090f3b9c221cb4b076e15e2220c37508f110fe0a281f704d203c474841458be210fc0a28446887f0f4c322843d087e136c1bc80050be212543498551059e160c9a186a8887f17c41fa8fe5078e4a6221ec4e50b0110c6163809487b701ec85043c3892a09d4275439993d63dca1bbc27f0982075400982a6860f0db4183429d845a0a74442436981460452072c0e5142501e603c8f52867b01e4278433980f23c0a196c07923a50cae03c877685f318f4319819c84ef29d437e8a7883ff347c1d98e5e83e307c44818d7483e3) (ReplayFast.packedGroup 6 0x1a9c0a38a21023a018c00280a30731053e031818d000a0da20a3c1d9024604740a388fb01de057a0a3c11d00c625ec02f8c2b03b203ba091c11d04a6018c4bd8ad705762abc0918ad10c160b3408e8089031a480c1638acd14ea073456d85170f922a9c33f822b153616e4102833d0a763ef4563412385762abc166811d00c60634002812b24060b1c5668adb0c0e29d40e68aa70b72094c56b85170cfe0cf47e7853b15362b1c06180a302f904760c682bb058e2abc56d86070246053c8e082b903d604740b88f7f15a2108c510804f028e1c843ce8acd24062b640bd84d50f561e943cd87170fba0a841ea88fa828f181c53a871d0f5e0a8c81e817b040a2a6c56c81bb047e07347cf41238576063420d812324060734566843507c621ba091c14708360b1c56d82bb155e181c53a818d15b205ec3d787a50e421c5c21a8ad1024647143ce90191e6a40f41be8acd040a092454d82ed02063c5c3e787f1022a3dcc0348039009e23ec48e445585d2174c15943dd89a21ae21e8c0c709dd06ee36981bb0446089c65543c981c609b413f438b86aa099c1a892a086ef2d2c1aa8e2c86630624198422f8cc20dda0ccc199045d0b16301881e81d703ac162437196e2162a183c4bb060d090601a8240869312641a4435b834e37e2167c0630009097e0f8845483ff097c1c541a192621bca0aec691093904a61e4859081df018c32e404f869e0f441b882cf0252018c07d835b1dd606841ef804f03fe3bcc92c82b306f64224856815d0bbd013e1e88371059e04a403180fb06b63bac0d083df06f60d5c1a1804f1e0a496485685df056603bc5d643d186e204a477581a117420fd479883c704d215c42b58c5686e30b3c031848d03420fcc4658ba106e21a5c4618f3086e30b3c0d087d51196018c002862900c62e8424681a10fc213c479842cf8342018c0028493191217ac2f984ff059e0c22094c1cd10be073403180fb000a04341ad8371090614bc293852d0b8a0dd42b88c33008a131423c87b502522afa1b8c10d06e2018c1e8804b000a2334298895f181e20021e8c063000a23343de437195ba4a7c03180fb021e404c94f837b0aa63ef406191170a06193463f82d486b73bac0d08b031eb6018c31f8661253e1f8407d837b06b61ef480983dd1f790d6e031848d1a9d078e687835b03d2078c676435b99f2076c6824309905e451c3d085eb10010b3e1ab802b0b7506860d0849b1fca1734184804d06b615ac27d83530a5e006c23782ce86b7126c031800506f60c24026804705aa22342c183531fca4a62184c3090ae218e43f083090bde18e457543098b9a126c184835b0bd2054c45c435b8c862e3c184c063000a17340d0849b0a5e149c2b584fb06ea11f457582e188de0fcc18441a189363f9402580630342123417084f106a64a62170c6430096126c17041a1834211b40ea84730b0a23f2170c95f0b550b161e8887b258d0ace51c89ff05c20d6c3a58a41134e0acc51e837912b21c0c826815b058a1d92159c35b14820b844d382b313fd0d6e17089a708560dc451e806312b23eb43b7872d06b50dc61bc895905c2269c4ff808f06ea28a455b86bf0e520d6e85582c314490b861ad8a3d06f225641608a2503160b1c52090530e56488c36083df022e0dd4170435b93fe018c4ac82c71e1a2902170c0591e7a28a2159c185085a145c4dc865320210a9e2848e1a848f02743ca420d90b2335a0f7c56d03dd06ee67482211c0d067e6ba8c15063e35fa08cc0270405031e06385f30bda3f446b240c780c6031c0158231091a0a9c2d391e3037649b438d8f7105e20b5489583c304ce3f4417081191a72018c17880fb00b208344c9819e841b131c1238b9d041a076c47789ed13e64b4c4fe42a780c6031c0158231091a3f443138bf8818f00ac11880630be204341bd80c70aa63b4c259837115c21ed2063c063091a00ac11884f10be21164063861d0576184c1b2843b1061031e03185f1091a031a015c063000a1a5c26c802709be123401585f10bd615b443280c793ba0734153402b91ee018c01381cd0b6200ac0b282f10ade03ec2468fd10d2e155c0028c8b018e13cc3168df905660a9c13481ef0c3249ac69c835b05c10ace26f84d9000a117c15985bf0bce2bd2316c92522a50cd619a83728c531a4400a819c8bff160c45b402b8bfe00ac67845ff806200b4633402b805631e22c5cbcb18fa00ac67942079e861c5c10340d7a542162c79840498022001c06b8063230201222faca7706f2258a2eec6890d0a29da2e6c14515c5116e24a845a820f013408345ad8072045a19bc37b066e0dca2c4c203004e17c424a92628aff17c4244844724d615fc27745818be2122425b84b50d51157e25b91828ab712642a8c4b708b5151e05f907918fd14ce02782e88a5714f4523452590b60d8c4e745198972116a019c9b106f500a601a8028804b00cc01880248a1f11ac231845a89d30e141764287918a11620d2c0410be2041424b8269034a0a1c154825d08b2018c2744501871a314486442878be20d3413481cd2192242a082c34f069a125c5ae856d0ae60a1c3f985f1020a242a276c3871ee50a1e24b80271ec2009c2da92e9092e3e542b6857309ce0a1c46282ad04690a1e1a8834f1bf2125c0138f950b6a1eec2b6857309ce19a41bc83df07ea)) (q (ReplayFast.packedGroup 6 0x13ec3f2804488ff0d4c0278357069e11fc29781eb013d11fe2b782e124fd11861a9834f04ce4a8222ac423009d11161d9890c8827312c75b831f1d3d005e1a7801684a318bc128409181222a0200bc01705c30dd497682e108250eee013820085c314bc1ba916d07764bb48ba925f009a0b8449a846105fa2ed41e28353088904b609687b4883f06741e5849088270d3c05d43bb8776045c1ba8bb48777104c9ac83ba882715bc08b804d08262c845ac44138ae215ac026869b02062c0c2d6811505e20634209849b083e2272209c56b0ade0de400285d305660ba4261847f02a10eee2b781fb069e099c1c94387890a1d7207fc1fb08a903ae5028a091182281a02ac5b900c60cfc1bd85ab077601547f2859080ab0fcc2a5907b00c60d341bd836d0b560cfc0208351069e04447bf80ff070e01542af80eb230617847b7841304d2147c0a9804106be0d347af822905320ab42da454b8b56018c1bd833f0776010400283730a96153c40843bb87e60d3403180050d4e00ec17e8fe51fa20eec232858a8b5716ac2dcc5b9022e3f442fc45b99fca045a2d5c2650b5516d60dd86ac8b570d341f9838d1215164619f83f305fa3f44465846106e6041c186458b8faa22da2c2c3550acd1476031851c812f089c04b44a7894e23ca2c0c641029210ea1e3c661078e230a278c48d09e115fe2ea82b2850748642b040af850602ba2b4c9fb0a2e28ea043c0b7010d0a96134918911ea0a922acc68d0bba29e22a8c4cf09a60aca272c81509ca208a29fc4970a3114ae07089a28a270bec08b450981be063c53a82df0e4e037a281c269056a43221fcc69107f113fe33a92230a5513de29e80ad09ed062e0c3818b12c913a69338cf08913061c0c1894885f7122425a82fb09d2009c38885f10d5100960128cf285f717c424a90d909d2009c17d44e989d217342f884950d3d13a68228581001615fa25dc5c10df511b625c80270de106b679281b0828b0de40028693004e15b42b7846d02c2143c0d68105097605141ba86d101761234086917515ba0fd42588a0b09322cd226acb1f0c81051608281450175131630b83f4897706b425c8489057a05840138f95093204142b68269045e127e32092a0841303ec85041ad81a2359431981ee82c315bc2b68379000a1a4c01382530ad2058420e81ad018e082432386fb069a02ea236c46d08e611943e685b487f323942fb85130c52378a090c121015a0fe224ec6490ca61592099c9290266229a249c93f12aa10b44ad4491809a178a241cc2f009e48b2237c4970aa10f66307860d11661f5206cc0d90bda116a1d2c8d905910b8e1ab835305aa0e9c08b83d100c617e47b38d97000a18a494f910d02ca0ae41ec42d585860e940318b0303220b8c331928b05aa13f47b1889a874b2c0c94f4215874a085471640038922089c78c8a130dc2000c35b905487db043c03e886885ab0bc416a427f84da09fc38443e1868a0dca0a3c14707c2288a0a3c14708dd0f860a389a5146e0b1c46a8a3e828f0fb45178a3707c2127450d83ed145e28dc1f0806312ae21344258147092628fa0a3c1810cca3d040a343ed890628fc51b849f07da0b34159449f890628fc51b84938586124a241ca3700c6255c241884b0302213433287650d96051c50d849d856a124e2158f831445120e1f58a3688df0b044d24423800a0434087806900ca112436787f70f690f5652a8a8b14f90ebe76f90f115ee34da009c3c5002640721ccc9b708b50e3e7f2858886d3185430c89d2867b03bc063432b8656399a03cc11f0c0e01e2195c6cd044e2622139cbe7042d00f689e803d1cce399489e85d31cb6018c4ae837b06be44f41748e2305b60c6c719833f06a23924661832f0e8a1c5414b403d92ba0f7c89e8e6700b2018c086810f22563d6c33d86610d2a1ef45d38e651c4637341bd9089060200f499782a10ab2297c2678a4d152e25a452d80ad259e09cc467876b0c460caa01ec077058200f2180c2b5089109be0be826f071d0bb6478860085432a341508a8307c20c0417682c101290bb61768a9505860a845418a8d07c20c02176c2ed15190a86546833d012a0da4150433d867a2a321b4c369073229dc1d78a9307da3e821d7c3f326090e6616182a086d310ac15085cb0b7e29645498369058629da1b4c28d0f4d0cf616382a1952a0a8404a82ed8d02018c4b3818907d6114c3b7872d22ae0bb453b42a1831a018c4b38189020604547b983df07e6016469e8a930ed21afc06780a713d627f440482a114b10bb643c887518ba29a2166c6910b4a189a150c9fd058229dc54681cd135a2a4a11fc49f117108ae23586f082f727ec20d921b02f610cc04a89fb140241343b286cb0ec61c5c3b3875300c6253c0c28833106e064411582b513e2181c29f8ac324263d9412482b3075e0e8c6eb920313de02444fb422b830a106c7ce82b513e105ee4fd841b24360b0c21d4147885a31740478fda824718c421d411d98ce330c1db8cb4814710fc68e409d828e2884051812302f608ac1be859300c6001408e803700ca2b6416382bb04ca2b6c8b48aaf0c0e0274123802107ea13a456884230c5640148e2422b82f6051c51080a300c6001408e803700ca0994176883e82f7051c5108063023a028c1c5814d04d2019401b8005013a0084078890a8147) (ReplayFast.packedGroup 6 0x2cac434806f069a1fa40cb820c81730de401b866d068a005c94980050096053420b82bb005a24b43a78667114a0e2c04482c70582016407f80770f6a221c05382330cf604d41ca87ed017103fe1bc8005048d02ce2b883df12ba00b400b874f05d22c0c3de80b318be32ca059c1b504ce0104798802d07be15c45818267002e4a4c01c81b707ea02cc1e2804100ca25743a787bd021a0de4002805901fe04e41ba8131111e10ec1c283ec8263005c3a7837908c210345f5878b049632bc1ea85d9221d03fe04a82c705760164086809513d6029c5818379072a106c05c818907be19447bd844a81732a3c53a8caf1522299c0c585990c0e19f2059c04100ca2c0c1c5803906f2001400b81eb1e4e0d74447807f082a2672016c01703de02e40168267117500b60f7802d07de02ca05cc42301fe00b41f781ef002e457c7918d1d04ce02e421f8e6481ff090c01682ab03de03fc1338e571b92174c1318e1304da0fac55640ff830600b415581ef0486005c3a782e91606395c3de82b307e223ea016c1a1005a04c415581ef01fe03ce0208d64805b04c41f78017005a03cc07ad32f104a0edc48340f38262005c0f7802d021e04340d083ef05560de4002807d047620140b8804701ea121c10d803904c64224036802101e621141fa8471036a11f207ac2ab021e0434402804702e206841218b0307de00b45bd8017047607bc46882e90e9e01f4098848106f2155c235847306ea11e4254916d045a084448682c902721aa49aa80e101ea1b1436386e50d46135c2ea8dcd037e3902016c02d0173043408781ef00760aac402817104f201040fd402d808207bc08783df034204c41f782ab0486005c1bc855708460abc05c84e5095a0cac2ea84d7005a1de43bf87310e2a0a5c17e8269044a119457083b5074606ec6368f83068e03c490493551ed20fdc0b141a1826207bc00b88ba826306840de826703de16b41bc80fb000a00b43e085a705fa04c484e851f0fd106f613383ef002e37e4132802d06f2068407d826708460fbc15581ef0486005c0de854907ca23ec17489931ab635c41ef826d244628320dec217056a0aec14590a905e906861338183855607bc0fd413187de07bc2d6856e805b00b40d383ef002e15e2059c01722bd026e34986d0805b069c1f781ef002e457c0d382ab002e07bc04d82270342088401884230486155c242802d1cce28541d184ad1bc223c46dc402d8486069c15581ef0136108c132802d1fca077a04dc1a708460fbc15581ef002e026c64d84e5016600b464c810f1fca324c18883a1192a049464b40b3834e327c47883a3192d026e00b81ef07de069c3d18243055604c48ae86db0d46155c05984ad09ae026c132922a8137457436d86a30aae12b426b85db034e09a47f2809a8167005c0f783ef034e457a04dd15d0db61a8c36f87130dc21b2436c87050dca155c25684d70bb2026c6658cc5021e0c441d08cc7024a332204dc03101c626ac13681bd0136093c14980b3040e1c8c0c141df802e069c2d1803106f2089c0d0915d0dc21b7c364871303c639d40ef8de683c7089c00b81e31bca376c08783110742377c0928de083c7089c018801706f2077c7388e6b021e0c441d08e6d024a39ba0efc9ab04da023c1498fa112e500b613283ef055607bc1218017005a00c41d68fe50b46077c8ae86df0e260e1c11384411bb6078c75d43879926336466281e38bb6439a016c0170aae078c01687a318c631a463784ad04da176c14a84d70e261df2016c0170aae089c0168d07070e355a220c0170aae373c73a8387895a176c1c34423855607bc00b86f687df0e2c15581ef03f603ba155c1ef06f2001402582ab006e17f41f784410a461f4c12389eb06ea08dc2114441806e257400b8379248224648c0831b0622218c3ad87b506de4bb21f7c351055707bc155801706f21d3c2a5895d1bf24a4c2338375069a4bb40f5844121ae424c1f7444196060de40028017021a3f941f68f2723410aae0f7895d002e11043a7915f16960c6c86b82ab1dd222c460c90208557005c0f7810d021e08ec4688b0302fa23e4155850d059205241ae4441802e25746fc41ef89f600ac2878379004e03ec89e80171bf2427410e81ef2311090e121844109f7009c0774441848600dc1bc91810b220e2c2d587b500ee13ec22045ab848600dc1bc8005048e0f6c00b838b20d113ee00b84fb20d222c40fd459181de090e2d582430b17136c2064243802e1644121858a8b5b4d1c1ba934516b1090e58180170486386c086810f00fa1cec086804d26860de4002801700720084468837504c624dc9408bb48487136c12145ab802e164689e873a8b17005c482456f802e15bc444457186f2001400b892c8adf005c653856b86221b52119c0170956009c949887682d305a4119455f94ea25943878a7a8a9f280c502454b8d2e24e2297c3df16b21dd2296c9f322fa27ea293c95320e625521a4c0392539060e0c18eee85df143c1a4849905dd13ee013907f1f5112ae0138fa8892326643da447f8aa63b4a230c017004e4cca22ac85b206d0b8650b83ee808b0de449d401786ea005a00dc4ab095a375200bc017069e0b842b7922c802f005c230856f009e07ec1bc8357069e0b84293801b038a115437f847e803715c42b5856f05c20de4002852d0036)))) (q (q (q (ReplayFast.packedGroup 6 0x18c07f441780c613c2177c2cf05dd1056031852685c30b3c170440f80c61e2a0c5c06303151026031848887f30b3c42943ed859e0fb21fbc2cf10d1036616780d887eb018c24943ef859e0fe21ecc2cf07b10da6167836884df0b3c13743e3859e18a219bc063066d0f6e0318524857f0b3c15f43d780c60f5a019c06300650efe03183da874b0b3c20e4395859e103a138c2cf04e10e1e03189b282af0b3c0ab416d859e05b21c2c2cf08ed0dee16787b286f30b3c436415980c60562130c2cf04c10d8e16788d286930b3c6014015859e0052060c06301810cae1678416817b0b3c05e429f859e0a7a09fc2cf027d0b9603182e4861f0b3c355430580c61e1a180c2cf11010b9e16787c085bb0b3c49b42d7859e19c2169c2cf0f290abe16787cc85330b3c22f400d859e0032073c2cf01cd0a36031836285170b3c4574283859e22a213fc2cf112d09e61678894838f0b3c0e34277859e223212cc2cf1091093e03187e68497018c3f14021859e0082123c06312d5090e03189628477018c4b4423380c62582117c2cf08f90896031896c8447018c4c6422180c6262a106c06312f908260318954840f018c4a141ff80c6252a0f7c063128d07760318990835b018c4b7417580c625da07dc06312f5037603189808167018c4bc406d844606b40ee403d8df6096201cc03f01b9006e69989f9061e0c6c69f400580c601b405980fb068207bc00d803d0d3a25740ac837b00ca03cc086810f007200141fa8109087627ac0ff8263081205d20ffc0f301f602cc031801b0716099c4ae8add06a60564020803d07be03d40118bac82130434031800511521ed41b780bd070a3a3420c401b84ce03cc89e87d501f602cc031806d06a60104240834106f625740ac83f307162dec0f7803d00ca04340878039000a24dc3da82d3023a2fac798836f017a03c417380e100360e240ff8577089204246df8e251c4e1ccc1df401b82b20dec81c83a505920b5c14c84f30212243400d8e0b0aaa38ca0f7c0f301f6010489e843303de0fcc0a9866f26521a4448d8f3083df03cc4ae8063016603ec1bd9089040e2b741a9803d00820e2c16383df036e07ba103c10d021e01f415e821683df018c15089b30a12008e03180590f0e008c65741b784ce03d2059c0b301e503ee13380fa821324341db859a807b099c01e80fb80824a82052c06300ee029201ec0f3021e04344ae806316060564559913d0082106c180826706a60d5401e80f50542042407d8ba28213018c02c8969149a0a6c54740fb8baa10fc3c0406d81e601b4059d13d016501b60798063069200e403680470212018c24680fb1eb60b0415a837b0cc61242084d13d12ba0ba401c81b700da25740f7820704c60422103c1470566018c02c828b11f615440c484f7078214d442a854e83df018c1a4913d0b1506de07980630072010425181b708ca13c479840f384ce03ca0f1c0b92459077e985907b03f5068625d89a8807f0d5400b803f1e4e0514949403f8b5200fc1bc8005112e16940d0801703761a7c46841bda4d61aa20ddc379000608220d0c027002e23441a882c70a8a009c1bc800520de0b943fd89cd245a01dc43441978202000c7b94183802e1d3a0b8cdcb1b9a18946e341638d221f940b683d919ce0b7441d40e381c609fa0aac567060a24cc843414d90b6488c4e885611f86469a0a4c9cf128e27940c38282826b35dc18a8d7e81ff25946578a75149620a454740b999220dd405c92ed004e16b49a182ff160600b4001801706f201644d9857503f619ec05989930abe0de42ab80ff149217d48be896881ff1aec35f87470e523b8437c40b986ea009c2d6802d16064bb4657837922da12fc125800313664d0c00b805911a207ec21880b31326027c22887690d7e2922001c02d0172000c16080ff031a04d40a48cae826b02e4160802d01fe2a3c53a868906f201641ba855e81ff0de401680b901fe155c16085f50006063409a878702932b7483a4135805a02e446b905681ff00b405c80030582235c07f814918be0de402c81350a36008e0c4878b004646d414687690ee6291a0a4c0b9058200b446b800300b2132c15d9223031229e43438149236903fe05c802d11ae062400182c100b2386c08680df20ae03fc34391b509960aec0a4d10f0ed229bc35f8c6b019e02b45234135804e02cc0fd40ff8312016406f9057236a294c3b488090d7e14b406780a713d502e61608379000a005c016818d039a0aec90180b9004e0194034868304ee0dd4469841b086a03fc1f583e3150103fe4a692230e9102e60778379000a005c015892c80df2a3c1488a748007000c05c82bb00de043407f916112ba012c00b802700d207ac4f5848f25261d3c1a68ee9110e408403f8265094d000e1bc81d308ce01bc08680ff039a257401680b905760b0400182fb1f2a15cc13492a1045e18dc0ce4003839a0b6409c80170e9e29fc81082652542052498c840d121e243448981e9000638ba07fc02d01720b041bc8005002e16c449680ff03d6119c098cef318be103207fc5b1069a03fc1ba92ed081903fe03785b106f2001400b892d021a0f7c01682c100b2317c4f580a706f21e1c657818908363dec226406f92ba00b40c680b9058204e41bc8005002e055408a90750572040c236907b0e9e24b42978e1b18be) (ReplayFast.packedGroup 6 0x2c0c02c8027030604b41ef8fe5069a07ac8ed802d015e2afc011415d804e10320a9c3450b0905260138c2f028b010408c404d8126042461589411a1e0bdc153882113c60ecc4d188b4803f0dd400b80c702120bdc1ae80c70126042400f8109185601345e085ad061612fc17b82a70fde3a4413d8934803f0bdc00b801f101a051404b87eb1d31051674583111d05031e61580370d36024c08482f70819024e6158093018e0f442b6857306ea45d4046850f05f612541708e1a811b023408440939856250408482f70bfa141c02380930b3a13bc118835507c21c6c331866b1ee20f0c1cd40938212094c01f844706aa388c1d88e1c80e301c436c86e10dde1cc435b820b065e024c2a084250af504260578e1481eb07647e884a481d709a412a8ae0815f136c61540458d6a469c32b84ae807b169401e801d0bf100f60a285a5003a4c1447283ef0682167401e82f106e500f69a38116803b0f7c00785a50d220b0c15e803d008a03ac057816d0212106c00e40eb87be011416382c300520af407a82a10b3a328c269814902a60bcc07581ee82a716942f5849e8293010419f8149067a0ac20a4c2f30a6503d61ef8045074a238a00ec5bf0da225349118a8114ce295c00e8a88808b0b1c1618029057a003c2d286910cd644b4022817b01ea15240b082f3137d03d615081ad0b3a3ef410440458a6a19bc1638095058600a402281530542131c33a8bf114e900f615e800f0b4a00f40b683b90292487c07a815d1bf206b670b815923d1057600785a50d220d64368925124123cc207ac00f008207cc2ce908923d20d5407a4149807a0ee42d283d9001e05b4348845919ce0d340ae80050d4e05240d6907b0361052692385a502923cc20d6c2bd1eda0dcc2ce415d807a16941ec8691033a16f422c800f02da0d3492382af19ce02bc1dc822102ba0d2c0d64221883e205a0d6c03d0b4a0f6422c800f02da0d3405783b902ba329c2b5888882bb0af40d890e317ce1672075c59d02b23bcc5f3403d857a0b0c1ef800f0b4a1a4416681cd0442167436880bf007a03ac118838912160d3479840eb8d22003c2d286d102ba0ba420d8147035a105483280ea844305842b8420989a607be27f8324835b08245198a190f92282207ec0fd125d014602880b282130be40844195802e23ca0c2c0050dd9029601b80a483033f442a541778aae15620bac10d07d9055e33783c682ab128486c414d802e4c6a0a0c0170ae904fe00b84aa8267005c341412d802e4a4a090c0170329042e4da822e8213200413840fb853a08d2062c177018903a600b899c817f02fc5f340d5a3420b2416e8265267e04b205bc9bb0019020605b833680c706140c080ec80530a3442d802907b501461bf8174809f30341e98d10802b3fbc967400f802a0d3c00b87e1253e003c0ab87a10725003e0078017002a013c24d91d701d2147c0288063253e13f488682e303624c4c3004051802a003c00b804f0936475c074851f022d013e1a9834f2541003e0318015002e4a7c007836f00a1003e0318015002e013c04082d50d3a06c400b8c17074e003c0f74081802a0d3c00b929f00c6460c02781b10ac6015c83d92ed06a60d0c040929513d601a408483648103005c031804f036241ec1e5801504061f7c11f8601265a1a72027c063002a005c2ce80fb02b23ef405f8553001e161c2e58f17074e013c2b183530266035434e815f0322020207dc0630dae0ba415980fb022e132c15c40fb802a005c03186d705d20d5c1a18353028e0d3c2ce851107be013c27685510f861f2c4d083f502aa3fe46fb85d7011e265a031c34f0906018c1a9835703d5018e00b80630b3a19cc00a929f06ae0d4c1a7927f185e120c00281d903620b3c22286ff04d60654392825e80c70d5c04a8353069e49fc489813d121900560318017105e00540858005002e167407d86730a5214c431a863f10ee0c041a183570b6e01a41fc410b88d203ee00b859d002a06c4294853120f604fc40081b100ae41ec448824080c700543488063036214c4294839504a20d22031c015002e0e141ec84c7058e14441a983ef07c60f7c29a859d0aa60b0c03183870542157419240638586005400b838507b20f8c2ce855306a60fbc29a83df098e0b1c288810b08aa005c288856100c61e4c146901b0d8203ec0a08a9a82170b0c00a8017070a0f641f1859d0aa60d4c1f783df0a52131c163851102162b5c4f28aa30442102404780ad0dea0af4560410b802e1674288810b1ff205349118a9d15a6083421081208217005c10c810b035a10ac7d088dd1be906b654e93670359042e4e8936709c1005600b8353021600543218c1306120fba085c0170a5214c42ce84ef057e0ba42c3834f090641ec261810a857f005c277859d028e0d3c1a980170aa2120c7178e5d06da0afc1d88e64859f43bc2c341ef836207bc87242b9802e0b3c174814705aa0d4c1ab834f05722bfc61a8483099e016417f8e1f269a2842167c0170b0e1672120c5531d9107be0d8845720f506c60fd8005040105be00b83e4826f04dc203816e830f005c0a288d082470da4091416b82d6343a0b1c22f04ee0cd2014c18703dd00960148241004901d60d886d90e62058c31284271bf601d4724416383621b743c190e10f3e37c20a4c2cf02c5018e031814881ff)) (q (ReplayFast.packedGroup 6 0x336001864a8177000c42e40af800642fa055c0030ff1028600184b28137000c9004093800613aa046c0030d39022e0018a9c80ff000c564407580060832039c00313a101c60018ad280d7000c552404d80060772023c003138500e60018a988063000c56f402b804e0d3423a402780560d3c0058039034e03d402380271a4205ac1a8857918ce441c36e8783009a346c1a380971a29009e1a8800300d6011c01c81a70056043c02a80f5069e002c02c80af006205d415985d524563b9c0134031800601ac01c802b069e240407a805922ba011c0d3810f00aa002c1ad864b03f60fdc0dc807f069a07ac04a803100ea32f46fa8e43027601c2035c039034e0d34045890a808f00e40d3802b008e01947328d1d021e043401d83a31c9e0bf4232826f0116000c05e859c808f000c01580f51cca00e468e87550db21b940878055021a0d3c480800b00b202bc464865f135e0acc0238dc91c7a0fec0df826d04d608b4709821f1bee13e42ca8198805700ac732834d1cba0ed468e402b869a00ac1a7800b00d61754260816a80d700ac1a6835100d632f41da8c6680d700e424281a714ca0d441f481af0dba1e0c36c873100560d34113804d067e1474721404d844e18943d4845d035500ae01c81a714ca0d441a68cc31cc20d3c19f802b001500e60208d83069a35f41da8cf0805b000c1b6859c8057036c724402780623994050833f069a392473080db027a0f7200fc00309dd005e001859c8017000c0088c3b1a3e002c72c831d06420c5c7188e631c7e0cfc1a8834d184612dc2378e471982397c0ec8073002e36041da861b1cce23b46fc4017801639640088c3b063a0104718400b801601040058d1f002230ec7108d8103ce005c73183191c7e0d441a68cc11cbe0e741da813d1ca2399c29588ac802f002c68f82fb1cce0ed41a68e5e802300447188d1f002e0eb472c40178016004600180591a3e00ec7e88e63000a3604018817901ea388412b86df0e26004472c8fe5021e0434733843d00aa0e8c05a8295056609a472882db04d601940d880f12192163c0ab8b3504c2096c60c82a90d3a08f42074011800a36047e88e631a3e388412b86df0e2603d42ed8397062a0a547288e3f04d63f944d782ed0361002e7188d1f076e399c17d8e63063e30ec1d083111ca238fc08781248007000c00580271f15002e00180050056009c05d8fb70006001421480ba800f126428c40038006001c0668027001600b408b83df1606328a005c003000e02ec0828116800f001c0158039004e005c0058df9005a143c25c801f03aa00448c4821c805b00e400380171dce1cec001802b004e29942bf915e803f005c01c800b1bf200ac287801f0022072c10d401f8016005c01c802b0a7e2d2c0018c4106ea380448890c10626089c65b400b800600ac013811707be002c7798b0318be32cc925853f14c9002e5818027000600ac0cb8117000e23a40c3809b097a1312001c00700062c0c005866f030e23a40058183004e0164049802b160600b462f400b804e002c3de8b03005a0164003802b18be0232005c027160600b4015865f001616c4098400b804e074c32f800700162c0c0018009005600e400b88e90d2613541ba806a8017007c013865f160600b4015800b18be05a4648922c803f2c0c016802700561ef462f800b80b2009c00f83410099001e0158027000e116c17d84b7097212d4005802d16061ef4849917b18be386a005c513000f099c1328007069a106c00581830056009c49a80d5160600ac01c8027002e0b641bb802d18820c7c8af40078056002c49a80070306009c13280ab01ab299406a82e8815700e40138375030600ac05592ed050a03548108b3903a205347df80e9059617244398413238204f417a40d5a0423de2055c0ab0175001e0058375030604b419f8006801709fc4714007a08a002c0038fe50056055449a8411061606f408b409b802e026a055c059005a009c01582b311de27ec1f88687221e0dd44fa402b8d2e00ac05581408173007498e40ab85ce00ae2b680ab007200ac05c8105017502e6082802709b217ac1d2829909be116414580b90b1a0a140d0803900563efc074843b08da3dca05cc4d909be116414585eb074a1a5c01c8027002e1414285835d18a6065c21d40ab807200ac08b407d896e143c06c403f8156033a01cc0270376045c1a8803905f6267a01cc02700720d4405d86d7185d00e62a4914d160600fc013854d0d4e3efc0d1838b231200e4115821c804f01f4013800301a9009e01381b100fa0d4401f812d0212046401b804b01720d541a2832b06ca49fa084c38b00f903561c5811880fb042403e802706ea30bc97681b080fb000c002807d0a921f5c0848027266a05bc09681b100d2078c06a8175039d042603e813f0cf604cc013816f03060bdc093814906ea06c40a2805905560424657852f060a443c1ea4149804e4d640d8407d80fa0eec9ac814900fb009c096800500ca07ec03e8697039a075a03ec005002e009c0b085a300d22c0c0c1812d03b202e40fd802d000614bc0ae81e31226243c04a8023021e04342e1826b0392408448686df049204f4389927f0526071c12a8d350682488c03e861f248e06520b0c027030606040b08b0300b2009c0c180b9005a14bc057840f0046174c132902082c3) (ReplayFast.packedGroup 6 0xfc014844f00e61da435f80d500e900fe05d80ab000200a404488df089e1d8c3ac809d000e485c1be93371f9629c2017c0bb01560004014808911be113c3b18759013a03740598207242e0df499b80508003022405d88410272022405d80ab010e001c22587670ed21cdc3a986bf000201c405988e711d6134c0c4805f070200fc03a8675002a432c19386570a7202a401790550d4a1acc07c8302800302ec00380010312090a000c0bb0156112c3b486bf0272021c0038001048601d602f80ca800302ec055844b0ed21afc3b187590ece1cdc0438007000201d4018805f0c0a3cf4067807f014e056c056840107fe022c194855306e60bfc1918083073e219a000c0bb0156112c3b4878f0ec61d64043800709a6472433a853b01aa093c12580dd0002024c35987310ee20cbc1c183fc81ab134c33a85370a76112c3b4878f093a1d9c39b805f002a0c9c0ad80a90802415478891008127133428a85608113021c044805f01250316055803101ba2a7c0f292ce811303ec05d80ab0126443c0c480d5010e114c3b486bf019e029c04480731396432c2a980c48113024c05d80ab0312114c3b486bf0196022437340fb8176024c0c480d50156021c084801708a640e43b4866b0d7e033c05380ad117a03ec045410980e62704056801481ab02ec0558087051a035403a80dd0cca1da43c784d30e72247c17f80330449035605d80ab221e0a3404384530ed21afc06780ad01aa00c45658a9f06663c1407dc2ff09a61ce206ac0d5010e134c071c0070265035605d842d01560a3422987690d7e033c05680a7221e035439c80c585fe031206ac53517ea01fc2a9808a818b22f400b40bb800e29d205bc00702be317a04ec09d0052024c06a801f010e001c53a8a79026204cc198818f002e19e402f83f12586029c59582ff18724b2c72b8a470f6a34d45f380050b2603aa04ec093010e001c04e818914f204c409980170cf24b0c17f8a4705762f9a049c0070485023e00f8e2e810f001c4f9407ba6ba005a03bc07707ed018600b812d0872030c21a808d05ae052a02dc0170aa6030c1f087d313cd013e8388a80809314f438087930af6051c2b2403f80b600fa021c4c90a723d12016c007012a033460e4027819a387a00cd20924d609a2003c027000e003c2bc80191dce110c1da834d106900660038027001e00b400c82fb22be012478489350086009c0038b4b1bf223e48af800b0032038c18f854718820f141e580c50f69010e00c802d000e010a024c00f000e009c00c82fb22be15e40168645106a0ecc5a580439fca12841c780bb010d00b6013800f0059009e1a8899f004e01ec1a8801906aa4a642c1804307e60f1400b827302860d142318f051665010e1aa80270fea0d142ff402786ae001c1a889190016009c1d983550ead0066090835102420d5c0058007022e00dc0248019004201ec48c8863075a009a00cc01905a60b92013c4e9000f099c0208bad001e0e2c020802d004e001c09082fb000a013c5bd8093008607845eb4043805a001c03082630085018609082fb0ab60edc40d4043996a382c6df83c900861ac43628061011e26aa013c005009e00b40908267004e2fac7988093016e080418f83190ac6389205bc1ed010d024e0498c2c809f00b400280b7003e06cc835804e816f099c0908027000a034a049c3b71879013e069855b009d00b6895800b024200b417d80930e7616941ef80b71576080c09e85170f8d02de016859f0b4e002c09082fb1bf23f940718bc1016e147c23584c3055a03ec46240e3921e089c489409384ce00b6090801d2256049c131812702420fcc02080050b9e04840db8135174600b40698c2f076e41ec7058c2d1b7e3274071402d800a173c09084990be6042408c88c504ea1164049802d03b2013c1db8e0b185a038c6df4135800a09f440d810902320c1c14341279dce09a460c82c90886063402a412181e604840078df9024e07342fc88e5022e0bc415285b10489049e09080f321ae3b9c09383ab1695049e090802b092e3f440798126824303cc090816505e2045c0078df902aa3d6c0c89339056a198c3088135261616c40409152826b03cc0b282f103221844895800b0e7629840ac85db026a0aca0aac0f30242003c2bc800b02ca0bc408b873b02aa1f3c0ae8a6102b228b409ac1e9026a0ba20aac0f30242003c2bc8265022e05740aa9251075220d20aecfd1075a2d2a0aac0f30242003c1648df904ca045c0058a6102ba07ec0328159002e040c78b82eb06360a044098b4b042212840aa829e82bb0484007800b04ca045c0ae81031e2e1edc174813d07d615a20aec12101e6003c51682e90016298439d81e9026b41ec09a415981e607ec83d81f7044e04d2090c0f321ae04844154157865e389a0a6cfbd002d05261998016828f131c0dc81b0828b30f460683b7185905060a08c3706a21f0c7168145063a39520a2c2fb254105066be801706be003c0058cbd16161b64398832f1c860d041b3833f187d021e2a8813c8007000c04340558006015209fc00305dd04f600181468277000c1e8413380060a82040c003010104c60018192825b000c1eb4033800600ca093c00324c5049600183c28233000c0ac410980061d32082c003109d03a60018a5e81b7000c96440d9800610da06ac00316dd))) (q (q (ReplayFast.packedGroup 6 0x6c31080b9248a004429084f3029a005c2a982c3000e0af416c810b0b42013200dc019029a006c01b805b077d006e00c8009000e046402580170186154c0a6800f00363d6c16081910cc20ad47b680bf06ba040c308858102f601a4141401b8032069c0048003000e0464025814d00460b64034801b08f601841b1401b8006069c00480070032046400b85530186012c011808d05b202c40e28021029a0b24107801a8043069c1348151004206a2011c119029a005c00381cd0046328c77992488047012c0618069038a0b7440987b50592271c05f40198032000c05c80070586003c00581a70c4200241d786dd0f06168c29084f303e201b492282bd05b208642e38deb1bee37b418d80228033000c00c8037002e0d5401481390fa6053c4f3800f034e168c00480ef00ee038488d890c8053029410a40198032063415d82c1002e00a40d383710012001c00183af0dc21adc01982d9011a06c40428909006100ce160818d034e000c003801706e200241d786e10d6e003c6d0859f240609dc01989fb07d6328a019c1a70362077c0408030803300a42c98009000e000c1d786df0e26016400c912b11ae012200cc0170052069c1b880390006003c2d180070012016401982d90362019400c83df22f6040c9898280803304cc0bb809500c6164c29e85090076006498983c1009d00ce00380950072003c0e68da10b3e09dc04f803307be0bc410a817b068223fc0d84033800e04cc29e8ca3008606c414d81b9019229d2018c139000e099415d82170816244c8488df71bda0c446f740298012001c0d38269002e008401482c100620b6403480651aca0b7405e87b480630aec13481cd21923cc2014c1a704d2000c0048007075e00845d680170dbe1c4c01482db052609ac2818f30805309a400388e905920a9412e80eb1ff60fdc16c8ca30bf200d4924401b84ca000c0d8806900ca02c40e283f7047208dc12c805301fa00c4014803300360d944ef83ad1c5900c621d80310065014e046810f02521dec1de404d84d2359479880f102e9012601c81330a7a0b6c16082b5012a027c01f804903822a3c14d823a809304cc33f8063052e0a4c1e085b3065a299a01dc133060a32bc91185d114f100d61f987b506de2ed2018cbc100520c34033812f0b0100660048059016a3bbc395876b0d821cbc018400d8076248c0878054800700bc00184dd09c600642f382fb0bda003417888db0a0a00d42cf800d001e01a400b835501ce058c99e827913ce048a01ac2fb00a2085200cc1a7000609a4028801907e619da010c0f11e61000e01a802f01b6143c00384c700b2000c17d849508b6026c03e82c5096a02041bc817f032204cc07f839909fd000e00c8051034e00bc06d81f500ca01a456e8ae100063cc200cc0511ac9000e13480f1003223c428080210292054c0014035805e07d408c402f81de04ea004c03503b204ec004810f02ce012402581d9009a069c02f80351282493c07a807100a61edc6418019079e00a42198405033a073404640098092012c0ec804d00be003c01a895f001201ac11b894101ea04ec017810d020601c683d922c805f04541ef817d03b201c41f9807303d200bc94b9197026d01ce06c8e1e80e341ec416929703d21032035c1d9202611ac10d405f801e01240ec804d0002001c01a800b00d6017c0e6814d1e59017e099805f1bee387c65f82910f22200c11d406b83b216c40e6801e809b03d40ec80072256017c0478049000e44ac02f81d9001e002c24582c1006a43c436c86dd0e621e0c0578cbf005a1474026405f83b20332024c1d9006a04ec1744035806a076402c80c6806b07641b581d900a2069c3338b45006a003c33385fd000e076c1aa8345002e041c331866b024a05c400590e11b85011e3459062808703b47d08242807b4b3c3b580488073001c01c8043008e292a01cc07b000e00f401c805f00e2293c385807f244641cc03583df083602540a78112807344ac00382c30072292a023c047137a01fa023c2c3007300e40038a4e807301cc01c8043800e293201cc047008600e41f892cf0ede1cb47aa807f800e291a01cc08b031a062402f807107e23b5401c81010dd601644f580a71ef62af203ac0a705e21a9c1ef80590029011e160804380862714023868107e2133c55a87690f1e309c04a4043808601ae0038fe1148d010e003806b085a04cc42b8fad00861d8c3b287170f2e01d415a8a4480eb10b434086070bca37742fd8ac30c56165c0cd406b80d63f9c526405f83b201c403a800700be1c2a03ac0071496001c099870b00ea293403884d1003e0fc41748c392596197c0514075a25601d403dc007149501d600083eb244501ce003870a80e3001c4f6405181a20cfc00b81a5092e3f443538104809b0d04722403f82662a5c54882470c12293a018c04d03fe088c0608f50804f001c017801f004d00be09c8007003e033462f82c7031a02dc0808d35001e023400b800b1a3a00144a0847f1afe122c0728e4f0962450c0958543238100a6007807a800302ec1f5809d007a00bc05d80ab000200a404488df089e1d8c3a3809d010e00fc01889d5018a2b540288acf266e1c6c90482ff1bae44c47799089159501463b4878f0ec61d640e184d3093900fe044800714e600bc05d80ab0002022446f8087000e) (ReplayFast.packedGroup 5 0x3dfc3538001058e3dcc0af80270f9e006415d87d305d2014c1c8400180060004003818b07be04cc00e8021004a0b7c40e80de804b000c00380210002488c03740218006001c651401d800600347c58009000e02e404f80190f860ba40bd400d80120f7c001800714ca328a004c003000e00140198025019a003402c859f0011000e00e800301e5007600e8051005a000c01483ad004900760018117000e000c002802911ae000c002802900b600ca009c31b0059000e00182fb00a200740f98012803b00ac00b80070006014409983df03f200ec020801d02ee156c9258caf007a0c1200ec007026614f400182fb00a2131c1ef83f3003a00849428f310f1a0cec1be87530122295a020c1cd027d00ae00182fb00a20014009c025005a0edc00940038362001c00b8003000a06d40d980411efe1a9c617856300ae130c83d83cd07964c9c1b6837b061e00ac89d819d1e6218ec94c402b813e10ec3e1401987e62722001c00703620f7c019802b00320fcc83d80028013013c01684170742002202dc31b001a00b202cc269002600942fc83f307460e34004402b871e00aa02ac0052659014e0a4843506b900fe116803e807302fc01c40038006243a027c003033d01362a680388097046401c404997ce00e2021c22d051100ee8448038806f026401c4035842600e2019c0031afd00c60e28038805b000c6ba4029800635ea012c00319e1008e0018d7c8037000c6b940138006360a008cf07007100266bc8003801e002c0048003034e09a400882fb0026008c1a283550036034c1d987c28037069c0018025001209a400882fb14ca001c2be86e10d92382c6888e271c5a26ac21790e08027069c001801b001209a400882fb14ca0d441a684ed005a16940094023834e000c005800904d2004417d8a65000e15f436c92770052008c68e92971c2630bc2b183c91b9100a600181a7001209a400882fb14ca002c003857d0dba1e0c36c8731091630345ff8c2d076630dc1a0851d1861008e00181a7001209a400882fb14ca002c003857d24ee1b64398831f0632382c6888e25079236fc9938023002d004e00d8003034e004a011c35f02ae32d2010c53d10161d0c15b8ada8037000c08b81a7000600242c48268803304cc2678a79244603a2004c26500120144015400984ca267c004401384520502004c0090023000c08b4009801e00240088313063e002c798811d25422fac2c78013012e100c71a401180060512004c007034e046c428800b0dba1e0c36c8731000e38cc6888cb5076a38b41a0851d1c4d000e00180091fca00aa004c007001e000c00481a70b460ebc36e87830032)) (q (ReplayFast.packedGroup 4 0x10b4023817b0045002e00080e3000e006c7ad8661032244ac54789fb09a20a3c0198a5700861ef2001c00101c6001c1608095056a3d6c3318661001e002c161912b000600dc00a801900262a44441887f152e29b452e8075259e047c00887630ed2081438b878f23ce0a8c12684f50b5e127200cc0f30051005600080072256235a009c001000e3d6c3308003006e0b0404a82b50cc606441ef8013000a06141318267036a1a9c0268111002200c40818205006a08bc0fe837d002a41346ee876714a205cc5314015800e299c52b8a810e3e4122009c003001300240718001056a44ac00b804b009200e426783cd006602bc8ad40098002001c07182c1012a0ad47ad8663225629ac5478ddd00ea081400840038002001c07181d90582025415a8f5b0cf6003c00582c322560b44056853d11ae000c01e803f10e22a3c533886b0a2a1af426786af00ba181c3c4800906710036099867f14d62a1452d8607122d002638b83608007018c099853d000603b41e0823a800704cc29e80ad002a22fc547400180020024001802f022d00260008003003e000417d800300a217cc1f980090932028406b84e6801300041f982fb00a21ee2000c001022e000c0038005006603340028033000200a42fc8fe50025000600183df000e003c004800d1f16) (ReplayFast.packedGroup 3 0x2001c001912b047603b416182c1048e0ad404a823300c6181c9094003800e000489582c303220b0404a8063000600145488a970012006494583e7150d00260718007000244ac1618a97140213441ef801f008a00cc02a8aec800b0004003912b000a235c00c40058002000c15a8f5b0cc6002c004800500aa01347798049002d0026004800b8002038c00383df00060b0404a8063056a3d6c33d819122560b44056853d0016001402a811101ee040c006800f019a4aca007c00700c6299c554807880170004071800700060b0404a80630016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27094 : (runProg 6 (evenMask 217) (s27094,get4 s27094 0) p27094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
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
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h74 h76 h86 h88 h90 h92 h94 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27094 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4046,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5207 u86 86),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2319,(R Z6719 u92 92),Z2319,Z2319⟩,⟨(R u63 Z3125 63),Z7445,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4310 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1388 u92 92),(R (R Z5404 u86 86) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2543 49),Z6909,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),(R Z7651 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4632,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u36 Z1770 36),(R Z5869 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2731 113),(R Z7058 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3542⟩,⟨⟨(R u15 Z760 15),Z4858,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2087 42),(R (R Z6350 u24 24) u88 88),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2943 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4170,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z5264 u112 112),Z1082,Z1082⟩,⟨Z2352,(R Z6767 u92 92),Z2352,Z2352⟩,⟨Z3177,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u102 Z288 102),Z4358,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1470 u30 30),(R Z5495 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2575 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,Z7738,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z622 15),Z4700,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1838 36),(R (R Z6046 u24 24) u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2778 u38 38),(R (R (R Z7094 u24 24) u74 74) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5068,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2145 42),(R (R Z6392 u24 24) u88 88),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u90 Z2998 90),Z7278,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4210,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1177 u88 88),Z5312,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6820 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3219 94),(R (R Z7538 u24 24) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z344 79),Z4464,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5702 u112 112),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2635 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z7782,Z3397,Z3397⟩⟩,⟨⟨(R Z694 u30 30),(R Z4752 u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6136 u74 74),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2826 63),(R Z7144 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3666⟩,⟨⟨Z941,Z5091,Z941,Z941⟩,⟨Z2212,Z6548,Z2212,Z2212⟩,⟨(R u127 Z3051 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4270 u86 86),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1287,(R Z5355 u86 86),Z1287,Z1287⟩,⟨(R u113 Z2525 113),(R Z6884 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z406,Z4524,Z406,Z406⟩,⟨(R (R Z1630 u24 24) u30 30),Z5752,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2686,Z7006,Z2686,Z2686⟩,Z3495⟩,⟨⟨(R u15 Z739 15),(R Z4787 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1989,Z6199,Z1989,Z1989⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7188 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3756⟩,⟨⟨Z978,(R Z5183 u112 112),Z978,Z978⟩,⟨(R u42 Z2243 42),Z6658,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3095,Z7386,Z3095,Z3095⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4128 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R Z5218 u112 112),Z1038,Z1038⟩,⟨Z2329,Z6728,Z2329,Z2329⟩,⟨(R u63 Z3136 63),Z7486,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z247,Z4320,Z247,Z247⟩,⟨Z1393,(R (R Z5408 u86 86) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2547 49),Z6915,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),(R Z7658 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4640,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1813 u100 100),Z5963,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),(R Z7067 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3559⟩,⟨⟨(R u15 Z767 15),Z4897,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),(R (R Z6364 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),(R Z7233 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4178,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5290,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u42 Z2360 42),Z6790,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3199 u30 30),(R (R Z7525 u24 24) u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z302 15),Z4366,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 Z1480 94),(R Z5639 u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2594,Z6937,Z2594,Z2594⟩,⟨Z3324,Z7755,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R Z4710 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,(R Z6107 u74 74),Z1871,Z1871⟩,⟨(R u102 Z2787 102),(R (R Z7114 u74 74) u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3617⟩,⟨⟨(R Z885 u26 26),Z5072,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u42 Z2149 42),(R (R Z6398 u24 24) u88 88),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u90 Z3009 90),Z7284,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4240 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,(R Z5319 u86 86),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6843,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4472,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5729,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2652,Z6965,Z2652,Z2652⟩,⟨Z3418,Z7791,Z3418,Z3418⟩⟩,⟨⟨(R u94 Z711 94),Z4765,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u102 Z1957 102),(R Z6147 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),(R Z7159 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3683⟩,⟨⟨Z952,Z5125,Z952,Z952⟩,⟨Z2219,Z6563,Z2219,Z2219⟩,⟨(R u127 Z3062 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3966⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4292 u86 86),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),(R Z5360 u86 86),(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R u113 Z2529 113),(R Z6888 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),Z7591,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5853 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2695,Z7032,Z2695,Z2695⟩,Z3505⟩,⟨⟨(R u79 Z744 79),(R Z4797 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2006 104),Z6219,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2886,Z7196,Z2886,Z2886⟩,Z3761⟩,⟨⟨Z985,(R Z5189 u112 112),Z985,Z985⟩,⟨(R u36 Z2250 36),Z6672,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3100,(R (R Z7398 u24 24) u88 88),Z3100,Z3100⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4140,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,(R Z5243 u112 112),Z1064,Z1064⟩,⟨Z2342,(R Z6739 u74 74),Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z264,Z4328,Z264,Z264⟩,⟨Z1412,(R (R Z5414 u86 86) u112 112),Z1412,Z1412⟩,⟨(R u49 Z2551 49),(R Z6920 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),(R Z7677 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4676,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u36 Z1821 36),Z6011,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2753,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2753,Z2753⟩,Z3582⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4901,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2135,(R (R Z6371 u24 24) u88 88),Z2135,Z2135⟩,⟨Z2961,Z7251,Z2961,Z2961⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4188,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),Z5302,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2372 u38 38),(R (R Z6798 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3209,(R (R Z7529 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z314 15),Z4426,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1491,Z5660,Z1491,Z1491⟩,⟨(R u49 Z2610 49),Z6945,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3351,Z7760,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z658 79),(R Z4718 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z6116 u24 24) u74 74) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2796 102),(R Z7131 u74 74),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3642⟩,⟨⟨(R Z889 u26 26),(R Z5077 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u42 Z2153 42),Z6439,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3024 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4250,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1259 u26 26),(R Z5340 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2478 u40 40),Z6851,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3237 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4498 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5743 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,(R Z6980 u92 92),Z2665,Z2665⟩,⟨Z3458,Z7833,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),Z4771,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6158 u74 74),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2850 127),(R Z7165 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3718⟩,⟨⟨Z965,Z5145,Z965,Z965⟩,⟨Z2230,Z6587,Z2230,Z2230⟩,⟨Z3080,(R Z7333 u92 92),Z3080,Z3080⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4299 u86 86) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1349,(R Z5367 u86 86),Z1349,Z1349⟩,⟨(R u113 Z2533 113),(R Z6899 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),Z7625,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4540 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5858 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2699 u100 100),(R (R (R Z7039 u24 24) u74 74) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3524⟩,⟨⟨(R u79 Z748 79),Z4827,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2013 104),(R (R Z6238 u24 24) u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2899 104),(R (R Z7202 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3765⟩,⟨⟨Z999,(R Z5196 u86 86),Z999,Z999⟩,⟨(R u36 Z2259 36),Z6690,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3111,(R (R Z7403 u24 24) u88 88),Z3111,Z3111⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4148,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1071 u86 86),(R Z5254 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2347,Z6759,Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4350,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1447,Z5440,Z1447,Z1447⟩,⟨(R u113 Z2571 113),Z6927,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3297 127),(R Z7685 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4688,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u36 Z1828 36),(R Z6031 u74 74),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2774 u38 38),(R (R (R Z7090 u24 24) u74 74) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5060,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2141 42),(R (R Z6386 u24 24) u88 88),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u42 Z2977 42),Z7256,(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4192 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1168,(R Z5308 u112 112),Z1168,Z1168⟩,⟨(R u102 Z2394 102),(R (R Z6803 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3214,(R (R Z7534 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z334 79),Z4452,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1530 94),(R Z5694 u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2624 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,Z7765,Z3380,Z3380⟩⟩,⟨⟨Z671,Z4728,Z671,Z671⟩,⟨(R u102 Z1906 102),(R (R Z6124 u74 74) u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2811 63),(R Z7135 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3656⟩,⟨⟨Z917,(R (R Z5084 u86 86) u112 112),Z917,Z917⟩,⟨Z2189,(R Z6483 u92 92),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z7305,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3884⟩⟩,⟨⟨⟨Z141,(R Z4262 u86 86),Z141,Z141⟩,⟨(R u90 Z1265 90),(R Z5349 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2511 49),Z6859,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4508,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5748 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,Z6998,Z2678,Z2678⟩,⟨Z3488,Z7840,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),Z4782,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1968 102),(R Z6166 u74 74),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2860,Z7173,Z2860,Z2860⟩,Z3733⟩,⟨⟨Z970,Z5169,Z970,Z970⟩,⟨Z2238,Z6607,Z2238,Z2238⟩,⟨Z3089,Z7359,Z3089,Z3089⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4303 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1357,(R Z5371 u86 86),Z1357,Z1357⟩,⟨(R u113 Z2537 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),(R Z7646 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4548,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u42 (R u36 Z1726 36) 42),(R Z5863 u112 112),(R u42 (R u36 Z1726 36) 42),(R u42 (R u36 Z1726 36) 42)⟩,⟨(R u49 Z2707 49),(R Z7050 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3533⟩,⟨⟨(R u79 Z752 79),Z4854,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6283,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2921 49),(R (R Z7209 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3793⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z5203 u86 86),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2304,Z6698,Z2304,Z2304⟩,⟨(R Z3121 u92 92),(R (R Z7409 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R Z4036 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4048,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5209,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2326,Z6721,Z2326,Z2326⟩,⟨(R u63 Z3126 63),Z7451,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4311 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1389 u92 92),(R Z5405 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2544 49),Z6911,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),(R Z7652 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4634 u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1791,(R Z5871 u112 112),Z1791,Z1791⟩,⟨(R u113 Z2733 113),(R Z7062 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3543⟩,⟨⟨(R u15 Z761 15),(R Z4879 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2089 42),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2946 113),(R (R Z7214 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4172,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,Z5265,Z1083,Z1083⟩,⟨(R u42 Z2354 42),Z6776,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3185,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u102 Z291 102),Z4360,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1471 u30 30),(R Z5503 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2576 113),Z6933,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3320,Z7740,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z634 15),Z4704,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u36 Z1840 36) u40 40),(R (R Z6047 u24 24) u88 88),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R Z2779 u38 38),(R (R Z7108 u74 74) u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5069 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2146 42),(R (R Z6394 u24 24) u88 88),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3002,Z7279,Z3002,Z3002⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4212,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1179 u88 88),(R Z5314 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6824 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3221 94),(R (R Z7542 u24 24) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z346 79),Z4466,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5703 u112 112),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2636 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z7787,Z3399,Z3399⟩⟩,⟨⟨(R Z695 u30 30),Z4757,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6139 u74 74),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2834 127),(R Z7150 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3668⟩,⟨⟨Z948,Z5099,Z948,Z948⟩,⟨Z2214,Z6551,Z2214,Z2214⟩,⟨(R u127 Z3056 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3926⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4272 u86 86),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5357 u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u113 Z2526 113),(R Z6885 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4530,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5824 u112 112),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2688,Z7007,Z2688,Z2688⟩,Z3496⟩,⟨⟨(R u15 Z741 15),(R Z4788 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),Z6203,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7190 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3758⟩,⟨⟨Z979,Z5186,Z979,Z979⟩,⟨(R u42 (R u36 Z2244 36) 42),Z6663,(R u42 (R u36 Z2244 36) 42),(R u42 (R u36 Z2244 36) 42)⟩,⟨Z3096,Z7387,Z3096,Z3096⟩,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,Z5235,Z1046,Z1046⟩,⟨Z2338,(R Z6731 u74 74),Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z249,Z4322,Z249,Z249⟩,⟨Z1399,(R Z5411 u86 86),Z1399,Z1399⟩,⟨(R u49 Z2548 49),Z6916,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),(R Z7664 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4644,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1814 u100 100),(R (R Z5974 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3560⟩,⟨⟨(R u15 Z768 15),(R Z4898 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2131 u106 106),(R (R Z6366 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),(R Z7235 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4180,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5291,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u42 Z2361 42),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3200 u30 30),(R (R Z7526 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z305 15),Z4368,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 Z1481 94),(R Z5643 u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2597 49),Z6942,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,Z7757,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R Z4712 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1892 u38 38),(R Z6108 u74 74),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2790,(R (R Z7117 u74 74) u92 92),Z2790,Z2790⟩,Z3618⟩,⟨⟨(R Z886 u26 26),(R Z5073 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u42 Z2150 42),(R (R Z6399 u24 24) u88 88),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z3012 u106 106),Z7288,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4241,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1247,(R (R Z5323 u86 86) u112 112),Z1247,Z1247⟩,⟨(R Z2475 u40 40),Z6844,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3233 63),(R (R Z7552 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4484,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5731,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,Z6966,Z2658,Z2658⟩,⟨Z3452,Z7793,Z3452,Z3452⟩⟩,⟨⟨(R u94 Z713 94),Z4766,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u102 Z1959 102),(R Z6148 u74 74),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2846 127),(R Z7161 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3684⟩,⟨⟨Z960,Z5140,Z960,Z960⟩,⟨Z2223,Z6568,Z2223,Z2223⟩,⟨(R u127 Z3063 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3978⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4294 u86 86),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1341,(R Z5361 u86 86),Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R Z6891 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),Z7595,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4535,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5854,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2696 u100 100),Z7034,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3506⟩,⟨⟨(R u79 Z745 79),(R Z4798 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2007 104),Z6223,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2888 104),Z7198,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3762⟩,⟨⟨Z986,Z5190,Z986,Z986⟩,⟨(R u42 (R u36 Z2253 36) 42),Z6674,(R u42 (R u36 Z2253 36) 42),(R u42 (R u36 Z2253 36) 42)⟩,⟨Z3105,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3105,Z3105⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,Z5244,Z1065,Z1065⟩,⟨Z2343,(R Z6745 u74 74),Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4338,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5415 u86 86),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u113 Z2568 113),Z6922,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),(R Z7679 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4678 u112 112),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u36 Z1822 36),Z6015,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2755,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2755,Z2755⟩,Z3585⟩,⟨⟨(R u79 Z792 79),Z4903,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u42 Z2138 42),(R (R Z6378 u24 24) u88 88),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2965,Z7252,Z2965,Z2965⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4189 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),(R Z5303 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 Z2382 102),(R (R Z6800 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3210 94),(R (R Z7530 u24 24) u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z317 15),Z4428,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1499,Z5682,Z1499,Z1499⟩,⟨(R u113 Z2621 113),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z7761,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z659 79),(R Z4720 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1899 102),(R Z6120 u74 74),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2801 u86 86),(R Z7132 u74 74),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3644⟩,⟨⟨(R u90 Z904 90),(R Z5080 u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u42 Z2154 42),(R Z6455 u92 92),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3025 63),Z7294,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4252,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1260 u26 26),(R Z5341 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2479 u40 40),Z6852,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3238 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z380,(R Z4500 u112 112),Z380,Z380⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5744,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2666 36),Z6992,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3460,Z7835,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z727 15),Z4773,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6159 u74 74),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2852 127),(R Z7166 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3719⟩,⟨⟨Z966,Z5146,Z966,Z966⟩,⟨Z2235,Z6591,Z2235,Z2235⟩,⟨Z3085,(R Z7341 u92 92),Z3085,Z3085⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4300 u86 86) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1350,(R Z5368 u86 86),Z1350,Z1350⟩,⟨(R u113 Z2534 113),(R Z6900 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z7629,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4542,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5860,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z7043 u74 74),Z2700,Z2700⟩,Z3525⟩,⟨⟨(R u79 Z749 79),(R Z4834 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2029,Z6255,Z2029,Z2029⟩,⟨(R u104 Z2902 104),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3767⟩,⟨⟨Z1000,(R Z5197 u86 86),Z1000,Z1000⟩,⟨(R u76 Z2278 76),Z6691,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3114,(R (R Z7406 u24 24) u88 88),Z3114,Z3114⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4158,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u86 86),Z5255,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2348,Z6760,Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4352,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1464,(R Z5460 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2572 113),Z6929,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),Z7733,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4692,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u36 Z1832 36),(R Z6032 u74 74),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2775,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2775,Z2775⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5061,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2142 42),(R (R Z6387 u24 24) u88 88),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z2987 u26 26),Z7260,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1171,(R Z5309 u112 112),Z1171,Z1171⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6804 u24 24) u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3215,(R (R Z7535 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z340 79),(R Z4454 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5695,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2632 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,Z7766,Z3392,Z3392⟩⟩,⟨⟨Z682,Z4730,Z682,Z682⟩,⟨(R u102 Z1907 102),(R Z6131 u74 74),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2814 63),(R Z7136 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3661⟩,⟨⟨Z922,(R Z5085 u86 86),Z922,Z922⟩,⟨Z2191,Z6535,Z2191,Z2191⟩,⟨(R u127 Z3045 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3885⟩⟩,⟨⟨⟨Z147,(R Z4264 u86 86),Z147,Z147⟩,⟨(R u90 Z1267 90),(R Z5350 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2515 49),Z6875,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),(R (R Z7560 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4510,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1606,(R Z5749 u112 112),Z1606,Z1606⟩,⟨Z2680,Z6999,Z2680,Z2680⟩,⟨Z3489,Z7843,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z732 15),Z4783,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1969 102),(R Z6168 u74 74),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2870,(R (R Z7174 u24 24) u88 88),Z2870,Z2870⟩,Z3735⟩,⟨⟨Z972,(R Z5179 u112 112),Z972,Z972⟩,⟨Z2240,Z6611,Z2240,Z2240⟩,⟨Z3091,Z7360,Z3091,Z3091⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4306 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1361,(R (R Z5393 u86 86) u112 112),Z1361,Z1361⟩,⟨(R u113 Z2538 113),(R Z6905 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,(R Z7647 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z531 15),Z4550,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u42 (R u36 Z1727 36) 42),(R Z5864 u112 112),(R u42 (R u36 Z1727 36) 42),(R u42 (R u36 Z1727 36) 42)⟩,⟨(R u49 Z2717 49),(R Z7051 u74 74),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3536⟩,⟨⟨(R u79 Z753 79),(R Z4855 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z6294 u24 24) u88 88),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u49 Z2927 49),(R (R Z7210 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3794⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R (R Z5204 u86 86) u112 112),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2312,Z6703,Z2312,Z2312⟩,⟨(R Z3122 u92 92),(R (R Z7410 u24 24) u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4122,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5211,Z1023,Z1023⟩,⟨Z2327,Z6722,Z2327,Z2327⟩,⟨(R u63 Z3127 63),Z7459,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4312 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1390 u92 92),(R Z5406 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2545 49),Z6913,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),(R Z7656 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4636 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1808,Z5872,Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R Z7065 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3553⟩,⟨⟨(R u15 Z762 15),(R Z4890 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2122,(R (R Z6362 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u113 Z2947 113),(R Z7228 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4174 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,Z5266,Z1086,Z1086⟩,⟨(R u42 Z2355 42),Z6777,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3194,(R (R Z7522 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z294 u86 86),Z4362,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1478 94),Z5506,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2577 113),(R Z6934 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3321,Z7747,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z645 79),Z4706,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u36 Z1843 36) u40 40),Z6087,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2781,(R (R Z7112 u74 74) u92 92),Z2781,Z2781⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5070,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2147 42),(R (R Z6395 u24 24) u88 88),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u90 Z3004 90),Z7281,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4234,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1180 u88 88),(R Z5315 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6826 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3222 94),(R (R Z7543 u24 24) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z349,Z4468,Z349,Z349⟩,⟨(R u94 Z1542 94),Z5705,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2645,Z6961,Z2645,Z2645⟩,⟨Z3412,Z7788,Z3412,Z3412⟩⟩,⟨⟨(R u94 Z705 94),Z4763,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6140 u74 74),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2837 127),(R Z7151 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3670⟩,⟨⟨Z950,Z5100,Z950,Z950⟩,⟨Z2217,Z6555,Z2217,Z2217⟩,⟨(R u127 Z3057 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3930⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4282 u86 86),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5358 u86 86),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2527 113),(R Z6886 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4532,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1659,(R Z5828 u112 112),Z1659,Z1659⟩,⟨Z2691,Z7026,Z2691,Z2691⟩,Z3498⟩,⟨⟨(R u79 Z742 79),(R (R Z4795 u86 86) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),Z6211,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7192,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3759⟩,⟨⟨Z980,(R Z5187 u112 112),Z980,Z980⟩,⟨(R u36 Z2247 36),Z6667,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3097,Z7390,Z3097,Z3097⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1048,Z5236,Z1048,Z1048⟩,⟨Z2339,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3151 127),(R (R Z7492 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z258,Z4324,Z258,Z258⟩,⟨Z1401,(R (R Z5412 u86 86) u112 112),Z1401,Z1401⟩,⟨(R u49 Z2549 49),Z6917,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),(R Z7673 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4646,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1815 u100 100),Z5991,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),(R Z7080 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3561⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4899 u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2133 u106 106),(R (R Z6367 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),(R Z7236 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4184,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z5299 u112 112),Z1129,Z1129⟩,⟨Z2364,(R (R Z6796 u24 24) u88 88),Z2364,Z2364⟩,⟨(R Z3201 u30 30),(R (R Z7527 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z308 15),Z4422,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1482 94),(R Z5648 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2598 49),Z6943,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z7758,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R Z4714 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z6114 u24 24) u74 74) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2791 102),(R Z7128 u74 74),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3619⟩,⟨⟨Z887,(R Z5075 u86 86),Z887,Z887⟩,⟨(R u42 Z2151 42),(R (R Z6400 u24 24) u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3018,Z7290,Z3018,Z3018⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4243,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1248,(R Z5325 u86 86),Z1248,Z1248⟩,⟨(R Z2476 u40 40),Z6845,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3234 63),(R (R Z7553 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4492,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5739 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2660,(R Z6973 u92 92),Z2660,Z2660⟩,⟨Z3455,Z7794,Z3455,Z3455⟩⟩,⟨⟨(R u94 Z717 94),Z4767,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6150 u74 74),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2847 127),(R Z7162 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3686⟩,⟨⟨Z961,Z5143,Z961,Z961⟩,⟨Z2224,Z6571,Z2224,Z2224⟩,⟨Z3068,(R (R Z7319 u24 24) u88 88),Z3068,Z3068⟩,Z3980⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4296 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1343,(R Z5362 u86 86),Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R Z6895 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z7603,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4536,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5855,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2697 u100 100),(R Z7037 u74 74),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3510⟩,⟨⟨(R u79 Z746 79),Z4802,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2009 104),Z6227,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2891 104),Z7199,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3763⟩,⟨⟨Z990,(R Z5193 u86 86),Z990,Z990⟩,⟨(R u42 Z2254 42),Z6679,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3108,(R (R Z7401 u24 24) u88 88),Z3108,Z3108⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1069,Z5246,Z1069,Z1069⟩,⟨Z2344,(R (R Z6750 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4340,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5416 u86 86),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2569 113),Z6923,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),(R Z7682 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R Z4680 u112 112),(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R u36 Z1826 36),Z6019,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2764,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2764,Z2764⟩,Z3587⟩,⟨⟨Z811,(R Z5057 u86 86),Z811,Z811⟩,⟨(R u42 Z2139 42),(R (R Z6382 u24 24) u88 88),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u42 Z2968 42),Z7254,(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4190 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,Z5306,Z1155,Z1155⟩,⟨(R u102 Z2383 102),(R (R Z6801 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u94 Z3212 94),(R (R Z7531 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z320 15),Z4440,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5684,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2622 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,Z7762,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),Z4724,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1900 102),(R (R Z6122 u74 74) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2806,(R Z7133 u74 74),Z2806,Z2806⟩,Z3645⟩,⟨⟨(R u90 Z905 90),(R Z5082 u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u42 Z2155 42),(R Z6478 u92 92),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3031 63),(R Z7295 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4254 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1262 90),(R Z5344 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2509 49),Z6853,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),(R (R Z7557 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4502,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5746,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2667 36),Z6995,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3465,Z7836,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),(R Z4780 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6162 u74 74),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2855,(R Z7169 u74 74),Z2855,Z2855⟩,Z3721⟩,⟨⟨Z967,Z5147,Z967,Z967⟩,⟨Z2236,Z6595,Z2236,Z2236⟩,⟨Z3086,Z7353,Z3086,Z3086⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4301 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1355,(R (R Z5369 u86 86) u112 112),Z1355,Z1355⟩,⟨(R u113 Z2535 113),Z6901,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z7630,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4544,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5861,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),(R Z7047 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3527⟩,⟨⟨(R u79 Z750 79),Z4836,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6275,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2907 u88 88),(R (R Z7205 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3773⟩,⟨⟨Z1006,(R Z5200 u86 86),Z1006,Z1006⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6694,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R Z3119 u92 92),(R (R Z7407 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4160,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u86 86),Z5256,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2349 42),Z6764,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3166 127),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4354 u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1465,Z5461,Z1465,Z1465⟩,⟨(R u113 Z2573 113),Z6930,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R Z3316 u112 112),Z7736,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z618,(R Z4694 u112 112),Z618,Z618⟩,⟨(R u36 Z1833 36),Z6042,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2776 u38 38),(R (R (R Z7092 u24 24) u74 74) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5062,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2143 42),(R (R Z6388 u24 24) u88 88),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2992,Z7262,Z2992,Z2992⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4206,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1174,Z5310,Z1174,Z1174⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6805 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3216 94),(R (R Z7536 u24 24) u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4456 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5699,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2633 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,Z7767,Z3393,Z3393⟩⟩,⟨⟨Z689,Z4732,Z689,Z689⟩,⟨Z1923,(R Z6132 u74 74),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z7140 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3663⟩,⟨⟨Z939,(R Z5086 u86 86),Z939,Z939⟩,⟨Z2203,Z6539,Z2203,Z2203⟩,⟨(R u127 Z3049 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4266 u86 86),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u90 Z1268 90),(R Z5351 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2518 49),Z6878,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4512,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5750,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2682,Z7000,Z2682,Z2682⟩,⟨Z3491,Z7845,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z734 15),(R Z4784 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1975 102),(R (R Z6178 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2880 u40 40),Z7178,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3739⟩,⟨⟨Z973,Z5180,Z973,Z973⟩,⟨Z2241,Z6615,Z2241,Z2241⟩,⟨Z3092,Z7361,Z3092,Z3092⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4308 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R Z5395 u86 86),Z1381,Z1381⟩,⟨(R u113 Z2540 113),Z6907,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),(R Z7648 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4552,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5865 u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2719 49),(R Z7052 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3538⟩,⟨⟨(R u79 Z757 79),Z4856,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,Z6299,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R (R Z7211 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3797⟩,⟨⟨(R Z1019 u88 88),(R Z5205 u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2316,Z6715,Z2316,Z2316⟩,⟨(R Z3123 u92 92),(R Z7411 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4126 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,Z5216,Z1025,Z1025⟩,⟨Z2328,Z6727,Z2328,Z2328⟩,⟨(R u63 Z3128 63),Z7484,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z244,Z4318,Z244,Z244⟩,⟨(R Z1392 u92 92),(R Z5407 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2546 49),Z6914,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),(R Z7657 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4638,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1812 u100 100),(R Z5959 u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R Z7066 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3555⟩,⟨⟨(R u15 Z766 15),(R Z4894 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2125,(R (R Z6363 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z7229 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4176 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5267,Z1095,Z1095⟩,⟨Z2358,(R (R Z6779 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3198,(R (R Z7523 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z300,Z4364,Z300,Z300⟩,⟨(R u94 Z1479 94),(R Z5604 u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2593,Z6936,Z2593,Z2593⟩,⟨Z3323,Z7754,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z646 79),Z4708,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z6103 u74 74),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u102 Z2782 102),(R (R Z7113 u74 74) u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3616⟩,⟨⟨Z864,Z5071,Z864,Z864⟩,⟨(R u42 Z2148 42),(R (R Z6397 u24 24) u88 88),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u90 Z3006 90),Z7282,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4238 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,(R Z5316 u86 86),Z1181,Z1181⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6839,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,(R (R Z7544 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R Z374 u24 24),Z4470,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5728 u112 112),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2647,Z6962,Z2647,Z2647⟩,⟨Z3413,Z7790,Z3413,Z3413⟩⟩,⟨⟨(R u94 Z707 94),(R Z4764 u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u102 Z1955 102),(R Z6146 u74 74),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2840 127),(R Z7158 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3680⟩,⟨⟨Z951,Z5116,Z951,Z951⟩,⟨Z2218,Z6559,Z2218,Z2218⟩,⟨(R u127 Z3061 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3950⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4284 u86 86),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z5359 u86 86) u112 112),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u113 Z2528 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4533,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5836,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u100 100),Z7028,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3500⟩,⟨⟨(R u79 Z743 79),(R Z4796 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2004 104),Z6215,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7193,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3760⟩,⟨⟨Z984,(R Z5188 u112 112),Z984,Z984⟩,⟨Z2248,Z6669,Z2248,Z2248⟩,⟨Z3099,Z7395,Z3099,Z3099⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,Z5241,Z1063,Z1063⟩,⟨Z2340,(R Z6738 u74 74),Z2340,Z2340⟩,⟨(R u127 Z3152 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z261,Z4326,Z261,Z261⟩,⟨Z1403,(R (R Z5413 u86 86) u112 112),Z1403,Z1403⟩,⟨(R u49 Z2550 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),(R Z7674 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4648,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u36 Z1820 36),Z5999,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2750,(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),Z2750,Z2750⟩,Z3581⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4900 u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2134 u106 106),(R (R Z6370 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),Z7248,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4186,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1150 u24 24),Z5300,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2367 42),(R (R Z6797 u24 24) u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3208,(R (R Z7528 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z309 15),Z4424,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1490,(R Z5659 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2609 49),Z6944,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3328,Z7759,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z657 79),(R Z4716 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z6115 u24 24) u74 74) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2793 102),(R Z7129 u74 74),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3620⟩,⟨⟨(R Z888 u26 26),(R Z5076 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u42 Z2152 42),Z6411,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 Z3023 63),Z7292,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4246,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1256 u26 26),(R Z5326 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2477,Z6850,Z2477,Z2477⟩,⟨(R u63 Z3235 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4496,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5742,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2664 36),(R Z6979 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3456,Z7814,Z3456,Z3456⟩⟩,⟨⟨(R Z719 u74 74),(R Z4768 u86 86),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6155 u74 74),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2849 127),(R Z7164 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3716⟩,⟨⟨Z964,(R Z5144 u112 112),Z964,Z964⟩,⟨Z2229,Z6580,Z2229,Z2229⟩,⟨Z3071,Z7330,Z3071,Z3071⟩,Z3982⟩⟩,⟨⟨⟨Z194,(R (R Z4298 u86 86) u112 112),Z194,Z194⟩,⟨Z1344,(R Z5365 u86 86),Z1344,Z1344⟩,⟨(R u113 Z2532 113),(R Z6898 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z7621,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4538 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5857 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2698 u100 100),(R Z7038 u74 74),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3517⟩,⟨⟨(R u79 Z747 79),Z4810,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),Z6235,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2897 104),Z7201,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3764⟩,⟨⟨(R Z993 u24 24),(R Z5195 u86 86),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u42 (R u36 Z2256 36) 42),Z6683,(R u42 (R u36 Z2256 36) 42),(R u42 (R u36 Z2256 36) 42)⟩,⟨Z3109,(R (R Z7402 u24 24) u88 88),Z3109,Z3109⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u86 86),Z5247,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2345,Z6754,Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4348,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5417 u86 86),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u113 Z2570 113),Z6926,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),(R Z7684 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4684,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R u36 Z1827 36),Z6023,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2768,(R (R (R Z7089 u24 24) u74 74) u88 88),Z2768,Z2768⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5058,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2140 42),(R (R Z6383 u24 24) u88 88),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2976,Z7255,Z2976,Z2976⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4191 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R Z5307 u112 112),Z1167,Z1167⟩,⟨Z2384,(R (R Z6802 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u94 Z3213 94),(R (R Z7533 u24 24) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z328 79),Z4450,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1529 94),Z5693,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2623 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,Z7763,Z3378,Z3378⟩⟩,⟨⟨Z669,Z4726,Z669,Z669⟩,⟨(R u102 Z1901 102),(R (R Z6123 u74 74) u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2808 63),(R Z7134 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3654⟩,⟨⟨(R Z913 u86 86),(R Z5083 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u42 Z2156 42),(R Z6479 u92 92),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3036 63),Z7304,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4255 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1264 90),(R (R Z5348 u86 86) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2510 49),Z6855,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R (R Z7558 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z390,Z4504,Z390,Z390⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5747 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2669,Z6996,Z2669,Z2669⟩,⟨Z3467,Z7839,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z730 15),Z4781,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6163 u74 74),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2859,(R Z7170 u74 74),Z2859,Z2859⟩,Z3724⟩,⟨⟨Z969,(R Z5168 u112 112),Z969,Z969⟩,⟨Z2237,Z6600,Z2237,Z2237⟩,⟨Z3087,Z7356,Z3087,Z3087⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4302 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,(R Z5370 u86 86),Z1356,Z1356⟩,⟨(R u113 Z2536 113),Z6902,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),(R Z7643 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨Z1712,Z5862,Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R Z7048 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3531⟩,⟨⟨(R u79 Z751 79),Z4853,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6279,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2912,(R (R Z7206 u24 24) u88 88),Z2912,Z2912⟩,Z3774⟩,⟨⟨Z1012,(R Z5202 u86 86),Z1012,Z1012⟩,⟨Z2295,Z6695,Z2295,Z2295⟩,⟨(R Z3120 u92 92),(R (R Z7408 u24 24) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R Z4034 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4168,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,Z5260,Z1075,Z1075⟩,⟨Z2351,(R (R Z6765 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3175,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u102 Z286 102),(R Z4356 u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1468 u30 30),Z5463,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2574 113),Z6931,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3317,Z7737,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z621 15),(R Z4696 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1834 36),Z6043,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2777 u38 38),(R (R (R Z7093 u24 24) u74 74) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5067,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u42 Z2144 42),(R (R Z6390 u24 24) u88 88),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u90 Z2995 90),Z7263,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4208,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),Z5311,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6819 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3218 94),(R (R Z7537 u24 24) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z343 79),Z4460,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1536 94),Z5700,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2634 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7768,Z3395,Z3395⟩⟩,⟨⟨(R Z692 u30 30),Z4751,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6135 u74 74),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2824 63),(R Z7142 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3665⟩,⟨⟨Z940,(R Z5087 u86 86),Z940,Z940⟩,⟨Z2211,Z6547,Z2211,Z2211⟩,⟨(R u127 Z3050 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3895⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4268 u86 86),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1280,(R Z5352 u86 86),Z1280,Z1280⟩,⟨(R u49 Z2524 49),Z6881,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4522,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1629 u30 30),Z5751,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2684,Z7004,Z2684,Z2684⟩,⟨Z3493,Z7852,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),(R Z4786 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,Z6195,Z1977,Z1977⟩,⟨(R Z2881 u24 24),Z7186,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3746⟩,⟨⟨Z974,Z5181,Z974,Z974⟩,⟨Z2242,Z6619,Z2242,Z2242⟩,⟨Z3094,Z7368,Z3094,Z3094⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4309 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,(R Z5396 u86 86),Z1382,Z1382⟩,⟨(R u49 Z2542 49),Z6908,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R Z7649 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4628,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3540⟩,⟨⟨Z758,Z4857,Z758,Z758⟩,⟨(R u42 Z2084 42),(R Z6303 u92 92),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2940 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩,⟨⟨(R Z1020 u92 92),(R Z5206 u86 86),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2318,(R (R Z6717 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3124,(R Z7432 u92 92),Z3124,Z3124⟩,Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27094 ok27094)
