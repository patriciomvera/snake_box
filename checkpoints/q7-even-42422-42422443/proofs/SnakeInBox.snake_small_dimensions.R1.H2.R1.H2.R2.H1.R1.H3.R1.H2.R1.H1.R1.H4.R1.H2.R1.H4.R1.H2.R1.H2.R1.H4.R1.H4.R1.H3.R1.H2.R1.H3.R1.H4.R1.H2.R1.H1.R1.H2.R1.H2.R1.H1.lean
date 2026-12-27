import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s22799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102265520603188) (lf 57349) (lf 57349)) (node (lf 7315218469) (lf 131954818023476) (lf 7315218469) (lf 7315218469)) (node (lf 12470512451469747699730) (lf 1004410480452206634) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956283577) (lf 8707773020082839044132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11476885643) (lf 113259361976336) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957911) (lf 8855401031261475225664) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 1004418178778546244) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 8117459206319666413624) (lf 2023615) (lf 2023615))) (node (node (lf 10268893331) (lf 1117002668952191000) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 136354072559706) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196226605860044900) (lf 6936642379230459625480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408175)) (node (node (lf 8191210140627507527822) (lf 13825064988) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 990873288258060308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194349) (lf 8560136008302017871892) (lf 16175194349) (lf 16175194349)) (lf 3195235))) (node (node (node (lf 1089541) (lf 1597516) (lf 1089541) (lf 1089541)) (node (lf 1581231) (lf 1008923970718318644) (lf 1581231) (lf 1581231)) (node (lf 999917328870719638) (lf 860288695843356722) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 9003074048749571244070) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 963853888912588824) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 15034024032) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 1004418178912763974) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 8117459208518689669180) (lf 17249050817) (lf 17249050817))) (node (node (lf 101715094462613) (lf 8043744270026546003992) (lf 101715094462613) (lf 101715094462613)) (node (lf 516155) (lf 134155384815679) (lf 516155) (lf 516155)) (node (lf 8255266891) (lf 7231952413996934955016) (lf 8255266891) (lf 8255266891)) (lf 3375425)) (node (node (lf 303139) (lf 864786790262145070) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 860290893927120932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846332147) (lf 9003074038853966594068) (lf 16846332147) (lf 16846332147)) (lf 3178869))) (node (node (node (lf 13221798021) (lf 7895891089861657165840) (lf 13221798021) (lf 13221798021)) (node (lf 837769598262853778) (lf 963870381587398710) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439179) (lf 882806688410271800) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 8560136020396645777450) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1543675923) (lf 837753097467363352) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780440) (lf 1117005965339246668) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315726437) (lf 1044946171204460618) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 9003074065242245660740) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 105557411659804) (lf 14698373275) (lf 14698373275)) (node (lf 9445602264933595545760) (lf 1004411577682149384) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8389533805) (lf 7305649324896429572116) (lf 8389533805) (lf 8389533805)) (lf 3260743)) (node (node (lf 12282290311) (lf 1008901980485681198) (lf 12282290311) (lf 12282290311)) (node (lf 59929625468997) (lf 1062972118612672548) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028083) (lf 6936777502612443775012) (lf 139104933028083) (lf 139104933028083)) (lf 3506559))) (node (node (node (lf 1188959098322862084) (lf 1116971880478572560) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538930286613) (lf 1080973874617516096) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398229021) (lf 1004411581171810364) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 9002857882564526833714) (lf 1056879) (lf 1056879))) (node (node (lf 29139004497941) (lf 837753098675372056) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010609527555859234970) (lf 1117024657037197388) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 1044957723861254236) (lf 16443547845) (lf 16443547845)) (lf 3522845)) (node (node (lf 188431) (lf 12885426204) (lf 188431) (lf 188431)) (node (lf 125357748953282) (lf 860277698713649172) (lf 125357748953282) (lf 125357748953282)) (node (lf 16175194343) (lf 7305712375291212873748) (lf 16175194343) (lf 16175194343)) (lf 3293523)) (node (node (lf 1515657) (lf 1135009369000722484) (lf 1515657) (lf 1515657)) (node (lf 16175079631) (lf 945860936248999974) (lf 16175079631) (lf 16175079631)) (node (lf 16577781975) (lf 7231970443788607258660) (lf 16577781975) (lf 16577781975)) (lf 13087473688)))) (node (node (node (node (lf 155659) (lf 837769590745808950) (lf 155659) (lf 155659)) (node (lf 499749) (lf 117653516156980) (lf 499749) (lf 499749)) (node (lf 981902380672499858) (lf 909820589593149482) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410315284664) (lf 8707854084876131860516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 139275) (lf 117657408552976) (lf 139275) (lf 139275)) (node (lf 100617327796375) (lf 9298239982621621616704) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 1044942872669577284) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 8117513249515194957880) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 1008889885857775640) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 138553498501216) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257865) (lf 6567779555349635563528) (lf 15638257865) (lf 15638257865)) (lf 3522863)) (node (node (lf 2214797329) (lf 1117005965339246620) (lf 2214797329) (lf 2214797329)) (node (lf 15638012103) (lf 1044957719029415956) (lf 15638012103) (lf 15638012103)) (node (lf 16175177961) (lf 8117450179329202356244) (lf 16175177961) (lf 16175177961)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 16643981347) (lf 4630585349) (lf 4630585349)) (node (lf 1581201) (lf 1135039055815114804) (lf 1581201) (lf 1581201)) (node (lf 8120967255) (lf 891817741525762098) (lf 8120967255) (lf 8120967255)) (node (lf 2072701) (lf 9002812842170206535722) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 783709901536215064) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119897) (lf 981902379933450326) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 1044943972181205062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 9002920938456868274236) (lf 17248952545) (lf 17248952545))) (node (node (lf 720660063086346376) (lf 9150566928849641881624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564859) (lf 860278797419986952) (lf 1564859) (lf 1564859)) (node (lf 15906726091) (lf 8707709954294892953608) (lf 15906726091) (lf 15906726091)) (lf 3506497)) (node (node (lf 1351843) (lf 1116988373152989230) (lf 1351843) (lf 1351843)) (node (lf 120410416439435) (lf 891802892548751396) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 8707610890496253411364) (lf 16577880243) (lf 16577880243)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 864770297587531792) (lf 4764803079) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 9150593966940080570422) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 1004423675531460664) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653501) (lf 8707755008982864412714) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3422773267) (lf 10200973336) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665770) (lf 16107044940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 1062972121162809418) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 9003074072938827055186) (lf 3293449) (lf 3293449))) (node (node (lf 6241394717) (lf 131948911951900) (lf 6241394717) (lf 6241394717)) (node (lf 680003) (lf 945830694914506760) (lf 680003) (lf 680003)) (node (lf 1135039063399416036) (lf 9002749779680795328532) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195211)) (node (node (lf 12416508069) (lf 8265105211006091182126) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 860285396503117862) (lf 1695823) (lf 1695823)) (node (lf 138555110105330) (lf 8117369123332002562084) (lf 138555110105330) (lf 138555110105330)) (lf 819744752043212816))) (node (node (node (lf 13490004103) (lf 900825488254566416) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864341) (lf 963875879145537600) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057693) (lf 1044940129527726140) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 9003056040948131495986) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182836929063844724740) (lf 105563317338136) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227823600260169882) (lf 136353267253326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 1099000919389798492) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 1319063) (lf 1135012667535654940) (lf 1319063) (lf 1319063)) (node (lf 125357547602052) (lf 860285395295158292) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911055) (lf 6936804515414115024916) (lf 16040911055) (lf 16040911055)) (lf 3277145)) (node (node (lf 1044936279761125512) (lf 12885426228) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16174882961) (lf 1044940128051331110) (lf 16174882961) (lf 16174882961)) (node (lf 2039929) (lf 8560136017098110894116) (lf 2039929) (lf 2039929)) (lf 10939170844)))) (node (node (node (node (lf 1204357) (lf 1135009371618508858) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 138546787221556) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1044940128319766570) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9003074047650059616292) (lf 2056315) (lf 2056315))) (node (node (lf 5167620113) (lf 9150548910053085855760) (lf 5167620113) (lf 5167620113)) (node (lf 9076653869361651925142) (lf 119860189937740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1062972120760156228) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 9003002001051137835064) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 113259898847256) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 8855419057754612645974) (lf 8389107741) (lf 8389107741)) (node (lf 16712081641) (lf 8560027915313891016712) (lf 16712081641) (lf 16712081641)) (lf 3408183)) (node (node (lf 6509830161) (lf 16107044892) (lf 6509830161) (lf 6509830161)) (node (lf 15638012041) (lf 1099000914557960212) (lf 15638012041) (lf 15638012041)) (node (lf 1974509) (lf 9002902902068126203924) (lf 1974509) (lf 1974509)) (lf 3342697))) (node (node (node (lf 2483200005) (lf 1135026963804553306) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 189124053827670) (lf 1044940128856637490) (lf 189124053827670) (lf 189124053827670)) (node (lf 114852675792889672658419772) (lf 7453313361573549899818) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1187857) (lf 900815593186639896) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 1080987069293920352) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 1098987173548294214) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 9003056046445689634876) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635262088) (lf 9150666008041444212760) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11806492703664705601592) (lf 828737104602660872) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250187) (lf 8707773004689676255240) (lf 16846250187) (lf 16846250187)) (lf 3195205)) (node (node (lf 1351717) (lf 9150404811357684154414) (lf 1351717) (lf 1351717)) (node (lf 1053962173196812426) (lf 945860936114782244) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 7231889378995314442276) (lf 2007157) (lf 2007157)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 1008885487810871312) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864371) (lf 105565599039546) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 1062950674377728056) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 9003074050948594499626) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013707411) (lf 1116976278525083672) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 1008923970718318668) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564517) (lf 1044950575089516626) (lf 7852564517) (lf 7852564517)) (lf 3375377)) (node (node (lf 85837127663781805736280084) (lf 1116992771199516700) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 1044940126038065160) (lf 1728707) (lf 1728707)) (node (lf 138554371817700) (lf 6567806583544469602324) (lf 138554371817700) (lf 138554371817700)) (lf 3408207)) (node (node (lf 1368201) (lf 109963377033268) (lf 1368201) (lf 1368201)) (node (lf 16040714443) (lf 860290894061338662) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 6936804524210208047140) (lf 8121147447) (lf 8121147447)) (lf 10939924496))) (node (node (node (lf 13490069641) (lf 8855301925681393827856) (lf 13490069641) (lf 13490069641)) (node (lf 64324987297813) (lf 1135012667535753280) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438441861148) (lf 891820491177246788) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105567) (lf 8117414170323392626744) (lf 2105567) (lf 2105567))) (node (node (lf 10201768082) (lf 9150449835259330035736) (lf 10201768082) (lf 10201768082)) (node (lf 35738222026781) (lf 8855401038958056620110) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 1099005865245966440) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 1269911) (lf 117661166649372) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 882786897200971796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974385) (lf 8560117993903508357140) (lf 1974385) (lf 1974385)) (lf 3277149)) (node (node (lf 129205167055019) (lf 1116998268757737524) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955221397648) (lf 1098983323579875366) (lf 131955221397648) (lf 131955221397648)) (node (lf 8121131065) (lf 8117450188125295378468) (lf 8121131065) (lf 8121131065)) (lf 13423108124)))) (node (node (node (node (lf 1335431) (lf 1638435) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 14630469684) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 1062972119015325738) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 9002812839971183280166) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 819738698689249304) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558581) (lf 13826064462) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564941984) (lf 909835989198389318) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 8117450201319434911804) (lf 8657838145) (lf 8657838145))) (node (node (lf 1677893641) (lf 119856968712216) (lf 1677893641) (lf 1677893641)) (node (lf 138551351550138) (lf 9150666047623862812768) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925227) (lf 6936741458422261956616) (lf 1925227) (lf 1925227)) (lf 3391803)) (node (node (lf 15100813465) (lf 1008923970718318620) (lf 15100813465) (lf 15100813465)) (node (lf 58829174317131) (lf 765702102982148132) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852679251) (lf 8707854076080038838292) (lf 7852679251) (lf 7852679251)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 684626311687372816) (lf 11074084997) (lf 11074084997)) (node (lf 63225878437907) (lf 109963377213494) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398278219) (lf 1098983324385181746) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 8707691958588081111082) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1187983) (lf 8264925054926368129048) (lf 1187983) (lf 1187983)) (node (lf 12953526425) (lf 13825065036) (lf 12953526425) (lf 12953526425)) (node (lf 1925283) (lf 990902981514461258) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 9002920942854914785348) (lf 3260675) (lf 3260675))) (node (node (lf 12550627475) (lf 927837185984806940) (lf 12550627475) (lf 12550627475)) (node (lf 12953559225) (lf 882780300131205128) (lf 12953559225) (lf 12953559225)) (node (lf 1941613) (lf 6567779561946705330196) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 1368103) (lf 9298023799943902789678) (lf 1368103) (lf 1368103)) (node (lf 5167996997) (lf 1004423674189283364) (lf 5167996997) (lf 5167996997)) (node (lf 13724936103172250681396) (lf 8560054952304818077732) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 864770297587728400) (lf 13356032135) (lf 13356032135)) (node (lf 29140480991253) (lf 109964048302144) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 882810542942093372) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 9002839868166017318962) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013756563) (lf 100065759117336) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 1117012562409111628) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 1062972121699680338) (lf 15638241477) (lf 15638241477)) (lf 3277077)) (node (node (lf 778273) (lf 1008908577555300380) (lf 778273) (lf 778273)) (node (lf 11953940561512599404548) (lf 1062924286098661384) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584210991) (lf 9002776801278559600660) (lf 7584210991) (lf 7584210991)) (lf 3162451)) (node (node (lf 1515685) (lf 1080963973643681844) (lf 1515685) (lf 1515685)) (node (lf 8781650092016033906830) (lf 1004410480183771174) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 8117396144929766834212) (lf 16712130775) (lf 16712130775)) (lf 89620398637080))) (node (node (node (lf 614411) (lf 1008916277358231568) (lf 614411) (lf 614411)) (node (lf 31339772796967) (lf 123158187999296) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553499295962) (lf 909834883244310596) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056415) (lf 7453367412465659838520) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 13423018008) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 123159664394326) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 1099008059235991647) (lf 16577781959) (lf 16577781959)) (lf 3260711)) (node (node (lf 1237135) (lf 622620) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 1004413777510744084) (lf 118211393167559) (lf 118211393167559)) (node (lf 1657395039200723052) (lf 7305757411287486660628) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490145)) (node (node (lf 1053944578863022218) (lf 1638452) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 860288695306485802) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905775554793) (lf 8560181053094384680996) (lf 136905775554793) (lf 136905775554793)) (lf 131952334995484))))) (node (node (node (node (node (lf 90117) (lf 119857706909748) (lf 90117) (lf 90117)) (node (lf 499755) (lf 136352864600116) (lf 499755) (lf 499755)) (node (lf 12470512453668770955282) (lf 891817740988891178) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956185273) (lf 9002920925262728740900) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13624369291) (lf 7896134284241535614992) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669491) (lf 8855446067257749012544) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 990899676537126980) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 8707755016679445807160) (lf 1958111) (lf 1958111))) (node (node (lf 10268893319) (lf 927825091357147160) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311925) (lf 138553095848026) (lf 68723839311925) (lf 68723839311925)) (node (lf 1621357445551800420) (lf 8707529810309797806088) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440943)) (node (node (lf 2214830105) (lf 963883575726948380) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 1004423673115541524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194349) (lf 8707709960891962720276) (lf 16175194349) (lf 16175194349)) (lf 3260771))) (node (node (node (lf 73733) (lf 123156241842252) (lf 73733) (lf 73733)) (node (lf 1433745) (lf 1080987063388209204) (lf 1433745) (lf 1433745)) (node (lf 1108007568553951382) (lf 860290894866645042) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 6789203553321033809962) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956875) (lf 981868287690506264) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136281) (lf 16107765872) (lf 66524279136281) (lf 66524279136281)) (node (lf 843843) (lf 990900776048754758) (lf 843843) (lf 843843)) (node (lf 17249018097) (lf 8707755018878469062716) (lf 17249018097) (lf 17249018097))) (node (node (lf 88520954912905) (lf 8265105198911463276568) (lf 88520954912905) (lf 88520954912905)) (node (lf 516151) (lf 666607518017028104) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 8117396129536604045320) (lf 7181262891) (lf 7181262891)) (lf 3408193)) (node (node (lf 319523) (lf 109962840145966) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 882810541331480612) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443662547) (lf 6272640672762163413028) (lf 16443662547) (lf 16443662547)) (lf 3195253))) (node (node (node (lf 882795696851320965) (lf 8264825971336519286800) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1089973376620322978) (lf 1008906378532192310) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139091) (lf 1004411580903374904) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 8707709972986590625834) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1812111379) (lf 864774695634239512) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 14362001484) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 1044957722653294666) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 8707908146763358076998) (lf 3178761) (lf 3178761))) (node (node (lf 981886983751221386) (lf 13422198812) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 565315) (lf 909832137216704520) (lf 565315) (lf 565315)) (node (lf 7584194637) (lf 7453223277486374420500) (lf 7584194637) (lf 7584194637)) (lf 3293511)) (node (node (lf 15503646887) (lf 113261375242286) (lf 15503646887) (lf 15503646887)) (node (lf 6241755205) (lf 1098983323445657636) (lf 6241755205) (lf 6241755205)) (node (lf 139104933028069) (lf 7231925407792333471780) (lf 139104933028069) (lf 139104933028069)) (lf 3539327))) (node (node (node (lf 1188963496369373188) (lf 1134986279256490000) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 64325524332597) (lf 1117002671636545600) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605853) (lf 909830485197799484) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 9002893911361545863218) (lf 1007727) (lf 1007727))) (node (node (lf 83417800140907063963435012) (lf 900825488791437336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029098) (lf 117661569302606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547813) (lf 1062970465587028060) (lf 16443547813) (lf 16443547813)) (lf 3408159)) (node (node (lf 778263) (lf 1008911876090232860) (lf 778263) (lf 778263)) (node (lf 109964384813188) (lf 860278798225293332) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175194319) (lf 8560090972305744085012) (lf 16175194319) (lf 16175194319)) (lf 3342675)) (node (node (lf 1908921) (lf 109964048203828) (lf 1908921) (lf 1908921)) (node (lf 15101190289) (lf 1004418176765280294) (lf 15101190289) (lf 15101190289)) (node (lf 16577781943) (lf 7305757420083579682852) (lf 16577781943) (lf 16577781943)) (lf 1080953530968047640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135007172595253302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315365925) (lf 123151745384500) (lf 7315365925) (lf 7315365925)) (node (lf 1089988771729391762) (lf 945860936517435434) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1121531563521933496) (lf 9003001990056021557284) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5167521803) (lf 131951059927056) (lf 5167521803) (lf 5167521803)) (node (lf 135801968418983) (lf 113263120072780) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 1044957722250641476) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 8707809059874974351416) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 1080947480969445400) (lf 14429642899) (lf 14429642899)) (node (lf 4094074909) (lf 136355548954736) (lf 4094074909) (lf 4094074909)) (node (lf 16712016101) (lf 6789140484234552836104) (lf 16712016101) (lf 16712016101)) (lf 3162419)) (node (node (lf 4362346521) (lf 14362001436) (lf 4362346521) (lf 4362346521)) (node (lf 13490512009) (lf 1062930883168428052) (lf 13490512009) (lf 13490512009)) (node (lf 16175177961) (lf 8707745989688981749780) (lf 16175177961) (lf 16175177961)) (lf 3211625))) (node (node (node (lf 172037) (lf 16644595832) (lf 172037) (lf 172037)) (node (lf 1974465) (lf 9150422830154240180278) (lf 1974465) (lf 1974465)) (node (lf 6510272537) (lf 1004411580500721714) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366109) (lf 6936804527508742930474) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706443) (lf 6715398552731947221016) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 1008923977697722454) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 1044957722384859206) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 8560280145480326545468) (lf 17248952513) (lf 17248952513))) (node (node (lf 828750302635278484) (lf 8855446045267516456984) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564855) (lf 1004393985495842824) (lf 1564855) (lf 1564855)) (node (lf 15906726059) (lf 7453367386077380771848) (lf 15906726059) (lf 15906726059)) (lf 3522881)) (node (node (lf 1368227) (lf 1135002771930906670) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 1004411579561197604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315731) (lf 6567806592340562624548) (lf 16846315731) (lf 16846315731)) (lf 3375481))) (node (node (node (lf 4765048839) (lf 109960826683408) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286643) (lf 9150666024534118629430) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407855819) (lf 1044940129259290680) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224522429) (lf 8707854088174666743850) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5570453523) (lf 963853888912785432) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 16643981388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 1098989367538212938) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 9003074085033454960744) (lf 3326217) (lf 3326217))) (node (node (lf 4093878293) (lf 136347495333916) (lf 4093878293) (lf 4093878293)) (node (lf 1614019) (lf 1004418174752014344) (lf 1614019) (lf 1614019)) (node (lf 1135039063399416036) (lf 6789149498030877360148) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244363)) (node (node (lf 11208532105) (lf 9150548926545760272430) (lf 11208532105) (lf 11208532105)) (node (lf 12322920488879339945998) (lf 1004400584578973734) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136355885498596) (lf 8560090981101837107236) (lf 136355885498596) (lf 136355885498596)) (lf 837759150552727568))) (node (node (node (lf 13490004101) (lf 864770298393133072) (lf 13490004101) (lf 13490004101)) (node (lf 33538661720085) (lf 1008911876090331200) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718491165) (lf 1044957721713770556) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105595) (lf 9003074055346641010738) (lf 2105595) (lf 2105595))) (node (node (lf 10182836931262867980292) (lf 7896071238244798824472) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548349) (lf 138552290541646) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 1062977068226936936) (lf 7047274535) (lf 7047274535)) (lf 3178789)) (node (node (lf 1319055) (lf 13422395420) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 828743699524943892) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 7231952420594004721684) (lf 16040911023) (lf 16040911023)) (lf 3342681)) (node (node (lf 1400875) (lf 981890277923356724) (lf 1400875) (lf 1400875)) (node (lf 16175079569) (lf 1044957720237375526) (lf 16175079569) (lf 16175079569)) (node (lf 8121147497) (lf 8707709969688055742500) (lf 8121147497) (lf 8121147497)) (lf 100066497314844)))) (node (node (node (node (lf 1335429) (lf 1135012670153392192) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 13825065012) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839151175) (lf 1044928579018416170) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 6789167522324991524902) (lf 8389615675) (lf 8389615675))) (node (node (lf 630801) (lf 8265123208911926280208) (lf 630801) (lf 630801)) (node (lf 9076653869361651826838) (lf 123158724870220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 1098986074036666436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 8707908139066776682552) (lf 8658034753) (lf 8658034753))) (node (node (lf 7896026202252887867526) (lf 7896134288639582126104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139101174472891) (lf 9150566962934502342742) (lf 139101174472891) (lf 139101174472891)) (node (lf 16175145161) (lf 8707601867903835865096) (lf 16175145161) (lf 16175145161)) (lf 3424567)) (node (node (lf 6510092321) (lf 16643981340) (lf 6510092321) (lf 6510092321)) (node (lf 1044945627757707400) (lf 860278799299035172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17248952553) (lf 8117477200926966628372) (lf 17248952553) (lf 17248952553)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 1117024659922944112) (lf 4630683653) (lf 4630683653)) (node (lf 32439284441139) (lf 8265006136212335362102) (lf 32439284441139) (lf 32439284441139)) (node (lf 189122443132952) (lf 1044957721042681906) (lf 189122443132952) (lf 189122443132952)) (node (lf 114852675792889672658288700) (lf 7748461266753439596586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1140973577) (lf 783709903146827800) (lf 1140973577) (lf 1140973577)) (node (lf 12416639129) (lf 1117015866312949856) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 1098987168514957382) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 9003074060844199149628) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 9298239960631389061144) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 860290892048072712) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 8707908112678497615880) (lf 16846250155) (lf 16846250155)) (lf 3227973)) (node (node (lf 3557072901) (lf 7084387489496965791790) (lf 3557072901) (lf 3557072901)) (node (lf 8634058124478159274122) (lf 945846088077295652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 7305676355290286866468) (lf 68727597867061) (lf 68727597867061)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 1116971880478375952) (lf 13355835527) (lf 13355835527)) (node (lf 33538661834789) (lf 8265006138411358617658) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675162) (lf 1098983324787834936) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104127525053) (lf 6936804531906789441586) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161191059) (lf 7084369463003828371480) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 1080981565829988428) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 1044950569250971730) (lf 6778560549) (lf 6778560549)) (lf 3522833)) (node (node (lf 270363) (lf 864793387331960860) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 1044909887320743944) (lf 1613893) (lf 1613893)) (node (lf 138554573168868) (lf 6789167512429386874900) (lf 138554573168868) (lf 138554573168868)) (lf 3457359)) (node (node (lf 1908903) (lf 100060658843700) (lf 1908903) (lf 1908903)) (node (lf 13893197967) (lf 1004406082137194534) (lf 13893197967) (lf 13893197967)) (node (lf 7986667575) (lf 7231952429390097743908) (lf 7986667575) (lf 7986667575)) (lf 13087408144))) (node (node (node (lf 13490135177) (lf 9150449830861283524624) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025198314593337380) (lf 7896134310629814681664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218715) (lf 891820484734795844) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 8560136028093227171896) (lf 2105535) (lf 2105535))) (node (node (lf 83572884127876) (lf 9298023787849274884120) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723839311931) (lf 8265123242996786741326) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 1099005860212703327) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 1269903) (lf 119860189937692) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 891817739512496148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856946281) (lf 8707691946493453205524) (lf 62129856946281) (lf 62129856946281)) (lf 3318163)) (node (node (lf 837765199679471754) (lf 1135012667535654964) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131956429406352) (lf 1099000915765919782) (lf 131956429406352) (lf 131956429406352)) (node (lf 8658034793) (lf 8560172045895129923620) (lf 8658034793) (lf 8658034793)) (lf 10939367452)))) (node (node (node (node (lf 1204363) (lf 1638563) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 15033172020) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164759) (lf 1098983323848310826) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599003) (lf 6936804525309719674918) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 864774695634042904) (lf 5301739535) (lf 5301739535)) (node (lf 31339772813337) (lf 963883583377424462) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 909835982755938374) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 8560172059089269456956) (lf 17249050873) (lf 17249050873))) (node (node (lf 3825410069) (lf 123155503644696) (lf 3825410069) (lf 3825410069)) (node (lf 16912982202) (lf 9298240000213807661152) (lf 16912982202) (lf 16912982202)) (node (lf 7315742795) (lf 8707628889501600137224) (lf 7315742795) (lf 7315742795)) (lf 3440955)) (node (node (lf 12953329809) (lf 1008926169741606940) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 1004396186398179364) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 9003001981259928535060) (lf 7852679219) (lf 7852679219)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 6715299469142098378768) (lf 13221568645) (lf 13221568645)) (node (lf 92487031319405306755432466) (lf 13423263798) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626206978123) (lf 1099000916571226162) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245757) (lf 9002839863767970807850) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1187977) (lf 9150368770466037219352) (lf 1187977) (lf 1187977)) (node (lf 16711688377) (lf 963883575726948428) (lf 16711688377) (lf 16711688377)) (node (lf 1990819) (lf 990902975072010314) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8707854102468317904964) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 11677319196) (lf 14698111123) (lf 14698111123)) (node (lf 141300197728441) (lf 1004410478170505224) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129722712141) (lf 6789140490831622602772) (lf 62129722712141) (lf 62129722712141)) (lf 3162439)) (node (node (lf 10847144907794593103878) (lf 109962840342574) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59929625469003) (lf 1044940127917113380) (lf 59929625469003) (lf 59929625469003)) (node (lf 13724918087124272316468) (lf 8707628904894762926116) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 109960826880016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412517) (lf 13423345728) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555817037) (lf 882808887433527356) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872513899808129212) (lf 7231970451485188653106) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161240211) (lf 8264961083723387158552) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 1080987063388209228) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 1098993770618060882) (lf 16443613413) (lf 16443613413)) (lf 3293461)) (node (node (lf 221207) (lf 1135009369000722460) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 1098983321566609416) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960527) (lf 6789203541226405904404) (lf 7449960527) (lf 7449960527)) (lf 3195219)) (node (node (lf 1351817) (lf 1116992771199516724) (lf 1351817) (lf 1351817)) (node (lf 15101190345) (lf 891817740720455718) (lf 15101190345) (lf 15101190345)) (node (lf 16712130743) (lf 8560118002699601379364) (lf 16712130743) (lf 16712130743)) (lf 109962102767640))) (node (node (node (lf 5033517067) (lf 9664299024) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855654) (lf 131954281152576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16913244378) (lf 1004413780731969604) (lf 16913244378) (lf 16913244378)) (node (lf 2056383) (lf 8117450199120411656248) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 963880281621315608) (lf 3691192343) (lf 3691192343)) (node (lf 4094124061) (lf 131955757547606) (lf 4094124061) (lf 4094124061)) (node (lf 16577781927) (lf 6051198663690790535176) (lf 16577781927) (lf 16577781927)) (lf 3309863)) (node (node (lf 1564823) (lf 117653516156956) (lf 1564823) (lf 1564823)) (node (lf 8486466157489772093634) (lf 945860935041040404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200723048) (lf 7453331363877431509012) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3514795)) (node (node (lf 8633913991695749628042) (lf 117661166649396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 860290894329774122) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554745) (lf 8707755005684329529380) (lf 136905775554745) (lf 136905775554745)) (lf 136350381572124))))) (node (node (node (node (node (lf 155653) (lf 131952334995508) (lf 155653) (lf 155653)) (node (lf 7315365931) (lf 138551887888436) (lf 7315365931) (lf 7315365931)) (node (lf 102158438020456222074355730) (lf 891806191083634730) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315284712) (lf 8707809048879858073636) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13624500363) (lf 8043708236831480463376) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669479) (lf 9150593972437638709312) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 1004423676336767044) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 8117477220718175928376) (lf 1958079) (lf 1958079))) (node (node (lf 12282175639) (lf 10201169944) (lf 12282175639) (lf 12282175639)) (node (lf 4362575901) (lf 131956428636256) (lf 4362575901) (lf 4362575901)) (node (lf 1621361843598311524) (lf 9002677715489687502856) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3457327)) (node (node (lf 4362346525) (lf 981897974504865820) (lf 4362346525) (lf 4362346525)) (node (lf 13490512069) (lf 1044940126843371540) (lf 13490512069) (lf 13490512069)) (node (lf 16175194345) (lf 9002857866071852417044) (lf 16175194345) (lf 16175194345)) (lf 3309923))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 1974447) (lf 1117015860944044084) (lf 1974447) (lf 1974447)) (node (lf 1108007568553853078) (lf 882810542271004722) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 6936777505910978658346) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956871) (lf 1008889885857382424) (lf 9731956871) (lf 9731956871)) (node (lf 35737953542169) (lf 16644636792) (lf 35737953542169) (lf 35737953542169)) (node (lf 843811) (lf 1004423676470984774) (lf 843811) (lf 843811)) (node (lf 17249018081) (lf 8117477222917199183932) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094446217) (lf 8855401009271242670104) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 860277697908342792) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 8707691939896383438856) (lf 16040960235) (lf 16040960235)) (lf 3440961)) (node (node (lf 352291) (lf 11677368366) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 882795693293994020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 6789149506826970382372) (lf 16443662515) (lf 16443662515)) (lf 3277173))) (node (node (node (lf 1105927) (lf 9150269686876188377104) (lf 1105927) (lf 1105927)) (node (lf 1089971177395601554) (lf 1116992771199696950) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439131) (lf 909828286174543928) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 9002857878166480322602) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3422724115) (lf 109961363750936) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 14630469708) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 1062960575552520266) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 8707854105766852788298) (lf 3211529) (lf 3211529))) (node (node (lf 1946378261) (lf 426012) (lf 1946378261) (lf 1946378261)) (node (lf 581699) (lf 1004413776705437704) (lf 581699) (lf 581699)) (node (lf 8389501005) (lf 8560027921910960783380) (lf 8389501005) (lf 8389501005)) (lf 3342663)) (node (node (lf 8486322024707295297670) (lf 8265069182209072152622) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315497029) (lf 1098968476817285156) (lf 7315497029) (lf 7315497029)) (node (lf 1135043461982863588) (lf 7305712384087305895972) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89619861569552))) (node (node (node (lf 1188963496839159814) (lf 7084369458605781860368) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 31339638464533) (lf 1135017070146060352) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057741) (lf 1004418178241675324) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007711) (lf 9002902918560800620594) (lf 1007711) (lf 1007711))) (node (node (lf 10182728842672787832836) (lf 864774696439644184) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029082) (lf 123159127523406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369543845) (lf 1062972122370768988) (lf 15369543845) (lf 15369543845)) (lf 3440927)) (node (node (lf 86441664369572614215221262) (lf 1080969471201902620) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 860280997248581652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943823) (lf 8707664924895688933396) (lf 16040943823) (lf 16040943823)) (lf 3178841)) (node (node (lf 1908873) (lf 105558217064500) (lf 1908873) (lf 1908873)) (node (lf 16175079625) (lf 990896932522786854) (lf 16175079625) (lf 16175079625)) (node (lf 16577650871) (lf 7453331372673524531236) (lf 16577650871) (lf 16577650871)) (lf 1116982327987077144)))) (node (node (node (node (lf 1106053) (lf 864793393975787578) (lf 1106053) (lf 1106053)) (node (lf 892965) (lf 131948912148532) (lf 892965) (lf 892965)) (node (lf 1089990970752647314) (lf 1004418177033715754) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315186360) (lf 8707908128071660404772) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 237579) (lf 8043744265628499492880) (lf 237579) (lf 237579)) (node (lf 7010591510958326464662) (lf 1638476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 1062957277017636932) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 8560280143281303289912) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 1116976278525280280) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 138554572243056) (lf 8389107765) (lf 8389107765)) (node (lf 15638241481) (lf 6936714436824497684488) (lf 15638241481) (lf 15638241481)) (lf 3375413)) (node (node (lf 6509830169) (lf 14630469660) (lf 6509830169) (lf 6509830169)) (node (lf 15638012101) (lf 1062972117538930708) (lf 15638012101) (lf 15638012101)) (node (lf 17248952557) (lf 9002893894868871446548) (lf 17248952557) (lf 17248952557)) (lf 3260777))) (node (node (node (lf 303109) (lf 1008926169741606947) (lf 303109) (lf 303109)) (node (lf 1974417) (lf 900825490804703286) (lf 1974417) (lf 1974417)) (node (lf 8120885273) (lf 945860937054306354) (lf 8120885273) (lf 8120885273)) (node (lf 68727329366077) (lf 7231952432688632627242) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222791) (lf 6862972505321892069400) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 1117010368754810966) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 1062958376529264710) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 9003002003250161090620) (lf 17248821441) (lf 17248821441))) (node (node (lf 828746454143238280) (lf 9150593950447406153752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564847) (lf 860280996443275272) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 8707745983091911983112) (lf 16040943819) (lf 16040943819)) (lf 3547567)) (node (node (lf 1400995) (lf 6863008546213539004462) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 909832139095752740) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 6789167521225479897124) (lf 16846315699) (lf 16846315699)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 927820693310242832) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579237) (lf 900825491073138746) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410684874907) (lf 1044957721445335096) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527069) (lf 9003001993354556440618) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10134659219) (lf 1008889885857579032) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 16912449612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 1099000918181838922) (lf 7315693605) (lf 7315693605)) (lf 3244301)) (node (node (lf 6241361941) (lf 138546787024924) (lf 6241361941) (lf 6241361941)) (node (lf 1630403) (lf 990866691188293640) (lf 1630403) (lf 1630403)) (node (lf 131957302051044) (lf 6936723450620822208532) (lf 131957302051044) (lf 131957302051044)) (lf 3260747)) (node (node (lf 15637733541) (lf 9150593962542034059310) (lf 15637733541) (lf 15637733541)) (node (lf 12322920488879339913230) (lf 860288695038050342) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554908754148) (lf 8707664933691781955620) (lf 138554908754148) (lf 138554908754148)) (lf 864780748316999696))) (node (node (node (lf 10268844169) (lf 105562780467216) (lf 10268844169) (lf 10268844169)) (node (lf 64325524299813) (lf 1080969471202000960) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492374438441861196) (lf 1062954528037240892) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2105591) (lf 7231970454783723536440) (lf 2105591) (lf 2105591))) (node (node (lf 10182836931263069331460) (lf 8265006119719660945432) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35738222026805) (lf 8043744299713359953998) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 1062977062656868447) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 1564833) (lf 113263120072732) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 860288693830090772) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040714415) (lf 7453313349478921994260) (lf 16040714415) (lf 16040714415)) (lf 3391835)) (node (node (lf 3959808043) (lf 1008911876090232884) (lf 3959808043) (lf 3959808043)) (node (lf 131956429406408) (lf 1062954526560845862) (lf 131956429406408) (lf 131956429406408)) (node (lf 8121131113) (lf 9002857874867945439268) (lf 8121131113) (lf 8121131113)) (lf 102265520603164)))) (node (node (node (node (lf 1138823) (lf 13422395427) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 1008919572671742004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5839151127) (lf 1044957720505810986) (lf 5839151127) (lf 5839151127)) (node (lf 8255135803) (lf 6936741474914936373286) (lf 8255135803) (lf 8255135803))) (node (node (lf 630813) (lf 9150593946049359642640) (lf 630813) (lf 630813)) (node (lf 9076653868811560468630) (lf 131954818023500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821469) (lf 1098986069003329604) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 9003074058645175894072) (lf 8657969249) (lf 8657969249))) (node (node (lf 1253401) (lf 8265069170114444247064) (lf 1253401) (lf 1253401)) (node (lf 12886450362) (lf 8855446079352376918102) (lf 12886450362) (lf 12886450362)) (node (lf 16712016073) (lf 9002749773083725561864) (lf 16712016073) (lf 16712016073)) (lf 3522871)) (node (node (lf 10805780625) (lf 16912449564) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 1004393987374891044) (lf 1663051) (lf 1663051)) (node (lf 1974505) (lf 8707773011286746021908) (lf 1974505) (lf 1974505)) (lf 3375473))) (node (node (node (lf 4630814725) (lf 1135039058432458864) (lf 4630814725) (lf 4630814725)) (node (lf 63225610018867) (lf 8855301946572114755638) (lf 63225610018867) (lf 63225610018867)) (node (lf 1549304248956272664) (lf 1062954527366152242) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 114852675792889672121417788) (lf 8117396148228301717546) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214731785) (lf 95667712540696) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 1135030264822464608) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 1099000917913403462) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 8117477227315245695044) (lf 3195139) (lf 3195139))) (node (node (lf 6107144219) (lf 95661001654300) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 846751503112175624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15772246187) (lf 9003074032256896827400) (lf 15772246187) (lf 15772246187)) (lf 3260741)) (node (node (lf 10773348927598900822020) (lf 105564793733166) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688581) (lf 1004418176631062564) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724936103172250681444) (lf 7748398213060121411620) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3375485))) (node (node (node (lf 11208417415) (lf 1134986279256293392) (lf 11208417415) (lf 11208417415)) (node (lf 33538661834773) (lf 9298023806540972556346) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029609626) (lf 1098979471933562936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 8117396152626348228658) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013723795) (lf 900819991233216536) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393259) (lf 1117010363385823308) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906709733) (lf 1044957723190165586) (lf 15906709733) (lf 15906709733)) (lf 3178773)) (node (node (lf 270359) (lf 109963645501468) (lf 270359) (lf 270359)) (node (lf 1459221259950268482) (lf 1044957718224109576) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1957999) (lf 6936741465019331723284) (lf 1957999) (lf 1957999)) (lf 3490127)) (node (node (lf 12416508041) (lf 12214255668) (lf 12416508041) (lf 12416508041)) (node (lf 16040714439) (lf 882810541465698342) (lf 16040714439) (lf 16040714439)) (node (lf 16712130803) (lf 7305739405685070168100) (lf 16712130803) (lf 16712130803)) (lf 1080953530431176720))) (node (node (node (lf 1138699) (lf 9298023783451228373008) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 9298086860234290741312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138553499295962) (lf 1004411581708681284) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056439) (lf 8707709980683172020280) (lf 2056439) (lf 2056439))) (node (node (lf 10000416900) (lf 109961363947544) (lf 10000416900) (lf 10000416900)) (node (lf 4094124085) (lf 9150593980134220103758) (lf 4094124085) (lf 4094124085)) (node (lf 16040911047) (lf 1099005867393450088) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 1564827) (lf 123158724870172) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 891794096455729172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380161132323242088) (lf 9002839851673342902292) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408225)) (node (node (lf 1053944579064422562) (lf 13422395444) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131956429357200) (lf 860285396771553322) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121032761) (lf 8707745998485074772004) (lf 8121032761) (lf 8121032761)) (lf 1597468)))) (node (node (node (node (lf 1335443) (lf 1638595) (lf 1335443) (lf 1335443)) (node (lf 11745419407) (lf 16107044916) (lf 11745419407) (lf 11745419407)) (node (lf 135804116066455) (lf 1098971775352168490) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 8117396146029278461990) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301723147) (lf 927825091356753944) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136309) (lf 14362935382) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 1004413780866187334) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 8707746011679214305340) (lf 17249050865) (lf 17249050865))) (node (node (lf 3825410057) (lf 131951596797976) (lf 3825410057) (lf 3825410057)) (node (lf 16913006781) (lf 122606687084582) (lf 16913006781) (lf 16913006781)) (node (lf 7315742763) (lf 9002812823478508863496) (lf 7315742763) (lf 7315742763)) (lf 3522875)) (node (node (lf 15100813457) (lf 1117012562409111580) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385855918146) (lf 860285396368900132) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7718199347) (lf 8707908119275567382548) (lf 7718199347) (lf 7718199347)) (lf 3506545))) (node (node (node (lf 11074183301) (lf 7084234350616960499728) (lf 11074183301) (lf 11074183301)) (node (lf 102816619585683) (lf 1117002670965456950) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398212635) (lf 860290895269298232) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067180253) (lf 7231970447087142141994) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319057) (lf 9297942723055982067736) (lf 1319057) (lf 1319057)) (node (lf 136902151184537) (lf 981897974504865868) (lf 136902151184537) (lf 136902151184537)) (node (lf 8929278100447367282850) (lf 1004423676739420234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 8707908145663846449220) (lf 3293443) (lf 3293443))) (node (node (lf 12550627467) (lf 100059182432284) (lf 12550627467) (lf 12550627467)) (node (lf 12953559201) (lf 891817738707189768) (lf 12953559201) (lf 12953559201)) (node (lf 7584194667) (lf 6936714443421567451156) (lf 7584194667) (lf 7584194667)) (lf 3211591)) (node (node (lf 10847144912192639614982) (lf 13423198254) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241755211) (lf 1044957720103157796) (lf 6241755211) (lf 6241755211)) (node (lf 13724936101522781798452) (lf 9002776810074652622884) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3383707))) (node (node (node (lf 1122313) (lf 9664102416) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 963880284305670208) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057755) (lf 891817742196850748) (lf 68725987057755) (lf 68725987057755)) (node (lf 9335178535360133824700) (lf 7453331380370105925682) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161436819) (lf 8855256894083166552088) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 1117015860944044108) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676933) (lf 1099000918718709842) (lf 15906676933) (lf 15906676933)) (lf 3326229)) (node (node (lf 221199) (lf 109964048203804) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 1098953083654496264) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449731119) (lf 6936777493816350752788) (lf 7449731119) (lf 7449731119)) (lf 3227987)) (node (node (lf 1908901) (lf 864793387331960884) (lf 1908901) (lf 1908901)) (node (lf 16174932169) (lf 1004411579695415334) (lf 16174932169) (lf 16174932169)) (node (lf 16577880279) (lf 8707691955289546227748) (lf 16577880279) (lf 16577880279)) (lf 83567984271384))) (node (node (node (lf 11476787339) (lf 1008885487811264528) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 136352327729216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16913268957) (lf 945863686705791044) (lf 16913268957) (lf 16913268957)) (node (lf 2023663) (lf 8560172056890246201400) (lf 2023663) (lf 2023663))) (node (node (lf 3691175955) (lf 1008916277895102488) (lf 3691175955) (lf 3691175955)) (node (lf 8389107771) (lf 136353804124246) (lf 8389107771) (lf 8389107771)) (node (lf 15503777959) (lf 6567707497755597504520) (lf 15503777959) (lf 15503777959)) (lf 3326247)) (node (node (lf 1826967) (lf 123151745384476) (lf 1826967) (lf 1826967)) (node (lf 7896134315035445444742) (lf 945837291984273428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395039200706664) (lf 7748479269057321205780) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539297)) (node (node (lf 4093992997) (lf 119860189937716) (lf 4093992997) (lf 4093992997)) (node (lf 12470512453668972421186) (lf 882810541734133802) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775456441) (lf 9002902910864219226148) (lf 136905775456441) (lf 136905775456441)) (lf 138549404860444))))) (node (node (node (node (node (lf 155655) (lf 138549404860468) (lf 155655) (lf 155655)) (node (lf 892971) (lf 622644) (lf 892971) (lf 892971)) (node (lf 1089990970954113218) (lf 909832139498405930) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445854497302812360888) (lf 9002956954059747770404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 909820593553129611) (lf 8265069165716397735952) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 135802102669463) (lf 9150666030031676768320) (lf 135802102669463) (lf 135802102669463)) (node (lf 778319) (lf 1044942878508122180) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 8707773031077955321912) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429659287) (lf 963853888912982040) (lf 14429659287) (lf 14429659287)) (node (lf 8389140541) (lf 136354475212896) (lf 8389140541) (lf 8389140541)) (node (lf 16712016103) (lf 6272631650169745866760) (lf 16712016103) (lf 16712016103)) (lf 3506479)) (node (node (lf 6509830173) (lf 1008919572671741980) (lf 6509830173) (lf 6509830173)) (node (lf 110514274869385) (lf 1044916484390510612) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974511) (lf 7453367392674450538516) (lf 1974511) (lf 1974511)) (lf 3342691))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (node (lf 12953444497) (lf 1117024657037197364) (lf 12953444497) (lf 12953444497)) (node (lf 9076798001593970114710) (lf 882803389875388466) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 8117369126630537445418) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 1116976278524887064) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023605) (lf 16913072252) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 1044943978019749958) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 8560199080687033729084) (lf 17249018049) (lf 17249018049))) (node (node (lf 6789122479188201341064) (lf 8265123213309972791320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581247) (lf 738665112055087112) (lf 1581247) (lf 1581247)) (node (lf 16846266603) (lf 8117414143935113560072) (lf 16846266603) (lf 16846266603)) (lf 3473729)) (node (node (lf 417827) (lf 1008901980485484590) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 891817740586237988) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 6936723459416915230756) (lf 16577880275) (lf 16577880275)) (lf 3309941))) (node (node (node (lf 2617319431) (lf 79168327090192) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376418857106) (lf 136351656640566) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139083) (lf 1004418177973239864) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 8707746001783609655338) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570207763) (lf 83567984410648) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 15033172044) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 1062960569982378058) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 9003074068540780544074) (lf 3227913) (lf 3227913))) (node (node (lf 2214830101) (lf 123151745187868) (lf 2214830101) (lf 2214830101)) (node (lf 614467) (lf 945860934235734024) (lf 614467) (lf 614467)) (node (lf 139104396091627) (lf 8707601874500905631764) (lf 139104396091627) (lf 139104396091627)) (lf 3162443)) (node (node (lf 1368229) (lf 131953073193006) (lf 1368229) (lf 1368229)) (node (lf 7315628109) (lf 1004396186532397094) (lf 7315628109) (lf 7315628109)) (node (lf 1135043461982863588) (lf 7453286336677250744356) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89619861766160))) (node (node (node (lf 1188963496839159812) (lf 9150404794865009737744) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 64325255864357) (lf 12885524544) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555702301) (lf 1004423675799896124) (lf 53332555702301) (lf 53332555702301)) (node (lf 909407) (lf 9003001997752602951730) (lf 909407) (lf 909407))) (node (node (lf 10182836931263069331474) (lf 7600923333064909127704) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9224227824150619963546) (lf 131955220676686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 1098999263142862940) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 1319067) (lf 1116998268757737500) (lf 1319067) (lf 1319067)) (node (lf 1026930679425286276) (lf 1004396185324437524) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943791) (lf 9002812830075578630164) (lf 16040943791) (lf 16040943791)) (lf 3211609)) (node (node (lf 15637880969) (lf 927847081589604404) (lf 15637880969) (lf 15637880969)) (node (lf 15101141137) (lf 1004423674323501094) (lf 15101141137) (lf 15101141137)) (node (lf 9150697582724241866934) (lf 8117414159328276348964) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1134996726496591896)))) (node (node (node (node (lf 1138821) (lf 1080966176089964602) (lf 1138821) (lf 1138821)) (node (lf 892989) (lf 136347495530548) (lf 892989) (lf 892989)) (node (lf 8929206034056095482002) (lf 1004423674591936554) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410180968632) (lf 9003056033251550101540) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 237585) (lf 8265105194513416765456) (lf 237585) (lf 237585)) (node (lf 9076653869361651925158) (lf 117661166649420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 1062957271447494724) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 8707854095871248138296) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 1134990677303197720) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 8265123247394833252438) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803273) (lf 7453223270889304653832) (lf 136905372803273) (lf 136905372803273)) (lf 3359031)) (node (node (lf 4362346513) (lf 15033171996) (lf 4362346513) (lf 4362346513)) (node (lf 13490495625) (lf 1098983322371915796) (lf 13490495625) (lf 13490495625)) (node (lf 17248952557) (lf 8707754996888236507156) (lf 17248952557) (lf 17248952557)) (lf 3309929))) (node (node (node (lf 565253) (lf 1080983768276009050) (lf 565253) (lf 565253)) (node (lf 131954281660560) (lf 864791189114060854) (lf 131954281660560) (lf 131954281660560)) (node (lf 8120967193) (lf 1004423675128807474) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672658419804) (lf 7305739408983605051434) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892968591) (lf 7084333434206809341976) (lf 13892968591) (lf 13892968591)) (node (lf 106115288719513) (lf 1008926176720978010) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990885) (lf 1062958370959122502) (lf 1990885) (lf 1990885)) (node (lf 9482761497348356702400) (lf 8707908141265799938108) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 828750302635278472) (lf 9298167903037351002136) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581121) (lf 860288693024784392) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 8707754990291166740488) (lf 16040943787) (lf 16040943787)) (lf 3178821)) (node (node (lf 1466531) (lf 7084369475098456277038) (lf 1466531) (lf 1466531)) (node (lf 1053955576127045770) (lf 909817291058266148) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16309182643) (lf 6936741473815424745508) (lf 16309182643) (lf 16309182643)) (lf 3539321))) (node (node (node (lf 13355786375) (lf 9663905808) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579221) (lf 864793388137316410) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 1062954527768805432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527037) (lf 8707908131370195288106) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10403094675) (lf 1080947480969248792) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 981902372551442508) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 1004423677276291154) (lf 7852564549) (lf 7852564549)) (lf 3326221)) (node (node (lf 6241624093) (lf 864791188308672540) (lf 6241624093) (lf 6241624093)) (node (lf 1663171) (lf 1004423672310235144) (lf 1663171) (lf 1663171)) (node (lf 138554573168874) (lf 9002758786880050085908) (lf 138554573168874) (lf 138554573168874)) (lf 3359055)) (node (node (lf 1515687) (lf 864791188308672564) (lf 1515687) (lf 1515687)) (node (lf 13893198023) (lf 1004403883113906214) (lf 13893198023) (lf 13893198023)) (node (lf 138555110105316) (lf 9002812838871671652388) (lf 138555110105316) (lf 138555110105316)) (lf 89619861962768))) (node (node (node (lf 110511187435657) (lf 8265006115321614434320) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325524299797) (lf 1116998268757835840) (lf 64325524299797) (lf 64325524299797)) (node (lf 12839366271999406604316) (lf 1098983325056270396) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105583) (lf 7748479288848530505784) (lf 2105583) (lf 2105583))) (node (node (lf 83572884127876) (lf 8855301930079440338968) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362575931) (lf 8265105228598277226574) (lf 4362575931) (lf 4362575931)) (node (lf 16040927463) (lf 1062977070374420584) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 1826977) (lf 1638428) (lf 1826977) (lf 1826977)) (node (lf 12027736550504854511682) (lf 882810540257738772) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8855513644349823500462) (lf 8117396136133673811988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244381)) (node (node (lf 7181033515) (lf 1080969471201902644) (lf 7181033515) (lf 7181033515)) (node (lf 123159128375440) (lf 1062972118746890278) (lf 123159128375440) (lf 123159128375440)) (node (lf 66528306077753) (lf 7453367401470543560740) (lf 66528306077753) (lf 66528306077753)) (lf 105564055535644)))) (node (node (node (node (lf 1204359) (lf 13422395459) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 14362001460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 1062954526829281322) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 8707628905994274553894) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887797112474236436484) (lf 83566373601304) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 1515577) (lf 136352864600140) (lf 1515577) (lf 1515577)) (node (lf 15101304993) (lf 1099000917779185732) (lf 15101304993) (lf 15101304993)) (node (lf 8657969217) (lf 7453367414664683094076) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 117657945423896) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551351550138) (lf 9150666042126304673878) (lf 138551351550138) (lf 138551351550138)) (node (lf 9150666052579048063176) (lf 6789167505832317108232) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359035)) (node (node (lf 12953329817) (lf 981902372551442460) (lf 12953329817) (lf 12953329817)) (node (lf 50033081294923) (lf 860280998322323492) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990771) (lf 9002920916466635718676) (lf 1990771) (lf 1990771)) (lf 3408241))) (node (node (node (lf 10000343173) (lf 1135043456478969976) (lf 10000343173) (lf 10000343173)) (node (lf 32439150206995) (lf 9150449851752004452406) (lf 32439150206995) (lf 32439150206995)) (node (lf 1794139) (lf 1062947375842844722) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 8560118005998136262698) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1224996691971784712) (lf 7895990173451506008088) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 136901614297241) (lf 1117024662405972080) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 1004418179181199434) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 8707773037675025088580) (lf 3219847) (lf 3219847))) (node (node (lf 6107389979) (lf 864786790262095900) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 882810539452432392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9224444023324234301610) (lf 6272631656766815633428) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509)) (node (node (lf 125355399856260) (lf 9150449847353957941294) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551710789) (lf 990882084351082532) (lf 59928551710789) (lf 59928551710789)) (node (lf 112434676557187077582389300) (lf 8117333094534983532580) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 819734300642934800) (lf 13355901063) (lf 13355901063)) (node (lf 64325524299827) (lf 963872580610654266) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956382669815962) (lf 1099000916973879352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 8707691962986127622194) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161207443) (lf 819738700165857304) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393243) (lf 1008926169741606988) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443580645) (lf 1062964968028889170) (lf 16443580645) (lf 16443580645)) (lf 3195157)) (node (node (lf 270351) (lf 102259682131996) (lf 270351) (lf 270351)) (node (lf 1459208065340948484) (lf 1062954524547579912) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7584211023) (lf 8707628896098669903892) (lf 7584211023) (lf 7584211023)) (lf 3539279)) (node (node (lf 15637733513) (lf 1008906378532012084) (lf 15637733513) (lf 15637733513)) (node (lf 131405532717255) (lf 882796792805621798) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 7453313358275015016484) (lf 16712130791) (lf 16712130791)) (lf 1134996725959720976))) (node (node (node (lf 352267) (lf 109960827076624) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 15034196186) (lf 909834889686761540) (lf 15034196186) (lf 15034196186)) (node (lf 2056431) (lf 9002857885863061717048) (lf 2056431) (lf 2056431))) (node (node (lf 10201768068) (lf 927851484602286104) (lf 10201768068) (lf 10201768068)) (node (lf 33539064504349) (lf 119861129461846) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911015) (lf 1099008064269221996) (lf 16040911015) (lf 16040911015)) (lf 3211559)) (node (node (lf 1826971) (lf 138551887888412) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 909808494965243924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657386792662171752) (lf 7231970434992514236436) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3473761)) (node (node (lf 1053937981793255562) (lf 113263120072756) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 828755794152849450) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943288) (lf 9002893903664964468772) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 123151745048604)))) (node (node (node (node (lf 7158066364012550996100) (lf 1335372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 16912449588) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 1099000916034355242) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 8707691956389057855526) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723143) (lf 10200776728) (lf 5301723143) (lf 5301723143)) (node (lf 35737953558553) (lf 14631370842) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 945864779774967878) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 9002893916859104002108) (lf 17249050849) (lf 17249050849))) (node (node (lf 84122774184073) (lf 136349643374616) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 122608834625599) (lf 532543) (lf 532543)) (node (lf 7449960523) (lf 6936804508817045258248) (lf 7449960523) (lf 7449960523)) (lf 3350935)) (node (node (lf 15101075617) (lf 819750793317351470) (lf 15101075617) (lf 15101075617)) (node (lf 99739700883462732043010058) (lf 860288694903832612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577896691) (lf 9003056024455457079316) (lf 16577896691) (lf 16577896691)) (lf 3539313))) (node (node (node (lf 13221666949) (lf 83572547584016) (lf 13221666949) (lf 13221666949)) (node (lf 133603213631667) (lf 12214435894) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 882810542673657912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 8117414162626811232298) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1204243) (lf 819738698689445912) (lf 1204243) (lf 1204243)) (node (lf 16711622809) (lf 1008919572671742028) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 1044946177043005514) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9003056050843736145988) (lf 3318163) (lf 3318163))) (node (node (lf 14698111115) (lf 102258474123292) (lf 14698111115) (lf 14698111115)) (node (lf 17248559293) (lf 891787499385962504) (lf 17248559293) (lf 17248559293)) (node (lf 68727060930637) (lf 7231862348601457147924) (lf 68727060930637) (lf 68727060930637)) (lf 3227975)) (node (node (lf 12282355879) (lf 11677564974) (lf 12282355879) (lf 12282355879)) (node (lf 7315497035) (lf 1062954526426628132) (lf 7315497035) (lf 7315497035)) (node (lf 13724936103172250566708) (lf 6789203550022498926628) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3473791))) (node (node (node (lf 9739988966106397196292) (lf 1008885487811067920) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538930286629) (lf 1008916280579457088) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555816989) (lf 891816086688284732) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872510601273245884) (lf 8117414167024857743410) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1220629) (lf 9150404799263056248856) (lf 1220629) (lf 1220629)) (node (lf 138001260044443) (lf 1135030259721961548) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906676901) (lf 1044956066809110620) (lf 15906676901) (lf 15906676901)) (lf 3391773)) (node (node (lf 778267) (lf 105558217064476) (lf 778267) (lf 778267)) (node (lf 125907571875973) (lf 1099000913752653832) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194347) (lf 7231925398996240449556) (lf 16175194347) (lf 16175194347)) (lf 3277139)) (node (node (lf 15637880997) (lf 109963645501492) (lf 15637880997) (lf 15637880997)) (node (lf 13893181585) (lf 1004413778718703654) (lf 13893181585) (lf 13893181585)) (node (lf 16577880247) (lf 9002839860469435924516) (lf 16577880247) (lf 16577880247)) (lf 10200834072))) (node (node (node (lf 13624270987) (lf 1116971880478769168) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 138551351017536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 945863680263340100) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 8707746009480191049784) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 1080973871933161496) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 123159932829786) (lf 4362575925) (lf 4362575925)) (node (lf 1908841) (lf 6789068426640514777096) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 1564815) (lf 136347495530524) (lf 1564815) (lf 1564815)) (node (lf 8486430125394151096454) (lf 1004418175557320724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192107241) (lf 8117414150532183326740) (lf 132507192107241) (lf 132507192107241)) (lf 3162467)) (node (node (lf 352293) (lf 123158724870196) (lf 352293) (lf 352293)) (node (lf 12470404365078690807826) (lf 882798991828877354) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956283625) (lf 8117477209723059650596) (lf 141303956283625) (lf 141303956283625)) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p22799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d863b987608f331e6c3cc47538f361d4a382c79b0e091e963dc87b68edb1ee43b647198f721c623c1c7bd0f051c5e3de87168e1f1ef438747938f261e923b8c7930ee11da63c987688edf1ea43b7474b8f521d2a366c7a90d991d9e3d987668eff1ec43bf46b18f621ac23acc7b10eb119a63df86688f0f1f0c33447858f8219a23c1c7bb0cd112a63c184a88f031e04254477f8efe12a2374c78709511b9e3c284a882cb1b9c0b246e58dd2059235ec6e502c9002e35e800a8d731ae400546b58d6a002a358c6b100153d961e783b29ec700fc76c42cb86420b2a166c32105990f3624383cc873f0d1c1cf43a3868e0e8a1cec3470739100e1a484029dc70d2c7714f5b89163d6a2b0c3290ac10d9e1a5836681ef122c07b4f47864e3d1a7a8c4891ea10da61a583689e77123479d4f4986523d227a7c3511e9d3c0e34c8f029e3b16bc78e4eef86863bba77ec3451df90d961a583649d0b0ca4742421f865a087a1ecc48f07b107ce0d681f283ef06b40fb41f5835a07d2227c48b089d0d861a5836087670d3c1d943ad869e0eb21d5c34f0755173e0d785ce851f0cac147429386560a4a14ac32b0529101e1a8840685d30ca417442e386520b8a170c32905c107160d581c483f306b40fc4241835e0902122c1af0489103e1a8840e88130d442044381869a0e02213c48d084d1096246842488471234211428d86560a32148c32b052109260d78248848706bc1214247835e091a0fdc1ad03f50e0e1a6838286ff0d341bf437b869a0dea1bec34d06f90ebe1a783ae87630d3c1d8440d86a2103220fc48d083d1086246842086830c9c1a044998912126222bc48b08ad114e245845288a3122c228445589161152056c34d01593d361a88f4c9dd712347754f01835e3c023a3c32b0e8d3d8601f8ed69ebf387c1038e128dc71b8c0b247ad80660d6a389c7ad0e253d762dd87370f4d3d6e09f80f68efb013402c8392815b016427e8382815302b4054801e86b70d0c1ad440b86a2102a051c13f01460602370c1870efa054439686e08ac31874171436780760d9a2afc5610abe12f27acc21903e93d5e1a1803301d23cb41ad440b8b5e03742054f5587260f3c1c14f538912066434f849885cb0ca41724f51833212621b4c04106d13d3e069840c9e9b122c246840689ef13ec27b86869e970d44069840a9e9318741724f478d420d027a2c35108153d0e27480490a0a018c773c78f0d931dcc36446ff9dce1bfa7a0c099042d0b9e19482e69e7f0ca430e82e6836f06a427181b68ad7131428245678ad6159c25e4ab387260f541c1487790ee023c4b549db885a10ac55949cf914e023c42248d3898a0d6a45fc8d3117e3cfc4e782ab13b53cfe14f82a313e122fe46988d1117e0a844614f3d807a03ba79dc10708453aee1de83b91d753ce60178f349e6f059c0b881289e6b132c1ae47378ee61cda799c16702e204ba36dc7730db5164e2c985850d0d3cc626d864f0b8d3cbe32885c89e5b1ce436ec71f0db93cae19386ad033e0d02794c6a10cb53c9e2ac8325013208523cbc7b70f721e5a792c5590a8215e2199c68f06653c8e786869b0d0d180e1a6848f091a0e0a2fec5fd0c061a1a790c11901d11c2e3d8870a95bf15042a18ade9e3f3c7c26884cd1d813c7e6fa84c91bed04c625e85c10a9104b6096816902613c7606e840e84fb0c8c13e4f1b8c1e1cc278cc42b12093c0e18f8f0286b300a41ac4f178f7a1bfa36fc7b90dbd3c560cb8f13820e04ba788c6950902155c1e68f0f8af61d3e773874e9e1b186430b84bc9e1714b42b74f0989aa14a42a64f078902064c78184931e0b1ca43bcc77b0ef13c0e0c98336855f04140cb82af025d0d9601f83649e0316bc06e82449dff131c0da4efd89da012c1ba4efb832a04ba77cc0610d8b1bb4307c7b30d89182e307866d0c153bde34e86549deb1acc3974ef3832e04aa778c62d0b791d1e2f281110521048e3a387b10e5d047e091811f03013bbe267803306b93bb606380ea9dd7179408884228db31bbc3c986d89dd317e42ff868681ef186c22940f181ee004407846bf869e14d404283ae8d6f130c36286c90d6e1afc3d1878f0b7612842824e858c4a0b8a066c0cf019a060232fc48f0ada0f621b1c34b06c5197632e866b0cbd1bf60d78e848d831b0437e47438df61dcc3a14ee78f7a1e5239dc7b10e8d1ace359873a9dcb1cec3d887889dc713741b4475f820e060235dc6bb0ebd3b8627483728f171adc3c54edf8a0a12842da473d8d6e1cf276ec4e511e13b6e1a583669db30d2c1b446f78f661bda76bc34b09c20da251bc0d101e91bd63d886f491e306a40db48df89d614122a9c10b021e007a2a7c553095a153a086c10d0212007a081c1030202007a19ac31f0669173e06882448b93173c25785c891a7237c47882a9053a234a478c8df146e0a6c47848df854e0a6415288de9dab0bfc528c2f514a13a1606885a5048939e673c8e7b07723a1273cc3bd078639e256ac90d15ba10ac56a4e879daa3a1c1e28e789dab0efc1dc8e7e9da706ac25a823f03893b467698ed11daa37b41268e609da73b4c131824b04be373a76ac25104ce3702768ced11da73b4c12b826d1b7d3b4e6ef82531cb13b466e88e5304b639da028c05100aa06021abc34306ad3b3e011802b005a33ea766c1930665) (q (ReplayFast.packedGroup 6 0xca4195824903423f3c35986b106ea031c06284111e8a30b27e7c6c3180f024c0304bad980e07fc5d64fcd86560cb47e5c4fd00b207127dbc03104ca045c36c4faf823a018a5f8c4d91ec52fb61e786be97d3104c57e4be189d20dba5edc07b0a460e8a5eac58b0a9d2f461c78366979b17b42dd48af935e0a8c4574bc9871a0d825c9c5a30b892d8e26c836096530ca41958a8781ba16bc1244a358a5215224f0ca87054628d2460c595045d18b6194832d1ef9038e3168b6307d22f444f080e3172605ec194816d064e076c0ec8b29024e2f3408b88c305de23024f0c329065609bc12a8bf1179225362d28242927f0c14177893e8c5b038c5c9803d0c5a21845f6462d97aa2fc419583291e722f2433d8673064e14e41f48bd10cae095c31682f193e6253417889e097ab038c5c986ef807a06da071c6ef1792038c1298bd107d30ca4193831481c73ebc0f18be9098e038c5ea803507d21dca071cfaf17c2038c5f484c71f5e0cac19380270ee61bc437686c90f162f6c2f482c1022a3eda5edc50509d22f6a7dbc06300922f6e1c28bda85e7250449f82f312990c5e1948327062d1b6607486d90ee52f962f482c097c3078459440e39f5e0c9c19580e305820d84339868109c21812071cbe91f5e045415f82271f6e2ca401387730de21b6c7e58bf109c217242e58edb0b4600fc5f08b63018e038c0a5814d17a219445f24fcb97d20afc7e2c5ed044d3efe274804906e93ede1b384e10bda2fc27d7c1b1179a3edc7df8bd51f8a089c7d78be903d217bc0398bf109c20d9a7d7c17b02da3ebc039812e9f9300c47e3c0e90db206d27e2cfb90a2a3ebe26c817b02da3eba7e1c4e90ad53f061968327045d3efe01a84d31f7b0fa40da4fbb8e6e0d6a7dbcbcd06560c9c45f8fbb0a2a3eda7ddc32b064e2f3445f8fb98ce61a043064fb786560c9c7d8c9d1118a0a7c4f146ef86520cac193824304823ce42d280bf16c62fc4138803109a206d437886ef0db61e4c0748fb1022a17a416088bf17993ed63c986ee9f67193c18b4fb186520cac12185970b4a16ec5f84faf9db63ebc01f81269f5f13641b34fad8b463d3a7d5c5590af116a62d685a88dab1ac436a80e89f5314ac2a44f8581423e127d3c10702511b1603186c503693e96023802900c63c6c1ab4fa38282189c2294fa18d4a18227cfc5e305292c6e269835a95bf2b7c58d854515b53e767ce8e930be23b2a7cec5ed0bea3a52762c42d15f12ab647e89db93b62aaa213c111084d23ee7628aad085e23ea762c4290856240275ac7b91d6a0f1476240d781b6035c0c04f9b8a8624ca7ccc38f13e11db623284671329174e769876c81ff03fc2e94f978a5607da7cac29910cd1e562d285ca8f071e0c3ca47778eee04ec1204f93808e06f23bbcf010eee090a7bcc53303f10546070818302a11dde2d684528ea71d4c3bb4f3981a2090275dc11108492c4e0838424944f1a3475d470188562c4a166c1ed1e4e1c0416645d38ba609f23abc01701dd1b963728756944b017405b47018e321c02507c78b0f01280e3c5873093e300ec1b149a9895a12dc2e5494b845a153a430c4df11e1185626b85ca87d318541ad422790c2089c1f48a02844f21847bc8a2510c2089c0c9822913e1089e5078a27144a252c11389f108ce3ce2113c86112961a5423384930eee1e6411389a90ab2150c2bc4f918b463d2a3b6c28904891d463b687508f2b1e542bc4f8f8d5a12627c6c4e10b953e2e33686750cb53e262ee86869f0f0e5c7c2c55d079516a62d48686842b157410a4f83807a23c27c0c62505cd3dfe30d84730cb52186430894b0122283a79cc3051e713df629581f49ef7138476d475f891a1d7a19ac68f066a18d4391c7a50e453de61f38a029eef064c79c4f6b8ab21a5c7b54f75836a18563798738887f18541cb843e9ee702841e64f718c4e115a7b7c10505213db625782449ed73d54371cf210af11b7e36f86e29ed308f41464f67820a0a4a75dcebb09253d6626e83608f77155c1e546618dba1daa0aec6130f7615640f687951e2e1c5c0ae82148afb050431384548aef15f433085769eab06147a0c69706693ce634c83351e0b3c142494f358f3215ea792c61b08a93c86395879e9e0f1ac4397415d82ba0b3277fc4931dc31de43ce4edf8d761cd2766c179025d3aee31a87a50ee91b9e00586e68f0b05943c246d38da61e7a469c0dd0b5e091a3e1c00d002e03d23e0c34f1ea904c626d81308f7f130c76f47bd804a3c823ddc68b1e490c7e18f8f068147122c05147b9877e3aea3dbc3c51e711ece01488d28f6306ac7ac47a9864a3d02199c31f06651e6e1a18f3486b30d0c1ac477b868a3b823b9c1a11dfd0cde18f8336842b0c9410a43a5868e0e92249c48109250dbe1a2836e86eb0d141ba41bd834606f20ddc1a30375085e192821687430d1c1d0427b864609ea164c321059106d60d081b48477069c11d4755863e3b32198c31f06611cb6019835686ab0d0c1aa435d86860d72200c34908010dc61a2837086e70d141b94377868a0dda1fec34907f910161a4840487ff0d241ff443f890610fa1e5c48707951b9639686e48e571cb4395471d8e5a1c7238ac72d0e291c2639687088da71cb436941658ef6059238fc77b0ea91bce38f86f28d9f1c7c36746cb8e3e1b2a005c7730015) (ReplayFast.packedGroup 6 0x1343758ca719622cf63028fc48dd71bac01a8fbc93f719cc34081cf0c0d277e02480628dd719cc3408c8719262d6c59b81d5187e181c2f78226809b222418b8fcd18160134444831700623ef2162c031022e1b12026c889062e3f34614804d00ba0b145bd8b8502f61a04212839313f6104c7c88cd0858b01742d88bf5062e3f343168c031f9a0b146108c5c858b0ca4162839313bd01367e686eb009a30c2375c1d116a101366148b3d006a0d0c26d81a10cf605d4195832d036a1bac37886ed0d661cdc3c5835d1f8617a42e485cb0c9a12d42cb84b70b4607143bf8453008a0054026837307620e645a14c299f9a302e6388c8718522d6e274832b064e009c02481b50de21bb4364878b00c6141408a85e9117e0b0461f48e18a921d5e25b85c6862f290418b8ba3184a302c1298259049a324c62c8b6f187e136c3278756862f29047e6832b064e23845d38b9d16b62e7c0ea8b250052012461a8bc30b36095c5d083170c520d6c39c87350d961e4c03185b517cb04545f24c3591c229045ce8b5b173e2eb45b08255174230863278316975b3f345d381d5164a01240148bbb09d205ec340842506b61cbc359837508263e445d84b5b86520c9c128824b17863ecc5d048e198422fd4129824d11c22eb418b8b5a8eaf0cac19685cd0b9212d40e282bf001a1d5a5adc0351f9a2d6a5d6c0351f9a193c5adcc6918ba30f41ad8bad03aa2cca470c0351f9a32c46788c5309d207545ad804911c20d6a616c64f0b992fd65208c3906520c9c3168bf503fa3ecc6114c219482096c13381cf1841302e5d1825b184922264448c0a9837012408b806298170ca41968a41173a30d460d84b30402302a60dc32906560cb40e28015040230b2520c32906560cb41218241096a005c0e248899112321c5dd8ceb03a22d4401a8a41197e0edc1ac87390de6073c0da824d189529065b48201182122264448a41183530a60e88b36948329040e88b56948330a452081d1168529065b481d1148130a61ca8c28967b3f34195832d09ce13a40e2804d167930a633d83290d0a0cac1968c29096614dc0e2801503e53266378873706b930c60e88b3c98530ca4196820103ea07445964c1b9112074459248899f9a0ca4193888918e22e9c6568035183632641db835d0e721bcc3b98253062a317260dcfcd16d20804601488991122e8c5df802909d2012460d878f0a0a0f141ae872f0e721acc3658375085a018a60dc0291f7522262748049004e2dec4448329064e1dcc1298c07862a31625bdcbad16f60d625d6c02709d2012419683270e721cc4365878b00c2140c0588571045d2dee0138049068a1ecc39c86cb180d2dce1dc8cc496d30ca41968b478a6a02140fd48e186560c9c39c87310d961bcc3c580630ee6141408a82a90bd20b0462948898dd61bc437686b30d921e2c1ba8063085a14121b4c0e31f9a0ca4195832d06d212ac25f84ad095e139426c84e109ba07140228015002e01340fd8b4711122f0c67b820118352226194832b04920cb40fd8889173a2fd41008c3491130ca4195824902f619cc34081a70b3610943028f4516e622242f68329065a07ec27488e10a0a2e5c5b4878896e7166c6538bbb19a2009c12d8413019606d43b0c76108012db6013825b0ee52da627483450d661dfc3bd85230a3a0f241d78cc4968f2d5c5928a4184022cb2507ca0f0a09238627485050f221bcc1958327004e3d0c3b98115023a096c7f04889994e2e9c6148cb1004e166c12d85ed0b763ed43b9436981c622241b486811f9a05ec212832b065a3b6400680110076071459e84b51e8a2d1c2098ac29167148c1d043699112038c1b48a40912b24343eecfd914890da67b1836900ba0d841c68b691f9a22cc3ee8b2911c2046444a81190ce61a046538ba7175a16943028cb10bda243244acb2906520cac2098cd1129a2252470cb7b08262dca3eec7dd1167009c0128b608fbb3f341b0838d00ba2da47ef841308221f74482811d039e2db23eec049068a0ca4195832d064e046447288e11166235c3ee80630c1e1bb47f18c31018a1ad40f6807503e630427f1cfd31fc62f0c5d885a31e8a004476c4fe386560c9c26387731e860a9c11985e91fc30b046104fdf96e62e9c614811904b2231a7eec6eb03692b562088ad5085210b44844fdb89660eba7ecc29f054629ba7ebc1c5001a3b62520c0e300ba2da4194832b065a290476c800d0022071425a824896d305ec0b68a579ec604a2520c32b11121a040718fcd02f61094520832914ae241c08c8ed9007e2da41198a08911322240714b65898609745b24fd586ea12842004cdb8d761d02494c92908b624b244ac04900c61b0c35984e91fa60dd42098cda911f10b4217888e91232244422842b11293f4e26185ed1e853f4641d82a1107930b60f98bf4981707d45fa4bad86520cac08c86d9048630a236cc0c504b21b625b2c59b179922267e6832906560cb41b48ed906c200340078011004200fc01d81c5096612d427381fb175a0ebc1ef868102f610947e98b65068a222403b8c2d03fe2c92444c3451e8a2cb46058c2d0826022c44447618ec21bc25d6cbad068e01e45b28fd1185a3f4e60181ff174d3f4659281ff16592d965b081ff16c930b60248329065609246168b97173a069406286b102321b0c0314c2d8092))) (q (ReplayFast.packedGroup 6 0x1be037817d091a05bc48b839719163e640974397872e330c24686cd15850e5e245848d15ee123c571839715851de60c3879f09251b1e79680e4844b1d9c398406f80de08b4112848d091e2b8a112c22500de1234561848f09120fbc363838f19161b3466183b70b2233ba363c17d02de04a43638c8b0d9a0ee466146cd9b3a0f1467746c78916123c3638f63072e12b41d58cc280df122424783f300de1b1e246848b15ed01be112817d091212340b7848b091e01bc5778ad1072e330c49183ec82af394466a406f844a122424783ed00de2d5452b869501620a5c24681571576116c18f82b914e5055e34a848d0aae15ec3ce877902ae124c22d845f12f5055e34a85570af61e7438f802302ae061c78883cb00920e5c03c805f012e1b343634a5782fa1224246816f0916123c5788ad316220e5c66183ed07e6248e1d58d9d00de12b467783c514ae322a489c6970aae063c475c72b066d1e7e770857a8e573cd4393422583b22ef424684891246123c4898297044a24942ab86950af61e7c3958f0311d60ce41048c6a844b08ac116822511d6210445b869903260cdc04d87211e2e07fc10a49db8bd21224246842f13b5034e069840e944310b45104e03891a122c7014ec381a23cf2728c5a31e99380e06984089bf30d4478e4de384e206d26e3c4df1f053676245848f1b1f14a41d54d65809e0df26a1c62702820b9a69ac49b06b534be351860c9a370acc1494d099406140a448c4c51775223e4478890979b130c5e64c0380f20ef460147198e320b2a67ec1ff1a3533ee67e825b04ba33ea67eccfd04e23422688c4f306fd343e25b81f8989717b42da4b6d87ee11645b64c0b8c36113a5b6c44f08720ef456248198a5615423dec52b0a991e9e10c8f968f4316442a647638a520eba35ac9050a7710bc56343998a6a0ec21afc03b008200fc27084dd06be13640108011001e0034688853b07321ad23b0c4eb008e06ea1ccc4af095a12fc25583490ec636846a3859903421d846c78049151a3f3c27486b30efe37341cc83c9075e36523b0c38108221d843d08d648ec31664065876116d91e8610481ff1b06355c16782468ec712b41068d490ec6350467b8cdb1a851d8e2cc8a8d077e350c1d883af086e0f246e687410d76104c1fe46c180f2146c6ce46b59a06083467d453b895e12b425f84ab00420044007800d018e1ad42cc853b0ec6344c3608d0d0f4e1d643d08e5104ba342412382cf040e341a3d3c403086e0ec466d8d0e8ec709c43d38c0b0ec51e9e1068599018e10042088381082634ba29dc0c7097e14ec69a8599018e12fc40c8c4b04ba1ef43d34c4b895a312c3ad873d151a0efc6e383af079e0f246e28dcd89d201241b94c4b880610dc1d88cdb1b8d1e9e3d38e50903316646e6825d10321e9c5e64819818e1ef2360c26f1896052c3d386db1dd914ee25584bf1bf2166406384af095a0d24701826f04d2091412386c10e8a1d8c3c884010806104421b83810762378c274804906e6140c40c8a8d072e1ba429d8e009bc7378c6fd82cf1b67081c6d946c184ee1b043bd8ec304fe37746e88207059e36b2761cda9040e369c1678da29c073b0c3d386db1c063bb2761c4bf1ca316645e64e03812a2a326fcc0c71a6b09c40da86f10f7b1b6c3de477b89d63e4a37bc4e90a091ad606384af004200441a4877b1c2234d40d08fb71d2a37e473589f904d609141238eb304ee09fc1678e211ca213ac0238077037a1bdc35a4df98042046436c477b8ef6083468a477b801e08343bd4cdb877e2a323bdc0c7095a2a341df8e0307620ebc67b8437079237f420980490ef6336c1ff4d9d877e0e82699c53f1545344625784ab004200440068d111b3a08346a24d1187ee37e41c084111dd634446998ecb02323b0a688cf390232344279ccec3041a383a761c0c70b3210043b186dd01d2097413882451b9537e679c8df9041a3b0a79cc41307ee2a74210810711f204646998d11841a3442778c3c506b9109e2f2842699ef12b425583cf06fe00541d74cf18b4611047a74cd1819616742014cc58c9a32fe26d85cc996304640314cad89b614a42a84ca7895a172a3d7c72b0f5d326634983368eaf12b43ab4c718d821ce262ec58b0a9931661c48516968713545a14c5386520cac4a64c4b8b323bc261ac32906563ce2618c2a1055622aa614c5950a2d16ee2f785ba98171bcc3b94c0388720e8a5fac0611dce140a5ddc5f50a092ec6011802f166d2eb62748502973b168c7a240e3993206d2026c0e303a601325c2ca2d0546298a5bdc4b703f52ca65ce8b2917612d8678d835a96b701dc03c8bfd16d231da5a8c02906b63c6c0304b438b12145a026c0e3038e0132520c0290e721cc4365878b00c60a8c2b543698bd222fa026c369009a290426384c51745290664384d3177501361b4804d01c527ee38986bc91c312cc2a4488989b623823d4c4ab09661532375cfab0dfe1ea218bc4db0c9a1712026c889062e19cc340804d0dd627ec520860d174605ec0b681d5175a04a2520c889009a0c5c5d186eb1f9a29040ea8bad164a2d841c9811911892906444804d062e1bac7dc89fb86560c9c4fd88bf05822e7a4fdc317044e2e8c5dd8a41173a04544fd8b61175a17d45cf49fb818a3d5a375cbbb178627ec7e2404d91120c5c7e686730d02) (q (ReplayFast.packedGroup 6 0x307c260802f078a0d7439a87930912122c2f685b50c5211e2590c2071325276e70183b3164216644ed4b218766081c6064a03940615aa3dbc09f000613041d98b21040e303c60083431c0630343db87350e621e4c3c58b5f0b322de25afc00316be15aa5bcc62b0b692d7e00184eb09d21bbc5de4b21800617b41d989db8dde081c60f4993824a2e343848bc10916123c1d584ad1f05249e00d80ee8e13049438483b3041a07fc60c47099b3a0492372c267044d19e627584e90be72e540568baa824b0e5c09245eb89ca010458841258cf204945c18b91000619c4244867f0c0a17b44c9424b92fe117c56e41258cf2092c09285eb0be60ef4338867f0c0a2b2a2f9c24b0cf204942f58e03091212342458beb0bda000a2f5c003199a17cc2f685ea8be719c433f86048bd7380c65b8aa5091a0e145f48c9c82931b941e54097878600bc0a480b5012d147e246848f09d613a421ecbd9015a31d2092c24b0cf2000c338867f0c0a049463d8c970bda10f421c8e03190110f62458b00887710f421d8784824b19fc33c86710c0a092c00181250bda2de2092c003024a13ac2748bbc824b000c01784c514ae1cbc39d8ccd16fe1cc43c587390d961acc1a1867f0ce21814246848b16f217cc2f585f518ae30545c484b50a3e0d4478e836b1876069c3bf812517e61c244ed81d513be2d7a384c1d5072504961b5848909163bf41b98429085a0e6c4938aaf024a0e4a28fcb210dea000c246847f091e2ef465a81a30efe148c28f85210f0e1c241bd8603071601145af850300c23c9c0dd4c15891212342458beb99ba10e457f842915ed2ef6246848f17e602b465a4b89891a122c0694b7f891a122c25385971806034c66e4b798912264e24583fb96022c1c22f8992849719e4125436d969e0e1c652424b86da00840178023005a32145a78bb909ca092a1b6cce91c06333c2cc8003098632f403c8b7f16f23ce464283b9091a122c2478ac3158a2ae41ae83fb07360db43974b7f99ca0efc67480030ce219fc30285ed15952de60d08dc717712d565f380ad19492c0e3278c668cf319e47b08b0316a91b36022848d091e02b41be8be70716011c5a7436d8e760d1c1d086b10efe01141b686cc96ab1bbc5dc820d03fe08246728c0f0522319a581cb5516052db6327881896ab0ef45784b0398f632f41e18af18912122c4c5cac5158e117c4bc467996f22e0c7288b7f0cf22db2366c4e70c063292148c52b09b6193c2c8854a8013138c01c88f080071b340048c8b00063d845c4424b871e3b6a001c6cd0012322c2708af100050026366824b001200cc01a8b890dde2ef2125c4bf0996134c6778bbd03b205f433f8c4d049630cc148898b049e371c5c4498b989a275413c81c717d5092e3668003022a16942e68cc50c9e3384635814f049625121b9c04b09da0dca004c35b16061b347288cd500061224246898b15f2104c6558009171204641c58b5480130024001498b8e5e000c338848d0cfe10ac2178afd0c1a000c215848d085e2bf43ac86cd1ca2335450b8cc3080216746198c15171203844c54c15982a1b32661c6cd1ca2335406380cb171230cc60ac2b50df92c0e0018489091a1e7654e842b15411b36244848b0f3a2c0c64586cd19860ed47884b038f3a000c04f8cc3077e33bc79c84dd17122bc65e8811916a91ae635d86b88f3b000c08a848d15e22b0a201c48d091610247a68017096a180a1f7c3ef045a0fb2037c42f1d89002608a80f080073bb46618ec30a3601bc64583b7072e33845818cd50872000c3ce8cf50b32100c00480050746048c3cd479d960633541cb8ce11dda330c21c806f19163b0c0018cd118663d0c5c486fd0f3a30545de4003876e146c3ae86bb0e961cd41d180030f351e763ce817d02de19fc1598d1b039604ba60acf43171201bc645839719c22c0c66a8eed198610e476183b70a3600d43cd872f0e761d641d18cd100f630cc60a85a501a2091c167820b18d53d0e0378c8b072e33845818cd51dda330c76183b70a3600cc3cd8f3d8e5e1cec6014b03872e33847618eed198601bc64583b7091a122c1a88f1d1866380c5c48033018a1e6c39c86dd029a03920abc04f0c0501be244848b08ee055c66a806f19ea3b0c29c8eed198619e4338848b19c2195421c862b1605055e701879d02fa12340b7848b08123d3400884af1db60e3c094406f82ae13843ce806f02fa05bc2098cab070e04a401f8b10870f123424783869d8712342458ec319aa0d4478e8e0308123d347288c331712004405f84af19ea097476c8c8b099e3d5a761c48909163b0c788c47719c13b0e7618eed198601bc21c8f109d8733bc7768cc300de122c7618ce10872104c6558a9f070a2b141da8c8a870f013c1c3837c9d8719347614f3989ba3d8a79ac3b906b93c46244848b15fe19c433f860508522c02776c3b3182a36741038cee8767122c24780850a6a0eca770c0d11d9716941234ec38912122c23a4b11870a3b6a3cec3970f39027e245848f075a0eac00784ad1db1027604e809f0d612bc633884890cfe181456a47238e4618c23cfc48909161e7a571c48d091637e2569c2cf0629295e1e1835c92470344079479f9232246c22f889e8f3b33840788b89029a227a125c2610496097c5c48c331d862ef210ac0a104290e5e245848908ed) (ReplayFast.packedGroup 6 0xa402387611676018252bc04f06fd2886684835c8dd702040fb45bb898616ea2e9c5590dd5015602a85d282bb0bf40ae45f389de17ca1cdc0310735129626d84a4923300bc79a4907898a1eb2448c4eb112123460178a56914310bc552443f81423e1a09bc137087d20a6269879e8fbf0c147aa47b386861eca3aac6990ea91e7e01a835c8f1f13141ac4753899e0d6a36dc44107611b6601e80f48daf033407a467f8bca3aea33cc4ef09e21a1a338c5d104f90f3624987530799180e02b837c8be7149426a84bc8ab713d41bf451f8d0a19f4246810f084a014e0298180837713ac0dd44a38946096c12c8d90894735841388e648943128473482711ac5128612d82591b3d11fe2d48246887b123c0538180882b064c0c5892c880725844f480e111d109d6119827487f3159425e431f8d320c7a1bac19f1f1d075634d8604817f0a8414f892c813b394405f809d072e333a04ec0bf013a0fe40ab84ff082613840be848d02de0e5c7b0812506ea07545e88129169e04644504375824a05f4246816f17a204a45a78119120d0756015809103aa2f445a741d5809204641ba89db00bd02fe04e8489091a122c05f841303aa100c5688461161d100e246848b08ce100622f8ace83ab1224246848b12f6265c22d8998817f394405f84ff024a1004201811b03aa311a201c16f09fe394409280df017e05f43cf812b03922ed4106820919b2319419c864f0639100606f817d02de04a45a581190f3d0fe627f812507f2074405f43f9813a0dac244848d09fe0e4c3ce80df02de05f4094809d06d613fc1c988f8873709940da40bf82fa05bc27f840107f22f6409280df07362cac09480be880310045ec83f9898a0fe45ef809d091a122c1cb8be7076a0d5439a879308062f8c209843915ed100e246848b09fe0d4478e8e51179604945b28bf2880305f40b784ff024a037c1cb8be7071e053459581290232227a1fcc3b3178e36741038bee873700ec338867f09fe3dec3028aa50bda2fca1c3c025183505260208edc813b128428f809d098a10f402084bf1db1027604e8bdd0942071c28f40bf823223e204ec4ff0942147c09284a31682055c2018b83069202fc020809c817f128428f84ff024a0e1c5de84e308062e0c1a484a31682055c588809d887a1ecc39787390dba0d2405f8b41004a037c200817d091212340b7847f0916123c0948119122e246c48889190fbe03941fc8415013a1dfc09a81870736156c0a4438788062e0c1a485ed069a0e1c2d8848f091a02b4338867f09fe18140ab8505091e2ba42458b011052128c5a081570f121e3c3bf873707361ecc5ef809f0879147e246848f0be5128627f84a1024910f6246848f087902fe06380c5017e2e0c2d7851e8943128c5a08027098e123424781190db2147c5718b83058a031c5af86031f8e09ac25042c5898e09947db80070589180e06f84a302de05f40948b41023219c433f84ff0c062ef430282710bda2342301c4a31682046401386d90a3e073c26381570b4a180c28285e91e6208345f7460389462d0408c80270db2147c5718b83018e1e3c36d86c901ca023c03344a389462dfa05fc48d091602fc063840f17051296327854a89470e2c5104387891a122c2cc859b17063c7428f41cb8062378a0abc4e709d613a42518b4102ae126c27584e909462d041c38bdd094a072c33c44a584ca07545af44a3870e13a427584e70946147c2528bdd0c06003424d825d04b22ef40db8678894b13ac27484a30a3e12945af838709fe072433c8259024912961c384ff049e0492251c05d09d213ac0be867102de19fc27f84a316be04bc306811d1711128e1c384e909d6126c2518bbd04e2076433c44a3893613ac2748ae31706031c08c838709ce1694251826b0cf200940a580e503921b5c5ee860f16f1128e27584e915c62e0c24d80c70232009425184a509ce12342478b67015a180c5bc8bd3008a005c36186b1048e01dc1678bc68a3f12342478b90893713fc0924401891a123c58f80ad16390e1e27484eb070e2cf45de438789d213ac1c38e5117050e1e244848d070e286c2158a16870f10045c684e909d6139c27f83871682126c33c81250392031c0128bdd01d22de430786d6893713ac2748b41093613fc01381b50de21b6c3648063000e147c0924387971a13a427583868a3f00c40744387870e07545ee44a198c202b45e944018a3e13fc092849b0942122406380331eae0d6c3978759080210ac50d4b8d89fe2e340924b91985602b45e54b8d82fa05bc06f812b09d213ac5af811b0cfe13fc338860d171317d448f4b83891a123c5f180ad19412dfe0e88bdc96f3180c0228062968312342478b41015a2caa59ec5b10ce219fc27f8b3c96cf073c5ee4b5f891a123c62180ad179d2cee37a86c28cf3123424786789643136c6164a21891a123c6b249db8d961d12362c027008e1b12465c8cb14422332465c429085e232a4c9c4db0b951ede501835481a303447b68f828f03091417447098b22153a092c1251b3a264c38481250766081c5b3470993261c2409283b30f02081c5cd47818006264c26081250766122c247809f1c06276c3db8c010a3e32040d2851d06921e0439e83ad07560054259860318ea104c1ba8efd00922f640e58b3a8f6f000c09289930f6e276c59083b30dde)))) (q (q (ReplayFast.packedGroup 6 0x2e6c6d540678b820752032c06700020192707c4ab095e043c5e5840d002e0dfa706c37b1902380e27c8686842f028410b4e018cf2145a37fc4dd1db513962728eda8af31a9424c42178ab215e437f821681db15747c280ed042d37f625a851694a3294449fc2ff127d294652889e8940b37f44f18307140937f617f830d14c923862ab80e68e2312ac47046e3807e0d8a198c53107550556293854a82a705540a9871082b71c9439087130e2e056c13e40ed8e3e1c1a04ec09d0005039e34b86e306610016076800501cd1de634a87789bd30f4435f468d8d2a1a345444de3804a0d6a6e5c4c51231015606a805499ab160466a487589a621d24aec53912b931862bf8c60978f0a8c5e34bef8bca2fba5d5c55d1ee52c1e014875295c3009c3b94ad98bca2eaa21dc48308752ace1a58ab28ab70f542ad4917922e2b8248fc20d1b59245e56d842f1215092e1258ad880df01bc48f8b0680df01bc48b4ccd9a0e33326e2caa1154a10a454e4db1841a081c6d84cd199a23832683c20d1a0d36be027855a9ac713bc2b74d6186f219fa57dcafb160935166f481ff1c810d9e26e83668e6711b43b787329a8311842338afe81c7134c01a80e29a37080c6d14a8188562a0257dcafb1239345634a8eff0af133be6778336836b131c02481b49a1337740ff8e389a0f081c1078dae99fb081c1068d0692b313d41ea856e92ab25644aa4cfb99de3d0267acc570ad133be7908bb4916701ec4594ce19bc20ee46f24cdd9eb61d8a66cc2031a0d335626e85688dcf012c3734969899e383a43ac4cb098a3832266c4c7099a134c75e45bd8b3616f2431c969152d147e1bd855b10ea218c222851e99a307fc7274b8399fa344a0dac0271df206d2529c3d71e1529361ac80291705218e2ad8875002e10322d7c5af10c525762658f1e92ab294c4b1418592aa257417d8a4c830706140c1472b8d2e1cac7aa4a5385f6294a616c45f1589255618282ef12a92c566168a6e92a32c544a84ca18a862ed20c1cca10305333672181ff1bd5293e17d8a4e962b0aac58a4c9d91f2327455248758cfa13d40878c80817f02fc43a82ab11b533162698b7e866f1a5c19b4cb585420aac46b48a1996a22844764cc394fa30b661688e892b30c14177895895fb04646b4491f95fa10ac48f4cb79e423d0248bc91712352c5e2b08b171e912ed634b857892d310bc47a434b869a0d2c1c941859942062c0c288a492a3254414f88a690eb02fc524487389ea2ed2081c17102f2021c081471d8a5a0f441d547118e2219c2190c3210ba20a7411987870e2a1c74165c67102b7056c16547b99d6a1ee41e383c31d6d216643a830f10b11c6602581bc8e231c6438842f785ee0be44b448678dba1e42432cb1909422f64251486381ba103242bc4730ca920ee42b883b10e5215e43182a70542215a431cf95044d0dde025837690ab21547e882ab0546219242ac873108a0a7c433484790aa0c0c184884690ab21541808862996b0454655c8a11541272e21589ca939310bc21689c8911f04544474b1591360a8444c49d99d260f1473e492593b22c54492892a962b10bc2168b14924b10a44924a4b8772362a052c5a50489016e052805a91bb237415088ee93c3292c4f04ca18326061c0c6889a993b10b454e4c9788be2a7a645c67f11f52fce26b8bf2990313d41bd4c75833a126262bc4ab18ad006600c8015001a0704086805a97c7095472c4aad9cee35a412e8e5291f723ec556495b97d62f8a176c2ed06020c0c4ad418391da060c4b14c6b854e28f2632c6930d2e2ada559cab309ea0e4a630c4d517e51a0e34286770d0619bc33c8bf318af12b42b74c4d89962cea623c52d075d310e29781f6987702040c04c33801a23c248bc429122d30b62178a78985700541bf499f8546267a60fc52f03e928462a085431421306e0d78294983301b408282b31df5305625a84b70add303615282268dd70b8c37582e4962f04f40fb46bd962e1af2600c5250a952fce27785168ad314942a643f98ad20fe25f7c111084e16bc14a410f8846107c087837e97d70d441a6841e97d306bc1a885af09792f8e2a98424979710945e5841e8ea301f40fb4137826e1d4421f4bdf859e07d25eec11105292f4e4c880e114392e56337867d0c091b863708492894312845ca8bd31c1d2f660248fbf16f3276c0304b1996322de25e9c25d04e2372a5e7c313048d292e155829f14952f2e085840c978f03ec3384bc188aa113c09d8f448eab1a647828754972b12846a244a389462e5257dc42b15f52ef60248b4117592ed61bc856e86ef13b41bb479b876e1e6a5d5c11105252d9606c8b64963306c467d8d0504b2347258bc7130ce1276658c893108562c5a41dc865053a216241cc9d9175620e414e883a97570a8c154885693b3219c113829b1089233e5d5822713b20a8c4674bab97560aa414e88dc9757292c14d89309737097469b4b959bfa350412e8dc4972337d41dc8e00971b2b242a08acc96cf15045384b0b96ce2c2a5c4c14105d12e0e78d806696ff011c59d4b7999f634525b3c91d085e2c125b2c2d1048d228645088f88f0b174407d878496bf0efc1e54b4b80922d425a0cee700c12cf606b840e967700a40308b2b9e360d6239bc7370f1d2c7e1e283bf1bdd2c7676083b91d8d2c4606a82449603) (q (ReplayFast.packedGroup 6 0xf3c76d800d001e3f6c1bf46d5879e0dfa368c6510d9b13842e646a98ca21732351c5a30d131104206467184b609b41388d5c8c6718cc12c826b1cc118ce6c282531acd18c62ed8e4e8bdf03ec4fd8bc68b770a7c67742bd8d4e0af217bc4ad096e1732179c4d917910bb617982ed05ee254a2dbc1d9025d15ce2468f888a1716a41244501895e1522272c41d0705126e4f0893087d705b40bd8128876708a441f808f113d0db630e8f28868f011c2628b50864312ac25a85cc85f3081c71d40f985f203e2165c74f087d0b260f9807d187509ee00781f284eb0ac411dc5db0c1908e611c8c0d121908e615382ab118d08de4728a2f053627920e4c5070a1612f20dec4b9096215420b1c1b1154a398c12c8d8c82bb13144b441578a8615145864153896612b428b41278a221a8c15a860c81fb01cc09640e59b62391c0ff8df480170ca41938c0700162e8c10581fd191a18b45fe400b809a077464384eb01fa30940ec8c3f04f2076c59b8047037a1bec07281a317622d6c093815300160d1c63b81ed16d22ff20a9c04d03ba321c27580fd184a076461f827903b62cdc02381bd0dea1e2437c879301ca08dc11c80c516de1bbc64985ef098616dc0ae8500824f2d6c0ed8bb1009a077464384eb01fa30940ec8c3f04f22cdc02381bd0df6068c194867306561a04404800b018a2dbc3778c930c0e17bc51540fd81fa076461f40e583b20134194832b065a0c9c61f80e501fa309413c89af05de301a07ec04d06520cac5438c53186a31f45ad8c9316de0d24063802b04d203f40ed8b3681fb068c02381170da9039661f804d02f60ca40b6832b065a0c9c4d689b304f20a7c61288ad186a076c093409d8316063c421407592f22b342348ac6800708ec6428157177209d40928033000613141ad80e50e5e1cd43c9807517ce027467481530b760724624407584763214245848f01fa01d41d6827a81cb03940b18b4e81fb08ec6428275024a00cc07e834303461ac4366804b1949058e0ab81db1771039611d8c8504ea000c262812500660d7439780fd0686058c0728cbd0766303c161c1a500ee1ac2072c1630476321413a8003098a0494019835d0e5e03f41a180e5013a068c03c86b081cb1ce436e823b190a09d4092803301fa0b0c08c80e4858709d409281630e721b2c11d8c8500660b0c0708062858733a40a987350f2609d45e6800284eb055c0ee8bb880830104272427383461b9a11dc15702922ee20b1c48d091e011c0248b5482b7104c7df41578342058c1398c85068600d42698157169e056c65e8275024a01e41dc80fd06b23c1c023809d03a62f9a0adc1630766303c100815b195a33920abc48f02ae3294246838b1ac9055e11d816304ea0274025800302ae09cc64284d3058620a4071872f0e621bd43c581bd0a0a0a740f08c4885870ecc13dc3b9197909d60b184d7041a07fc1048ce5181e319c32785891f5109ce0b184e1041a07fc1048ce5181e2db4633416382c608ee0ff8c0e82c733a426883b3197a058c139803104e2083403c8ce5047632147ba8918847714ac138803101fa054c26881a11fba0ecc65e83470e161ac411d87b117ce012c023836c84770b0c167823b185d09ce24d800304e613542958c5c84e7083467241638412319a0b0c4d50b16152a0adc20103fa2c0c67240fd818e031407e41538b36166407ecc2f15c6333a07cc29d0466184c34485b305961c343da82730c6203e438d8201059103e62d986130d1208cc14e82cb0f6a18c431984590ba21eac2fb84c10e1a09d4139803101be056c0a983330da209dc2f4871304f62f1c33884eb02c203e40b180fd064215cc38783eb14f21aa4115892a8d530ae477943eb837213fc0d883750d5223bc16083eb03d2289441e46a986ea066424c81290d52017403680b710e11c3e23480e510ce140a0a9c29d0466054a165c70f0e2e0b2a7adc3131e913cc62ec841e827f04fc7984f578c3e0d3c22a45af8b5e3baa7aac0e114353d3626d85489e87050431382e4857b0af40cb83409e3713841b0434f869e136c78d4f359cfa168c2cf817b084534ce5538d3315193cc609d801e9e43078c0974f1d82823dc230fc61f0c4612f277fc4cf1dfd249e0078926910308b44404f1b8a5212f22c1c02f073e048c1ae45238b061a1a03dc487090601ec29183a48b7709a42dd4f118bb2181224fc49f0a0908961ad822508610e7e2438483073d11b6241848108d93c1676f835a9dff0d6c76f8efb890612142cc83fc88db18ac2364ef9890a120408c84331d7a1d643b24eed801e3b6276ec7690e810e7624384830a360e72763c11908652f86243848517c13b163b48432873f01e41cf4ec380660d5c76f8ebc9d8305342374ebd8906121406383fe9d7701241b84a4183ca33ca204c445081a10242ee8b128eab008c03046bd89d6011c3978a410dea3e4a076c0a101d9030e0c987548183030c06080c50d793ade2e085c307f1362e19585db0d0d0e6604283989abf01646c5405180a20712552caa504e2096c6af4d8b89fa0dfa69fc2d51ef12a9669f825d1b8516ae55389f90b662a921dacd991b160ed46ca45a78b56169c3434eb587861e3a73ec5a10b3e1a1a732c61d05d1394626a85168baf175c2ea84bc9c9f0adc7b34e438a1e34ba720c3a907b136ae34d86549737) (ReplayFast.packedGroup 6 0x187e0128cb08c2713d4701434b869625a20e4c34b039118461a58f568be70d2c30f413f869604fa2ebc34b0bad171e1a58eb682070d2c0814019869600621fcc34b07f116ce1a585f28acf0d2c2b3455f8696157a2c1c34b1e4504c61a581308aa70d2c786410d8696043228fc34b0aa5007e1a5801e897b0d2c25e450f9196089a27ec0f7063113961038da8897736a4246c2071b45118e0ff8e1688a300bc1ab439b8a1e1764697417782ea05da197c559177109561758254864b016427e430f8772160a185c48d1e690b3627c84e4858f133c468415d89a60572146c4c7073502760c9809c80cf175403342338d321a320d5c3850dcd02a61a582110ffe02a20afc4f50a3d0546197895081f3150c67d40ef896212e43d04013802606ac0d484b1097206b4119401382a2023c077801301f206bc0d68561035212c425c815f101a2f34119cbb5199903e61978229011e06bc0d680130ac21ffc07c87ca83db1a7c7bf40f983da03e20dec55919f506ae0d781ad00261584185415f835a0bec11681a9096212e42a68ccc82a31f14099c0930fe503e60d781ad05f6389404787cd051a1f2411987c681df02543e74013802606a40d681bd1999004e0778013060e0c443f740ef8026204c07783050ff903be07787d7035212c425c81ad045a152c66640ef811e1ff200ec1af03560ad45b9401384521e14009828d04561fac0d484b1097206b42a583111999004e00e8013045612ec0d781a9096212e40d68ed10b8e1a9c1a0816705c2152c5fe8ccc803b1f1c04787e880271e143ff832505720aec07c85590d16004c3e382270fb202642e88189003a03bc40086130266057c33487870e0a1c5479382c7178d04ce3ff85590132062407782cd100103be3ff8325035e06b422882e305c21844401401d8f0a0c443f4401385720aec25884bb0b8e06bc00e81a9002604cc077825482671e1415c82bb096212ec2e381af003a06a400980ef0c6616cc33887fb0fca038469e40f9826608ac07c87d4826708ac40240f98ffe02640d781ad04561f8c419818901f2203c22882e1105e1fe4099848308c60c3c0a84785851a1f5c40587e705721e1411588348fcf303425d81af035212c42e38ed1100d0a360d781ab055a0a3c146866d02d20d023c2c7e70312303441b87ff01321e1460788108f0b1a443ff8559064a06bc0d6845105c60b8441886118c2204cc2418784981f1f9c60688370ffe07b479387030e262f1c1198806981b06bc00e81ab035a004c15d86a7057a0d045b987e7100e1ff4077816710160384170829b17fa35a2603c38307251fb60cb8f468617301c17a830b0fd9301e40082fb0fd12ff65fe880105fa201a5fec30d05ea20425f5c4ff03d12f9e732831497bb155c6774bcd85de0c143f64bbb835206b44154337831e0cda3ffc7ff1776088c04980950f892eee3ff82230f9e023c3f94bb5845a15325c1c591045d2cae30d8658963f119c7bb4633835e06a43198dec88a305042284b1d8326155c34b49958b02163473e48eb956a25d42318aae8d8f13ac26385048c6b00cc363835a84e713b41394451835e06b431382e8861311a431a430388ae114430d847c86030c24181830113290c2650f830912891a5e34b88ea859715641658bb4960719342a8482b99fa2e0a413c5db052520960fb82e6904300a4595481d963a0f141df8eb88feb062c19b47e18412346a3e9cee50ded1b8669b8d5104b635621a6ce2704b639321a5c6e106961f4c412834d16061f823e9c42910550d2e3708b1f0fa60d2c40e47d389221f4c41240a7814e0f62370c8270fea2084370881c97731a5c2bd434b80e60d2a5d8c3b91d511f4e413842b0fc11b861f387d2826b04d43704ba38bb618223e9c0910fa52e466ef81ff1c752466269891882ef05dc3434b738bb60a3a202c485090610125b7c6bd0f1d049e2ed812696db3bd41ad4b2b9656018a38cc4ed0e3104de22d813696d3156468a4b5b8ce218ca36fc5571a29054607d83230dbe05425aace0b04b2399a1a8ce0b1b9209446ec434b8a2a0d2a1a6c34d06a22d3e0838420966f06642bc4b1f8bb22faa581c42f08562c0c41585d910492c0e2158beb1049197e057865e887335ec6bf84391af92b8e58f8b90954b136c2a64a87801e050a541cd831bd609c4759425584aa09b4319425584aa352412b8d3884ab09541378dce95030ee47534a698c8e18f434349ff93fe10bc4624a2b879e1d8a370c18708be1b82513c45b08ce2632512c3c516e5280e2348187144d27ee1e183b91971158e2b18dae82c72a940b143cd831a0f322aec5250a4e1a1a1e6c0a10aba0f324edc5a30b9926ce34d860c935f23bc5408a82935b0374775487582161e5a266c4cd10ea37d42608df292d317042e184bc84eb1a9c13a4953853626c2498c4f90bb20e0a486c6ef0c1523a6535842914d122b626284eb144121c6088838290cf168c1a743b3876623a2404c64d1e990d7e1b1835f06c11ed608387978bb2108a317c54308ce34522bac62f0f2e15d23d8c5e517b91eae501878e82c7058c6fb42f985f23a523a7c4eb17751c6e08e89de8e2f011c7d744fd89fa073c3a381c48e1f3b9c2824535810a14d40fb470d9d8a1d0203fc07f07a60eb2385c9db13bd1be62568c28888f12d425785168663111c19846e799ee))) (q (ReplayFast.packedGroup 6 0x38b2139c34504e5321677681f298fb342c1068d2498f7081c6dc4c0d9a2e081c6924287850e0cac53a82d3181931de3d88d5f0cfd0a1e19581f5059214cc143491f9a12081c48f4c6788ce0c7a5c2ca931eee29623e6ca75170a0ca43098b8505a61f32615c363001e07dc256836085db30ac1764c5d89e2179a615c30506220bec52a4b8583ea07cc2598c2a947b1a7432b4895912a240446a82a111c522565c2829f055628f2400cac7063e299a3eec8950fba32d447247dd90021f72629c88f1edd1bfe01f86fe92a710bc50d48ab8536292241ac83511560aa44a948ab915622ea624c4170d0d273626a854c917322e44e489cc96b72d940c0486390c62a4a4aec4cf09a62574708462189ae18ec3f142e985d218845ad489991320a7444b4b4b8946058c5a58b18987f259c4a0829d129d16861678f010b4214da61dc4d51ca21c44324863f0fc530be0078eda985b19f43378608935b26b43a34a6994d20b22612c55d0a9522ae14e88aa94eb14cc53a4c2381aa20325c4c62717111f9e26d87e70b9904e609c818101aa0ba2089c0150225303e0ae8162981b0604143c2870d0d2ff6001838294eb0b540fa48f38b4e3d121e6c9b911e60f3453a48f183e607d400784ad11e12f4e5e9891c97eb000c1c04be58fc2172c25585e6979b13dc0284bc78b421ee20bec17d158d2ef66ef8dbf04ba34ea5dcc00306f9178634d87d681d33c04074435793da0d5c47645738ae6178425e4a77919a0a8c4eb483390662a12519c3b314ee10ac53c4a179466285c54247c593d2287c50d87c5140d2dce58c84a1177a128a41ec18d10792d6e31284bc968b047408d8d02967b035c7a2480190022cf2525ca4b1b292cf61518a2e960f15147cd437f8c260dfa447c5e30bbe12f204fc88f013d2c0e25b82488a6314c43434afd8bf618043434af18bce1a1a089c01b022529a616981808f8f1f1c52f4a638c7e19243434a5d945a0a745314a17854623b24edc11d13b517d650b85f50be23ac24d8c9b1053e22ea510c02f11510e1e1c38e7490970254049884a942f39dc2f68e728fcb15743f2855093ff020c3b14849811e257a423c847109127862628a4c93b7046c680499f95fa347a2d4c1b9009a16a4145855d09790e1e1c38eae932b0c0c23b49698d96019242cc69b0cad18d61808a7f0622258230fc1191bc618d439c80070d96187a424c8591091254626d8b02924339dc1388d6891bf19043f048dd87b20fca465c4dd0a991efe2f687bf160d22a62628a209147011c2758bf490bb09a46f6484589ee0712421c4e113b520fe41f885d01c2213a413cecb0486042441348418aa6195241bca15128e288c2ab872a906b089c4cf88a890670a74519483193fe089a207c017081d126e4f088dd0935209e413829309e2145a22ac67b08a9072e26881ca905f3b7421848138ed210c2087c5d9021d20362d4824485bf203410681ff1c9107ee16f81fa9023234c2be8df8901f37640a68d3a901b36cc6fd480b9b6e081c70448079caa03146b7480588d211744b9480381060ec2400c29f055629123fec5351a851fee1958105030117765ad85dd1a791fe6214842f1241156e34f84730931111620b8443088a156a376c9f10dc604a22adc6870006156a307c0a9043d0e1e6c18d291d460e1c365860f0e721bb41468deb0ff2052474e47f99a5213146f147f38986237a3d6c4cf0f591fbe637825b18451fae04081808b430ebc1d6853108a5148e26d8cbf05ee167c2d085230a951fa609e81808b271714029859f0b42164a029cdfd0b89000e00180528c27000c30945238006148a3f3c00313291576001855c8fcb000c53442c980060b22285c0030a1511fe001847e8fc7000c70045a78006169a3f0c0031cf91f660018e0c80a3000c02847d78006362a36bc0030dad047e001811e8cf3000c33c45938006164a2d4c0030b51035e00180d689ef000c27b45fd800617f22c1c0030b051f560018ee8819b000c066468780061a1a0c0c00303011f4600185a716791f3e329854e8f9b000c029837e8f971a9478844ed89da1dfa3e4ca1b0852285a3e3ca5d0856238a3cfc50909790e5e25a85ca83f3006c0fc409f9086210421488448007027c1cb80028b7b00dc07a4357853628ca075c03301d63cb41ab441388263bf2247c4d104b616f2245c4cf1eba1e7a244c23914de239415489e482fb3c64561409f813e2bc20b7cc2d12f1049625b84af0a99027e1de809f02de04941c687c70912123c1f64125813e0ef4092409f9b3a027a092c12502df0f0c63d41258f8e122424783ed02fa12240b7848b071e2d14092814d01be046409488a508b6228a3e3c5910f8d1d6602487588f8f027c1e383bd1991027e04f83c3078e32422c7c7e11c2a07fc6d343098d160c442a083088a47163c29147c588ca030a3acc4130232031c21987650d661d647ea40e981d2042c21043558bda0d543dfc7350e621e4c3c587be8f0f05043138d4305ca14d47808f1c8f0b11947bb471584e2356a382c2071c211b9e3c5877b04ee1a622bdc6950af504ce09987d08d4f14fc67746998a0a2f940314133811e04ca346c4d70b99014e02b805281f3155c07c45dd9bda09746e040e9883e19fc2ee82448003000400380e88ce3016c00f46698c36195a317c1870c5d18ce33e866f0c0d) (q (ReplayFast.packedGroup 6 0x3d9c33a85df147a07a427185ca82130424115894f0d1d04262c8810885df0bbc527895e821303cc11588470b2a07a43e3866908b20bac2ca81e901e60f94115868f045a04b418a883b02121b6241dc83b05423ddc0478c3e8cd316540f4822b108e03cc3e3859503d2211c34e80f307ca11dc33486ef0259212618a81090db204b2347c8470b2a03cc11681e91096164442489d910aa1a3c314812d0dde0be43df8c86909316541168847045607a4079884b07ca1644429887d063e2122429c4590f8f04b437787c6908f1644115887f0b2a03cc116831d03d204b43778093012a211c2fa885290ff08ac18e822d01e6165443f81e890fb21f4047897c90ff04b4377887f1f3a083c2fa487f91aa21fa3e3c7c70cb920ce14c8a44854320cc11389ed0542275a128c22713d20a844ea424f849e09a41288d5c849f36141278e60806700cc0148d00906720cc14c82a71491253e50b894e91b729bc46d89e48fd701f43f5494f844e274415089e2925b1d445344877971214d478e484b909621da46ac08f12fd03ce079822d11aa0f9442548d581e60f94546486b9f622354471829b14592126424886a9133273c0478898840b05444a7889b0546259a100c205125a0804476492d85520a94542490f921e0f0c1e28e8e90ab3a1c1ee86be8f8f3bdc289c61d06290e6e79f8d43197d095e12b826f1ab5081611389ed05562332100c2a7125907f60fe8205040103ce2c8822b0a2603cc1cd8cab1a5e049c2ec850391aa1f1a1cdc51303d20e4c1ee839b01e608ac1168cc300de2b6442a808f02a103ce07985130a0634bc68dc5d90f39140e65580f38a2607a41c983dd01e60e6e721860b126200340db40f380de144c1ee81e90736140c01e86b51f0603cc256801b1a35140e1cd86b50a260e4c2b88e8713b22fb42818c868a2714442898caa921f39fc1e38e7a8a0735f4487835b0e621e2c28184eb1b5136c623b88f3060536be326854e9b530f1470f46e58be21b926d1cda31e55213e6d380950126213a6d3c979011e21ea6d1c3751b3b16443e742939abe0a4a6cacb0904892f9601f86d68d572f943434351832e1aac1a0434d86a207fc1a64d8b8ca211f207ac00f01e92c060d68582911f05b40bd812e8d2b05ac76641358d2a04d23e4cdb5040e381239bc7c9044d1bee33c84bc85272b641bd860309f20a4a2b6c76116021bec0498736815f15b4057821e8e0b023c4ba428f911e0a3a105c7051b79017e014805e840b08141058dac9afb13142658e92921f00a40198cfe9217242c2a0890e973735cc5b3c2071aa507f60fe8ddc8b7f16fc5cd82091bb929b65b38a6c9acb080c6d648138e6a17b440945bf841e2e6a2dcc5bf093a16e26a8c4db024a172a6a0c21b1885160e2ff85f90b061f8434642e781b20b9a490c9211ba134e65848246973737441068e748ffb1ff440846e18dc22e6c12c82711c5127f64fe89f513c6268c50082cb13ed341e6a0898e9923341c64849398d660dca2eec5590aae24e2136c28105a20602129c5dd04da094c73145dd9bee095c6e1425584aa1772698c60b0bb23cc44d988428c0b1a04339860488ff091c60a847e9613035458449eb93d6153a690c6a50d3e172211dc6a504752e6e5cd8dbc87f30fe41ec4d1b875e3a1a525ca4b077e0f146c34d0989b6157431b854a8db714b41d546898db612dc3444d03814a1694475c0d901aa23ac1214cfd8b8e2e52303c69b0c0d33a62e68531982a1f82296c52d0a611e763ce88f899cb0bdc7a64a738c722972215c8e7085629ca635c58314c6004a611c5330a5e2bf25bdc64d11110cd63318334963716ec52d4a718d361962311cc47075e0eb43118afc84930b645bd824894bb19d433586048217109420f810b0d4528be25b81f693d7136c320855d0a991de627b84bc8a0312dc280476d8eda0ee41de8df08edb37bc1e18dfe8b77062c2dd468b82f6308a084c1091ed117be01a8b1a86cf0e3c1b342cd80ae0b321d8c441095a0ec400d84af081901a6035806900e204cc00f44f7837213da2bac68b0ae90c8e19185ee8b7715642dd40c186460302204c4670ef1036e06d840888d71db4235898e84d709ac1368d7491d323a453749e794e211a44af4137934227744f589ed026e279a50bca5d053231aa46dc2a7053a28ba05fc0bf142d0d5e1ab8ce5119a0a6446d4ce5853e0a944eb48d59f620a6415288d4827f04fc0c04b0981b206023c0c429158d09ce2cd82728e47006c09e87808d1f34841e28d2488d711ac58443338d1e1c8c19947c58f8a0c044f44c5d896e14cc62e868691cb06344724ccf878a0ee4698476d89221db403a4ccd88ca29fa664c5d9136515ce2b98686997f020c1d64cbd8fc218525f3cbe7063932e67d1840b171113de02684f688ab05d422a4cb583fe3462513c2031b6d255e3168a2685f70bec4a042ef85de0c144ab4cb19ba207fc7154c979c7e07fc6f3410d8656043400f818101b20a525fdc4db192d289e5d081ff17f504fe09f880288c3006c3b1416f944e05ba22fc46108be2a4a64bc7e10b8925de71681ff1ba523ae1948180900b23ac4028c9712ed041e02b8107070508067158dd1040239d2231c4631b511ad635a8aca994b12cc1c14c93806a22b2648cccd040608246dd41fd9c7207f473a4c8d8a6607d2643ce7f040e) (ReplayFast.packedGroup 6 0x17e023805e8677333c1df41fb8c960cea0bbc0471a3d020604081770a6607ea09acaa1154625bc09a8a9e93f302c45a589f88f8b095432e87c495b7238454c45ab8c6a16ac6998eb292bb257478f410d8c6a09540864a099d423aac5048de6821b158417d405b80b60432560c4e106c90b865f382e0949b192c7924a3189be1ef24f0c4770cb927061078d0c91d311844748626936f2a344afc543154523ce59e8c1511e525264158a4d01c90e5e255839691d3186c5e048db8026154c53841b392f620ac16f81b31f7d21de0ca822d17ce20de09284568207010c0814833845a354216cc08105b2343c69c480d98da1b961068ba08b1f0ca458b8531194d10a61b083631eb212b400781f719210a86584842884cf19142988f8c821b306c086405f80be00a45b0413782c6293458c40f781ee3d2413382a1026e0bec7bb883685432944518426784ce0a842df44299b2a3054406440184520c72125c24b1d0e20743728ae28497163c12588db12920a9c419424b91d2030c200842904951cae2248cbe88bf2e144b5845f1521163e4be8adb14d61cac4e0434794a2163c4238d45068e19a40ff8de113c227a21a3cd19068e38f2129ca511a8a257c43b825306aa26da556c1f303ea00546524a85862a0ca4534494793da0c144a34a81963a2b020bac17502e62a02335c6750cd63422540cb09014929f6746814d1ae113f67d184fc92d30b3c5818bde907b130c62547c9898e130c2608e10836725a43a2415b93de0c7c511406592f620ac16f80650d861acc0ad87c9107a06cc7e94837906e27b2527c09512e925ee668897b18f5286626e87bc92f708346684273818a09ca388ca4f0e2121be2ac862e8d1717cc60a868a907b3b241068e06900714d46a083d88493060458482488e2330043888a188e5715643954267880210a4248826704951006401840112f5200e233845b132d027604e883c83130274401818910dd29be0fa8c908ffb37e43fe88d2929325241134a5582ce0ba2401c09d107a23b21d6c44d07590f061e083b71b250efe69683bf1a5503a633f80e8880f101c230425384a6200a527c7a9024a15a42f38a62907b064441e493589be30ca406c935101929261f2854e8ec70bfc67d462782de211a1d5c5290d7e0eac3b186270e4524f658c84a109463f4c49e4a479fae0712505c481090a121c577495f844e257c4f2c9e50186282a4a0c941044d286e50d8a0708ca287a522c6a50c1928c66f38e5f049a39c2364c6c9000e018a2efc5df1aed28b628a860a87371afc1cd4249810209222d0c4590f710b4616885a0904f16944134a278a5e3172310c6450c4116a60d785a88b27135c2c9461189b6184250cc50102aa1abc5784a17840638d20fccd4103f1284e4888ae5085e2ba24dbce4503fe37b24d8c9b1136d211e4238a27192d28260da8d2693d3336468649e7839e02bc11742f59a821a1a173c2ff05ea0c3452a4243848a0b9c12147e987d6267200fc7e9003d276665882091ac9275e04a809310a10d562618354939f14ac58b8f7c883b10740c041f983f21a1a4cecf3707263e9c5fe47518a563df43a88d95162d0366122824301b23cfa49fc1bf045d0bee49f82fb13b9248634f8473165521764a28095140d1a3e3478a1a908f082464b450b9da2098a137c1bf15b109ae1308263908e089a130c26b04bf097c130885d1a79098613182611a9109ae490826b1bbe09bc69d43238cda142a133c46708b62672132c0990645097e132825f04ce36120e2c77d0389093e1278aac93973a442f68e8c939317d4113403d807a1b5a4c6c38d03d125064a082ab112d0906584824090e721cc20f498b86560a0c2ae4949941610a4504493d96aa366a268c4d107e923761c2867e89a30e1446e415d89a205746fb84c31be51ede26287b6926b0ca412048bb9176252221ec43d17710cee19d86ae917724d44a088970b7624f245cc2550a1d22de45c898b116e22ea4c5c8b91392272a3f1c6370c821f8a4bfce9907723a9245bc429085e22da4afc95f0bda2a0474d46d98b4e1b624afcbb11d3d254e24a8c248f032b2c3c08ac2826f04dc4f2494f8a62172a49dcccd13cd243622d846712e523ae6078b4a91ab31c43bd487f85020a0c16e817703010bb6193832905d921de670880307722ec412d8e5c90ab15744ac868690a72a5452c896b1ed626ea424c3f118ea0fb2230ccdd1b1d101e2038f4508c22f02073c55901cd108e28584228fdf1fbc5d046d99e9e110c62486d8908f254c464483b8bda31a2402c8c5134628044f185bb13a1200e6f08e5b04b63a7a3e3c9ed13ae269c46685bb14450b760c082dd1a7113460ae84d1098e3afa3a1c9e9143a238450942cb927625844c8897913020b2c4c646d98b4e3d2a347ca1908b6281a334c3bd07863a5a0b7c16f1a0e262a235c66d0cd101d623580748cd319d433e85728be7173c12281010251177e1dc8d7a8a231d0c38c450b8cea19f4340857288f314a4401445791d6091216dc5ab0b92281440284791d5904fe29483d3027d0a766f3814d1a7907e629982db03f2142a084c5f308ad03ce08480f3053a1444486812c8a2307a414ec5110211094614e8251054e0a64523447590ee11d214ec25114620a7453e41098b2a07a407981090bbe08ac42445df8b22165442380f30212))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec56a85ed0a863882025cecf05c60a04534804a85c70194143c7b10a1d08fe13b8ecf017a02e405883e304f60b8c2518b190942012403087c90d861bd43bd82ed0dc22d2c1f183e7017a02e4116823f050d0bb60ff84e485c70f8c1f382eb0543019411689e313ea231450089f7031603e2143c2871886315c617427b845a06d411fc69f063906d61408b0908fe08fc5ad40f785d6076476780bd044602e4114829700ca08b405882c10bd209ec0da80f714ea082c150845901860b7c2a189e485bf019411687c7063e230c4d0818d16d10a866d5831c836b0b7c4bd81b5105509ee03282c10bd23b3c11680b107ce0f8c35282a10416278c4fa89a3118a28044e885430b75082e2518b19094206d6274804900c21f24387404b81620b7c4bd882b04f6012c0da8061041617b435b42db822628ba165c065045a2c1c032822d12150b260328c9c84f70b7c4bd882b036a12ea133cd331505094e0588a1b08fa2822125c5d903a9030e4f780c314450906032822d135d07ee56f80c314d906ce19d8119149506561ef8c06830b103c1c1417581f2284a09bcb410a0904be101820f182d041e3dc8a8c820309442df40f7859e0902032c0bb00ca03dc0ca817b1e4103de05d80f700ca0ca4193831502020ca4193818512ae2032080c19500ca05ec2db40f787be0f9c0ca806502f604bc1f58c35052e0ca43428673065a0c9c11682bf0f860c540ec8101072603dc1cb83830616172c25684db14dd040679c8f63095a29ba07bc32706520c541f587c30cf619cc340832d072603dc2a789cf0f5218a432c838308b211dc79d844104a503de33d86730cae0bb4406406581760194096817517e203dc09b8a8c81ef05d403283e707be143428a81b3032a04bc0808f13173a041409686fd03ba08a411184ff1e6608b42e4894f1066041c32280f6836707740ca8223025e04147898f33025a1a5436b800f036607ec768873683f709042e785ad096e20920d9c695032a04b436b800f03ba08a4111812f020a3c4c799822d08021c440d98f010542192c27e8bc702de094440041b385d613fc5f381f70a6a289c526824a82eb01940ca812f020a0404799812d0d2a1b5c01e800f03d2088c1148051095612cc25a84fb03ee09145f38135072e3b4442e41358c1626cc2e641218d1a18e43ea41158d3e31d2081c6130701037e5518a5b136e2b6a06dca5b063e2a82040c37b190213e4040406d896a2d947cf406585723064036819501be0f9c03281490dda0d8c1b08171001e12b4257822303ee17cc5f3842880cb037c1f183e7057e0ae460c806d032a08b403281d90172088c06d85f30542049434f811481b7004c06d854f139e156c2b08d8f020604a40c080cd150e1b5a081c1210205036e08a855b0d3e036c79b80cf0dae003c0a1861d0b1e195a06dc1150ebe036c64841158b9216aa06dcf49183e3234355865680cb037c1f183e7057e0ae460c806d032a08b4058831d0d3e12643e78f2f03b2078c05c82230542019453487cd024223ac42e40659e5e0c7418a861d022a02c45f38f370f860dfc06d806510b9037e15f82b9183201b40ca822d01be052405c822317ca3e9c0948f37020204d421483df02ea17cc12080a50d1604943c389e10d5d05d65f2814902ea06cc2a7812509ba1ef459e88e883670524648873704aa13842e48ed91e9209ea0bac47708fa1e1c0ba88cb09ba15a432385291b6105d60a48c910e6e07cc12a800f1dad04d6036819501be02e45f2812902023cdc7d3822303c6052415f82b918320454058813512d217cc20580a510ee12bc1b0838500ca1cda09ac0df044602e40f18149057201b40ca818117ce04847678c2b05722f9c29a819503020484080875f063a0c540a482bf00da045411683df070a099c09a857d02de24f439b413583f611dc479830281bf078c06f41078c2a190c29840df857e0ae460c806d032a08b40ec80b90446037c08383ed026a14e42a781250be61d442b08a5110a604de04a896e826b04d41df80cd02421f0c36b8181001e04dc0a182db0cba3e2c30e8175072e3eb479d82e30702200a09ac4770f0e06cc1df410781be088c05c81d9039e0afc15c8c1900da0a5c0ca8115045a02c41ef8393026a20cc3d4854f024a041c31485f30ea206042b089ff068e1164129413580da0f7c06f82230172076415f82b918320a5c0ca8135059204840c0813702de32fc3dc8800826f1e1c09b42c9852e267425a83970be61f1209ac1d901be088c60c806d032a11dc3c381350367048409bc2c9192104d61c983df032a3e9c5568c9081bf088c05c81d9057e0ae460c806d052e065411682eb062a04dc41987cf0f5204942f981b30596037c0908181028204d2165c15d032a3e9c79b8bf513f106ce11681250a720f7c1d5857d02de0b2c04a8800826f0ae418a82eb044602e40ec82bf00da06542998137077e04840c08a85028208b41f681150162117c3dc8dc5079e10440d943bf9f4e371209bc53303b2133415c8315044602e40368195022a02c41ef8137024206045428141197e1ee44a4413787be133415c8315063a187460c806d032a04540588f37077e267432284b50be60b8429a885d0f7204da299c2b9062a0c7430e80b9057e01b40ca822d03f611dc0a0875f030204846e283bf832a0f7c1c986131339) (q (ReplayFast.packedGroup 6 0xcfc493892d020a2f32185c0f31b9e08340ff8e6b1efa38a2181c5db0c0d0bee36486f085eb074468e40f381e608a442740f381e60bb6111884e81e7052473181d91cb2076c68e81dd038e00a47348e1901e6011c275822f0162019403086c30d961bd43c8877b0ad609dc1b4425783b6050e0ec8142820715cc081424f849e095c5f18d7485c70f3c1c942df88b61fe4380892885bb17040e442db8c8618e43f086fa85b31a4c2fb42d7896612b44d48840859b0ed41e08d890776361a144c48509062b3a120c3e7045d0876117821d03d107160998567045d058e30c8617039104fe17d85f4821b07fc71b40198032213a021ca6b012a258a00fc065063e10ac36f8240803302ec26a84db003208a403280550089006600c85910a9e18f43e7806509ba137c26d84d5096212bc25680bb045202e405e822301e207a40dc804d0c16098402182270bea0bec375845716120a240e0801e803308a400c405586561814160401980ca058c05d84db008a01940788163017a02e426f84db09aa12bc256860b0446006418a8d3903ea098408689c88033137c26a80bb03d202f411184dd00ca03c402181630172164425884af09560b3429a854f0c3a071467b82d708ae01540748019027e101a16bc2e1171211e20e2c3df0efa1f040e28f0b0736179453142cd89be135405d81e90446136c305806509ba12ac2be82cd07ce0e4c0e2806f0b5e0c92166c4db09aa182c03285910a9e045465542a18c1632aa0b1c4df09b6135419586050c5a22fc1608162852b19345fd427b83c609ea143c69d09ae18dc2a3857f11be1bea142cf011f461dda13fc589139909ee0e980f284cf155c353425399de1ca438f8b5e849314a4552423f871234420fdcd3f05e9075665b832e836b06d4535818b121106d60c988e482eb288c152892a82c72e7c0ff8bf882bb0a7c15289d280a7135c029415b89e60e2436a40d781ae1a8a0abc31908f63c7435f8b888287071c079413d8b223f0209cc9e9041232d2025ca6d0a8a012a077c5570c5d036e032822d1009030e0308ee70ded01d603a88cd031627b2022c04500ca03c2053c687050a2112022c1e30089020652d830512dd016e2be84f514a5015e0ab8b8c8097150c544404583b2012c02b80450102029c061827f05020a0c05c8223017a0b640c08043045a153c0928d3905ba350c09e805b10aa191c31340c3814e012c11680b9017a20da053c04500ae0764032825501b60764022825500ae012c29c829700ca08b4114822305821f1c0538459117611a452e8a71143d029e11680a68103011402b804b03b208b426e88cb0a9e04943de85270a52030c12182ad056a262c1118647017202f469c857d01020f7c46e87fd11d1020603288a11062211c17f80808187012c022805703b2019412a80c301b70ad40e78286818708b43d4854f09ba14e414b80650452088c16088db08b2029e16f815a8103117c4868a4e80eb06340c988c2808b02f405c81cf0452088c025822d00ae01942a78649008a0ad403a83df036a1ec4037407580ca0c54136806d8f6223ea022c04b045a153c07787a9024a02f405c81cf0452088c17580570a72076414b806501620b0422b807507be33d453185d900da05740ca80450e862c645a8816280db0f7c11681250a7213743de845705d601941168183062a2e240b78afb14660c7c03640759eb2010c116854f00ca0b041f681250c7e1f3c14b831500ea0f3c2be816f01b501d603a8535172a029a03ac31508ae2f9c09c872302e219c2036c8e119f615644e24057809614e40ec822d033a0f9c1f180570a9e049434f8921044633d411480b900ea21fc0364075845a153c4908125033a14e422b806d84aa27f202bc04b045a153c3e7864918e9012e0ec82970452073c05c8223017a012c1b5805700da020415a814307be297442c863501862a0c03a81fa82870a5c52e88590c6a08b413380c39436030a040cc9100ca0bb4160406d80ae012c05e822303b20f9c1f1806d0d4a1f2c1be800301023242036c3e307ce015c02580bd0172073c11481d900ca3244160806d05c6178c1bd406d85820b8c16c86030529015e02580bd044602e411481d90162050c1ef838502ba01b452e831d0c521a6c0ea8dab00ae0b34498897b105603940c080450f7e1cac40e8b3a818708b411f80c280db050c1ef806d04520bac032818300ca08b466186b502ea2c2a0fdc065045a2b7c0fd854504663ddc1e64057870a0f7c1168a7514d2184c02b82cd032a1a1c20c852f10e5050e036822900ca050c18e8d1b03a908fe50882de828703dc036c04b017a08a41f383e300da1a943e5837d0c0610f43ec8015002e0c7416b861b028501b61f183e7009602f411180b9039e08a403282c104f61ec41bd860300da10f2025c0bd044602e411481d900ca012c15082b5047e324452e88590c6a092412a82528493115c07482db049108fe1f383e314ba216431a823e8543012c05e80b9039e08a40ec806505820a8464882ed85c622e416cc28105b10b8e3d8811105b30b640c042a180ca0b041f3867f193908fe11682670541082e032806e81ef0194655404b83b23b3c05e82230172073c114806501ee09dc15a823f0096082c140818116ca2fbc037420b80ca02c42518b1909422194105804900c21f243618b730dea) (ReplayFast.packedGroup 6 0x27c202ac01f0082002a01dc1370076007c1b1800a8077002c01f803b025e05ec0b683270252015209bc01f1e36002a097c00b003e2d8a018c2710061007e1f4800b071a0e3c02681b9003e05240f4401f826e07644ab8143052e16440058539025e1a041c2817b084a0ca4193832f027a36bc0bf845507ce060c4aa801f1daa1a3a09bc00b029204dc0a1c32700160e3c1c6804d037207a40978054826f002c194832d09c23214648412f80ca3f04005838f111e05b40bd8129186a076415f838d06520c9c2c88f61062a19ec1948327147a0b9a005c3e9025e14e4005862d0756050a005c12f0c5a076c0058b3304062cb2005c12f03b218b40058bf9040630f2005c00b04f204bc316804d064a31a41018c108053011c01484c509d604da097c2ed0656076c0ec82571f8202c400584c5009a04bc107845b166504be194832d18da09ec0978b4714490cae19583ab177d0cae10786e485db09e46758279041e31a213dc04d16ae2dbc627427983ba078c13d800b009a0cac1938b9f03ca2c94176888f075a1b0c44a86b30dea0e245d38719082609e459442ed84f6078c5cf832b064e1454176886a88ff14a4404427b84f608341d5c1b10412255c63642ed80ca0eaa13dc00b03ca0eac13d81dd01620bb4592847f09aa1f3c235876d094230845e144a1809a011c2678b3a88ff013402382d3177d0bb61d580b103ca002c0268329065a0bb410681ff16ae305c5a38a2519890bb60f283ab016209ec005817b02da0cb426a82ed0f9e11ac02681ff13f63314596426588820e62030c78f0e721b2c39786f509d6011c3b0877b0f6e3e94132806088f319a44bf446b8a521e82061c04901850d161a284ec88bf078c6c0445b808e00a445185431675085e2a18216887b270468943b18b4a1aa217dc3b11db2003c0088688806300c40e582fb1f91102e43a8eeb04890df6297837c875b00a438b436d8d3e102a081c38b020509ee0f2827a83130c4c1b640ab8156390204ec18909220272041c083075910ae11683ec85a31894168442989ae160a211c4d7104d107626b8b00881f08b41f68e850ac2152a1b9c51106e5102e30d8856880f1fac0fb44018a1a1e7a1f6c0190f790fae76984bd03860912176c52b0c5a24b2157c4db0f79090628a858b03ba07941208327065601347e080b100ca1f745978b9f198a0e34005424185da0fac2c5851503ca09041f6822f055e1ad21f6c51507990fae28a858b07da1a8434f884f04460faa1f6c58b0f5214544e6852709aa15a409286870bce0bb42c582410a2a07941f58f150d690fae11783cd80ca1ad2120cda304810f0603283f4863308a442541439922255c1018b96821b14942b74105821a376a05bc0b70da615ea027c85b011e250a01ac04f1b420fb401a81051b1a013c6d084cb03b634140e38d4f03ba367c0a183cc806b04146c68035005235240ed8d0482070f3c52b404f8632040c02781051b1a0c640ed8d050f1e0fac0e38d4e809f0c6426f81051b1a013c1dc854d0a52365a18ccd4900320c62082c105071a2d8c082c1051f323412082c3c11a9204146d084dd0633013c0ff87bd1ab104166cf8319020a35d218ccd9f0982008c1068d49038e353c0a1c3190e9d04160ec81cf020a3522027c5911b42013c200814307d910060278d050b2236841068d4903ba0f060e383c11b3d040e0ee8d9e809f013c6c8840706ce10046d0404f8716076c6a4804f020636341b3820d1b41040e2b881db1a9207942058d9e809f27c46c68353080e36442b181db1a92013c1168133041a36842c68102880f076c6a48d8d006a07946cf84c7045a15c42748bad11521e243c886f50de61dcc20381d1045607846a78d750e320a64049886882072e3c1e183b91b36365c67b8529079e0cc4081440b992607446a7440780e2213a200c1db07db08346a443eb8d7a0f360ec8d74878304140a48d48820b06c46a784ff00ba0f04106820903fe36846c28d590b2214ac4658d8d0ada331410880b102090f066a783c1098e009c04988a2878315c42a18da1041207fc6c28d590f9e28646cd83c31b190efe26e8bc882ff05fc34283d8877727d415288f4827f04fc11343b58e8e16a456c42f18e5e1ce439886f50d961b9a173c2e7044e0bc441d8c6e85cf0ca419382e70fdd0eae0f2827b1f810e0e511822d10bd0a1e26d82870fc50bf6074840a85e30bc417e830713b90e060f2812c86fb086c6b1437b883a1a1a1b5c6a1033505de0bb8e1a86d3108c0bd85728337066c1a043478b36096c2f6848a865f14a446543258052224418ccee70e2d0c2e08987ea85eb0cec08e8e8682c7058c2f042d588d6107a169c3c51899055626d815518022bf44444105845e0ce40f440f3820a39a40798dcf041a39ac26a859503fe1ef4714410585a6398c0798dcf041a39ac1048e610b221f3c73383c3006a041470c84c706ba1cc43c582d51a3a07844488e5885ab03cc6e78035098e0d74398878b0e721b2c39786f5020a3864275804716de1dec72c827706721a62169c0f31b9e07fc1068e291cd6164450c4105820a086471480f303fe373a082c2f5020a359c0e98e6901e6373c0e782c51cb104160798dcf041a07fc7358e290f4e249c61c830b01e6373c1048e6103fe38a41068e6b0a561e9c08280651705041616a82d3067a))) (q (ReplayFast.packedGroup 6 0x212a13fc4ed18e5001625d8019049a050c0028f59005a13d420984f918fe3bec3ae874b00f609fc5ff44f9805a13b40a144f589da2dc225dc58d0c8e153a126c5810ad1050e0028f59028600b463c8b77005e093465d811b198216243e7826987da318c1018c08849b12ac6e38baf0c5200bc00c811b198216247d481ff181100167ac8143005a0014015824d18f2046e24284810235093601681431eb20014261830f049a1d341cf807b077a2ffc25d8c82849b0014261830f0ee2093464182690977367462d8209174a137c13fc5910f7909a6261830f0ee209346418d9d17fe080c62d424d890612041de8ec0800b12ec63c8cc10b1213545ea827f0ad218a42938153095609342f48cbb188a1f3c134800518c512ee25d84ed899e0c3a25dc0791912162426a848709062f5413f85690c5214642938153074a17a4126874d18821e4c13485b88957120c24082c707861cca21acef517c1046e4098752800b1214240814b023610d43308004805b12ec5e2802d199612ac67c84e589be11aa25dc1ff183a12ac67c84af8b220fb2251cebd018e1ae2016c02d095633e42518f591929128e2518b5d095633e41dc839f0e761644397878f19e613540ee87bd095e2f12251c4ab19f2128c6658367192a076c25d8bc48947076c5e284a317da12be0ff8c1c894712bc5208cb3095633e41b38c9517c21acc39785ee805b12ac67c802d0286332a016c4a3178a12ac67c8485005a12ec64a8367070a0e345ae8cb319e62f845ec873f0e96024c1cf44bb89a60c3a251c48109760f6c1ef887d095633e426f846b19960ee425144bb890e120c25d8abd012a261225dc4ab19f2137c23584b51492332c0ed8b5d090e11cc6e381d919ce3d4c01a8c55077a045c48144b5890e120455f8095130d12ae25584b519962fb41038c1c896b12d464a84cb061d12d6255820d0bd62f12255ccb309562d7410684af83b62f12255c487090a01241b886b30e5e08345e280230942128e0a48c948943132c77843b7890e121475d439d876e0e72169cf3b1626066435282d3166d11e65088a0d0a8a28a21c5c3db07120e2c3f4445f92363d544c7428784460a1a14fcb0b0a861ad214cc29f11b20a64464429f854a0a7c4ea428788be26fc4de822d138e0a1c03288b5031603e41ef89c288bf0a1c17f89a488ab150468a42878452088c4da41c39b9a01245bc41c18c9e004c14340a7838607042a980a6887310e432e4445840e083469b40f3977a111401a825901e5111612d87148873144c32a437b83fe354a005c00b06f50c2e005830a850f002c14342db80160b6a0aac00b02a90a56005829485ab002c16a41fb801607ea136c00b04d9035e00580d6814f002c053403d801600f2090c00b024107e600581f88853002c3a8441d8016254a209c00b0db1102e0058428880f002c20e43eb80162c221f4c00b0cd50eb60058c228757002c296437f801631aa1b1c00b0db50d6600585308697002c3114337801627aa196c00b14c50cae00587e68653002c2b9432780161882192c00b18750c66005837e85db002c57e42e78016237a169c00b08890afe00587e4857b002c29142b78016164a157c00b0fa1000e005800284f7002c309427980161572138c00b0b4d097e00587e080a3002c028411f8016047a129c00b0cf1028e00580a2849b002c2fe421980161f52066c00b0199063e00586868303002c0c04127831e0af4093420f806e28da0c7c2b70bb6063c4d982750639063e0e98630824f049c3188065127d026e0c785570136094c19b4045801601c40224185918e0a6446b415d82ba08da070c90501c2281a0bfc00b19d105ee00584d50bfe17e4283855d069630920b6cfcb1dd602b2019c16d006605246bb4033806634040ed816c806706140198d83078a05fc0bd8d3c830b36040bf81dd1a7905fe019820d1b0504de0058cbc80bb01746bb80bb1a0205b40198d83016204da0b6c0331b06083469e405d8066360c106805c826f071c6a6804705a5038e38e83d108e60fba019c0331a020d9c09b80e28287006423540e38066340407180bb1095038e0a18d81006634040ed8d3d02da35a40e8806b1a9a13ac0ff8d551dc635dc0718a2104be15c4157416d806607846804033828636040b68d77006634f426f846b0bbe05ee0ec81c71ad22dbc6a6416d806601760a48d3c806700cc2c88a1903fe3552019c1431b0235dc0d8805d02da35fc1e1803282db16440a18d811aee36bc01a854f0c521efa0a1c3bf09aa11ac0f281d303ba35dc2ef8d4d1a7a134c68080471042078c08e8d6880670d4c680816d1a9a2dbc6b48143006505b66808d3d10521ce43798ae1002607fc6aa87a7043214ac00a801b039e3df46b48261049a136c1f58d5c806734043c7873900661cc43c586cb0e5e1bd4262804709d61dec13b83190d31050e6bb884f016201c468081431af2012409b8b3b098a134c6c081df1a79050e09b884f00e235dc22f822d0286092409e4143801608b4092854f0f52131468083590e5e1cec2158d551af62f6c4598437079204f432689eb0872105c0c2413d8016011209bc84f0bbe08b4294812f8032153201fc03f124504a6005840680ab1db41048478809b16cc319403b8b0e256200fc2451e02005c2058ab2801701340dc812f007601540f4800b003e) (q (ReplayFast.packedGroup 6 0x50c5b88975029607066c58c5a8237050c08d41ab85aa3cc43ab411b838206ac1c68385000a13845e8848702923b3c08d8b2316ea2e1c0e181578162213a08dc38502ae077c08d807b0412317a08dc149070a2ea408d83b683bf05241c281df00f62ea20efc4850902077c3b58ec683bf0e14365820d03be32bc08c89de83bf001412581598c9e33920abc149071a0e1400284e117a216c4332848302b212045a98b27167e2f843a287410de61dc41468b3104122cd419c8157169a11c44bc8961078e0cca0abc4e10ca20ec419c847d10860f6c0ab41c183560e341c2800509c22f440ef81491d9e07040a581e7164e2cd4328847d149208345ac41e78296001477c807b193e317c2d186d083bf0e341c2800509c22f440a48ecf038205345a6807b194507062438b2316ea2e1c04781c283573c6c002403d892e00f20a1c005028606ac3778ba5041a08240ff8c8f18b60a445ff41ab870a2b020a1c00502863d846394143800a06ac0e084d70286079c64781df0b1231e42948a35101218dc32786410026094c433834f08c20f441734143861e0edc0a141e78356077425541c18356121c64484e917c21d1435986cb0f12079c64784c103822ce4011820d174a071c0ec89df0a0a2f5c62082a306e5079e0d58c8917c2001426d81df08d631e20efc0050e7e1d2c243848300f20e7c1d283bd0a32254464141cd87e20f4419489708383076c25541ab9ec20012065c59d019610120d4c529038205820b4c4c506b5048e2628f051d79046e08c870a810710d4483407b890a120408c870d076d00e61ce81230f3500b62418a90800b001408d83c500f62a32002c11b06ee00e403d804102d206a41fb80830236001401684810c560f1c106820717320e64566836d158d05a601c8377023601ec0b48041035308345d7416980720ddc08d807b005a06ac0b4848516c627c41af8cd303ce2d220b4c0410e821aec3b88efb03be020e106827e80730ddc016811b099201ec241848118f2104c0418c7f0692166477d875b0d761cf413483ef079e31cc1878bd700720e644168bff0a3a12a427481cd191100e61bb8c7904d201ec016811b010631fc1f783cf18e60f4c77d875d0ede077c641875b0e7a104c242848108920ea457c803902d2108201cc30f17ae06a42428181039a147c64480391f7e2ce2134c11b00f60014138836d04d109c603d8483153d09a62438a8d06c22bac4c0853f01222204573408386ee31e408d8005005a020c641862b078e081c5ff826507320db4566426589022b1a041c37718f2120c240844115fe0ddc63c826517fe01dc08d851d08821c7403f802d0992125424b8271055e3d3c5b8802b01060f3c6398269191203a40e98c2704e62f5a041c08306c6106c0c04413974a083408d4377823601ec66d436187c6213a187c487090a0dda0f3cfbf193d046e002811b191e00b40f38caf06c22d641348ced09b20c3a1b0c0050236323c0f38caf005a121c242848100920dc43a08769086210cc2f6811919da2fc45c541e7800a046c64781ab03ce331a187c00502362f4464741e7800a046c647807b00f200140168487090612142408361097e136467685ed08621d943b4873b0f1a127c1d2411b80f6001401684cf005e0c3c663811b082632ba08dc005005a046c676848509021d4c39787350d661da41db843116b217c40f38c508827121c17dc3cf1531077e1e3846c80f701ec002802d03be323c1c2838d195e33b4134cbe1098617b43e941df80f600b424384850826129c0ef838d071e32a45a9804906e21d0439f86bb0e961b04660838d1df6334c17d8269078e337a0efc4a7090e12146398c8907222ce4011804906e21d1436581df16721c6c62041df83be12ae1068ba4894f0e141c48c888827104c1c2802d00f617b42438485090210c43b2873b0d8231e45f6820717fd104e016807b082631cc0a4820d1751104e2f684c90fa62f8213fcbaf176e0bec5d9407b805a00bc08d807b005e001401687530e5e1acc13483c519da32bc1c883b716b109a6240812f07b62b1a097c487157101ee03d802d099e0c3c0178005090e120c1c4875304d21cd46768cc10ee20f1423683cf025e337a134c02d005e046a097c441157901ee016802f1dfe001466b84a10e5e1acc03d8c9f0712046c669407b97c20edc669839116910016002807b0a5204bc125c487090208b41ee83e5029f2afc049888680f71644016807b029e133c187854f0c5212ac65d865304d101ee26e8005005a0e141c6807b08d6092a03dc38d070a13742438483090a120413f8ca900f217b421887650ece1cec3d1807b074a30142538819064b18a441e427f89ba2f44243848504fe2f841b8804916a509fe3a0873f0ed21d2c03d827f095e304a13fc485090217b4218424b890a12046608c9b0bda20bc5f0414f800a121c2428019029e0e441c48b3918e601241b8873f0e9616243de8f0917fe01ec63c414f800a00b464485ed029e075e1f3884e829f213c0028487090208b41ef854f1416092c57a414397ae075c59c400582863d64016800509da120c242848119060ef41cf874d0ed21dc4237814f18b610c42f485ed191216241924005805a3d640a1800504fe13b424384850902104c5ff807b0e9a1d243b4873d08622f841b785e91912139c5a144138856) (ReplayFast.packedGroup 6 0xb401c8037092e01fc005811b16fa01ec0418b4919a60e4426b803c811700140168039006e125c03f84950016046c1a98487079e1cac198800304f60c64081838b07ca36bc0458b7d1692335c08c83c51205022e0028037005a0f3c01c8331092a125c395800306320f946d7800b0236121c04581691715022e0028037005a0f3c01c8331092a125c395800306320f9413d8daf0206046c7618ef9078a2d62024c005005a00e401b849700fe002c08d802f16ea012464f8123195101fe220807f01ad012608d802d006e001426b803d07b60f941248caf078a04ba01ec483153e00dc01c802d000a12142398441103606ac54e40398236002c01c8b81078600f45464039823600f40718038807b00b401b8005090e0f6c1f2824903be2ae201cc02d0236121c01c803d19be020c17d8ca2807b046c1e1814d12f100e60168037023600142418481007a077c67180ab007100f6294858b02c204c408a8132805b00b401e8049073e1cec397845102350126016803d0016046c241848119762ddc0a6803988de1dc439a872c805b00dc016847308b2046c02483b9073e1cec3978dcb02360ee401b802f000a16c43338665090e00e455c8acd0aea0f845644049806e00b4239811b090e012466383c515720f841ed8d32809300dc0168473090e292454c8037005a11cc1f0854e805b00dc08d80050906121402483b9078a331c26d864d15ee00b444485d9083901262418ac4806f12042418037155e120c24080371336121c57983df02a62b5a01bc487090200dc55f804907be21f2024c481152600de04a84870902261c01b885107be25d201bc11b090225f41e28487130e1fdc24289990196002c0178343000a02c4045810b07ea00dc6d7837908822e2c66b8caf0946020c0248ced07222d62085c481090e261c1ee897481971204065822d02160f74382822d02160f7424088788217121c240814e8197121c24080cb157e1204065887d07be2a4a065c005007a09240ef40ab80162e2c0a68ce2805b1934195400b82360014005802d01560ee41e2803d198e193423e40ab84ca00b6243848301e2019401680ab110a26140488abc815700b4005848701560f9401b8ab88157001407881990156168c7a5810b0ab61722055c005001603c401680ab08e6044409040ab889e048433a8f3a805b00b41ed80f101560664002855b019604462e4810b8bb20b4a065c485158502ae01683e10016046c1dc83c5007a331c239854e805b0f6c1f080f103320194005811b000a3eb40a187b51e7619b424c8b7b005a0ee41e28cc6807b046c1dc83c3197500de08d800507720f141e18cc71b5e32ea005c037001600146908f5101e100de005803d03be121c2408abf079e0f4c1e8800b007a077c065811b06a60014240810b1f5a112c22680ab074e208c08f86b50bb208644ad80370221047e240882301960014589811f0646135c088c2e31525042e1e7800b007a077c06584830902107c210867502e2114c57f40cb890a1204568403d800a14a408584db007a168c7a58fad02f6112c00983290abe15a201ec0050a52042c00580cb007a0f74124410b89b619042c68548807b001400580cb07a200f4088852909b6042c327863700260ca2088c48509022aaa085ccad0009032e29484db08c2154201ec00507c20922005c005001600f41ed83e1021611fc065410b8236038e1e28a8c8197001400583d1007a125412f83db19e2044407180ca807b12142408af900160f3c1e8800519e2044408d810b1e622d3c33686751e5e0a54009803d078a1ad201ec3d1000a120c24080cb09ae0da41d38afe801712d4088800519e2002c09086bf02163cc4210859f062e3cbc0bc803d1921002e09083310e5606a424b849502b601fc38e800a8353001408d848709020fbc55f8389078a032c326852904963d320adc72b0662046c2438497092a11cc00183191492056c0658169878a2ae2065c11b005e335c61b8ced01963b7c0b44121890e121450581cd15350446002848509021bf4770811119e228dc007812103520f3c1ed842715f106a639583af0d7e12b41d88f80824300146788487090a04847758a9a824300146788483090a12041e983cf084e2aa45558449092e1fec0784111800a1bf47708483090a06a40888fa3038204845544111822200120d4c0050dfa3b8451b800f0b4a070c7a585e503ce06a400286fd1dc228dc00781c303ce0bf451581df090e120455f41e7800a1bf42d28ee1038635847a541df82360f141e18ce28387120c24284811f4607041e783db084e2c3a0e0c487090612147758aec822304440078a368223169437e8f4b0bca04440e083cf084907061f781a9875e34841d54121879e109a071c68d0c2a038c090417b8b462c820a9c0911125052e25284b902f6054a098c4d70a5206a451a85ff026218dc1294143890612144cb82890122223208dc1430236070c5b8848702960f6c1f38ab9090e0254049884c8297001424384810382052c4c341c1800a12040ef897d029705340a581c11905077e1ef848113ad0736243848507ce0f6c4c18abb0122220a0e1c14302362dc400284870906121424081c3190605344b6897512e61fc44b583e307c20ef41e38c79191e0e9c26d8a350c82186c0e641c3890e070c42583e31531070e24080050236)))) (q (q (ReplayFast.packedGroup 6 0x524427803f1196149c0928cd506ce006409e82ed0b9500fe1c68367131a06e43d4854f07da0e1466a832f003200340eb8539007e0fcc268865f02e605ac34a821d1e4a01447a3833f04ea35842d4864f013e143c45b8925069a174c34883fa807f0e341b3898d024a153c1f68cd5001a075c0328229017a02e401f864f065a28b40438f3905d60c545f3814100ba03cc113868f1395017610088bf09121794034403f871a0d9c05c80bd045201944c688cb0a4e0fb41c28cd5065e006400681d7108e04e401f840f01163d84528805d1a8a32c4162829d007a3792045c06503ae28b4285403f824a153c12180e9010e00fc2f0850f066e0982043c28b08ad003642780711b5e04f4427806501e2213c3e78daf010e28b40eb81250f52019400681dd04d5003625d819b0856075c23b8d430032093415f807107be0e4c0418a2d00ca075c430800d0022065412385e5117e093c131408383d2088c0414087945a12ec0cd842b03ae11dc6a1838d1e720524130813e80e701cc7994083815a105c0b6406b832202da031c20d08c500f61de8978806b00d401e8d6b00c635cc2c88a19010d018e01e806b1ad500f601e8d73006a018c0418d3b1462021e3e78d53040635a2031c03d0b2235ca01ec03d012e33fa01ec0871ae20f1401784cb06862dac3c7820d0e5e1ce469d86f50d9602bc0e380b50166352c0d184eb115a011c3bd87610f56018c07d85d104222d9c0f585351e4e35b4381870700f21c4c01e86b1019209f2043c20d013500d604b8cff010e35cc0658d6b005e03040458d7109421cc43c5872f0dea132c6b783c304ae071c0578d4b016213ac3b08505042217a411785ed006a1724103818911e2354a04bc1db0181022e0ee80c0810f030404580c109be11ac6b6808719fe14e40658d6b1ade2dac054807b80f23ad439c86cf012e1cbc39d86f5098a00bc1e184eb008e22b45bf877b03761eac4108691016603ec2e8855900f610ec29083a281970524060cd3b010708340418d72815f071c5bf8d4a8153071c6a5409b83ba34ea045c1dd1ae1021e0ed8d3b010712bc1bd406b8292083469d406999860b7c7bb403b936230c4457403783c204f2018cf4305fa3c7200fc4c30061006e337867d04f2273200bc01b07c6005a00dc01b045a0df400f84ef03ba088c0868c90803708a411681dd0aca0f441ea89cd03c6006a00fc1e30452007c0ee83ef07a20f5400d401f8cde19f40f2822d0296318409e860880372d8c0f283e30aca019400d8037039230b400f85a30f723cc40be40379916218c44a8e86803f30b42e3847c803706b45dd891f023a1f6a00bc223045a0774277856f0a5e043464883ef017a08b40f184ef0ade14bc341822918ae0c542bc8c2d0ca211ec1d88b88802b08a400a85a51326019400a8223002e0b0414089a9017a04a200bc1d90006324200ac0030b4a17ec34d82b5048a036400d81f8800716943288017003e00dc107803b00062f3c1ba833d01aa26b4095806e800700ec01b85a516ca005406580170c2a0e5c00f80030ca2191418a8ad3047a020c117893f00d609bc03480af0c1e02a465c867d06c6021a041c015002e007c01d803707ca074456c807300dd00ee0f080378c9e16945b280150196005c30a8397003e000c2e584e3097e19441c9803b052e0ce414181cf15a600e42c383d5056600dc078882b01ca020c08c883f0806247404d8910810711141e18d98806f03c47678ad3105603944bd878f006e118c22280e10c3d00ee2d280170c2a032c00a8393003e172c27181af0ca2191432782d703d206fc145803b0071000e0388393017a02e41ef800310e2060200fc5a5048a042c4274017802a169406085c30196005432285a5035e022c06e894d062604442d28645002a032c04580dd048a00440db863b0c9e170c4a682cf002e006c1898f0116221e5c32881af00720bb42eb8083003e08ba041c3dd05a1007e03981d1043e05ac24c8082802f091400b8f0116221e5c0d7839304f612f400f87c10a6d03762e180dd0029022e5b2807104520e4c18a810b017a02e41ef8245011609b430640cb802a169427080dd0196091206ec5a500b7172c2ed82b5018204d200ac6510c76005408386450fae16942e181af0abe159c02d8eeb01ba0c4c13a82b103a6108a06ec127023608ba02dc0dd11a60bf402d840c820f041c00a86510b4a19147808b110f2e212c08dcc750f39041e032884a802b16942e58015129a16941228011036e006c18982cf0ca20a147808b110c8a193c25684e104a2247c1608f511b8a10847b28106802b194432280151b8a3d4464e40158bca00e433f8eeb11a619442d280dd081a15f41eb863b0c8a0c6400a8c468223157c0e2410b817a02e41f541039a463a0474487591add038e7458e831a4a1d646b940d7914e226c15388968197004476b40c18a2a1852055ced700222e72041c083123d022e001893081070a64519407f84221ffc2b340618436307a002c00500c101ee002878280930014060403d800a059201cc6450c76063a01bc04709d60bc2016c4d704be12f2005c4d709e63162003c24d0f520fa410c8e50800b00140458049023600bc2438483090a002c1ff83fd000e12745b683708017046c0458049005e121c242875b0d761cf439a8d3506dd00160458049000a) (q (ReplayFast.packedGroup 6 0x22451f805d140d0226546851504e9021648282a9140d01f60ab887b00ca24141528a06803701f404283d8800f165426b80070036165428a88890c8204da038c051109d01564ed899e80a30154038813d00e208b4028808907260234327864d04920cdc09287a90026024c3088c0b0276105c5ce4093811a193c32683e708560764313408d845a0552044c1e300a9021e55b82ab14c100ee032822d00761f72041c53b1595020653b82268023202c106801080f70c9c0294055845a015203cc2b50101006e2bf801a80ef16141be405d8536241202cc3590979013626b82da808f0cd467d403f802e0fc201ec311030e11a42a084550cc6280a010c2f3007a013452285d504760e3c3058f61025a0e1401f80210d9a19444bc8f2b008d0086248812d06ea25e40108035029a040a026c2f3007a182c7b0838f025a0e14043817c809320ac48f811700b9011e01080e1006900fe4218cc9015500f65b18f1b0c1500be21e820d041234a2015c1b917d5008611b815d0309007e45382a512cd00460ff8e4a8013141c2054005836231f40ff84af1a2d000600089d9000200242c88021000a00444bb801f03fe38d40158b9109b612940bd846b0a3238cc7188f3d123100ae00080090b22001400889770042007c0ff8e350786134c01782c70e5e1cec01f81050056146425b85291c6201e460183a31c6610dc06984110bda00f2015c2c70e621e2c39a8793078607fc2c88019068e17b4015854b1c461b1c31f8649035e1de4709403f89aa11ac7188079058e1cd43c9872f0e760f0c2c8803f1c66300c28c89cc807f13542358e310e76012428c84b707460e8402384370792166c069803f1c45012626a81610c5218fc324848f04a62fa4711404789aa11ac718873b09a606841a1859107460e843bf84370792139c02385e90a2e0e240e98e2f068a384a023c4d3091616d412d86291c4614046fc803f8b9e03a456c8059047d00f6112845d06a900ae2cb83250a01007e01080011bb200242c88005002225dc1e18dad00ee153c3278b91058e1cbc39d80190b22153c324846b0a9a375c28c83a10792212402a809e8023137401f8364800b0004004859100420014197854f0c9e00446ec880f007a375a008c001172200241df81050b220d9c0ff801f1a2d001601a8001001200844bb800509a607fc71a88d10e721bcc00881cb1721004601a81ff1c6a053426d80af1c46031412c83c301d500160008977004237641e1880f12f1000600485910002056400086ef006a00242c883e9002200842728e7903b614e40248097000a38ac0d28077038e05dc01580c7018a39bc72985a304862b64408402b868600ac358872f08a1001602382031c6201340e38004809b080c5fb81dd00f638da024ca171ce1011e68b82031a3d001670982031c3500060048591002200842728e7909be076c7c180350056011c0a68145011a051c73d8e351a463a440d28eef0e5e1ce436e80010462077453e81c7000a3872000c343006a201c72a86b104ba04640004047801200842c884e5002239e44bc402180120134384401f80a2007c37f8034802301440204009923e012417c8009029206dc37781dd038e321c0088021006a3d7c6be8c0d008e38dc1038e92808f0d0c02380890dea1dec13b80a50106081c16180c51cad022636180928107011c0d183431c72388c22d84a1018a02247834049923e01240a48c868093030448f80c903ba020c6928e9300922e6c06881c704ee02b47af4049810638e403b81a5123e07740608e931a4a00bc1a187ad0e5e1ce439886f50d961e2c0e38f5f0ada011c3bd87f304261ac43aa80b50091020e48f80c903ba03041e282071a2e38dc3c7872f0dea032c01a83c50f1e1cc43c5872f0dea133c0178343123e071c7af81a308b6011c3bd87f3016a022405980828197247c0688277038e1dec7af40c9899e00bc1a180c1123e03241e282071a2e388c0d3859b03ba38dc3c7872f038e3d7c27588ad0a7a1dfa064c0c1123e395c0ee859b1c72069469284cf005e0d0c48f8e93038e3d7c2b6804709d607bc374877f0d96024e397875501260d72060c1db123d02de7958351078102be2d280030b99007e08c801e815b23543d940a9897212c42a6409f83ae0fca040c5150605003631e800d0ca6191c3268081009a0dac61687d700ca21aa040c00d009a194c1b58647010212cc256852500ca32741da8894810300645da400d845a0032026c09f1096194c1b58065013e1934026859105420f8c04080de813f1644006409b942a2f7451140819e560202026c58b001a191c31e825309aa013461440979cda080c716404d9096193431e8653002608b4092804d0d361f5c032836b0a720a1c51d88f916362a8a045c54f0bb60cdc18140879a620e4a041c0490d6101a625986f880bb11146a381ff1aad015603883df0a9e01741c4806904460152034c9b3010624d4498405580a2153c00c854d0a5209343d48065001a075c034806f00ca08a473c803b076a021c3248054807700ec102849b10de02fa043c1c715b101a60eb83cc80bb0034028807107260174175851509fe00642a685290a9e075c120822900ca088c73c806f19862c2c0c1867f03aa00ea02ec05d00e201441c980190a9a14a42a78051001a0154120405d80e201440ee839280a3) (ReplayFast.packedGroup 6 0x23dc47f88b118ca085a023c95d004a133200dc01b007e0f9c114806510d608ec2ed80051f41006e016803f07c6006c020ce870d7e247a00dc03f05e6006c305402d808200b41f3803f045201940ee823b10d500b61f3822907c600b2020c3e7008208a401f83e300ca011c44a8e870d7e0002023c3e7007e0f8c149867f059100fe1f3803f00ca32741f1822907ce088c05d813d007e01240238f1b092a006414b819d00ca0ad42fd804d00be036c0298065045a238c47b88ff05fe238202fc065045a017c2a188fe80bf0194029c0f103650136032836307560ebc08980a280930a5c032822d120a2a3c40a881713762a2c52c8a9503161fd42168559014233bc3928729152e1a5c26087130e3e0ad41e58bab147227d428d84e901fe08d45074047833a15e408a85c9027900fe01f83e7017604f411483e300ca0b0463b80150b9100fe05d813d044606741f383e3045a1a942fd8579008e063c62b835902be00fc0bf4047827a08b4352819d0af217ec0f18a73008e110c707817e808f04f4190810e805b0674032822d15460a1c47c8a9914b6062c3fa82670e522a9c38f855b087e2a7a00fc46300c6123200dc3e71e35002e0c58046801327b41c181bd134d001e4a080d70552007a002c4d700921654002802d0026002c2e589a90b460b52002c00503620134003802d0026006c26b804903a600240f1806f07b634842e581371352169403b808503f90096026800900920f9c03781e30092074c56c804d07ce088c00281b1000e00b400d803b0b7d00160398053009a0e34003801b03ca01242ca800b03a6078c27f8005006a046401281dd1ba636946ee8dd509960d6c02f807100da1cbc489893880a700240f1802d0092135c02680130036074c04b404d809a01242ca800709ae30a42788447005a002c00482b7193a07b45e5404d80920024655402d8092165403d81e30092074c0268ad90036002445f806100a60f7c016801b0b2a012400484ff0102241458a8917085e2a02040c1e3001201841c68007005a0124175801b121e11647bb8cc280c3078c26b80490b2a074c0268ad9071a001c016801b0012079400585b109fe02fc030890f00e619445c98adf01c5018605f81b5162a2b740488a4280a70024024802d0d6a00b4004801b0092330c2ca802d00920024585802d0012006c04e82eb09fe3d0439387990a8615da026c09f005b01242e4804909ae1e5400d8595064e194432283e70a12126418a802d0266295200dc221003601343568052809b027c1148595003604cc024800b09ae023200dc221045204cc02485950016078c26b801b06263d1c795816702d60fcc7ad8f3f0b4a14d41fc401b844208a4024859500160204328837507e60134030801b03e50136040865106ea078c00480490b2a08a40ee80070442026427f804d123d02060f180490b2a002c11481331e560fd44d48092809b20d446788390102013408e889881030204044808f1149027e024800900dd02660f184d70092074c11481330f2a26a41474097917e016c4d485a50109024e024800909ae10042d182d500dd014e2ca804909ae171402983db06b101ce00480f08093213c00480f1009101a6415811d123d0126034850703ba079428a800703c6005c203804880d7119448240698012145447c404d8ab20264035400983ba078c1c0807300ca024c2ca804d00122fca026c07301260134034861904310136049859500e60194099804d1ea60fd2049c1e503c63ccc039859503a6014c318809f012e024a04fc1d30b2a014c31886fd0a0e17e42ff81e30d2a3ccc032813309ae065c05b80cd06360ba407a81fa812f19dc00386fd063a0b940308c908127165402985ff04be1a32039c38d013e024c0f180970a2a079478a8f91032e01cc2848221000e019409984d70a6a042405280a706ea1e02053cf2f0fda11ea052c7b91e5e265424a8340813f14542e48093012e14540f281e300e6019409984d70a123c547c88007032e3d1c35085531e5e3d44229801182de004204bc0970a2a019409981e309ae001c3ca89a918a6040204bc09303c6025c79980cf0b79025e03280970c8a18ec129809f005b04cc4608315043607c4016409f8a2a135c3ca8be68123174404840978a2a1722049c1e301f9024616c87af193102365c981aa81130aa44554085851e22fa041c5571e1e1eea01fc55b179500160ee80051a15002609982dd0012159401f4071932200f40388091111501c603280710106264401e808518ce2c12042c3e7154500de2e48036810708a453d4071923a08a453d82a5143901b62ca84ff14f601b44368a5b050e15641f38a79007a10244b0406d807a02444b040198b220062027c57d06290066038801907ea00dc26d80510032088c11480650152153c19b85690c8200542fd82c1014e01b200cc019009e020c2a7869f0c9a31d2041c037009f01c42a787bd07e2279c15d8d5104520ab415c8083033e076411583390442049421480d901e209540274083845208ac1fa407d94a2187431a405d8292377201eca8d103e017403e8ac912f20214563803d159a213c032822900a22414400808308b205bc28a869b02fa186c2ec8cc90cb6063c15a8315050a33f42be81410d7e0b82042c1d7151901f6116884e80bb01740328da680bb01f453380851596))) (q (q (ReplayFast.packedGroup 5 0x5e00b822d0452012c04a802112c9005e00b8301052e08b414380e700e1005e1168056800b014400c800d00ca001400b82bd0541005e0028019005608a42158051001a0194116808b199200b2002c02b12961a6c00c84d5000a014400b822908560034032850717460dfc2ec802d8a060002015c051001d009e00185a0804700341e64021845a08cc032800d030624ec2498d150eea198c2ac87a500420c2411189368043088c4dc401b831a08b40388b69050d004e0328193037a01ac45e4011802e18ca007c00d01ed000e05d80b105e6006c02883850006003c09e8f9d00223a4c6928e831d2a130c061802700b9004600d805105e6000c00780bb027a3e74305800d0452088c00888dd007500460068065045a249466188b7082a06f417f850e801f003c0068065045a0a7a007c00300360bcc022860a8007004c114801b070a0f7c028800d00060bac007869b00fa294432d839b006211da007c003001e08a4032800d0306006c1ef822d198601bc585830511ba150c0a88cef04461772007c00305d6004c11482ef0c3a003403286b51dae003c009814909c2006c02882f300420bb4033807f18863242001c0130176006c0288f61029200ac017864500061944114800d005a008c18a85fb1dae003c0fd8b89002100be0198119005d00ae1148065001a060c00d83df045a2414015803f08b23ddc477889b01de239a01fcf61007e00cc00d800d07be08a40328183120a00ac032822d17a6100c07c8b1f113900fe006801b07be08a40328183120a00ac009838505e600b401185fb00ce3b5c007834b009e2f2c0b78f771465008e114838500ca0b0433f8022805b004c31d86450292138400d83df05e602ec1168223131a0d6427b805b148d004e114831d002500ae032822d11da24ac07c8914802708a47b0801b070a014417980bb002618d41c380550595008e006820a8027004c270801b07be08b42e482f70642180411180588037006c05d8f1b0279006e179800d00ca3c6c150400d84520f9c01f8223001a26ec1f18a8b045a2a5452c806512f21f7c3908f17042a07ac1dd8000801b00fc00d894b001a045200dc03f07c600b40118041044601941f3804d11620f8c47b80a1003608b411488e318ca23fc016803f0176011c1ca80ed0056020a023c3e700ca006c02689010452238c1538023005a088c1f180bb15c60cec02386c500910136011803f01760bd405d83e3005a00fc35f80688047006c016803f04460f9c11483e3017608b417981e90372357c0248023010e150c3718b44804708b4058895f1d2634947418ddd098e008c5ec842d01850126032822d11c6) (ReplayFast.packedGroup 4 0x1c2004c007001e0f7c009800d003200242a188e101ce088c4e240098032001c00783df002608a40068065045a150c17f80750011006e17f89468033001c00783df00260004114800500ca0c7c013846700320bac1cd8a508033064c07c889d085e2622003c0130452003403282010472001c58f8305000d005e078845f0069004e114800d008608a41168071050e25842ac862f14cd002e0068065045a05d2000c0010079002604d89ec800308b40008479045200340328075001227cc514822313560c040de4009800208b423c8223045200340328075045a02c400489ed13de2684232855908a900261838785001100060058229000a004c0008545061a005a000c013001608a4002800300323a1c00086bf07be299200cc22d161a0bfc009800b045200142a18017863a39d2009c00d00ca08b400b8019054a0bfc165892f12663ddc1118012803308a453f4017802e0a94114800d14f2005c2a284650035005e03283b3061a003403287851235002e01b85e9000a000c00680bb00ca08b4058801715be02f40ec8019004204f40128223039e007c29a83ad0f72168400581f503ee04a41c9830b083211d200fc01f01ca25ec014882a80430ad401b4019817a02e405d82b51a0604f2005c229001a019411688fd14be2ad45588a050015)) (q (ReplayFast.packedGroup 3 0xc0098001045200140068065052e001c34d843908b2002c7bb835700f20074181801102c5002e175807d10b100260048003001a02ec032813d002d00260098f030e4e1e64009822d00e20a1c2ac8ca08007004c114800d00ca08b40c1803d0016000c18f846700e20a1c4a285430ab21d8a001c00b007a0194000800901e2004c11480050006003422f801b002e00cc00a85fb0ca20c5401c82cd001e1c72005c03d0452019400680010012060c078801300320d5c22f801b0016176c01985430072155467d4019807a004c032801905fe0a9458f889e803300f40098945060a2c7a007cde9171100260118009045a) (ReplayFast.packedGroup 0 0x109e0004004803c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22799 : (runProg 6 (evenMask 217) (s22799,get4 s22799 0) p22799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h36 h42 h44 h78 h84 h86 h88 h90 h102 h104 h106
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4374 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1083 22),(R (R Z5548 u36 36) u90 90),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2107 u42 42),Z6312,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3110,Z7270,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4876 u42 42) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1370,Z5740,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6548,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z7656,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z5019 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1512,(R (R Z5845 u42 42) u106 106),Z1512,Z1512⟩,⟨(R Z2669 u20 20),Z6737,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3538⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5165 u42 42) u78 78) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1815,Z6155,Z1815,Z1815⟩,⟨(R u104 Z2888 104),Z7125,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3767⟩⟩,⟨⟨⟨Z35,(R (R (R Z4596 u42 42) u102 102) u106 106),Z35,Z35⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5573 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2237 u108 108),Z6402,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),Z7397,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4915 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R (R (R Z5770 u36 36) u42 42) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2515 49),Z6580,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z7701,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z594,Z5042,Z594,Z594⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5950,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2717 49),Z6819,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5420 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,Z6190,Z1894,Z1894⟩,⟨(R u113 Z2943 113),Z7172,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4745,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1282 u90 90),(R Z5619 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2326,Z6455,Z2326,Z2326⟩,⟨Z3214,Z7441,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z408 1),(R Z4967 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1443 u90 90),(R Z5794 u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2542 49),Z6619,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,Z7768,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5104 u78 78) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1655,Z5996,Z1655,Z1655⟩,⟨(R u22 Z2768 22),Z7044,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3647⟩,⟨⟨(R u84 Z951 84),(R Z5477 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1941,Z6228,Z1941,Z1941⟩,⟨Z2992,Z7216,Z2992,Z2992⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4824 u90 90),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1300,(R Z5714 u36 36),Z1300,Z1300⟩,⟨Z2357,Z6500,Z2357,Z2357⟩,⟨(R u63 Z3234 63),Z7587,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z471,(R Z4993 u102 102),Z471,Z471⟩,⟨Z1494,(R Z5814 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2575 113),Z6692,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3458⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5141 u42 42) u78 78) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6102,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u127 Z2837 127),Z7098,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3704⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z5531 u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2064 104),Z6270,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3061 127),Z7238,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4096 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4423,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 (R u6 Z1093 6) 22),(R (R Z5553 u90 90) u102 102),(R u22 (R u6 Z1093 6) 22),(R u22 (R u6 Z1093 6) 22)⟩,⟨(R Z2131 u106 106),Z6319,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3120 u108 108),Z7288,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u22 (R u6 Z250 6) 22),(R (R Z4883 u42 42) u106 106),(R u22 (R u6 Z250 6) 22),(R u22 (R u6 Z250 6) 22)⟩,⟨Z1381,Z5751,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6559,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z7674,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5025 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,(R (R Z5849 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u84 Z2683 84),Z6751,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3543⟩,⟨⟨(R u15 Z763 15),(R Z5170 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1850 104),Z6160,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u104 Z2897 104),Z7133,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4665 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5585 u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u44 Z2248 44),Z6414,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3177,Z7422,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),(R Z4952 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1410,(R Z5774 u36 36),Z1410,Z1410⟩,⟨(R u49 Z2524 49),Z6591,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),Z7711,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z613 u108 108),Z5049,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5966,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2732 113),Z6837,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5429 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1912,Z6199,Z1912,Z1912⟩,⟨(R u113 Z2953 113),Z7186,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4757 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1287,Z5648,Z1287,Z1287⟩,⟨Z2330,Z6480,Z2330,Z2330⟩,⟨Z3218,Z7459,Z3218,Z3218⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4972 u42 42) u90 90) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1469,(R (R (R Z5799 u42 42) u102 102) u106 106),Z1469,Z1469⟩,⟨(R u49 Z2546 49),Z6624,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7842,Z3357,Z3357⟩⟩,⟨⟨(R u6 Z686 6),(R (R Z5112 u78 78) u90 90),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6007,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2800 u102 102),Z7052,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3663⟩,⟨⟨(R u84 Z998 84),Z5495,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,Z6242,Z1977,Z1977⟩,⟨(R (R Z3014 u90 90) u106 106),Z7223,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3998⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4849 u36 36),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1304,(R Z5719 u102 102),Z1304,Z1304⟩,⟨Z2364,Z6522,Z2364,Z2364⟩,⟨(R u63 Z3247 63),Z7631,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z5005 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1499,(R (R Z5821 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z6700,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3467⟩,⟨⟨(R u79 Z743 79),(R Z5147 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6118,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2849 127),Z7107,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3729⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z5535 u42 42) u90 90) u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2075 104),Z6282,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3071,Z7245,Z3071,Z3071⟩,(R (R Z4134 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R (R Z5558 u90 90) u102 102),Z1129,Z1129⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,⟨Z3124,Z7292,Z3124,Z3124⟩⟩,⟨⟨(R u6 Z262 6),Z4892,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1390,(R (R Z5756 u36 36) u102 102),Z1390,Z1390⟩,⟨Z2454,Z6564,Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z7684,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5029 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1520 22),Z5854,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u84 Z2691 84),Z6761,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3574⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5175 u42 42) u78 78) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1863 104),Z6168,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7144,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4706,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,(R (R Z5601 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z6438,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z3199,Z7426,Z3199,Z3199⟩⟩,⟨⟨Z353,(R Z4956 u36 36),Z353,Z353⟩,⟨Z1427,(R Z5783 u36 36),Z1427,Z1427⟩,⟨(R u113 Z2529 113),Z6598,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z7731,Z3317,Z3317⟩⟩,⟨⟨(R Z617 u108 108),Z5054,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1628 u24 24),Z5983,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2743 113),Z6861,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3633⟩,⟨⟨Z864,Z5441,Z864,Z864⟩,⟨(R Z1922 u102 102),Z6210,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,Z7192,Z2965,Z2965⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4764 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1292,(R (R Z5656 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2343,Z6487,Z2343,Z2343⟩,⟨Z3222,Z7488,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z440 65),(R Z4977 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1479,(R Z5803 u102 102),Z1479,Z1479⟩,⟨(R u49 Z2550 49),Z6662,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3392⟩,⟨⟨Z694,(R Z5125 u78 78),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6018,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7069,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3682⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5511 u36 36) u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2006 104),Z6250,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3025 63),Z7227,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4022 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4856,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1308,(R Z5724 u102 102),Z1308,Z1308⟩,⟨(R Z2371 u42 42),Z6534,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3251 127),Z7639,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),Z5010,(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z1503,Z5825,Z1503,Z1503⟩,⟨(R u113 Z2622 113),Z6706,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3495⟩,⟨⟨(R u79 Z747 79),(R (R Z5151 u36 36) u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),Z6131,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2859,Z7115,Z2859,Z2859⟩,Z3746⟩,⟨⟨Z1064,(R Z5540 u90 90),Z1064,Z1064⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6290,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u44 Z3087 44),Z7253,(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R (R Z4150 u36 36) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4561 u36 36) u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1156 88),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2230,Z6344,Z2230,Z2230⟩,⟨(R u127 Z3152 127),Z7331,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4908 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1395,(R (R (R Z5761 u36 36) u42 42) u106 106),Z1395,Z1395⟩,⟨(R Z2503 u108 108),Z6570,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3274 63),Z7693,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5037 u42 42) u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5869,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2700,Z6782,Z2700,Z2700⟩,Z3591⟩,⟨⟨(R u79 Z791 79),(R Z5179 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1874,Z6175,Z1874,Z1874⟩,⟨(R u49 Z2920 49),Z7168,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4737 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R (R Z5608 u36 36) u102 102),Z1254,Z1254⟩,⟨Z2300,Z6446,Z2300,Z2300⟩,⟨Z3209,Z7432,Z3209,Z3209⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4962,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u84 Z1437 84),(R (R (R Z5789 u42 42) u102 102) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2536 113),Z6614,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,Z7747,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z656 79),(R Z5094 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1643 88),Z5991,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2753,Z7040,Z2753,Z2753⟩,Z3641⟩,⟨⟨Z917,Z5463,Z917,Z917⟩,⟨(R u6 Z1931 6),Z6220,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R Z2988 u42 42),Z7199,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4815 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1296,(R (R Z5708 u36 36) u102 102),Z1296,Z1296⟩,⟨Z2348,Z6494,Z2348,Z2348⟩,⟨Z3226,Z7577,Z3226,Z3226⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4984 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,(R Z5809 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2570 113),Z6668,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3417⟩,⟨⟨(R u15 Z730 15),(R Z5134 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1735 u36 36),Z6023,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2815 63),Z7081,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z5518 u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2029,Z6256,Z2029,Z2029⟩,⟨(R u127 Z3050 127),Z7234,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4066 u90 90)⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),(R Z4864 u36 36),(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨Z1343,(R (R Z5734 u42 42) u106 106),Z1343,Z1343⟩,⟨(R (R Z2397 u78 78) u106 106),Z6539,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3255 127),Z7644,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,(R (R (R Z5014 u36 36) u42 42) u106 106),Z512,Z512⟩,⟨Z1507,(R (R Z5839 u42 42) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2634 113),Z6711,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3503⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5158 u42 42) u78 78) u102 102) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,Z6140,Z1796,Z1796⟩,⟨(R (R Z2883 u24 24) u40 40),Z7119,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3762⟩,⟨⟨(R Z1074 u86 86),(R (R (R (R Z5544 u36 36) u42 42) u90 90) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2095,Z6302,Z2095,Z2095⟩,⟨Z3099,Z7262,Z3099,Z3099⟩,(R Z4178 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4402 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 (R u6 Z1084 6) 22),(R (R Z5549 u36 36) u90 90),(R u22 (R u6 Z1084 6) 22),(R u22 (R u6 Z1084 6) 22)⟩,⟨(R Z2108 u42 42),Z6314,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3115,Z7271,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z238 65),Z4877,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1371,Z5747,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6555,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z7658,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z5021 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1513,(R (R Z5846 u42 42) u106 106),Z1513,Z1513⟩,⟨(R (R Z2670 u20 20) u36 36),Z6746,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3539⟩,⟨⟨(R u15 Z759 15),(R Z5166 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,Z6156,Z1817,Z1817⟩,⟨(R u88 Z2889 88),Z7126,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3771⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4606 u102 102),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5581 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2238 u108 108),Z6406,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),Z7411,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4916 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1404,(R (R (R Z5771 u36 36) u42 42) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2516 49),Z6587,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3295 127),Z7703,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z602,Z5043,Z602,Z602⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5959,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z6825,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5421 u36 36) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,Z6194,Z1896,Z1896⟩,⟨(R u113 Z2946 113),Z7173,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3843⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4747,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1283 u90 90),(R Z5621 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2327,Z6460,Z2327,Z2327⟩,⟨Z3215,Z7442,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z411 1),(R Z4968 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,(R (R (R Z5796 u42 42) u102 102) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z6620,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7794,Z3351,Z3351⟩⟩,⟨⟨(R Z669 u78 78),(R (R (R Z5105 u36 36) u78 78) u90 90),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5998,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u22 Z2769 22),Z7045,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3649⟩,⟨⟨(R u84 Z952 84),(R (R Z5481 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u6 Z1942 6),Z6230,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z3002,Z7217,Z3002,Z3002⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4825 u90 90),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1301,(R Z5715 u36 36),Z1301,Z1301⟩,⟨Z2358,Z6503,Z2358,Z2358⟩,⟨(R u63 Z3238 63),Z7596,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z480,(R Z5002 u36 36),Z480,Z480⟩,⟨Z1495,(R (R Z5817 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u113 Z2576 113),Z6695,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3462⟩,⟨⟨(R u15 Z737 15),(R Z5144 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6106,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u127 Z2840 127),Z7104,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3706⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5532 u36 36) u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2065 104),Z6272,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3062 127),Z7239,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4466,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1094 22),(R (R Z5555 u90 90) u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2133 u106 106),Z6326,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3121 u108 108),Z7289,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u6 Z251 6),(R (R Z4886 u42 42) u106 106),(R u6 Z251 6),(R u6 Z251 6)⟩,⟨Z1382,(R (R Z5753 u36 36) u102 102),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6560,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z7676,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5026 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1517 22),(R (R Z5850 u42 42) u106 106),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u84 Z2688 84),Z6752,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3553⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5172 u42 42) u78 78) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1851 104),Z6163,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u88 Z2898 88),Z7135,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3794⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z4668 u42 42) u106 106),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5596,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u44 Z2249 44),Z6416,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3194,Z7423,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z341 79),Z4953,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,(R Z5775 u36 36),Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z6592,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z7727,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z614 u108 108),Z5051,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5968,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2733 113),Z6840,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5430 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),Z6200,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2955 113),Z7189,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4758 u36 36) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1289,Z5650,Z1289,Z1289⟩,⟨Z2338,Z6482,Z2338,Z2338⟩,⟨Z3219,Z7484,Z3219,Z3219⟩⟩,⟨⟨(R u1 Z426 1),(R Z4973 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,(R (R (R Z5800 u42 42) u102 102) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2547 49),Z6627,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,Z7852,Z3359,Z3359⟩⟩,⟨⟨(R u6 Z688 6),(R (R Z5113 u78 78) u90 90),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6008,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2801 u86 86),Z7056,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3665⟩,⟨⟨(R u84 Z999 84),Z5497,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2001 u40 40),Z6244,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7224,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4002⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4850 u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1305,(R Z5721 u102 102),Z1305,Z1305⟩,⟨Z2368,Z6524,Z2368,Z2368⟩,⟨(R u127 Z3248 127),Z7632,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z484 u42 42),Z5006,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1500,(R (R Z5822 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2598 49),Z6702,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3488⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5148 u36 36) u78 78) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z6121,Z1765,Z1765⟩,⟨(R u127 Z2850 127),Z7108,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3732⟩,⟨⟨Z1023,(R Z5537 u90 90),Z1023,Z1023⟩,⟨(R u104 Z2076 104),Z6284,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u44 Z3079 44),Z7246,(R u44 Z3079 44),(R u44 Z3079 44)⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R (R (R Z5559 u42 42) u90 90) u106 106),Z1141,Z1141⟩,⟨(R u44 Z2191 44),Z6339,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),Z7295,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u22 (R u6 Z263 6) 22),Z4894,(R u22 (R u6 Z263 6) 22),(R u22 (R u6 Z263 6) 22)⟩,⟨Z1392,(R (R Z5757 u36 36) u102 102),Z1392,Z1392⟩,⟨(R Z2478 u40 40),Z6566,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3271 63),Z7685,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z562,Z5030,Z562,Z562⟩,⟨Z1530,Z5855,Z1530,Z1530⟩,⟨(R u84 Z2692 84),Z6762,(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3575⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5176 u42 42) u78 78) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1868 u108 108),Z6170,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u88 Z2903 88),Z7148,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1236,Z5604,Z1236,Z1236⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),Z6440,(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨Z3200,Z7428,Z3200,Z3200⟩⟩,⟨⟨(R u6 Z354 6),(R Z4957 u102 102),(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u84 Z1428 84),(R Z5784 u36 36),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2530 113),Z6599,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7732,Z3318,Z3318⟩⟩,⟨⟨Z618,Z5055,Z618,Z618⟩,⟨Z1629,Z5986,Z1629,Z1629⟩,⟨(R u113 Z2744 113),Z6881,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩,⟨⟨(R u22 Z881 22),Z5443,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1923,Z6211,Z1923,Z1923⟩,⟨Z2978,Z7193,Z2978,Z2978⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4766 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1293,Z5659,Z1293,Z1293⟩,⟨Z2344,Z6490,Z2344,Z2344⟩,⟨Z3223,Z7567,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z441 65),Z4980,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1481,(R Z5804 u102 102),Z1481,Z1481⟩,⟨(R u49 Z2551 49),Z6663,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3399⟩,⟨⟨(R u15 Z726 15),(R Z5127 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z6019,Z1712,Z1712⟩,⟨(R (R Z2805 u86 86) u102 102),Z7070,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3684⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5512 u90 90) u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2007 104),Z6252,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3037 63),Z7228,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4024 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4857,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1310,Z5726,Z1310,Z1310⟩,⟨Z2377,Z6535,Z2377,Z2377⟩,⟨(R u127 Z3252 127),Z7640,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z5011,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1504,Z5828,Z1504,Z1504⟩,⟨(R u113 Z2623 113),Z6707,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3496⟩,⟨⟨(R u79 Z748 79),(R (R Z5152 u36 36) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),Z6134,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2860,Z7116,Z2860,Z2860⟩,Z3756⟩,⟨⟨(R Z1070 u86 86),(R Z5541 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6292,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u44 Z3088 44),Z7254,(R u44 Z3088 44),(R u44 Z3088 44)⟩,(R (R Z4154 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4562 u36 36) u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2231,Z6346,Z2231,Z2231⟩,⟨(R u127 Z3153 127),Z7332,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4910 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1397,(R Z5762 u36 36),Z1397,Z1397⟩,⟨(R u49 Z2509 49),Z6571,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z7694,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5038 u42 42) u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5870,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2706 49),Z6791,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3593⟩,⟨⟨(R u79 Z792 79),(R Z5183 u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,Z6176,Z1885,Z1885⟩,⟨(R u49 Z2921 49),Z7169,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1260,(R (R (R Z5610 u36 36) u42 42) u106 106),Z1260,Z1260⟩,⟨Z2303,Z6448,Z2303,Z2303⟩,⟨Z3210,Z7433,Z3210,Z3210⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4964,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u84 Z1438 84),(R Z5790 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2538 113),Z6615,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,Z7764,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5095 u42 42) u78 78) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1645,Z5992,Z1645,Z1645⟩,⟨Z2756,Z7041,Z2756,Z2756⟩,Z3642⟩,⟨⟨(R Z940 u20 20),(R (R Z5464 u36 36) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1932,Z6222,Z1932,Z1932⟩,⟨(R Z2989 u42 42),Z7200,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3880⟩⟩,⟨⟨⟨Z139,(R (R Z4816 u36 36) u90 90),Z139,Z139⟩,⟨Z1297,(R (R (R Z5710 u36 36) u42 42) u106 106),Z1297,Z1297⟩,⟨Z2350,Z6495,Z2350,Z2350⟩,⟨Z3227,Z7578,Z3227,Z3227⟩⟩,⟨⟨(R u65 Z450 65),Z4987,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,(R Z5811 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2572 113),Z6670,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3418⟩,⟨⟨(R u15 Z731 15),(R Z5137 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6026,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2820 63),Z7095,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3699⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R Z5519 u90 90),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2061 104),Z6258,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3051 127),Z7235,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4869 u42 42) u102 102) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1363,(R (R Z5735 u42 42) u106 106),Z1363,Z1363⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6540,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3256 127),Z7648,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5015 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1508 22),(R (R Z5840 u42 42) u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2635 113),Z6731,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3505⟩,⟨⟨(R u79 Z752 79),(R (R Z5159 u78 78) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1812,Z6146,Z1812,Z1812⟩,⟨(R (R Z2884 u24 24) u40 40),Z7120,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3763⟩,⟨⟨Z1075,(R (R Z5545 u36 36) u90 90),Z1075,Z1075⟩,⟨Z2096,Z6306,Z2096,Z2096⟩,⟨Z3101,Z7263,Z3101,Z3101⟩,(R Z4182 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4410 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1085 22),(R (R Z5550 u36 36) u90 90),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2109,Z6315,Z2109,Z2109⟩,⟨(R Z3118 u108 108),Z7281,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z4878,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1376,Z5748,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6556,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z7663,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5022 u42 42) u102 102) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1514 22),(R (R Z5847 u42 42) u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6747,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3540⟩,⟨⟨(R u15 Z761 15),(R Z5167 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1845 104),Z6158,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u88 Z2892 88),Z7127,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4652 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5582 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2240 u108 108),Z6410,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),Z7412,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4917 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1406,(R (R (R Z5772 u36 36) u42 42) u106 106),Z1406,Z1406⟩,⟨(R u49 Z2517 49),Z6588,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3296 127),Z7708,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z605,Z5044,Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5962,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z6827,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5424 u42 42) u90 90) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z6195,Z1897,Z1897⟩,⟨(R u113 Z2947 113),Z7176,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩⟩,⟨⟨⟨Z88,Z4749,Z88,Z88⟩,⟨(R Z1285 u90 90),(R Z5623 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2328,Z6463,Z2328,Z2328⟩,⟨Z3216,Z7443,Z3216,Z3216⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4969 u36 36) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R (R (R Z5797 u42 42) u102 102) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2544 49),Z6622,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z7813,Z3352,Z3352⟩⟩,⟨⟨(R u6 Z676 6),(R (R (R (R Z5108 u42 42) u78 78) u90 90) u106 106),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6000,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u22 Z2773 22),Z7050,(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3651⟩,⟨⟨Z969,Z5484,Z969,Z969⟩,⟨(R u6 Z1943 6),Z6231,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R Z3012 u106 106),Z7218,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4827,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1302,(R Z5716 u36 36),Z1302,Z1302⟩,⟨Z2362,Z6512,Z2362,Z2362⟩,⟨(R u63 Z3239 63),Z7604,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z5003 u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1496,(R (R Z5819 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2577 113),Z6696,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3463⟩,⟨⟨(R u15 Z741 15),(R Z5145 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),Z6110,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2846 127),Z7105,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3725⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5533 u90 90) u102 102),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2073 104),Z6278,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3063 127),Z7240,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u6 Z1095 6) 22),(R (R Z5556 u90 90) u102 102),(R u22 (R u6 Z1095 6) 22),(R u22 (R u6 Z1095 6) 22)⟩,⟨(R Z2134 u106 106),Z6328,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3122 u108 108),Z7290,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u22 (R u6 Z255 6) 22),Z4889,(R u22 (R u6 Z255 6) 22),(R u22 (R u6 Z255 6) 22)⟩,⟨Z1388,(R (R (R (R Z5754 u36 36) u42 42) u102 102) u106 106),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6562,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z7682,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5027 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1518 22),(R (R Z5851 u42 42) u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u84 Z2689 84),Z6753,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3563⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5173 u42 42) u78 78) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1856 104),Z6164,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u104 Z2899 104),Z7136,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3797⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4693,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5598 u36 36),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 Z2252 44),Z6426,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3195,Z7424,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z343 79),Z4954,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u84 Z1425 84),(R Z5777 u36 36),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2526 113),Z6594,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),Z7729,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z615 u108 108),Z5052,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5970,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z6846,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5431,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),Z6202,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2956 113),Z7190,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4760 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1290,(R Z5653 u36 36),Z1290,Z1290⟩,⟨Z2339,Z6484,Z2339,Z2339⟩,⟨Z3220,Z7485,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z434 65),(R Z4975 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R (R (R Z5801 u42 42) u102 102) u106 106),Z1471,Z1471⟩,⟨(R u49 Z2548 49),Z6628,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3375⟩,⟨⟨(R u6 Z689 6),(R (R Z5114 u78 78) u90 90),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6015,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7057,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3666⟩,⟨⟨(R u84 Z1000 84),Z5504,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2002 u40 40),Z6246,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7225,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4006⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4852 u42 42) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1306,(R Z5722 u102 102),Z1306,Z1306⟩,⟨(R Z2369 u42 42),Z6526,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3249 127),Z7633,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z485 u42 42),Z5008,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1501,Z5823,Z1501,Z1501⟩,⟨(R u49 Z2610 49),Z6703,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3489⟩,⟨⟨(R u79 Z745 79),(R (R Z5149 u36 36) u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,Z6122,Z1783,Z1783⟩,⟨(R u127 Z2852 127),Z7110,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3735⟩,⟨⟨(R u22 Z1025 22),(R Z5538 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6286,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u44 Z3085 44),Z7247,(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4553 u36 36) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R Z5562 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2193 44),Z6340,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3140 63),Z7296,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u22 (R u6 Z267 6) 22),Z4899,(R u22 (R u6 Z267 6) 22),(R u22 (R u6 Z267 6) 22)⟩,⟨Z1393,(R (R Z5758 u36 36) u102 102),Z1393,Z1393⟩,⟨(R u104 Z2494 104),Z6567,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3272 63),Z7687,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z565,Z5032,Z565,Z565⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),Z5857,(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u84 Z2693 84),Z6763,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3579⟩,⟨⟨(R u79 Z789 79),(R (R (R Z5177 u42 42) u78 78) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,Z6172,Z1871,Z1871⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7150,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4726,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1239,Z5605,Z1239,Z1239⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6442,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨Z3201,Z7430,Z3201,Z3201⟩⟩,⟨⟨(R u6 Z364 6),(R (R Z4959 u42 42) u106 106),(R u6 Z364 6),(R u6 Z364 6)⟩,⟨(R u84 Z1429 84),(R Z5785 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2531 113),Z6600,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z7744,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5088 u78 78) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),Z5987,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2745 113),Z6883,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩,⟨⟨(R Z888 u20 20),(R (R Z5457 u42 42) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1929,Z6212,Z1929,Z1929⟩,⟨(R Z2986 u42 42),Z7196,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4767 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1294,Z5662,Z1294,Z1294⟩,⟨Z2345,Z6491,Z2345,Z2345⟩,⟨Z3224,Z7574,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z446 65),(R Z4981 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1482,(R Z5805 u102 102),Z1482,Z1482⟩,⟨(R u113 Z2568 113),Z6664,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3412⟩,⟨⟨(R u15 Z727 15),(R (R Z5128 u36 36) u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1733 u36 36) u42 42),Z6020,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2806,Z7071,Z2806,Z2806⟩,Z3686⟩,⟨⟨(R u84 Z1004 84),(R (R (R Z5514 u42 42) u90 90) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2009 104),Z6254,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3045 127),Z7229,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4038⟩⟩,⟨⟨⟨Z194,Z4858,Z194,Z194⟩,⟨Z1311,Z5731,Z1311,Z1311⟩,⟨(R (R Z2395 u102 102) u106 106),Z6536,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),Z7641,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R Z5012 u36 36) u102 102),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u22 Z1505 22),Z5833,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2632 113),Z6708,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3498⟩,⟨⟨(R u79 Z749 79),(R (R Z5153 u36 36) u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),Z6135,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2881 u24 24),Z7117,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3759⟩,⟨⟨(R Z1071 u86 86),(R (R (R Z5542 u36 36) u90 90) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6298,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u44 Z3091 44),Z7255,(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R (R (R Z4164 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4564 u36 36) u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5569 u42 42) u90 90) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2235,Z6347,Z2235,Z2235⟩,⟨(R u127 Z3154 127),Z7339,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4913 u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1398,(R (R (R Z5768 u36 36) u42 42) u106 106),Z1398,Z1398⟩,⟨(R u49 Z2511 49),Z6572,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),Z7695,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5039 u42 42) u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u90 90),Z5890,(R (R (R Z1552 u78 78) u86 86) u90 90),(R (R (R Z1552 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2707 49),Z6817,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3596⟩,⟨⟨(R u79 Z793 79),(R Z5185 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1892,Z6182,Z1892,Z1892⟩,⟨(R u49 Z2932 49),Z7170,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4740,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1273,(R Z5615 u36 36),Z1273,Z1273⟩,⟨Z2304,Z6450,Z2304,Z2304⟩,⟨Z3211,Z7434,Z3211,Z3211⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4965,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1439,(R Z5791 u102 102),Z1439,Z1439⟩,⟨(R u113 Z2540 113),Z6616,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,Z7766,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5102 u78 78) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1646 88),Z5994,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u22 Z2757 22),Z7042,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3644⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5466 u36 36) u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u6 Z1933 6),Z6224,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R Z2990 u42 42),Z7201,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R (R (R Z4819 u42 42) u90 90) u106 106),Z141,Z141⟩,⟨Z1298,(R Z5711 u36 36),Z1298,Z1298⟩,⟨Z2351,Z6498,Z2351,Z2351⟩,⟨Z3228,Z7580,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z452 65),Z4988,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,(R Z5812 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2573 113),Z6672,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3420⟩,⟨⟨(R u15 Z732 15),(R (R Z5138 u36 36) u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u42 42),Z6027,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2826 63),Z7096,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3701⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R Z5521 u90 90),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2062 104),Z6260,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3056 127),Z7236,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4085 u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4872 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,(R (R Z5736 u42 42) u106 106),Z1364,Z1364⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6546,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3257 127),Z7649,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z5017 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u22 Z1509 22),(R (R Z5841 u42 42) u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2636 113),Z6735,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3506⟩,⟨⟨(R u79 Z753 79),(R (R Z5161 u78 78) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1813,Z6147,Z1813,Z1813⟩,⟨(R (R Z2885 u24 24) u40 40),Z7122,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3764⟩,⟨⟨(R u22 Z1081 22),(R (R Z5546 u36 36) u90 90),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2104 u42 42),Z6310,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3106,Z7264,Z3106,Z3106⟩,(R Z4186 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4418 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u6 Z1086 6) 22),(R (R (R (R Z5552 u42 42) u90 90) u102 102) u106 106),(R u22 (R u6 Z1086 6) 22),(R u22 (R u6 Z1086 6) 22)⟩,⟨(R Z2130 u106 106),Z6318,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3119,Z7282,Z3119,Z3119⟩⟩,⟨⟨(R Z244 u70 70),Z4879,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1377,Z5750,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6558,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z7665,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z5023 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1515 22),(R (R Z5848 u42 42) u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u84 Z2682 84),Z6749,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3542⟩,⟨⟨(R u15 Z762 15),(R Z5168 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1848,Z6159,Z1848,Z1848⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7129,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4660 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1216 88),(R Z5584 u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2241,Z6411,Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7419,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4919 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1407,(R (R (R Z5773 u36 36) u42 42) u106 106),Z1407,Z1407⟩,⟨(R u49 Z2518 49),Z6590,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),Z7709,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z612,Z5047,Z612,Z612⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5963,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2731 113),Z6835,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5427 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z6198,Z1911,Z1911⟩,⟨(R u113 Z2952 113),Z7177,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4754 u78 78) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1286 u90 90),(R (R Z5636 u42 42) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2329,Z6472,Z2329,Z2329⟩,⟨Z3217,Z7451,Z3217,Z3217⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4970 u90 90) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R (R (R Z5798 u42 42) u102 102) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2545 49),Z6623,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,Z7817,Z3353,Z3353⟩⟩,⟨⟨(R u6 Z682 6),(R (R Z5111 u78 78) u90 90),(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2781,Z7051,Z2781,Z2781⟩,Z3661⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R Z5491 u42 42) u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u6 Z1944 6),Z6236,(R u6 Z1944 6),(R u6 Z1944 6)⟩,⟨(R Z3013 u90 90),Z7219,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4836,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1303,(R (R (R Z5718 u42 42) u102 102) u106 106),Z1303,Z1303⟩,⟨Z2363,Z6520,Z2363,Z2363⟩,⟨(R u63 Z3244 63),Z7629,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z482 u42 42),Z5004,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1497,(R (R Z5820 u42 42) u106 106),Z1497,Z1497⟩,⟨Z2594,Z6699,Z2594,Z2594⟩,Z3465⟩,⟨⟨(R u79 Z742 79),(R Z5146 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u106 106),Z6112,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2847 127),Z7106,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3726⟩,⟨⟨(R u84 Z1016 84),(R Z5534 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z2074 104),Z6280,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3068,Z7244,Z3068,Z3068⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4502,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 (R u6 Z1096 6) 22),(R (R Z5557 u90 90) u102 102),(R u22 (R u6 Z1096 6) 22),(R u22 (R u6 Z1096 6) 22)⟩,⟨Z2135,Z6336,Z2135,Z2135⟩,⟨(R Z3123 u108 108),Z7291,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u22 (R u6 Z261 6) 22),Z4890,(R u22 (R u6 Z261 6) 22),(R u22 (R u6 Z261 6) 22)⟩,⟨Z1389,(R (R Z5755 u36 36) u102 102),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6563,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z7683,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5028 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,Z5853,Z1519,Z1519⟩,⟨Z2690,Z6756,Z2690,Z2690⟩,Z3572⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5174 u42 42) u78 78) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1857 104),Z6166,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u88 Z2900 88),Z7143,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3799⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4698,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5599 u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 Z2261 44),Z6436,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3198,Z7425,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z346 79),Z4955,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1426,(R Z5779 u36 36),Z1426,Z1426⟩,⟨(R u113 Z2527 113),Z6595,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3316,Z7730,Z3316,Z3316⟩⟩,⟨⟨(R Z616 u108 108),Z5053,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1606,Z5982,Z1606,Z1606⟩,⟨(R u113 Z2739 113),Z6854,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5432,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),Z6203,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2958 113),Z7191,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4761 u42 42) u78 78) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1291,(R Z5654 u102 102),Z1291,Z1291⟩,⟨Z2342,Z6486,Z2342,Z2342⟩,⟨Z3221,Z7486,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z437 65),(R Z4976 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,(R Z5802 u102 102),Z1478,Z1478⟩,⟨(R u49 Z2549 49),Z6660,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3380⟩,⟨⟨(R u6 Z691 6),(R Z5116 u78 78),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6016,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7067,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3680⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5510 u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2004 104),Z6248,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7226,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4014 u102 102)⟩⟩,⟨⟨⟨Z185,Z4855,Z185,Z185⟩,⟨Z1307,(R Z5723 u102 102),Z1307,Z1307⟩,⟨(R Z2370 u42 42),Z6530,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3250 127),Z7637,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5009,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u22 Z1502 22),Z5824,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2621 113),Z6704,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3493⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5150 u36 36) u42 42) u78 78) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),Z6130,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2855,Z7114,Z2855,Z2855⟩,Z3745⟩,⟨⟨(R u22 Z1027 22),(R Z5539 u90 90),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6288,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3086,Z7249,Z3086,Z3086⟩,(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4555 u36 36) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5566 u42 42) u90 90) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,Z6342,Z2229,Z2229⟩,⟨(R u127 Z3151 127),Z7305,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u6 Z269 6),(R (R Z4907 u78 78) u90 90),(R u6 Z269 6),(R u6 Z269 6)⟩,⟨Z1394,(R (R Z5759 u36 36) u102 102),Z1394,Z1394⟩,⟨(R u104 Z2495 104),Z6568,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3273 63),Z7689,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,(R (R Z5036 u42 42) u106 106),Z579,Z579⟩,⟨(R (R Z1548 u86 86) u90 90),Z5860,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2694,Z6781,Z2694,Z2694⟩,Z3589⟩,⟨⟨(R u79 Z790 79),(R Z5178 u78 78),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1873,Z6174,Z1873,Z1873⟩,⟨Z2912,Z7151,Z2912,Z2912⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4730,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1241,Z5606,Z1241,Z1241⟩,⟨Z2295,Z6443,Z2295,Z2295⟩,⟨Z3208,Z7431,Z3208,Z3208⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4960,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1430,(R Z5786 u36 36),Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z6608,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7746,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z634 15),(R Z5091 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),Z5990,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2750,Z7038,Z2750,Z2750⟩,Z3639⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5462,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1930,Z6219,Z1930,Z1930⟩,⟨Z2987,Z7198,Z2987,Z2987⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4813 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1295,(R Z5674 u102 102),Z1295,Z1295⟩,⟨Z2347,Z6492,Z2347,Z2347⟩,⟨Z3225,Z7576,Z3225,Z3225⟩⟩,⟨⟨(R u65 Z447 65),(R Z4982 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1483,(R Z5807 u102 102),Z1483,Z1483⟩,⟨(R u113 Z2569 113),Z6667,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3413⟩,⟨⟨(R u15 Z728 15),(R (R Z5129 u78 78) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6022,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u63 Z2814 63),Z7080,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3688⟩,⟨⟨(R u84 Z1006 84),(R Z5517 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2015,Z6255,Z2015,Z2015⟩,⟨(R u127 Z3049 127),Z7230,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4046⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),(R (R Z4859 u36 36) u102 102),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1341,(R (R Z5732 u42 42) u106 106),Z1341,Z1341⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6538,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3254 127),Z7642,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R Z5013 u36 36),(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1506,(R (R Z5838 u42 42) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2633 113),Z6710,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3500⟩,⟨⟨(R u79 Z750 79),(R (R Z5156 u36 36) u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,Z6139,Z1791,Z1791⟩,⟨(R (R Z2882 u24 24) u40 40),Z7118,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3761⟩,⟨⟨(R Z1072 u86 86),(R (R Z5543 u36 36) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6301,Z2083,Z2083⟩,⟨Z3093,Z7256,Z3093,Z3093⟩,(R Z4173 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4594 u42 42) u102 102) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,(R (R (R Z5571 u42 42) u90 90) u106 106),Z1181,Z1181⟩,⟨(R Z2236 u108 108),Z6348,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),Z7341,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4914 u42 42) u78 78) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1400,(R (R (R Z5769 u36 36) u42 42) u106 106),Z1400,Z1400⟩,⟨(R u49 Z2514 49),Z6579,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),Z7696,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z593,(R (R Z5040 u42 42) u106 106),Z593,Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5918,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2712 49),Z6818,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3613⟩,⟨⟨(R u79 Z794 79),(R Z5418 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1893,Z6186,Z1893,Z1893⟩,⟨(R u113 Z2940 113),Z7171,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4744 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1274,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1274,Z1274⟩,⟨Z2319,Z6454,Z2319,Z2319⟩,⟨Z3212,Z7440,Z3212,Z3212⟩⟩,⟨⟨Z406,(R Z4966 u90 90),Z406,Z406⟩,⟨(R u84 Z1440 84),(R Z5792 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2541,Z6618,Z2541,Z2541⟩,⟨Z3326,Z7767,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5103 u78 78) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1647 88),Z5995,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2767,Z7043,Z2767,Z2767⟩,Z3645⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5474 u42 42) u102 102) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u6 Z1934 6),Z6226,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R Z2991 u42 42),Z7215,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3884⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4822 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1299,(R Z5713 u36 36),Z1299,Z1299⟩,⟨Z2352,Z6499,Z2352,Z2352⟩,⟨Z3229,Z7584,Z3229,Z3229⟩⟩,⟨⟨Z459,Z4989,Z459,Z459⟩,⟨Z1493,(R Z5813 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2574 113),Z6691,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3452⟩,⟨⟨(R u15 Z734 15),(R (R Z5139 u78 78) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1754,Z6028,Z1754,Z1754⟩,⟨(R u127 Z2834 127),Z7097,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3703⟩,⟨⟨(R u84 Z1011 84),(R (R Z5522 u36 36) u90 90),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u104 Z2063 104),Z6264,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3057 127),Z7237,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4093 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4874 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,(R (R Z5737 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2401,Z6547,Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z7650,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5018 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1511 22),(R (R Z5843 u42 42) u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2647,Z6736,Z2647,Z2647⟩,Z3536⟩,⟨⟨(R u79 Z754 79),(R (R Z5163 u78 78) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1814,Z6148,Z1814,Z1814⟩,⟨Z2886,Z7124,Z2886,Z2886⟩,Z3765⟩,⟨⟨(R u22 (R u6 Z1082 6) 22),(R (R Z5547 u36 36) u90 90),(R u22 (R u6 Z1082 6) 22),(R u22 (R u6 Z1082 6) 22)⟩,⟨(R Z2105 u42 42),Z6311,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3108,Z7268,Z3108,Z3108⟩,(R (R Z4342 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22799 ok22799)
