import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s34300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 990885382684278826) (lf 57349)) (node (lf 2214830105) (lf 1135012667535654936) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768011) (lf 1004413776973873164) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194319) (lf 127556167499880) (lf 16175194319) (lf 16175194319))) (node (node (lf 1006739467) (lf 3383707) (lf 120952453627952) (lf 1006739467)) (node (lf 15772115115) (lf 131953073651758) (lf 15772115115) (lf 15772115115)) (node (lf 133605092909203) (lf 105014501081126) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955257345633878072) (lf 8560136001704948105224) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82209907356971112272592904) (lf 1008913531397734458) (lf 945857082321043512) (lf 82209907356971112272592904)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 860288695843356722) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 990868890010189836) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 9297942718657935556624) (lf 115455969345604) (lf 6107144219)) (node (lf 1564859) (lf 630578720997998600) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 115461539381316) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 936830093601931284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3359067) (lf 9002839863767970807850) (lf 1204363)) (node (lf 1008911880453062800) (lf 1135043453861691416) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100949364644900102929465358) (lf 1098955282677751820) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 8117197971152999383048) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 107212852920344) (lf 134148203937840) (lf 1155085)) (node (lf 855780147877691534) (lf 131954281611328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 1099000915765919782) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 6789068428839538032652) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 981902379597906006) (lf 1044936275599753272) (lf 5570207763)) (node (lf 136902151184567) (lf 1080987068354265146) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843423) (lf 105015306715186) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 6789167512429386874900) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 1080981567977472016) (lf 1099005860212703320) (lf 33537050976269)) (node (lf 581699) (lf 1004403881100640264) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 108858027212870) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 765703203366191142) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3195235) (lf 936846584397054000) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1080963976596471836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 184723389923344) (lf 860290892853379092) (lf 184723389923344) (lf 184723389923344)) (node (lf 68727597867123) (lf 6936741458422261956616) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537279629) (lf 878301993364799516) (lf 846774593728774194) (lf 10537279629)) (node (lf 133603213598867) (lf 1135030262674980960) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248956297302) (lf 122606955724842) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727329366077) (lf 76970377740300) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182728842672787832836) (lf 702640708586242064) (lf 7453376421863937851452) (lf 10182728842672787832836)) (node (lf 7010609527555859234970) (lf 1135039060378615872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564843680) (lf 1004423675531460664) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260675) (lf 6789203541226405904404) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 131951864545304) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 1004423672310235144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 1044957722653294666) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359035) (lf 6936804525309719674918) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1098979471933243440) (lf 1122313)) (node (lf 15637749927) (lf 8043744272225569259548) (lf 15637749927) (lf 15637749927)) (node (lf 15101206673) (lf 1044957719029415956) (lf 15101206673) (lf 15101206673)) (node (lf 16712130743) (lf 9002812823478508863496) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 131953072652323) (lf 1044932977333436466) (lf 11745222795)) (node (lf 1387172460931514418) (lf 9298023799943902789678) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1810525) (lf 12818350128) (lf 1810525) (lf 1810525)) (node (lf 1153060609204125884) (lf 8560117989505461846028) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 48929945346057) (lf 8043483056850111528976) (lf 1098981670956761148) (lf 48929945346057)) (node (lf 12953559227) (lf 1080987070233313366) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 122608163684412) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 9002839851673342902292) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 1008901980485435416) (lf 1319067) (lf 1319067)) (node (lf 15570960520) (lf 1004396184787566604) (lf 15570960520) (lf 15570960520)) (node (lf 16040943787) (lf 1099000918718709842) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 91265371242534) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548869) (lf 3162451) (lf 6789203553321033809962) (lf 548869)) (node (lf 2214797329) (lf 1135020364117164056) (lf 2214797329) (lf 2214797329)) (node (lf 14832722061) (lf 105012756414476) (lf 14832722061) (lf 14832722061)) (node (lf 16040911055) (lf 1099005860212703327) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885902347) (lf 3506559) (lf 990900775847247920) (lf 2885902347)) (node (lf 1053944579064422538) (lf 1008906383364194358) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16443400341) (lf 936839988334166054) (lf 16443400341) (lf 16443400341)) (node (lf 141303956283625) (lf 74772696825864) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 114908697059469) (lf 927848738507571264) (lf 1098979471933341752) (lf 114908697059469)) (node (lf 1515577) (lf 1080983769550897206) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 105015306387506) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 8560280119092047478796) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 9150404794865009737744) (lf 134148203937860) (lf 12550643867)) (node (lf 35738222010417) (lf 860278797419986952) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274567) (lf 120952655151172) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 990873288056700948) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3178845) (lf 936842186350690346) (lf 872488965)) (node (lf 1384581) (lf 864783497901375516) (lf 1384581) (lf 1384581)) (node (lf 131405666967751) (lf 1004393986301149204) (lf 131405666967751) (lf 131405666967751)) (node (lf 7718199347) (lf 6936642379230459625480) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 107214866432024) (lf 134148204101680) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 131955221135438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 1004400584847409194) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 666609717912698892) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 1117010368419266646) (lf 9003002001051137835064) (lf 10403094675)) (node (lf 1116998273120780456) (lf 9298276008120105762874) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843297) (lf 1004406083345154104) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 765693307761541140) (lf 17249018097) (lf 17249018097))) (node (node (lf 85835946946058649289785356) (lf 1080987065535692816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 1004406080123928584) (lf 1663171) (lf 1663171)) (node (lf 197919140266084) (lf 108858899685446) (lf 197919140266084) (lf 197919140266084)) (node (lf 3211569) (lf 91264028901414) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 97863783039024) (lf 4764917767)) (node (lf 100616656707719) (lf 8264979100320919928860) (lf 100616656707719) (lf 100616656707719)) (node (lf 16174948559) (lf 122605479165972) (lf 16174948559) (lf 16174948559)) (node (lf 16980549875) (lf 828737101985349640) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155205) (lf 1008913529384468508) (lf 1044932977064706098) (lf 1155205)) (node (lf 133053390676114) (lf 6863008546213539004462) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133398278219) (lf 105014769844266) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 1044912086343614476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237015) (lf 864770297587499024) (lf 9002902924058358759484) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1080981572138221646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 101162318291000) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 801722104780570644) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 100066832859160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503909063) (lf 74774039224328) (lf 15503909063) (lf 15503909063)) (node (lf 16175145129) (lf 114355585351760) (lf 16175145129) (lf 16175145129)) (node (lf 3522875) (lf 828753596807315494) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188963496369373188) (lf 3449251) (lf 936852081955274800) (lf 1188963496369373188)) (node (lf 12416524425) (lf 8265123215508996046876) (lf 12416524425) (lf 12416524425)) (node (lf 12470512453668972421186) (lf 1098983322371915796) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781943) (lf 7674674271766769500168) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 878304194132918326) (lf 7305757431078695960632) (lf 13892968591)) (node (lf 31339772796967) (lf 1080981569990737966) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 122609103093808) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 7674692288364302270476) (lf 1056863) (lf 1056863))) (node (node (lf 48929945329673) (lf 9297861653864642740240) (lf 9003056046445689634876) (lf 48929945329673)) (node (lf 16980091067) (lf 1080987070501748826) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 1044957721713770556) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 846758099712180244) (lf 3178773) (lf 3178773))) (node (node (lf 1826977) (lf 131953609588760) (lf 1826977) (lf 1826977)) (node (lf 12175256455500754599946) (lf 801717705861644300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1126030764498567338) (lf 127550328922200) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3227975) (lf 91266713583654) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342675) (lf 801734199408476202) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 131956025802776) (lf 6509830161) (lf 6509830161)) (node (lf 13960298636) (lf 1004423672578670604) (lf 13960298636) (lf 13960298636)) (node (lf 132507192074449) (lf 134155384815724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476770955) (lf 878301992559493136) (lf 114355115524144) (lf 11476770955)) (node (lf 1548429) (lf 864793394311331898) (lf 1548429) (lf 1548429)) (node (lf 16376283284) (lf 990896932522786854) (lf 16376283284) (lf 16376283284)) (node (lf 1153058410315284712) (lf 936823495189987336) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 114909770817677) (lf 131954483134528) (lf 909828285704781880) (lf 114909770817677)) (node (lf 35737953558553) (lf 1080969476167958586) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810589) (lf 1004413779524010034) (lf 1810589) (lf 1810589)) (node (lf 9445859000902036996286) (lf 1098955282677858316) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627467) (lf 9150422809263519252496) (lf 1098987168515063878) (lf 12550627467)) (node (lf 106115557171361) (lf 765686709819359240) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577798375) (lf 127558314950724) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 9003001981259928535060) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 9002947950159027896362) (lf 4630618117)) (node (lf 30239724199943) (lf 1008898685977493532) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092566125297862) (lf 122605479002132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 9002677715489687502856) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094371930116) (lf 119859854393368) (lf 8560118010396182773810) (lf 1206980094371930116)) (node (lf 167130062790672) (lf 1117010366607327318) (lf 167130062790672) (lf 167130062790672)) (node (lf 999917328870719638) (lf 1004406082405629994) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 7674593209172499939340) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 131956429316192) (lf 891816085010546748) (lf 14161207443)) (node (lf 1531963) (lf 9150512907644345892928) (lf 1531963) (lf 1531963)) (node (lf 106389051217826615441096736) (lf 891813887665029176) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17248952513) (lf 846758097833033748) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736230924) (lf 1135039057157390352) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221259480481796) (lf 891787499385962504) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803303) (lf 936859779543466058) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375413) (lf 1044926379994775590) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 891813885987192880) (lf 11208302727)) (node (lf 127005875298439) (lf 7600923335263932383260) (lf 127005875298439) (lf 127005875298439)) (node (lf 123709085573265) (lf 936830092729516052) (lf 123709085573265) (lf 123709085573265)) (node (lf 1135043461982863588) (lf 74772696662024) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 107214867333178) (lf 9002902918560800620594) (lf 5301739535)) (node (lf 7852204083) (lf 1080963977804431406) (lf 7852204083) (lf 7852204083)) (node (lf 121510733439179) (lf 105015306240048) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 7674647252368028483596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838921751) (lf 131951059206160) (lf 8560226102284798001212) (lf 5838921751)) (node (lf 68723839311931) (lf 9150593980134220103758) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 105015977476156) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 7305739396888977145876) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615890572) (lf 117659019165720) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 1099000913752653832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1044957723055947856) (lf 7449976939) (lf 7449976939)) (node (lf 3440961) (lf 846767993974652966) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907719) (lf 3219847) (lf 1044938474622779440) (lf 9731907719)) (node (lf 1400875) (lf 9150593952646429409308) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 105014500917286) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077785) (lf 9002839845076273135624) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 44531361898509) (lf 1008913531129298998) (lf 846777890921480248) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 1080987067548958766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846489067548) (lf 6376063024) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 115457138689183988937637950) (lf 936825693676273676) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054144109948558278664) (lf 131952670801936) (lf 111056580591684) (lf 84628054144109948558278664)) (node (lf 139101174472861) (lf 9298276025712291807322) (lf 139101174472861) (lf 139101174472861)) (node (lf 1089999768121016514) (lf 1099000917242314812) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3375385) (lf 9002857866071852417044) (lf 3375385) (lf 3375385))) (node (node (lf 1826971) (lf 131953878056984) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 1004403881369075724) (lf 15772278987) (lf 15772278987)) (node (lf 200119438647402) (lf 14966161496) (lf 200119438647402) (lf 200119438647402)) (node (lf 3195211) (lf 801734195516145706) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 7674674290458467172394) (lf 1597573)) (node (lf 15100813469) (lf 1117015860944044056) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 105012756578316) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124957392) (lf 6789032397843495747592) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11476885643) (lf 1008913528579162128) (lf 1098992666072973360) (lf 11476885643)) (node (lf 61026184060971) (lf 131953878958138) (lf 61026184060971) (lf 61026184060971)) (node (lf 48934106587207) (lf 1044957720237375526) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315186360) (lf 74774039166984) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 936836693155233932) (lf 1008919579315667022) (lf 936849884811231288) (lf 936836693155233932)) (node (lf 8120705081) (lf 1080981570796044346) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 990896933328093234) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 747678907909849108) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 1080969473349386256) (lf 1098992666073202768) (lf 1286173)) (node (lf 9445602264933595545760) (lf 860285394489851912) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 134153237332036) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 765703199339659302) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122437) (lf 3490145) (lf 1098971775352274986) (lf 1122437)) (node (lf 10846928735012479320070) (lf 8264925057125391384604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8781650092016033906830) (lf 828743699524943892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 6936723444023752441864) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 138546786885656) (lf 7748479285549995622450) (lf 10537246859)) (node (lf 92487031319406406267060242) (lf 1117012565630582874) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 66526963769431) (lf 122606955561002) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 7674611223571009454092) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 136355548954691) (lf 103359999148092) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1080987068756918336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564942032) (lf 1004417078461595704) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3187075) (lf 990873288056373268) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 864776894657298456) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504854511682) (lf 936823495659749384) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257833) (lf 122609103208522) (lf 15638257833) (lf 15638257833)) (node (lf 3359031) (lf 801731997700866086) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 101160975794224) (lf 11208417415)) (node (lf 1035927981128999046) (lf 9298023790048298139676) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16175079633) (lf 990873288258060308) (lf 16175079633) (lf 16175079633)) (node (lf 7986667575) (lf 1098953083654111240) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 136352529449080) (lf 97863783350322) (lf 9731956875)) (node (lf 4094107669) (lf 8264979110216524578862) (lf 4094107669) (lf 4094107669)) (node (lf 8191345281055680184474) (lf 101161445556272) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975676) (lf 828739301813977100) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642887) (lf 6420169578360718196752) (lf 945859283089244220) (lf 14429642887)) (node (lf 4362575901) (lf 8265123247394833252438) (lf 4362575901) (lf 4362575901)) (node (lf 942115) (lf 1004411581171810364) (lf 942115) (lf 942115)) (node (lf 3178765) (lf 828743701202665492) (lf 3178765) (lf 3178765))) (node (node (lf 221199) (lf 136350717116440) (lf 221199) (lf 221199)) (node (lf 15638077577) (lf 860278797688422412) (lf 15638077577) (lf 15638077577)) (node (lf 7449960523) (lf 122609640079442) (lf 7449960523) (lf 7449960523)) (node (lf 3178821) (lf 8560136018197622521894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342520453) (lf 3441021) (lf 111055641018416) (lf 11342520453)) (node (lf 12550791339) (lf 9298275991627431346204) (lf 12550791339) (lf 12550791339)) (node (lf 16309248211) (lf 860288695038050342) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950943288) (lf 7674692286165279014920) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 26939175837705) (lf 878307492936286266) (lf 9002857885863061717048) (lf 26939175837705)) (node (lf 135802102669479) (lf 1135039059170656302) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 12818677808) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 8117504218126684389388) (lf 2105567) (lf 2105567))) (node (node (lf 84628054252200188107194376) (lf 7895990169053459496976) (lf 990906273405468740) (lf 84628054252200188107194376)) (node (lf 516155) (lf 1135043461646352504) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 111063492804676) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 1098959680724041748) (lf 3375389) (lf 3375389))) (node (node (lf 1564815) (lf 981890277923356696) (lf 1564815) (lf 1564815)) (node (lf 15772246155) (lf 122604942295052) (lf 15772246155) (lf 15772246155)) (node (lf 7449960527) (lf 120953527591004) (lf 7449960527) (lf 7449960527)) (node (lf 3359055) (lf 909820588183650346) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 1044928579018031146) (lf 90117)) (node (lf 2214830097) (lf 1008919572671741976) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 936825694683004940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 127550597431391) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812045835) (lf 3408255) (lf 127550328700976) (lf 1812045835)) (node (lf 15771984011) (lf 1116988376374771758) (lf 15771984011) (lf 15771984011)) (node (lf 8929206034056095482002) (lf 91265841004582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554793) (lf 846751503984590856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907429036952849072140) (lf 131954483085370) (lf 101160975892536) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 8265069186607118663734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 1004403883919212594) (lf 1843421) (lf 1843421)) (node (lf 2056383) (lf 1044912086343942156) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 7084369458605781860368) (lf 120952453791812) (lf 6107389979)) (node (lf 1564855) (lf 1004379691844468744) (lf 1564855) (lf 1564855)) (node (lf 1908965) (lf 115455096930372) (lf 1908965) (lf 1908965)) (node (lf 3359007) (lf 9002947938064399990804) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3391835) (lf 846770192997908522) (lf 1597587)) (node (lf 319523) (lf 783718704608559132) (lf 319523) (lf 319523)) (node (lf 100949364644900102929432590) (lf 1099000914021089292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 630578721870413832) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559947) (lf 13087604760) (lf 120953527566384) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 1116998271979421760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 105014769352746) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 6936642381429482881036) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570256915) (lf 1008923977362178134) (lf 101162318233656) (lf 5570256915)) (node (lf 136901614297257) (lf 9298167921729048674362) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 122607492759602) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 6936741465019331723284) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 9150548910053085855760) (lf 134148204101720) (lf 51129237020685)) (node (lf 614467) (lf 846751500964691976) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 122608834773062) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 801731996492890150) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 97862440861744) (lf 2617319431)) (node (lf 100617059377319) (lf 9297978754052024352796) (lf 100617059377319) (lf 100617059377319)) (node (lf 184724396580880) (lf 1004406080929234964) (lf 184724396580880) (lf 184724396580880)) (node (lf 8389599349) (lf 7674611221371986198536) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187981) (lf 878307490923020316) (lf 9002857882564526833714) (lf 1187981)) (node (lf 102266796662930) (lf 136355549347960) (lf 102266796662930) (lf 102266796662930)) (node (lf 1549291054346977304) (lf 1004423674591936554) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68727329235005) (lf 936825693676109836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537312403) (lf 92368640606224) (lf 8117459208518689669180) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 9298276011418640646208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 1044936275599810616) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 6936777493816350752788) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730837) (lf 1116978477548142616) (lf 121508719730837) (lf 121508719730837)) (node (lf 14430101703) (lf 1044909887320743944) (lf 14430101703) (lf 14430101703)) (node (lf 15638241449) (lf 111057922941002) (lf 15638241449) (lf 15638241449)) (node (lf 3391803) (lf 828753595465138214) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 103358656905264) (lf 9739988966106397196292)) (node (lf 101716168335497) (lf 8265105201110486532124) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 105013293449236) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 6936804508817045258248) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 131953072824366) (lf 9003056040948131495986) (lf 13892706443)) (node (lf 11363716799950966112276) (lf 1080977171944161326) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725987057755) (lf 6375899184) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 828739304498331660) (lf 1056891) (lf 1056891))) (node (node (lf 18143619751945) (lf 8264843985735028801552) (lf 8560280145480326545468) (lf 18143619751945)) (node (lf 106115557187741) (lf 9298167937122211463254) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 990896933999181884) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 846758098370002964) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 131953072652312) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 105012756086796) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 120959097602136) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 990883183661187110) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 90119) (lf 3195219) (lf 801734196724121642) (lf 90119)) (node (lf 4362346521) (lf 131955757334552) (lf 4362346521) (lf 4362346521)) (node (lf 14832771213) (lf 76972190007308) (lf 14832771213) (lf 14832771213)) (node (lf 16040911023) (lf 1099005867393450088) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 3539327) (lf 1044943972181000240) (lf 5033517067)) (node (lf 1548459) (lf 131953610522678) (lf 1548459) (lf 1548459)) (node (lf 16443482261) (lf 1004418176765280294) (lf 16443482261) (lf 16443482261)) (node (lf 141303956283577) (lf 990866690986770440) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 114908697059465) (lf 963877535526600768) (lf 891813887195267128) (lf 114908697059465)) (node (lf 4362543159) (lf 1080987068085829686) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 97862910771250) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 990868891083964428) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 9297978747454954586128) (lf 127550597431364) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 747672311309844488) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 122610311200836) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 1044916484390453268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3244381) (lf 93464394498090) (lf 1409359877)) (node (lf 1876137) (lf 927833892684677148) (lf 1876137) (lf 1876137)) (node (lf 114912858267791) (lf 860280997248581652) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 7674512142180183867400) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206973497100812292) (lf 107215269134360) (lf 6936804531906789441586) (lf 1206973497100812292)) (node (lf 35737416622097) (lf 1117005968560816206) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116164807) (lf 860288695306485802) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 9002677717688710758412) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 1135024766928781398) (lf 1044936275868319800) (lf 12013707411)) (node (lf 136352328261814) (lf 8043708263219759530048) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555800657) (lf 105015709040696) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249018081) (lf 9002776801278559600660) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127537679366701088780) (lf 9150593946049359642640) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 105012487815176) (lf 1728707) (lf 1728707)) (node (lf 1621361843598311524) (lf 122608834936902) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244337) (lf 936839987327270950) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 1098976173398310960) (lf 4765048839)) (node (lf 127005875314855) (lf 1080966175619760156) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448465) (lf 891794096455729172) (lf 14027448465) (lf 14027448465)) (node (lf 16980582645) (lf 846751500763267080) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286285) (lf 131954482839580) (lf 97863783186482) (lf 1286285)) (node (lf 1089973376620322962) (lf 7084369475098456277038) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 50033349713947) (lf 122606955888682) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 76973062094860) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691192343) (lf 963849490866044944) (lf 7748542341442337062972) (lf 3691192343)) (node (lf 1548349) (lf 8265123242996786741326) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 122607895412792) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939732) (lf 102265856147480) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430036103) (lf 122604674187272) (lf 14430036103) (lf 14430036103)) (node (lf 16712016041) (lf 990906273606893648) (lf 16712016041) (lf 16712016041)) (node (lf 3350935) (lf 8560118003799113007142) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496839159814) (lf 3506553) (lf 945859281344233520) (lf 1188963496839159814)) (node (lf 15637881001) (lf 1080983767806066716) (lf 15637881001) (lf 15637881001)) (node (lf 12470404365078690807826) (lf 1099000914557960212) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 828737104132898824) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 878307492667850806) (lf 7453331383668640809016) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 9150548926545760272430) (lf 65424767508519) (lf 65424767508519)) (node (lf 1567320846489067610) (lf 115461539381296) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1007735) (lf 846753701665669132) (lf 1007735) (lf 1007735))) (node (node (lf 48932092846101) (lf 783718703803252752) (lf 1098981670956924988) (lf 48932092846101)) (node (lf 139100906021021) (lf 9150593986731289870426) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 105015977803836) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 8117414150532183326740) (lf 3195157) (lf 3195157))) (node (node (lf 1269911) (lf 1116992771199516696) (lf 1269911) (lf 1269911)) (node (lf 12175328513094792527882) (lf 1004400582834143244) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441399517284) (lf 127558314950744) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260743) (lf 8560280133385698639910) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 9002812842170206535722) (lf 1106053)) (node (lf 6510092321) (lf 1117012562409111576) (lf 6510092321) (lf 6510092321)) (node (lf 14765605004) (lf 1044940126306500620) (lf 14765605004) (lf 14765605004)) (node (lf 141303419314385) (lf 6124949611188743929864) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13624254603) (lf 878304191582781456) (lf 990906273405468720) (lf 13624254603)) (node (lf 12617859212) (lf 963872586113663034) (lf 12617859212) (lf 12617859212)) (node (lf 134155184259220) (lf 1004423674323501094) (lf 134155184259220) (lf 134155184259220)) (node (lf 9445854497302812360888) (lf 8117504215927661133832) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 114909770817673) (lf 1116999922857476160) (lf 936849883469054008) (lf 114909770817673)) (node (lf 66524816023607) (lf 9150449853951027707962) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 1004418177570586674) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 747678905225494548) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 9297996761853464100880) (lf 1044946171204403274) (lf 14698111115)) (node (lf 141300197728441) (lf 105012487651336) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 12818677828) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 1044916484659019796) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 8560235099588448108586) (lf 4630683653)) (node (lf 56628540203047) (lf 131952670900252) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191291231262545068174) (lf 860285395295158292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 6272640657369000624136) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720907) (lf 123158389325848) (lf 828760195219259442) (lf 86321394720907)) (node (lf 1466419) (lf 1135024765116842070) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 93463052279850) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 747674511205515276) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 1117015865977405536) (lf 909830483788464188) (lf 12013756563)) (node (lf 33539064487979) (lf 1080981571198697536) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537184) (lf 1004411580903374904) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248821441) (lf 81368424251412) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 9298275985030361579536) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 1004411577682149384) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145191) (lf 1004418179181199434) (lf 16175145191) (lf 16175145191)) (node (lf 3391797) (lf 91266713255974) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 909828284765110320) (lf 13355786375)) (node (lf 819750800968704134) (lf 8265006121918684200988) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1843409) (lf 945837291984273428) (lf 1843409) (lf 1843409)) (node (lf 2023543) (lf 990866690986606600) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 113262785265742) (lf 936846586276347954) (lf 5301723147)) (node (lf 4094058517) (lf 9150404811357684154414) (lf 4094058517) (lf 4094058517)) (node (lf 138003407855819) (lf 122607492284464) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 801717706734059532) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159251) (lf 1116971880478343184) (lf 936852083834486844) (lf 12282159251)) (node (lf 4094124061) (lf 9298167932724164952142) (lf 4094124061) (lf 4094124061)) (node (lf 876611) (lf 103360468910140) (lf 876611) (lf 876611)) (node (lf 3260681) (lf 7453313349478921994260) (lf 3260681) (lf 3260681))) (node (node (lf 270359) (lf 119858042454040) (lf 270359) (lf 270359)) (node (lf 15638077639) (lf 860268902083624972) (lf 15638077639) (lf 15638077639)) (node (lf 8255283307) (lf 114356457824336) (lf 8255283307) (lf 8255283307)) (node (lf 3506497) (lf 7305757421183091310630) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11342520455) (lf 3375485) (lf 103361341259824) (lf 11342520455)) (node (lf 10994736881380318601250) (lf 9298167905236374257692) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14698602707) (lf 122606686961702) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077753) (lf 846751501300236296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26939175854089) (lf 131954483052598) (lf 8117414170323392626744) (lf 26939175854089)) (node (lf 101717107957927) (lf 9150593962542034059310) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 14965997616) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 76971720081420) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107210772) (lf 1116985076229275664) (lf 111057922768964) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 1117024664016584800) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 108864469516356) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 936830091722784788) (lf 3408153) (lf 3408153))) (node (node (lf 1237135) (lf 1116994970222805016) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 1004406080392364044) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441399517284) (lf 134153237332056) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244363) (lf 828755793683021866) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 828755795830571050) (lf 1138823)) (node (lf 12953329809) (lf 1135030259721961496) (lf 12953329809) (lf 12953329809)) (node (lf 61028331806795) (lf 76973062479884) (lf 61028331806795) (lf 61028331806795)) (node (lf 140753663541456) (lf 6936606350433440595976) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13624369291) (lf 131954482741264) (lf 115455969345584) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 1116994973444538426) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426915254355) (lf 105014501408806) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410180968632) (lf 990866692060708872) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 936836693155217544) (lf 131955221356622) (lf 9002947957855609290808) (lf 936836693155217544)) (node (lf 8120639513) (lf 1080983769819332666) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 1004423675128807474) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 747678909252026388) (lf 8658034785) (lf 8658034785))) (node (node (lf 15944730714125) (lf 9150449830861283524624) (lf 1044956066809086040) (lf 15944730714125)) (node (lf 1153027620231151776) (lf 1004400582565707784) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 134148203995204) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 6936741474914936373286) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 828760191729549360) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 1080959578549895196) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1712209) (lf 860288693830090772) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 747672312182259720) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155211) (lf 138546787147800) (lf 846774592386596914) (lf 1155211)) (node (lf 102816619585683) (lf 1135026964140097626) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287348761) (lf 1004411579963850794) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072701) (lf 801717702841729036) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 136355549569144) (lf 990895278289092668) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 9150593972437638709312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976714698912) (lf 1004418177973239864) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195139) (lf 1044916484390125588) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638229) (lf 963856087935844376) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027664488512300269574) (lf 105012487979016) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803301) (lf 990902975072010314) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408183) (lf 8560090982201348735014) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 990893079265738800) (lf 13355901063)) (node (lf 1035927981531652230) (lf 7896134290838605381660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101206673) (lf 1004423673115541524) (lf 15101206673) (lf 15101206673)) (node (lf 16712130803) (lf 6936777487219280986120) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 138551552704636) (lf 1098976173398622258) (lf 9731956871)) (node (lf 7852236857) (lf 1080966176827719726) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675162) (lf 122607894986800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345000124) (lf 7674674273965792755724) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429905047) (lf 6715317483540607893520) (lf 990895278289256508) (lf 14429905047)) (node (lf 8389140541) (lf 1080983771698380886) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 1004413780195098684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 8117396136133673811988) (lf 3195149) (lf 3195149))) (node (node (lf 778267) (lf 138549740404760) (lf 778267) (lf 778267)) (node (lf 15570960582) (lf 747674510333100044) (lf 15570960582) (lf 15570960582)) (node (lf 8255266891) (lf 1004423677276291154) (lf 8255266891) (lf 8255266891)) (node (lf 3195205) (lf 846767996659007526) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11342585993) (lf 3506557) (lf 114354578554928) (lf 11342585993)) (node (lf 11745452171) (lf 819750800967778350) (lf 11745452171) (lf 11745452171)) (node (lf 14698569875) (lf 1004403883113906214) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950812216) (lf 7748479262460251439112) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 44531361882121) (lf 927848738104918074) (lf 891813885987291192) (lf 44531361882121)) (node (lf 100617327796375) (lf 9298276001523035996206) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 14966161456) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 8560226075896518934540) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 8043564121643404345360) (lf 1044949469739221060) (lf 1269787)) (node (lf 516151) (lf 105015709261880) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 111057050353732) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 9002902902068126203924) (lf 3391773) (lf 3391773))) (node (node (lf 1826959) (lf 1008911876090232856) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 891789698409218060) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 122610311331932) (lf 7449731119) (lf 7449731119)) (node (lf 3408207) (lf 936842186350526506) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 93465736511530) (lf 155653)) (node (lf 4362346525) (lf 131955220398104) (lf 4362346525) (lf 4362346525)) (node (lf 14832771275) (lf 945832893937762316) (lf 14832771275) (lf 14832771275)) (node (lf 16040943823) (lf 127558314983528) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 3441023) (lf 7248314416) (lf 2885787659)) (node (lf 102816082649227) (lf 1135002774884286510) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482323) (lf 122606687125542) (lf 16443482323) (lf 16443482323)) (node (lf 136905775554745) (lf 9002857859474782650376) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82209907429036952849072136) (lf 1116999922454822970) (lf 1044936275599589432) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 8265105215404137693238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 860290894866645042) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 76973062422540) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 8264961079325340647440) (lf 127550328864836) (lf 10537361555)) (node (lf 1564847) (lf 666607518017028104) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 122609640030276) (lf 2007269) (lf 2007269)) (node (lf 3408159) (lf 945837292856688660) (lf 3408159) (lf 3408159)))) (node (node (node (lf 873778601320824964) (lf 3490139) (lf 8560136020396645777450) (lf 873778601320824964)) (node (lf 352291) (lf 819747501627588636) (lf 352291) (lf 352291)) (node (lf 100949364644899552838074382) (lf 860278798225293332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 666607514862911496) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 107214061027352) (lf 127550597431344) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 1135012670488936512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003799) (lf 122606955397162) (lf 65426781003799) (lf 65426781003799)) (node (lf 8255135803) (lf 7674512144379207122956) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 131955758227542) (lf 1098979471933505592) (lf 5570453523)) (node (lf 136902151184553) (lf 1117024661466447930) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827031) (lf 1099000916571226162) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 7674611227969055965204) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569877) (lf 1080983767000760336) (lf 1099005860212736104) (lf 51131384569877)) (node (lf 680003) (lf 860290892048072712) (lf 680003) (lf 680003)) (node (lf 1621361843598311524) (lf 1004423676470984774) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506479) (lf 828753594659766310) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 990889780730806320) (lf 4764803079)) (node (lf 96218610196615) (lf 7084387479601361141788) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712335) (lf 105013293121556) (lf 1712335) (lf 1712335)) (node (lf 13724936103172250681444) (lf 765686710691774472) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246853) (lf 927848736091652124) (lf 936846584397201458) (lf 10537246853)) (node (lf 133053390700723) (lf 138554572603516) (lf 133053390700723) (lf 133053390700723)) (node (lf 1549304248486510616) (lf 1044940128319766570) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68726792364093) (lf 76971719917580) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537312389) (lf 819734300642705424) (lf 8560181066288524214332) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 8043744299713359953998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 1044957721445335096) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 7674647256766074994708) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730829) (lf 1134992876326060056) (lf 121508719730829) (lf 121508719730829)) (node (lf 15503843527) (lf 1044957718224109576) (lf 15503843527) (lf 15503843527)) (node (lf 16712081641) (lf 1099000918181838922) (lf 16712081641) (lf 16712081641)) (node (lf 3440955) (lf 7305739406784581795878) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 891816085010481200) (lf 9739988966106397196292)) (node (lf 128105521160359) (lf 1080981568782778396) (lf 128105521160359) (lf 128105521160359)) (node (lf 63228026216531) (lf 81371108990996) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 828737102790721544) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 131954482987054) (lf 1098976173398786098) (lf 11745222791)) (node (lf 1387172460931514388) (lf 9298086850338686091310) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 53332555816989) (lf 14965833776) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 9002839847275296391180) (lf 1056887) (lf 1056887))) (node (node (lf 48930482233365) (lf 1080949682139791376) (lf 990895279363031100) (lf 48930482233365)) (node (lf 139101174472891) (lf 1117024663345496150) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 1004423675799896124) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 7305757411287486660628) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 1116988373152940056) (lf 1319055) (lf 1319055)) (node (lf 50033081278475) (lf 122604942131212) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250155) (lf 122610311200856) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 91266713419814) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3227987) (lf 7674647268860702900266) (lf 155655)) (node (lf 6509830169) (lf 1135024762163740696) (lf 6509830169) (lf 6509830169)) (node (lf 14765654218) (lf 122604942458892) (lf 14765654218) (lf 14765654218)) (node (lf 16040714415) (lf 134153237332076) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 878287698908119056) (lf 108858899480624) (lf 9597722763)) (node (lf 1400973) (lf 1116992774421282870) (lf 1400973) (lf 1400973)) (node (lf 16376365266) (lf 91265841168422) (lf 16376365266) (lf 16376365266)) (node (lf 136905641238713) (lf 74774039003144) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88520417976457) (lf 981891934036115520) (lf 8560181064089500958776) (lf 88520417976457)) (node (lf 3825655833) (lf 1117024661198012470) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218653) (lf 122607492431922) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 1044912086612508684) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 8264979093723850162192) (lf 1099005860212703300) (lf 12550627475)) (node (lf 96718788228421268288176160) (lf 1004393985495842824) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6912794663) (lf 127556167467076) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 81371108933652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 990885382684442666) (lf 4630585349)) (node (lf 15302197380) (lf 963862689703706652) (lf 15302197380) (lf 15302197380)) (node (lf 131405532717255) (lf 1004396185324437524) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 666607517547266056) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930122) (lf 113262784528408) (lf 7674674294856513683506) (lf 1206980094371930122)) (node (lf 167130062790702) (lf 1008923975550238806) (lf 167130062790702) (lf 167130062790702)) (node (lf 118211661586583) (lf 1004403883382341674) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 747674507178983436) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 1008926176385433690) (lf 9003056044246666379320) (lf 14161191059)) (node (lf 136351858475176) (lf 8265069192104676802624) (lf 136351858475176) (lf 136351858475176)) (node (lf 70925010280529) (lf 101161445654584) (lf 70925010280529) (lf 70925010280529)) (node (lf 17249018049) (lf 801722100888240148) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280084) (lf 9298167898639304491024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178127595151426) (lf 74773166587912) (lf 178127595151426) (lf 178127595151426)) (node (lf 197920146923622) (lf 1098987168514957382) (lf 197920146923622) (lf 197920146923622)) (node (lf 3326257) (lf 91265371078694) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 846777889042399280) (lf 9597689991)) (node (lf 127004935774343) (lf 9150422815860589019164) (lf 127004935774343) (lf 127004935774343)) (node (lf 15101206735) (lf 1004411578487455764) (lf 15101206735) (lf 15101206735)) (node (lf 16712114405) (lf 74771354484744) (lf 16712114405) (lf 16712114405))) (node (node (lf 1140973575) (lf 1116999920441557020) (lf 1098976173398458418) (lf 1140973575)) (node (lf 4094107699) (lf 8043600166933097791534) (lf 4094107699) (lf 4094107699)) (node (lf 104576584825608357357961242) (lf 1098983323848310826) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 1098955282677366796) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838675991) (lf 981863889643962384) (lf 8117477222917199183932) (lf 5838675991)) (node (lf 4362575931) (lf 1080983771161509966) (lf 4362575931) (lf 4362575931)) (node (lf 843843) (lf 1098983324787834936) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 6936804515414115024916) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939724) (lf 105564391079960) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503777927) (lf 1098983321566609416) (lf 15503777927) (lf 15503777927)) (node (lf 9150666052579048063144) (lf 1004423677142073424) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375425) (lf 828753598149492774) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188963496839159812) (lf 3539321) (lf 103359999082544) (lf 1188963496839159812)) (node (lf 15637749897) (lf 9150566931048665137180) (lf 15637749897) (lf 15637749897)) (node (lf 12470512451469747699730) (lf 860280998456541222) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9150697582724241866934) (lf 8117396129536604045320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 927848737836482614) (lf 7674692312553558081592) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 9298122879135705120814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1567305453124927516) (lf 122609640030256) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1007711) (lf 8560136003903971360780) (lf 1007711) (lf 1007711))) (node (node (lf 48932092846089) (lf 819747500822282256) (lf 108858899480644) (lf 48932092846089)) (node (lf 12953559197) (lf 1117024663613931610) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 122608163848252) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 8560136008302017871892) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 864793387331960856) (lf 1269903) (lf 1269903)) (node (lf 12175328519691862294538) (lf 860288693293219852) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441399517284) (lf 12818677848) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293511) (lf 1044926380263669798) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 6936804527508742930474) (lf 1138821)) (node (lf 10805813393) (lf 1135026961187029016) (lf 10805813393) (lf 10805813393)) (node (lf 14765654156) (lf 1044912086343999500) (lf 14765654156) (lf 14765654156)) (node (lf 1153054011731804368) (lf 6272523563778688778248) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11476787339) (lf 878307490117713936) (lf 1044949469739221040) (lf 11476787339)) (node (lf 1433647) (lf 981886984623177786) (lf 1433647) (lf 1433647)) (node (lf 16376365204) (lf 1044940128051331110) (lf 16376365204) (lf 16376365204)) (node (lf 1153058410315284664) (lf 936823496532164616) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720655664502898824) (lf 1135014321366990912) (lf 8117504242315940200504) (lf 720655664502898824)) (node (lf 66524279136281) (lf 9298023806540972556346) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353181) (lf 105015306551346) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 6789149498030877360148) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 7896071233846752313360) (lf 1044949469739286608) (lf 14698373275)) (node (lf 869299194305118368) (lf 74773166424072) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257831) (lf 7248535620) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 9003056024455457079316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 1044928579018358826) (lf 9463472261)) (node (lf 56628003266567) (lf 1116985077034582044) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125297806) (lf 801722103908155412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 747672308155727880) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940491) (lf 16107724824) (lf 9002839868166017318962) (lf 9731940491)) (node (lf 3959873587) (lf 1008926174573494362) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553853078) (lf 105014769516586) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 765688905688498188) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 936852081955340348) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 9298122889031309770816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471084095471648) (lf 1004413779926663224) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9482761497348356702400) (lf 936830091722620948) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 103914386186389) (lf 92369445945368) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459221259480481796) (lf 909801897895477256) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016103) (lf 111063492919370) (lf 16712016103) (lf 16712016103)) (node (lf 3424565) (lf 1098969576328527910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 936849882931986480) (lf 11208351879)) (node (lf 1035927981531660455) (lf 1080969474154692636) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1974481) (lf 105013293285396) (lf 1974481) (lf 1974481)) (node (lf 8121147479) (lf 1044909887320358920) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 117660831776854) (lf 945853785531105330) (lf 5301723143)) (node (lf 7852236851) (lf 9297978763947629002798) (lf 7852236851) (lf 7852236851)) (node (lf 120410684874907) (lf 101159298072624) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 9002812825677532119052) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14429642899) (lf 1134986279256260624) (lf 8117513251714218213436) (lf 14429642899)) (node (lf 8389107771) (lf 1117024662808625230) (lf 8389107771) (lf 8389107771)) (node (lf 876579) (lf 122608163520572) (lf 876579) (lf 876579)) (node (lf 3293449) (lf 7674674278363839266836) (lf 3293449) (lf 3293449))) (node (node (lf 778273) (lf 123156577386520) (lf 778273) (lf 778273)) (node (lf 14027382921) (lf 666609717040283660) (lf 14027382921) (lf 14027382921)) (node (lf 7315742795) (lf 1098992666073096272) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 7674692302657953431590) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92918464454789) (lf 3391869) (lf 1098981670956531760) (lf 92918464454789)) (node (lf 10994736874783047434250) (lf 1117024659453181980) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16309215443) (lf 860285396503117862) (lf 16309215443) (lf 16309215443)) (node (lf 66528305946681) (lf 7305757404690416893960) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 44533509398543) (lf 1116999922186387510) (lf 8560136028093227171896) (lf 44533509398543)) (node (lf 135802102669491) (lf 9298167915131978907694) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 122610311200816) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 76973062258700) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252196339615170568) (lf 1134999474738790416) (lf 945870276460675140) (lf 84628054252196339615170568)) (node (lf 1135012671898730652) (lf 1135039062526099552) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 108858027065412) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 81369766592532) (lf 3424537) (lf 3424537))) (node (node (lf 1564823) (lf 1135009369000722456) (lf 1564823) (lf 1564823)) (node (lf 15772377291) (lf 105012756250636) (lf 15772377291) (lf 15772377291)) (node (lf 200119438647396) (lf 134155384815704) (lf 200119438647396) (lf 200119438647396)) (node (lf 3260747) (lf 846770192460939306) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 8560118005998136262698) (lf 1204359)) (node (lf 15100813457) (lf 136355548954648) (lf 15100813457) (lf 15100813457)) (node (lf 61028197556239) (lf 122604942622732) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011731804368) (lf 630578719186059272) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624500363) (lf 1116999919636250640) (lf 127550328864816) (lf 13624500363)) (node (lf 96218744414351) (lf 1135009371954053178) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587159) (lf 122606687453222) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615731) (lf 1098953083654602760) (lf 8389615731) (lf 8389615731))) (node (node (lf 1204243) (lf 1117005970372755534) (lf 8560235107285029503032) (lf 1204243)) (node (lf 66524816023577) (lf 9150566947541339553850) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 1044940128856637490) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 9002758786880050085908) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537051025421) (lf 9298023783451228373008) (lf 120953527566424) (lf 33537051025421)) (node (lf 1153027620231119008) (lf 860288693024784392) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 134155384815684) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 765703200681836582) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155205) (lf 3539297) (lf 846774590507466800) (lf 1155205)) (node (lf 10847144907794593103878) (lf 9297942725255005323292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750412305) (lf 828743701672427540) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 765686706665242632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940485) (lf 138551552344088) (lf 8117414167024857743410) (lf 9731940485)) (node (lf 133603213631667) (lf 131956429095008) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882073) (lf 105014769680426) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558125) (lf 828739301008605196) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946329107) (lf 138554572824700) (lf 1044938474622844988) (lf 1946329107)) (node (lf 103916399648939) (lf 9298167925027583557696) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 105015709204536) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 81371108605972) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 981870486713761816) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 74773166751752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 1004423676739420234) (lf 16175145189) (lf 16175145189)) (node (lf 3424567) (lf 801732000385220646) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 1044936275599491120) (lf 13356032135)) (node (lf 12416524455) (lf 8265069172313467502620) (lf 12416524455) (lf 12416524455)) (node (lf 16174948497) (lf 1044940126843371540) (lf 16174948497) (lf 16174948497)) (node (lf 16712130791) (lf 801715505026449416) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745239183) (lf 878307492130979886) (lf 8560280139982768406578) (lf 11745239183)) (node (lf 7852204053) (lf 9297996778346138517550) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029609626) (lf 105015977410608) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606779068) (lf 828739303156154380) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 963870385950048390) (lf 6862891436130552741904) (lf 1044938474623008828) (lf 963870385950048390)) (node (lf 68723839311901) (lf 9150566962934502342742) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 1004418178241675324) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 8560117993903508357140) (lf 3244301) (lf 3244301))) (node (node (lf 778263) (lf 819750793317302296) (lf 778263) (lf 778263)) (node (lf 13960265864) (lf 1004393985764278284) (lf 13960265864) (lf 13960265864)) (node (lf 7181262891) (lf 1044950569250971730) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 909818389160558630) (lf 3227973) (lf 3227973)))) (node (node (node (lf 756683911430455428) (lf 3539325) (lf 115454224400432) (lf 756683911430455428)) (node (lf 15772016811) (lf 837765199477293102) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 860290894061338662) (lf 16309182611) (lf 16309182611)) (node (lf 113643491687329514818043960) (lf 846751502642413576) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 44533509398541) (lf 963877535123947578) (lf 909828284765208632) (lf 44533509398541)) (node (lf 135801968418983) (lf 1080966177364590646) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 134153237332016) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 936825695555420172) (lf 2056439) (lf 2056439))) (node (node (lf 1946378259) (lf 8264925050528321617936) (lf 114356457701444) (lf 1946378259)) (node (lf 516143) (lf 127558314950719) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 122609103093828) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 9002920916466635718676) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627507527822) (lf 131954280759320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 1004411577950584844) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 1098999268176199772) (lf 16175194347) (lf 16175194347)) (node (lf 3457359) (lf 945849385739485226) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 1098971775351783466) (lf 286725)) (node (lf 6509830173) (lf 1117005965339246616) (lf 6509830173) (lf 6509830173)) (node (lf 14027415693) (lf 1004418175020449804) (lf 14027415693) (lf 14027415693)) (node (lf 16040943791) (lf 1099005865245966440) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 3473791) (lf 134148203774000) (lf 5033271307)) (node (lf 129205167055019) (lf 864791195288076342) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832787605) (lf 1004411579695415334) (lf 14832787605) (lf 14832787605)) (node (lf 136905775456441) (lf 936823494653018120) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 79724190736521) (lf 1135014320964337722) (lf 101162318069816) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1080981570527608886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1004406082942500914) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 1098955282677694476) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 1080963975791165456) (lf 7248478276) (lf 10537361547)) (node (lf 1581121) (lf 1004384089891045384) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 14965997636) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 9002956945263654748180) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3539291) (lf 909820588183814186) (lf 1089541)) (node (lf 417827) (lf 837761900137103388) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 747678908379611156) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896979) (lf 6789068426640514777096) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887580933094851559428) (lf 107214597963800) (lf 1099005860212703280) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 1008919577503727694) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151126) (lf 860285396771553322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 666609716570521612) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 1117010363385823267) (lf 990893080339775544) (lf 10134659219)) (node (lf 105565532897448) (lf 1135039059975962682) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827023) (lf 860290895269298232) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 765693306419363860) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569869) (lf 9150566924451595370512) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 846751503112175624) (lf 1630403) (lf 1630403)) (node (lf 1621361843598311524) (lf 1044957722384859206) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178801) (lf 846767993437683750) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 1044932977064558640) (lf 4764852231)) (node (lf 127005338443943) (lf 8043618171436002656284) (lf 127005338443943) (lf 127005338443943)) (node (lf 15101206735) (lf 81370236354580) (lf 15101206735) (lf 15101206735)) (node (lf 16712114419) (lf 801715503818473480) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246853) (lf 963877533110681628) (lf 97862441009202) (lf 10537246853)) (node (lf 133053122240658) (lf 1135043456814514296) (lf 133053122240658) (lf 133053122240658)) (node (lf 1794139) (lf 1044957720505810986) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 990868890009862156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85771907383428) (lf 837748699420622864) (lf 891816087560699964) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 8265105228598277226574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 105015709368376) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 801722103438393364) (lf 3318163) (lf 3318163))) (node (node (lf 6936696433977169445004) (lf 95668786282520) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13893165191) (lf 105012488142856) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803241) (lf 945870277333106768) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506491) (lf 7674674288259443916838) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188959098322862084) (lf 3424633) (lf 909830483788398640) (lf 1188959098322862084)) (node (lf 128104447402121) (lf 9298122869240100470812) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618214931) (lf 122605479493652) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 7453313342881852227592) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 1116999921649516590) (lf 846777889579302968) (lf 13892706439)) (node (lf 1499191) (lf 8265105211006091182126) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 111063492804656) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 846753700323491852) (lf 1056879) (lf 1056879))) (node (node (lf 31337759285257) (lf 9150287701274697891856) (lf 1044938474891575356) (lf 31337759285257)) (node (lf 12685107357) (lf 1135039061855010902) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 1044940129527726140) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 7748479269057321205780) (lf 3490065) (lf 3490065))) (node (node (lf 1564833) (lf 864791188308672536) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063694914) (lf 860285394758287372) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 127556167467096) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 1098969576328691750) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 8560090984400371990570) (lf 155659)) (node (lf 4362346513) (lf 1008926169741606936) (lf 4362346513) (lf 4362346513)) (node (lf 120960239353996) (lf 990868890211549196) (lf 120960239353996) (lf 120960239353996)) (node (lf 8855513644349823500462) (lf 134148204101727) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403029131) (lf 107213659176976) (lf 1098987168514752560) (lf 10403029131)) (node (lf 12684976269) (lf 1135007172930797622) (lf 12684976269) (lf 12684976269)) (node (lf 14765670548) (lf 122606687289382) (lf 14765670548) (lf 14765670548)) (node (lf 141303956185273) (lf 909801898767892488) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 114908697043081) (lf 1008913531800387648) (lf 7674755362948341383224) (lf 114908697043081)) (node (lf 8120639543) (lf 1135039059707527222) (lf 8120639543) (lf 8120639543)) (node (lf 2072797) (lf 1004411580500721714) (lf 2072797) (lf 2072797)) (node (lf 1827007) (lf 9003056020057410568204) (lf 1827007) (lf 1827007))) (node (node (lf 14698111123) (lf 1080966174814453776) (lf 134148204101700) (lf 14698111123)) (node (lf 96718788228421268019740704) (lf 860280996443275272) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040927463) (lf 127550328922180) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 1098959680724205588) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 93465736675370) (lf 1409392645)) (node (lf 1368103) (lf 981877088213221404) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 105013292957716) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 666607518889443336) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206980094170578948) (lf 117660831105048) (lf 828760193877082162) (lf 1206980094170578948)) (node (lf 167129056133136) (lf 131955758006358) (lf 167129056133136) (lf 167129056133136)) (node (lf 1108007568553951430) (lf 860290894329774122) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 6789149493632830849036) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 1117012567442522202) (lf 1098979471933669432) (lf 12013723795)) (node (lf 136352328261800) (lf 1080977173152120896) (lf 136352328261800) (lf 136352328261800)) (node (lf 106390194929471084095537232) (lf 122607895085112) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17248952545) (lf 828743699055116308) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663781805736280076) (lf 1117024658647875600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178125514752004) (lf 122604673859592) (lf 178125514752004) (lf 178125514752004)) (node (lf 197920146923620) (lf 1099000917913403462) (lf 197920146923620) (lf 197920146923620)) (node (lf 3162419) (lf 990883183661023270) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 101159633616944) (lf 10134560903)) (node (lf 127005875364007) (lf 9297996768450533867548) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948559) (lf 1004413777510744084) (lf 16174948559) (lf 16174948559)) (node (lf 16980549861) (lf 936823494652854280) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154255887) (lf 1135014318951071772) (lf 891810590002561074) (lf 3154255887)) (node (lf 3825623061) (lf 8264961095818015064110) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608357357895706) (lf 1099000916034355242) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 6789203536828359393292) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691175943) (lf 1008885487810838544) (lf 8560199080687033729084) (lf 3691175943)) (node (lf 35738222026781) (lf 1080987069696442446) (lf 35738222026781) (lf 35738222026781)) (node (lf 843811) (lf 1099000916973879352) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 828743699860488212) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 113260972589080) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023044231) (lf 1098953083654496264) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 1044949469739343952) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 9002839861568947552294) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 990895278289027120) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 1080987066340999196) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12470512453668770955282) (lf 1004396186532397094) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039929) (lf 828737105475076104) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854093) (lf 963877534855512118) (lf 7748479288848530505784) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 1080983769014026286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716380) (lf 12818513968) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974959) (lf 846753703007846412) (lf 974959) (lf 974959))) (node (node (lf 84626873552489231146975240) (lf 963862688898400272) (lf 936859778536783940) (lf 84626873552489231146975240)) (node (lf 16980123837) (lf 1135039062123446362) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 1098983325056270396) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 846758101054357524) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 963872580610506776) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 828739303625916428) (lf 14698537163) (lf 14698537163)) (node (lf 200118431989860) (lf 7248535640) (lf 200118431989860) (lf 200118431989860)) (node (lf 3162443) (lf 1098969576329019430) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 828755794488393770) (lf 1204357)) (node (lf 12953329821) (lf 131956428505112) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 1044957718492545036) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 630578717843881992) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624270987) (lf 963877532305375248) (lf 114356457701424) (lf 13624270987)) (node (lf 26941189349415) (lf 1008908582387449914) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 1044926379995160614) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 9002947931467330224136) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 936828446616682632) (lf 963883583041880142) (lf 8560226100085774745656) (lf 936828446616682632)) (node (lf 4362543129) (lf 8265069188806141919290) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 122607492595762) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 6936723450620822208532) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 8265006115321614434320) (lf 1044949470007853136) (lf 8043618171440365453450)) (node (lf 1153027620231151800) (lf 122604673695752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 14966161476) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 1098959680724369428) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 1044928579286925354) (lf 10000343173)) (node (lf 56628540137479) (lf 1134999475544096796) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092566125265038) (lf 1004400583371014164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 6567788562548890320904) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246859) (lf 136352529055768) (lf 7305757427780161077298) (lf 10537246859)) (node (lf 3691405331) (lf 131956026441818) (lf 3691405331) (lf 3691405331)) (node (lf 9076798001593970114710) (lf 93464864260138) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 765688907030675468) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 136355548954659) (lf 945859281344299068) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 1080983770221985856) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194929471083827036192) (lf 936849883938816056) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3162371) (lf 81369766428692) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 837755296490422296) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 1004413776705437704) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 111057050468426) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506485) (lf 6789203551122010554406) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 945857082320945200) (lf 13355835527)) (node (lf 1035923583082487942) (lf 9150449837458353291292) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712273) (lf 122605479329812) (lf 1712273) (lf 1712273)) (node (lf 8121147447) (lf 74774038839304) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 16107724968) (lf 1044932977064869938) (lf 5301985295)) (node (lf 7852154901) (lf 8043618181331607306286) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029675210) (lf 105015708942384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 6936804511016068513804) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282159239) (lf 756690508969115664) (lf 8560235109484052758588) (lf 12282159239)) (node (lf 68723570860061) (lf 1135039061318139982) (lf 68723570860061) (lf 68723570860061)) (node (lf 942147) (lf 891816085010505788) (lf 942147) (lf 942147)) (node (lf 3326217) (lf 7748461254658811691028) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 16107503640) (lf 221207) (lf 221207)) (node (lf 15637995657) (lf 1004384090159480844) (lf 15637995657) (lf 15637995657)) (node (lf 7315742763) (lf 115461539430482) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 8117414160427787976742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907717) (lf 3416479) (lf 108856349327408) (lf 9731907717)) (node (lf 10994736881380117200906) (lf 1135039057962696732) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134419) (lf 1004400584578973734) (lf 14430134419) (lf 14430134419)) (node (lf 66527500640313) (lf 7453331357280361742344) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143082815497) (lf 1135014320695902262) (lf 846777892263657528) (lf 18143082815497)) (node (lf 101717107859607) (lf 1117024660661141550) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810651) (lf 127556167467056) (lf 1810651) (lf 1810651)) (node (lf 2105583) (lf 936825694213242892) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107210760) (lf 7084333429808762830864) (lf 114355115524164) (lf 84628054252200188107210760)) (node (lf 532543) (lf 9298276029010826690656) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 122608834625604) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 81371108769812) (lf 3490073) (lf 3490073))) (node (node (lf 1826967) (lf 927847081589604376) (lf 1826967) (lf 1826967)) (node (lf 14698504331) (lf 76972189843468) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 1044957723861254236) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 93463052156970) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597575) (lf 3342681) (lf 828755797172748330) (lf 1597575)) (node (lf 15101075617) (lf 138554572242968) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929465414) (lf 1098983321835044876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140753663492304) (lf 7674476113383164837896) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 7248478256) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 963875884648546368) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254295) (lf 1098983323579875366) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615723) (lf 666609713886167052) (lf 8389615723) (lf 8389615723))) (node (node (lf 3422724115) (lf 1135020368882270286) (lf 990893079266000952) (lf 3422724115)) (node (lf 106115288719529) (lf 9298140900131284402234) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 1044957721042681906) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 765693303735009300) (lf 8657838145) (lf 8657838145))) (node (node (lf 18143888187405) (lf 8265105194513416765456) (lf 127550597431384) (lf 18143888187405)) (node (lf 565315) (lf 828737104602660872) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 7674611237864660615206) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1220741) (lf 3162467) (lf 97861098684464) (lf 1220741)) (node (lf 10847144912192639614982) (lf 6863008536317934354460) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 184724396580942) (lf 1004403881905946644) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007157) (lf 6789167505832317108232) (lf 2007157) (lf 2007157))) (node (node (lf 10537279629) (lf 107213659275292) (lf 8560136024794692288562) (lf 10537279629)) (node (lf 133602945163411) (lf 1117015864165466208) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769369) (lf 93464864423978) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366109) (lf 846753699786522636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946361877) (lf 1135043453861691459) (lf 103361341325372) (lf 1946361877)) (node (lf 138001260109995) (lf 1117024661869101120) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397716005126304) (lf 122607895248952) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3252619) (lf 1098959680723877908) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 1008892084880637976) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736550504384708614) (lf 122604674023432) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 1044946177043005514) (lf 16712016101) (lf 16712016101)) (node (lf 3506487) (lf 9002812839971183280166) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 101162317971504) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 1080977170736201756) (lf 11342766217) (lf 11342766217)) (node (lf 16175079633) (lf 1044916484390510612) (lf 16175079633) (lf 16175079633)) (node (lf 16712130775) (lf 801715507710803976) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892722831) (lf 963877534318641198) (lf 990889781804892210) (lf 13892722831)) (node (lf 7852236821) (lf 1080969475362652206) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956382669815962) (lf 122608163455024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054572732) (lf 8117396131735627300876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 48929945346069) (lf 7084252365015470014480) (lf 103361341489212) (lf 48929945346069)) (node (lf 8389107741) (lf 9298140915524447191126) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 105015977639996) (lf 1925349) (lf 1925349)) (node (lf 3260685) (lf 828743702544842772) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614215221262) (lf 963865983540641816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15570878600) (lf 860280996711710732) (lf 15570878600) (lf 15570878600)) (node (lf 16040943819) (lf 1044957723190165586) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 936839987327434790) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1138699) (lf 3359103) (lf 5906137136) (lf 1138699)) (node (lf 12550758539) (lf 963865989043896366) (lf 12550758539) (lf 12550758539)) (node (lf 120410953375891) (lf 1004406082137194534) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445145505848) (lf 8117414143935113560072) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44533509398537) (lf 981891933633462330) (lf 936849882932084792) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 1080969475899523126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 134155384815664) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 9002947933666353479692) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 1080959577744588816) (lf 1098992666072973380) (lf 3959660571)) (node (lf 1581247) (lf 860264503768612872) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 114355585286212) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 936830092259754004) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 1116998268757737496) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 909804096918732812) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 1099000919389798492) (lf 16175194343) (lf 16175194343)) (node (lf 3490127) (lf 93464394334250) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p34300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5e2bc85aaa52b0a8c949c60b0c0e15c2948c49909891506112808504ed117e22f872f0a814a3e1f083df08520f42946c3e123760f7a1cec73307390ece2bc83b2a5170974181825aa5133d7c7508f2124263d3a917c5d7044a02149178277250f475c3ac5285a50a392407d8ebca50b03f407f8e18a5073cbc724816920b14a0601f8146a4ff1bf493ec6f30d3149ee1c0862d0c620d221d8c031076149e6112808b04ed49de317848ea42715f42eb839f044a021401892128fc320bc3f052758b0a1942939c7e30edf1f2c3b74b018b3e2c02938c7270db949be399821f073549b606e8118a4d70dc4934c7270735499e38c838aa4cb086c1cd5263873e0ec62be83b0a4c33b041489062a45f021491751d18af6474292fc3a70a4e14941e852578e66495a92ec16d02d23d3a347c6870d1e1c423d7c08b04e9046e43787ae822f046c0f28116a4b73ccc0b4907ea4b300fc11652578a42087c2a05255826e120a177c37b05dd494e01683b100ca49463a787daa49f00b40148ef0a4570ddc915524d805a0ec2925c3a700ae03a41e8524985e62c02923c025237e0afc18147a391021e8a922c5190a6a06ac921c833248321dc3bd46a78d521a9c2b8523f8bbe183a91ec37f0e5a0c841ce523b86fe0e720ecc5810d1a1732081c1d9020548e60c084ce886b149c0748434a46f1abc23c84daa46b1f4c41cc83b107148ce1b786d8a457084c1c752278d4a060c19c521787021ad490ac5fd0e21483e29085070a7947a62da8690a24b192c36d41d18c7604dc16341cf839e07840e851118ab6489c2f948558b1a012c1df474f90e21d3a424c6030c3517ae2f5858322411e3e23091ec8e7b01741ef45eb8f1e39ac881873d0bd644441d1857322460ec439fc7dd0e7e215491247e588160f8234dc6ad0e211a5e34d86f50d2d1cf601691028bd717ac1cf91028e731c8c36b45eba20616148928573242e1f6c3ee873d0e7e212442a8739223e448c35f91e90bd51e6620383e08e73485c3ed873d100613dc39c878f1cd6158c2af8403080a102420b91131dba03ec22047398ae6440c1d691230fba1cfc3ae87d90e7220fc3f287990f1e39ac881839f01263b74014809d2036089403f80210b0a44942eb922f2456444c8579215241d48c635f85f2a45f00a407d80aaa45b477c3ec522b8ac209dc19882c88f1f448c3c7857322060eb43ee873f24562154888809d2432406a1d6c39f075948ae2b985d5220617bc1cf857310aa1cfc3ee83aca453156c913c85110de20fa912c5d50bdd1e3e3c78585224a158c01c80252206448c2b992251dba0a4414690f120361b042eb85ed10aa1cfc3ee839f24123d6416a812b215d489601883b50fba1cfc42a85f10bde1b042eb90f10516406a1dac39f076948662eb85eea397162c2d4478fa432448c3c790f1220600c41488edc8f1f15cc2c29125008201447e480532216162400e9219244a406c2eb86c10f1e1ce48e5478f8bae000c11185610f1e1e6411f827705aa0b9c19882cb215d489690c910300620a3476e5219a432406c881805322160e842b9912307621f7439f88550b0a449414590f124471b042f85221834e13ba90cc0511f92440c89180532216088c2c483a10082161489285730bae48642eb8223052243c482c86c1052e17b411e91c510a1487e1d885f3243b1f7490dc86110a9486676e808507621f6439c879904ea0a5c82c52178ae60eca90ac417084e442c2c480450779484e13b87990e721f641da520f8566089c2b985630aba34f4312855b0b12162c8858fc900ba0f449078259242319ac0ad8302a41f097c7359059241b03e405547ef8fde21bc3ec520b9cd603e482c52098afe00cc1da52078c721adc16452058cd6056c2595203840e077c2998783110220c2900c3a50c460484237476d90b61db28ffc1df104621dc3c246898d061a2438851fd834602c28fdc14d0caa05dc33f91f98eee20ec43551f7889247d6300861aa3e707940f182a70e0a0c128f8c603054d47be35584daa3db14842a042f78b2a099417b85f580b209622f8c5f50a8a17c230fd1e7028d186630c86f70c3d47ae2ea85f2a3d315242d451e78252049c0fe51e58b1647748f1c5ab23b347643c744358c1a10d2152c38505491b860d981b90172478a36fc6df0de61b828f1c15903f91e5e29384348e971d2c3cb47ed905e1fb23fbc7f70f31478643787eea3bf1ce43f251dd800e00042c5823ca3b71f948ecc86f108d475e4378798a3ab175c8e551d3800e000c2eb8274a3a31b042f9480f8bae175481347438e86203a8e7c5890779473639e88488fcf1cf43f351cb90a217ca3a3c7470f3d47263f787f790de21423c8c8710f210a861c282a08e8f1d1c3fb51c78f2221c43cd51c590de1e3a3cec8610f39470e2c585aaa38320dc3b2c85d0ec905660aa8159004946fe0ab815300490e6e1bf839aa37b1aac0c584da9603017412c438d86c6085c1cd407586ee0e32037c06f00ea00924f5c6fb0dee09ec15249e793d62c0418d830f13cd2c064f58b01061a27fa4f5c31906160c5c4f551bb888a0f428dcc12b236f18c416351b583c607ac0e651b383ca07b40e651b18df61bcc13f8346a35f1bec3798189068946b648888e50556226a8d5c317063222da8d4c6f90de6065426d43af873e0eba8d3c2130715) (ReplayFast.packedGroup 6 0xa9299dc77d0eea05ca99cc5030a711e16920878490fb172430c47818f0221f299bc07b022d4cd632486d6a6671444246533181ba4a6a997c05104ad4cb612b83068207040c0d7532b8b2a095a994c14d02ed143610c850d0a7d4c663979318a64f01841ef53258302139c35084cea6470fbc26e532187de4c7e0ca86b709b94c761e184370e0a12d298dc0c302314c6610f9230a62f115c08c47678ece1f4a98ac0dd05494c4e01c822ca623193c36b530fa48606ba986c71f00ea4c2e91a8534a6131cdc3ec530780724aba982c7770fa54c0e06e82792603180c15252ff8c1a0a9297ec7430fbd4bee35084cca5f3217c41952e188aa18621cec37f07391e2e3f0878aa57b00fc957c58304594a5682f8ff3209e484c75e528b907e20c2933c04d009e07f2929c01b00f949362708494a48f0f0c25a52458d4221ba91cc15b0cd6481423a8307026e0b22918c45323d9487e3e4883ca42b04dc31d82c88dc31494370520387524af23d0c2250f4147f69458256a3f70e0c92351f38a32480a8f4c39f243d473e1c29294a377081c92251a7873e494a892c4bd23f5222e01791fc911315ec918488787024b821d9c02d07652216354921491030e14957487786ee499a43ac39f24991ebe2ee87ae90e31cc430d486f8a3648e2434c1e723e521861d091ce90bb19748f4483b8e4244921c7c377071d0a6e1be829a84e708941394277844a09da13ac22504e914d628c853487730e841dc43bf87420efa178c37b05e108fe111823e8477088c11d423d844608f211cc22304710906111824087d70e8c1f542ed86f60bb219bc379066d0ae611382b8905f0ddc8d3438b86ee0e2a412c3a723751f5e01983ae88db0e9423643bb87420eea1dec3a107790f061d083c088d30e942344471874a11c2235c3a508d5133e28d84ce8843147c21047878fae1e1a3eac7d70fa91f263eb87c883bf20ec0ef477f90761dfa3ffc83b0ffd1f2e41d88248ecf20ec3b3477790761dda008c7cb00211eb63e587ac8ec71f2c3b147578f961d5a3a2c82f0e89201e41788068ec320bc3b047fd90ba1ff23dac8690f692056434881490bf21dc43a482390ee208a3e1c8770f851ece43b87b2907f220441f474991021d22410c8811041204e44088128ff322043fc47c191021f023dcc8810f71216e42d885e905b216c416481d90b62072415c8611055201643088048fe721843f947ab90c21eaa3aec8610eb9206e438881a900721c440147a990e21ea23c6c86f0f191cde4378736901321bc40446f1910e1bc2441c88b0de121fe44186f0908722243784841910a1bc241fc87f0de1156e420855a8f1b20fc2ad478b9086156a0efc78b03bd1e263c481de8f0f1e340ef47838f0e077a3a4c78303bd00463a480108e8b1d1400847418e82004239dc73b00211cde39b80108ef7081c28c8535106621dc3bd817f035a21d435186c7106222043e082d706714bde20192f5884e105219ac37906690ce61bc833886770de419d44cd8a361332253c51d094d12a628e84a8884b147c212441f8a3e107a211c51f08450fa61d183e887db0e8c1f643e787460f9a237c3a508dd14ce28c85328a5f146429745318a3214c296bc21325ad4b3e1c092cea3df148c8f7445f8a42117a422c25f10894aae1bf92aa873b087c1ce52ad87024ab2924c59f249148ae38f922aa4f3177493c5255843649b291bc63b24a948261cf9208a41f0864907522786f2489a42ac3a110a947c62919236a37b0e148f845018a0246f2151c38505450aa61c282a88873149c21c44d78a46135a201c3a9080510ce29384328863149c21844378a4e10da180c38306010c161c18304860f0e0c183434987020d221a1c38106850d061c0834089070eac24144b78a4a12da25ac525096912ce29284b285ff0e0c17f430387060c0a4f5c0e113d50e361c0838c87a30e9c1e844af8a4a12ba258c52509610e5e1bf839687330dfc1cc439586fe0e5229ec5210a79137e29184de89b7148c26d44d98a46136226ec52309b914ee290853a8a73148429c453f8a4214fa96dc3a725b54bce2c29258a4d7085c93552058a4a4812908c38324214bc62c08650a5df05cc976c8350eeb21a43ba52eb960209642ca83de81cb0a8407280dd00f91e163c281dea5d300cc1da52e78b021734972c5670ca1205e41d88168f7b21a43de52e38c06185a970c27906814b7e0d08e2284ab094c12a80130aba08b296ec21707351cf6028873ca5b701742cf83d0a5b303940708024a5af146438f8532a36306448d852d5870a03748f852d382fe06b2968c207107a06b43c0c7d70f014aee10992baa59f1ab41a145378a3214da966c5ff0bfa15c2965c83510cf21a443352c98b2a1732963c051258b00dc03e52c38dea1bf436b52c18756124295fc5250cce0f2425a52bd87be0f8421383d0a577146438f8533246a01d295cc3a90bce15c21a2c3810689211601c805100f91e862eb80850ab609d442287cb0f414ade00c801f00f94ad600e807ca567014412c52b18b3a166438852af84f20d0a956c6ad068948563919214a5571c9c1cc52a98b1201142d592a780d24a964268755905e1d52951c59504a90d1e1c08346a5430e043568346a53f06240e6529d8e2a190c363529b842a02fc08c42a7870a0a9a94cc37f042e0e52943d2870a81)) (q (ReplayFast.packedGroup 6 0x2c72a05c1bb23cd50269e583b4a80f145436e53c18a2a4f02a02c1892559500e1858988a803143c3bd477d88e612ca079c17f06f2080c07981a901de03e43c1877502dd03ce3be87790eea1d24079816ea7ff010c11f53fd88f6123a9f6c60d27d94fee09f820103594ec63bb87bea6774cec0d840b9a76206b2051c0a301722cfa9fcc15305fd108621088378ffa20da94fc0cb06ce4a7a9fbc4530a754fd615a8338a7d704ac16149a782b612d2370c533030b4be436340b9a6b2144405c89ab0dc226449f5851106da032c0e6818b030a269c2718973063e262416193f3856a42f29f8d2d9054d1bbe37784730dfa136a9f7c3ab075213629f6c0e9054d02e605c8a1c8dc30d8c9df40b996e61c5c05c84e316da1b84379817a963b196417746ef88e6136425983f702b11b860c582110a224c8c26e84db16aa0f8c2318473087a03445b2814d097614dc41a8831102a1fe425386ef084102e605c817b86da0e6a05ccb730dea084438b893b0a220dfc9f5839322b612ec5b280b902f607ac0c58189096612d45b68b1d08c60f0c2668b55104210f44188534817314440e680c7039602e40ac81430dc212d402b8024a7d70db41ca53e788a64f9a9f4c01d028d4f9e281853aa7c30fbc9f053e58efe06b229fc7330a7d4f8e0508414a7c31bcc37b93df89ba07b43cb4b1d8d461a8458e53dd863e48ec37a86f727a94f5e3c081aea7631dfc3e3493989ee1dee1f7840c8147028c59f8b7308a64ec23a0c7750f050cee3c281ac814729d405189ae853315e41da414f89ee1372081c3e301421042051c4e9040e028c0818b3f029e4da441a88330eea49049eb836120d1053e21e8b5505321a840a74299887a2d5419d93a315ee0a64067837d087a2d5427482070a324f74586874101ea2db4586843d16aa13a410387170a321dec3bc8873035a1b1c09d82d70c7e12441b081d120791dee4108749099a05240a8846316ca0f0c2584741819e0df407e81af0ef21d240a58a1c86770d841ca42998302053e5b680f589ee4c82051c10301462cfa05ec4e90ef5028e0518a74814b09ec15240a3935e13a410387170a3224e449b8b2506f205fc351877b087a2d5407a829915ee033c19d93dd161a0ad419c87c710721dfc0ef8533017a06bc0a7814b02a2028c05284c5103a1d029eec31f15850cee59286a302fe13a410387170a3248ec37a833b0ef221cc0d686c7027618fc16e82d70922485481d433b8f820cec19c82b516190cee1bc87c10e920ce40a482b306050a660bf843525fe0f8c1f7827116da0cec43787cb0f8d03d60bf837901fa03d40d787790f821d2419c833b02920acc15a8271161a4bfc57b8299158620fc18f86530605040e0818a74a35307b426e410388761c5c10384e926d21dec41992410206266c8d48990a7b74a5c9ecd1cd0ab546a6103836107360e543798973063e254c09f81ad02f606041a289a703a213dc8d441038876081c9b48833248220d43ba871709d21dec0818b3f164a4f5e1b0839506122b0c18f8a1d27ae2c329e3c24305460a8438293c6a7af04fc0a581b101f205ba9eac243054e4f1e0f983048207040c53a53c588e648129d1c3612745040e21d871709d21dec9e3810315464f141cd52ff81d24bfa081c10312e54f460189365876a1e8e05587658ec61f8a081c20709d210ec9b4883324821c5c41b876510621e8c3bd8103014602849e8906f080a41cc149906720c609c42ea857d164a17bc9b2885115ee4784067829b07d54f4e98483b4a7a310ec27486bb0a521cd438b877b06c22a6a9e7c7e307694f1e274843b0e2e1dec9e393cf07362cfa9e7d3c5167d4f363a2879e817b04f405e53c78d7614a439a93c7072a418c839825d04d209ac7d38e4b20e215f443a858b279716ac9e4d1cd0fb54f1e35d85290e6a10ec38b84e90ef64f161b08b24a7870a2c15253c1819610529dfc0cb253d4ef635a93bb85020d1a933c03724ce00929dcc037276f499c03e53b587de14ec29c81e10de613729d9c7cb03021a840ef849d09994ec639991eca61b084c986539d84fe4e729d7d1bf06594eb61e183daa757208c419407580ea06bc9d4c77f0fa54e9e3918848a74b160c1359258a7474d9413c839b03c207949b153a18dfe4cf29cfc1e507354e7615d8024a7371cc4932536182fe4d820c3c185030e00929b0c35726c14e6610d9268a72f062c0e653958eca1e229c9c1850286072a9c8c53725da05e29c7c6f50dfa1b729c6c76310b14e2e13092f2a713198c38853878bf610829c2c6350e214e0e10b93818e620e6a14dc5fb05354dfe10b929ea6fb0284209537b8dee0a9a9bcc7d3107214da9bbc5e505114dd635a8346a6e709c4149537184f24cf40f692a0a6df0d7438c8074a6db1c94284536b84fa15c29b4c4e926cf1c5c29a536584f21bcc37b834703da4cf2284c5090db94d8e99e86ff068d4d86351833aa6bf137c0e88344a6bb217c3e7535b8b924b82286c72508a614329acc50b04324d5e399853ca6ab086429d532383164c8a9a9c53725da05da063c0c7028a07229a8d1cd10a54d3e39285090a714d361c5930502ed4d2e8df8304a693035c21153478e4a1424229853882fb1adc26f40bd82fa06b205ac0bd016a00929a2d1bf05fd4d0e2299256a6831ac40c682c106914cfe06e933d84f2) (ReplayFast.packedGroup 6 0x1eae11e82af0f561e4aa67d2fd0769521e1c0837f0386521aa66c2e917d9532e14b8ceea99321b433d4075840a01d2a5cc2e91a8d51560929454a90f1b541ba54558c5211ba706c16900d1381e2eb85f29a9b1c7433d838f10db1f544364b1f963e2c8c2728a4e999b52c494b4caf8a8e0ed2634c57d006647a260fc71d071d30660218bdf876a2f4e92880688e971d2c3f14bcda992094c111838107060e14a5e94bf18320b0c1629455004218842b5828917a6521c6348c1f199a0e7c14885d71ade0b646a6826904d62f347068e0697a752f45ef82dd17a60a4416d8c4097bf0e041c182c3058a15ac1c280210512515460c94bf297a094c381870d0df62f7c5e98c3b18560a4413586d9188230bc30b86c1052e2be25efc38107060b0c162856b070a0084144862128aa3064a648bdf17ea0a4416f8d5097bf2f7c1488cae97bf0e7c129822317da2f7c134826b0bae2dfc7068c12995f0e7c129822305be349c657826904d6175c5d28d671c1b0ecc631c58b0f153066a5f8e0d297a364c6318c1929720b746a354b9873e094c1c08383058a51542b5826904d652e45e38e0119f2332402183b30b160a5c3ec91c504795326a64857f0af6364aa64c3810706521c2be94651c19531e1da94c5a43a17baa61c62105895306021949ea97f0e041c19464a90f0acca4354bd87020e0c9f554bb852e0ab2a5cc381070a5212444c5d7111152de03392a50b5152d633b85aaa8ff175c2ea8cc528fe36fa5c4c5d7171152ce2d494b1909a1f841d654afa95e00b40148bf4a95f2eac0188b7ea95b1d6c3a78066a95716242d45481a902214a5c4c5a926a217ba129cb8904a62e241c1838504c24a8aa54c6bf23d5529ea218066a94b1754a51c57d0d8a47a2a50c085010e32d4a3f8d78a93f00b41da925100cd527601687e30fb61d5c8e68069062a4a5aa4dc75700d132461c08383131e0ad44c3425384a632441ef425384be094aa4cc7bd0f05525e0928736a92b0534a0e9493a3f205caa48c04500d1523e34c8650a91b15ac328432987060dfc194548b808a059c0345489858a0b0c2b3801d04b5521e1c083831b325194684548581220a22a41c085015552068e685a8a8ff0e041c2947d8bce027414453d9a7b216aaa3dc5d70f190fae2ee83eaa8ef097492c5475897e2d62a39c1210c4611b2a2dc7430fd5327e25d8b6a933f12f425f899e9347268c4a984bb1355326e28f80d703bd32564a28313129132461c183851903167c02e825a98fb17143484c7982da01a263ac589077131c604585dd07d931b604380ae984b0e041c18bd9826e18ec1654b89971230945ec8031190130965c4800328b60e041c1828d0522326c6368c7d0bae51cc61293eb18ea0b341998c7904ee09ac8eb8c9510a251e25c4cc91184a51d4648947705220dcc5ec8c71184a516c38681f90df6079c64f8c7904d209ac5c481150c2e03e44b2813f12a151de1c0837f06ea0a44a3b54798aea17ba64fc38107060b3c16e8c9ea8ef32440f381ef0a220722a3acc7d28e70e041c182df05a6327e64f8c7528cb18c41624c919936519464f838307024fac63a947328ca327c2bd8c9107060e049f58c7528b60dfc1ba86bb28ea0a446368c7117b2175c04285f310ae1d8405580f9171209a41688c789923326c1c1838127d631d4a32947518da066464f85d728ee0a440e18bd919220214444938d015d51dea398c9ea8eb327c145947385aa31f2a37c085015d519664d946f190215f493187dd243651cc148828b17b231b404285d728c951ce63e848b192251c636285f08a83175c2a0546f99361d8c3f19263190151b6337832aa8d701141df54698b124a5aa33c629024a11b2a32c38106fe17cc05794638d7651860cc837486535174194545f87060dfc193545d8df61c24348545ba8aa31d437d83830e120dfca2d8c9f05ae0b446128c7924b20ca42df8690a8b7515463a838306fe4bcc61282cf064e31e2a2cc03928af1614116545587020e0c16282c30ac2514e00b822c84a70e0c1c2805104a551461ad8876a89f0de4351883e8cb30d440a88659056a0c2c1778877289b1ee43e65385890212da2e3c7290b8e185a31cc6392709029601292d90149512e15282a704fa091c2b8544983ca1e5a9c3c0d7270d2c561af8b14a88f1bd43828616830b138c3508717040e4da41af81848843084406884210a6d5116021802d00d2510e92883aea883065435b84daa87f1c8432586948dc31c5c37040db81b2036c01245078a0e50d639594348ecf1d9c1c7543d82fe1a8c19c543b86d24a8229fc21f0a7d50e63348306a86f1c5c2718534a86b086429e478f843a1e3a178c65902a20bc2a16c325285950ce27481aea8631ef43e2542fa5f21b2aa16c72d247519e632b83150cf150ae73781691ebd4c3e103818109ca4c3c2995353862a4d4aa14c3150296509e32b82f0a84b06940d38ea6a847056c25b542189c62712a0fc20d02ed507632a867aa6a7052c9a94131826a04c40fe541b897226eaa0cca2109722832a0bc473095d4d4e38d820d097e4d4aa0ac6a30d422c6aa09c20b06b61c6418b838aa8230e040c481fca81f06241a35227831621ce1fa84dc8f931a8438f8183099e209c41087d50f9221cc417922705a21b1aa06ca2109c6284a5aacb73135e10f45aa4b1d82a2))) (q (q (ReplayFast.packedGroup 6 0x8c629184e1091e149419d862f0906007406a8c6102d22f1401a816b1a8a477c118810f00fa0f541318da710aa3262118c52309c2123c292833b0c5e120c0108c61075648dc68f811f044e3644019839f0e1607ec0fb85210e0e149c6e8852b168e2d641ed92db29a632641838565160a100c6e083e50e6e08c41538ae6877b012c2c683bc8837347c314846c81a71a8438b84bb041a20241d2812102be11b406986270f0e20f4441841b286d0cee6c8833b006631840188c171c161be43838691193e351416d8a1b28e9327e0168bc50062305c37c81e904d20a4420ec39b065d0cee64f8463083a0cea265c4cb030637044fc8409198e38149098c1696bb4b2c33f433b8676327c231848d1c16190c06a85210a4a37ac25e84bf0a1e2d8a19dcc611c16327c3118b5d0afe0ed43ef885b0fb220241cf80d516fa1be429085170e0e149c32295251bee38143608d69038637ac3489281023a04ac2368d1f029a12ec1138b5114e2034c1008181067551d61689522993f382c2bf83b50fbe216c29285231bbe0eac91b8d1f0c4a0b5c63084871bd637dc64f95250c89327e70580d50e021be42908525097a12fc32186d716c52d7606a86f90a42149438385231bd61a44a3a8c9f16b951d629085250a4612f4a3a551b829a083425d871725de14ca3f7c7ef24c5543e2ea880d0e861fcc3ef83ed0006498aa67c6c50be5523e029925ea83338146c8940d8afa0eb2533c7d90759286e0df8d6894331aec3284a158a4a149c6f594d32a41283e2be91e89413215c3f083b093f3148c29388bb813a179c201482182561e2631882c88dcf1f7c1d7449d805e04841d292730761107609d849081ab37ac4fc851101aa1384a878b7d0df2145c38387891c16283c34886a10dce22ec38b84b9138622dc0c0820706be28246ef8491093a126c09d81ad0ef220843a4883f083a133a504c5250a4648dc2438d1f05ae318245dc7891c161c1c37c869101aa1aec2908a188f1336444fc950f091612146308ddf0932369c3eb87d90fba486c6c889f90a4a148c29387891b821014a698e050aca15f4201809d2432331a3c4c5270a4a4b6c64c822302423644019839f07c61e2460b80870e6e010c5e288b987aa10423c4c5270a4a4b6c64c82231b220e7c4fc950f0e161be4291840b0c2a534c70285870afa17543c6846514211b9e290852714cd0356a068c611c0a27e4270950f16fa148428b85230a4e143c2888a15117222ec5048a1b138a06041039419090a36446ef8deb0066498c0908499093a1f6406987490f1220c43fe80d508461b9c29a40d58e161be421d8615143d034e06980d50e6d50664fc850f0df21c1c348852114361494a0c8deaa81b27e437c85210a4a1c1c287848b143637ac348941894cf280c25c8a06941f14842918a0f2a1e1be43838deb0d22523a4fcd51f1bee1484291940d137a07a40f8951b1c0a37dc2908523281a26f4a99836d13f21c64533952f069618fc184813b037e305ca9a84e3105e1f4424487b51bbe364417194550afa00c4a6755359bee54cc2908523281a26f40df841508aa285a4fcc5210a4627ec27189f8aa6737dca98cd690d8a3812a97cdf71c16547ca92c6bf1c09547ea06870b0df2185c50f540d8e021be436b952518c250346fb950f0a4207a40f88291182e07240d189bf0c96547c4e1552d8a4a148ca80552b80420074095925f1a3e1594a2a840309923702a92ca67281a549438081f70df21c1c94086d702561614325836f28ee0c1c195552586e65032a47c4b91425503638086f90db9299ea47940d14ce382aa06c6f90e0e523c3498e0b1bee14842918a19281a190c6a286f903d20c6491d8a009433286c3218a18937b26f4a928a0f09d22852a92c4e509ce286aa8fc4b91bd5547609583670591523e6fb951f2a4a07dc37c87070b0a5474a9583030c62523aa95d5251a8a1be438391b91a3e0b346b4836d0d32279aa92cd450df214840f487070a4654944de8d690522305c0d18c61250200fc34c80210046007493a91fb2a5348ec4f3551f9bee547c6a295251ad21be40f48291182e54a463081a30c96270c18c923b137154a60fb86f90e0e4a0434c812b06de549e18189e6aa4b0b641668c612a47540c68f551f8e021be4a8f86dcaa4312646d3551f86e20dac6a281f70e0e192c32489e72a3a0c0c0a182c8aa3b07a40f8951b8392546614881ca8537035c14d4b5f860a0b12533c7010df218fc36b4a6194c214942918b5f09ca299a530c5250a46138c2748a60a4e749cc0a055178986545640d87daaa271d743a855118086469aa87c70b0df2185c2928a0aaa1b084c38f86a109c60d6ca28935da6ba1b1aa85c58b0086542614b823caa0f149429186210c46301ca82c12d0905540e0959280aa030eac91b54ff97fa4b6c5ee54fd8d6e06541a354fb8baa53e62be94c6a8434b2c33d49bd937a50844df469b8e461a6aa7bd3c90b5153d62bc94b4933f267c4d154f3897a11b2a78c04b047953be2ca94dea9db1f0c19c475f8eda1d7aa75c7290d221c1430a54e988da00341df5229a45217baa73c0f929cb021c05554e3874a048c0418736a9c3162c021823ca9bf0bcc12c54dd8d5a1b62a6dc58b27fd53662c485aaa9af1e4439d54d585e60b1aa11c66b2845534e1e8805307c1534613f81910681) (ReplayFast.packedGroup 6 0xe6c6b2834716820d345934b7d8a462dba49fc6f90a4214940f481f116ea2d9c49f817b1682032c109871f039a287c1a5814d0976285618b8a0982e64c141c5493f96fa29da313cc6d14ed154e62d8c67000e2f5c385870103f61be40f48291051a030c62186dd18620a9430b839b0d8a11965a08af9055626c2003c4650aa6001c4fc8c2d019a35a46244465819a154c2ba800713f211942438a09127e0334003855308ca189c50a89f9091631346674c6182da5112626c57500620ed43ed91cd0ce216ba50ac0cd1ad2154a504c5511b4e2822313c4870c4e3764311848b1be928262438c611b09189e243857513f2189c49fccb914c2361411285d7074a48a2313c9f919820e7c2ba82250bae0ec43ec878d0aaf162c2c48a148a974f2494b4465819a27e45048465197200c42ba85250a4e0ed43ed91cd281251a42c58cbb25b631ba232ca09019a15d411284650aae152c31084cb0c4e347c6c246278a9615d4018940888cb282406685750e021be43838d910dae1a4449f8c4d0c4e119249fc5d7044a15d45308d8b1b3a1afc49f91109b23175c11285751b22132c6b48da29a3f347c42385aa9b4f15d401894c69b23175c112857513f21c3c38581fb03ee1c1c29185270ace15ac31786310806006c92f8da31b4e162c2c48d909b4f0e7c2eb82250aea4f6a6d1cd8514c20e949ec4d91990e0a948fe4c4d873e175c112878b076128264fc80cd189a19c46608d871bca22261cf8a09111131364fc80cd189a33046b48d86989b033433b857513f231342c28d91197232b41d694770fb631bc8e691ca9b231614066866f0aea08942eb8d910996194435d85f310a2215c3f083ad1b0a29841d28d1e9b2307ec4fc870b054a1c3c0fb87070a46149c2b386210ad618c4201801b23fa497c6c88d69806235a26c8c5751aee29846728c8507420a5c3d04d698bae331e2ba94c6989b15d46ce8ccf00620ed42eb94c49797486c2f74553819a154c3d5c5791b2d154e2a980311b2d156614b87aa8aa7033400385530fb6473463385590b56365c4fc8ccb010a2f2c6638e1097974bcc6f886771a9609a467d8c4d1795331e6638d968ab31494293858b0b1215626a2c7e30ec6520a68fc5d723ae1e342a086290c460cc468688211b3931b65b78b7d89ca2dd22a9c3b51b2d00260958146800f4df45be8553019a00c42438d971b0a15d40188009000e35f453085d50bde21443c68c618c4631b22a9c0cd0aa631842bb8d97076a331e3ed91cd1be214942938671252e51a42c58558993f10641de4c61a6fa2df42a98c6098db122c6ce4c6189163842626c579182f03e49b2455396fa4df42a9848b1b8a53ec6ce4553819a305c2ba85490aa617546be8db9076219c49e54c17a6fa2df40668575090e305c6d98d7d074a53141d84c178e0e18fc37c937d16fa1a443858617019a121c1d194fb0aea36145308d870c4619c42f78851126e1e321c7c2130e3e0e3c91a92d6978b4e540824b7d9892319c6278b63806253ea582c5250a4e162c2c48c2925b63132534ca690ce619c469f4a699bea19dc6a74a638aa21524a744a618a4a149c2c5858914b7321496d8d7694374b6c1ef4a158a4a149c64792db1b45189e2bc854b0b16162427880310a4a149c1da87df10b6191435f8559993a4b6c6d544f18a4a149c65092db1b5d132e29285232a09119629285270b16162464992db1b49106e292852725b6324c1ea804317810cee0188231815e057e3b193ce81ab04ac16440d38cde4a5a066c33b01aa16140af80cd18c237ac0b581691a8a05945e240cd819a36440698c1700620cec06a84890916377c6fb8deb075e1f643f187df10121d8c41680af09da003c25d846a82bf03346c880d3182e00c419d819902be318424492811bbe04ac68f83af25fa51520afc13f01a9033619d80d502be37dc2458c61027e03320b2c269262503366c880d3182e00c406683af0fc61d8c636415f9b22034c60b8031019a0ebc3f18763010e0cec2648ddf091231840d180ae819b36440698c1700620cec6e089f9198e02140668ddf091212146308df703460ebc3f18763015d03360698c171b8227e46638085044a3644018839f067603545be8517046237dc2458c611bd605940af81211c0a498c3ec87e30e6e1d8c0428031242602bc05581830d4a21bc06691fe8463034c60b89f9198e02146c88031075e1f8c3b18e050afa175c05784e723d106fea37876524c5034e6f581bf1bee14440df8df70a1e0cec06a81bf1bee122c6308d9104621f64702857d090a377c1cf870b0df2148429285230a4e10242058dc10c2a175406984bb093228546d3858725b63264111878d08ca04fc53440d38a42364411887d910120cec2458c61090a377c090803301aa2df4292846b0996106c069813f14c5106e2928527027e296a069c121101211b42ac846b0a4a145c0698b668463364419d848b0fae31820dfc33b0a46149ca0c87d9101208c40df841b091200ec6ef84991b4e54ac0a3441b89c214942918c61091e0eac91b8d1f05220b4c6b441bf81aa08c425d94190fbe20b427081e903e206642789519037e54c2118d4190fb22024118803b0836051c0df862688370cec2448ddf023a04ac20d46279c0a138438086f90a4214946b486dd0d8a2d8c0658a6087cb1b142eb857d0be5)) (q (ReplayFast.packedGroup 6 0x6a2a7bd1d70f5d53d607c949ea9d3037c30754c5a5ae48d441753798e3e4de44175495a54a019aa45c21b24755206018947b8b164e12a3ac045293d4cee100933a96bb2d7429b54698eba1e4a058c6570cfd02b605880030159512e9168874a87b4b2c29b543b81ba0a82a19c02d00865384a0cca6700cd502610a81c6a7b71524a3c51dd8b1616a4423884d238a1f848ee83b4a79f00c49e5d4f707694ed62c59394a733003c0574a6185e62984a6f5395a9ee37d29c8c5610aba0bcca6f801d05954e162bc9408a6df12f4a4a5369a526512a9b2c20d27211f261ad87c8a3f715bc8fd4ddf8cc6377a9abc5750b51108621e8420a64f081ca1940bd86aa02f26a0c2071a8131362728c4ca64715e4974469b87021a6a988c58b29e94c1601883b4a3d715f48f552378aea489264dc37d1935031e28880c6a453143c9884da782ae369a913c663270947f61ab943ca3d313fc9134e0b840a4dba702c20726d1326627f932287630e7c1d847af844a1eba417c71f105d324e2238c928a03148c2804a6994d232626fbc1e103da04626fac57910e937c60428deb8bae09d26f2c57f0769377e2b78159004a0f2c25a49a78cd6269a6ecc58f0b221c420bdc21702f5370627d8dc09ba3195c17744238a6a20dc2114dc188e636e60c584da9b67177c2014dab80ae07f26d3c2490609109606b85fb0849368e2c5823c9b3f09b49834d97a5e649642c183289b2318e41644d698a4e037c0fe4d4189ca14ca457c8af0ae1347e102820f0416250260ec4b918392036415880c99f7082410689aa85c70ad41714ccb86de4e6265dc6050ae1324e27a93b49917087c9ab4c6f8dee1bfc36b4c6d8e421a4262dc217073131360c08c4c989f081c0d64c4d840e06ba60ec71b283930366e289f9199d301e24c9466980314942918bfd8c5e120a5f0c263076e168c1ef855714d12ece3188650902750744098862960b16145824b7d8b0a00f4582c25d04592b5e00083b494b71584116476b8056522a131c2630af2296a131c263160a296c1d9c39f0ed60eca52dc5250a4e296a131c2630a4e149496d8a69990a168c003857900660ed43b5c7db239a15342d444f18276001a131cc8704c6157412f931284c7168ca478c870ed62f841318ad7000e155c16e84f08ed7523c6438c010aae0b5c278454d8b46161c2c585890a9a2c14a47876b000d098ea4782628ed7162c2c4854d160a161c643825f2626155c2b084f105ba0b7c16b8ad7180e2f822abc25f28b1153e24184908a9b155c2c4858b0a9a153c2c3876b17c22ecc643925f00823004015816905a6047c5be8c7f0e9a0a4439b828b14d202146374bb38b46149c29292db264d1dae03085890b16161c29285270b461dac56b8bfd09e218c450d81f70e0e321c182925f14c30074163476baa5a300409d84910aae07a4600858b0b1254b45d9812102d2161c38587010df207c42d1863114c20d2c3b5828d0736185c1a389fd069a27c23b5c34b005604ec0f481f114d2071c0d089b5028209743b58c870e9e2df2530c58b0b1230042c38a61180f1c2c0fd8c871ab20bcc16382c5003a0cf4152825a94c3155c0b4802b0a9a161c5be87570fc62982600c5a3000d2f86292852717c12ff62d182dd000d098e643826300a2537a5f0cd0f25b631da5d9c5250a4e322c96d8d9e96fb497c0208068960b14942938bb325b62e3256bc5250a4e34cc96d8c7a94d3149429394fe94c30ecc5304a67a38a1d3249bc03b0196051a493c225052e1eba349c5230a4e024c2014553989e27e46164007819a154c0038693160a31242bc8c670812313ca4092248d27154c24580cd000e154c20587ab124e1a4c49b85250a4e161c531d4d307b524de1d687db239a29a42d246938e161be42058615081203343d584870e0e365c5308d2f1b0a35f41d285d509161a4c6ce86730c4624dc9ec47ab8aea1eaa493c553000e249c20585250a4e0f84a6982690aba4962493c40b07b5001e2a98007019a1be43838bd7183a15d45318bfd0916308ca838691181a19c44934a63983a0334292852725b62f742ba8487180e0e942458bf91846541c533858b044615d43c6893f0baa2f844fc8c00924f16242438c07074a149460684990b4a249c42391df1012298c3c6493f844a15d4a3d4553800e033438086f90a4a07c42938553127e1aec36b86dd0b0a0a2c148943b17c230745f288210bae15d45f585ed10a2214c8e291cd15ae2fc45be8bdd25b652ac5fe4b7d8b160a5c174823a95af15d4148947723962f7249fc553000e1c2c38081fb0df214840f88523127e313465d8291051a185c152834716fa316c2c2882128ee31b46fd8c9d19f635b46658d23052e0ccc56b84e315b131b60f88701068e07ec38582a518da33d468d8d651986324c660c333052e2b6a636c1fb0e160a9429085230d8a337c63f8c6d196132ee38581fb0df214842918c11183a1afc3628c2317e616141459477054a2f8430b8be517ba31b614b8aef09c62bc262dce111bfe1b146b84c4d8df207a46268585247631b462d8bf11a96350414886c51a5131b637c87070d31316e0fb87070ca218c4a934c4d96fa308c7088dff0d8a0a446b84b7d96fa1afc3618c1d052235b25becc111bf61b041488d64927f001c38587010df207a40f8861716fa24fc6088291051a) (q (ReplayFast.packedGroup 6 0x2ce4b108a550a6604fcab3883482ef1384b1a961513de138431f806125ae20d43ba886702ee30740a4814b090a590c2598b06ac8709a412f8304ac831e24945d215092147e6b1a8b3915be58845888b411666146429b837d0d4619549454a0d841a47e24f7d55f14dd26ee25c8a0d13de02f44dd5555aaaa58fc50b84b9141558fe25f84bd16c158f609f95b8ac77165c1e8563988ae4ea2b14d5ff2c5158de06f8432ac07580c588835314a958d638d871d167158ce5b98a1d14ea573c5bc55378e3a54dab0fc57d29815526b0f9548aa3b5474a81561f8632587aa9cc71d2a7151d62be9474ac6311dc259562f826e12cab16c213040e08344dc562b86be2d0ab14cb412c4f0d7c52a56258bc20a227bfc1671efd588e10a80bf0229588659c820d13f9587e18b8a1ca98b1574a62561d8036004c12491bf00bd586e16990b4ac3343e47a682d72155585e4dc835f14015856102820b1381584e6d391fa8d0356b434051aba356244c18d88aa949f0d341ac835b149d584609f95b2ac1f27ec1008a52ac1b0534504560b8656097418355fb8c6257eab04c6ff0dee13e436e528fa51e165c1ef53a98186045a0d8c3592bba4ea40d855f585260d1414454c58abe183a637d4c5105e13843e88c6f10ce57d2b03c57d293d06a610283592bba4ea40d4560586b20d6c53c560386b258061a68a4aabff0d641ad8a76ab8b0d241ba458f8b1e5712047c63124e90236047808d03f9166631f86d88b1f163c2cc826eabfb123c24a862f0ca157ee9ee8490abf3056c9ee8306a4f749ec32855f789ee135aafac63f0cf957360f195ccabe704fc10087150c865752aebc6a109ce0604aeb559f8c861c6cacf51f389ca06048f955f183c60c0aaf7c14b0cae0834321952f01fe47e2ac6c4e92b1a4c9aaf6c8170fa502c60a580b0abd71bdc90755e98dfe1bdc36c55e789ee136a6dcc4fb1b71579625c95af141554ae0a586572a55578e2708492abc3102424a55df88760f82aeec20506b20e2aaedc211087a14daab6c3192ad957660a582e3056a0bb43d8555f827e0d64100838b0fa21f4c3ba877f2abd575e0d687818f024a72aeac14b0cae524aae9c1e309655746181830102ae095aae7c717027e13a4adc4741829a1d02ae6c1f30231572e37f84732846135c2cb83ef247d532618e94130c865322ae4c35301e54b2e9659592ab8f07841cd55c38e2a570aae2c25b04dd47be0f591eeab87081cadb55c1842a037c060844b02314ec609f82b502e64ec46e855bf87de135a058c0b102e556f601d8146ab7714440e755b786be56daadcc2010a6620d441987752482557eaaf8172ab6f13a4321959fab3e14caadac58f0b9956ce8fe835702fe02e265dc3c32b4518263048cba9b7311e46dc4a0984162822ad8c6f72af9282609f8359141156be23a84b2ab5b0eac1d384aeab57191c2b853dd875618ec2b84869863e4f741218868ab531bdc38295a78b961a62ad2c63b09211a060ac84b48cfb1a04372867cab4711d425755a188ea4812297c6430e3614bcacfc8351066219c42f867b0dd64a72acec6a103021b1c3c081acab3705349a655998a221052acbc7bd05dd56562c2918ea927524c33d555d827e5572ac9c4bf0e3614da176c7b905d90cde010801d01d50bb63e082ed052e0cda298c1d702c206ac9218530aaf704fc18d84bf0e3655ec977559182b60c1a0b8c13f06be3814274883510661dd4920817103ae313aaaec35f2ab950be38d864309d238141af942eab1f05340795365841a14dc4199241027e4bbc9b281d701f206a2968d2d10a6956369218532ab171c6c561558989762ac2ac3cefb0ce63bfa058c77710d602c2ac2c4f50a71560e0f084daab030acc956557f89d20d74a62557d88a64ce2abdc1d7237555e60a58dd08e77019c3a7873aa6171c7c985882eaaef19542545575a92a52aaab9d1e702b955c632b83150cfd1d063a08172aadf04cc0fe51298d8a1b04894556d86b253128e3c29729e2471c3d743c18b1a0f02ab5c75500cd47e625f871b02ee47e433d556982b60c12ab3c77502e947068eb8df08203470408054f18b1a53c2ab2c1e30969558e102835d10ed1f3e41187ceaac3087422d811883a704fc0b7417989c21b720bac17903a605d2aafc1d7035955762748e05248606c2aadc643027e3dc2aacc7170179555e96d924b054155565b98a1d09762d92a74c511082549b693694e8aaa7027420855518e3a4d32aa7d54f06360c3c4a2554f93120c344a9554d86362b0aaa5d54b06360c3c4f4554b961a0c3450e554993fa0c6c59f54e9a9d204629a6c20b2699551e90a8306aa8b275c56184bd155d550e02e8256aa834944036553f88a60f82a9ec4bf12a1541e0709506a3b3162ca7091d90b5150a638e820b285154ee597843d167154e61059537871621b433f54218c86508429b40a381462de2a9ac20d0a6220d43ba8173027e29d4a99ca412a5f083425f865702961c6ca97553189ee11cc246552f8a6e20d4a95c7750f7a219c6e8817305ae19eaa93c7150c8619eaa92c051009e0c1aa91c71b041a12fc29b552180ca1d543cf551fa43a498a3f6c7950fda2152a26c02d141d4ca625e9328a6f3084c9bc5429a85251341c5551981fe527a60cc02d1831541e04882a0a5df4bbc29b55058eae1f8c93154ff83ae) (ReplayFast.packedGroup 6 0xf2c7938025247e178404f5403acfa58844a8954f26be1bfc25f967b2c9d4d7e38d965b2c5a284c25f952b0fa2597299dc9850296258c09f966b02e61dc43dc957905660ad4956898ca64359fc9909554a66b2dcc53a817116f13c9e38289a31e4e4c8695f860e9e4f491c4d14a139426261a78ccf19052e3c9a52cc35306aa2962589c35b06aa2c4a914c32b04dd2c8e1af95d694130d7c59141b1827e06c22c7c32b0b1d02c6a0180b090db190c38a820f06325144436941c8163032c058922914112d865378b0b027e052c5b081730dd21dc4ae487b916425604abc52298dfe59ea5b0c14b027e1bfc37b95d502e618fc3b886db0f721384abc82d52675288618d871d1441142637f86f70a1127fe105820112bd02c60588a0913fe599c50b49ffa45256c406480bb0412588405889ff0e0a2d844988a6f16ea58fc0ac813f06be1df4aeb8b6896c302c4b1089ff063608245378b75027e0d7c38a86432be64dbcaeb8b0b16c22da427b95caa61f2d041558af8a453588405895b1135144961008b6f827e5912504c6f72c4202c4503d57d2cc127feb2f966716e502c6a0180b08b3306241b3834481631bdc2cc80b122491fe618d84bf0e3604fc98795b72bb256e45b784e12b7d02c637b859902f602c4294870506120c7c3fc8211141227fc21e89c1140a02ec0649229140e5552914c71b0dfe56dcb3d8a1e93ff1bdc2cc87f906120c7c504821102f602c429486ff0bee1c144ff89e31382555406780bb019259ec3408a1f076e0f0c2749677140927fe37b821102f61c6c29b883510ce27044f495b70cae287c33dc9ff0cf5282637b817b01621bfc5048b5d81fe10f45ae8a412bde59ec53b4b5d897e084438d813f02ea1dd441a8d410a661384b3a82110e3612fcadb813f0a3257645878b6f02964c84ae48b26941312fc108871b2a5e2904adb967b161d1fe62cc80b12c421fe44a84a0787861a024ffc63f24651fe618f83090dee05ec38d84bf041a59344b2898706de57a409f863f2ba9166605896212cb646b43fc8a07019616624f9c3551621166618d820d097e1c6c05086ff0dee1c145108a5513e604fc2cc8da713fe48a45ae45998dfe1bdc50995d505221662503c0cb2c42596c10680b1097e1c6c050899b140d1fe6065830901625884b2d84bf235a1c6c05086ff0dee1fe45048a2114aa27fc21e8b2f0a1e48a499a860893ff083425f871b0dfe1bdc9b289ff2af5288615596651475284eb368afe9413588405080b10612596c10684bf0e36281e4cc965d12ca1f4c09f8a0906b21dfca7f49ff89c20d2c36e47f98612596c10684bf0e361fe44f982ab147656dc57c49f38e362954adb8b408ff30c24b2d820d097e1c6cb34895f2b6e2672058c0b10142588437f953912a628744f289ff0c0258cc50387f92d0228823fcc6f702f6270c37f871706be02f470289f3106220cc1b087f924820e5c1cd9387189a0c7c0f083e326be284aa9cc0cb2a715a061b78619081649c2a9cd4032a7158ce21d8618aa7354e405086f72aba0c24892555d870e588437f87052cf608342948b7914ea0d7caae80a32c662d540f1967fa48e5552b3ed621135d59ee1b7850f24e154e6058962125c2597aa01c0b125c104060808534a3f727044f88a1f02fe13a43518781264d02c613580b10dee44961488396992b48144d140b1ac421724b2f80b118df0c6cb2d4b5d8e0a10f459791fb0c1105e638d865509722d72058d62104d61724b2f81792b6217242d1965b2cc212fc89292cb0e0a54e4065871b097e08246378a55027e02c457f4c6f8556500c51d835918dd05e6b10899b2b6258842e496612c421724b2d965f192a09ac4cc85c92cde168c38281790caa2684a9cc2612ad105e610684bf0dfe1bdc33f9539299221ac1a589b1107205e264ad6210b92597cb2d8c952cf356c4b304c958b9259bc2d18999041a12fc37f86f7130e195c64a952b29920d2c41a89b102f305e429951fb817603248fd499bacf2266c18d8948acf30c5c18c8952a15b3d5416990aca8070aac1078ad115f2500c51d5565aaca47b2a01c35d192b195c18995368783012c1e04983a806325418e83151305500ea01899aacef1c5c211567586de49c2637d53718de195c567567386b60d644b456718a061032b37c71d133159b61558ad0acd726b44a789852be6258a919c6ff0dee48cab34c9b12afe2592b33cc8b0816495aab3c6432acd599609f8a0903ae06a24d1c99f1346285c25c894aacc74b2c4d05661acc226a2965cae905562cca892c71b041a449432a80ff259619fa4ffc9ff05562792b30cb3905562bc2b2fc9af167e0aac57b565d933257744b2565b93fa254415589e28a9f13dc2a74cbb8e0a32ec3044aeb95ce2bcc25d8aea95cf12fc25e8ae6acb304b42465657a42a2084247405f878e017ab2ace7d01f23baab28c2930dfe5894b2895f4aca748ec7bfc1e306093a467488f7f222559461608024ac9f59344d753358dfe1bdc99a564d92ca26c4af98986ac972dcc5bc84e914e959264d589b309d2259ab23c62f24e9591615a95b2ac4301ecb1c561586a62c4aaecd5c316ad559e09f86a32bb10bb635182ed10c5501e5378b752be62c2a96bc6ff0dee0dcca0349ef84fe027a228c21d01be114408c41778dfe1bdc38286d90dba1384b1a806102ee))))) (q (q (q (ReplayFast.packedGroup 6 0x5549134f278d6647a21b5c36b2809385628d93b28ddf4fbc3774e13888a50024c4c989251935164c4928e9a8300cca7d4cfb8b2e15c264cc71b0a65325690e83ac989f00c45b0cd4507692d764cd86750cee429a593d5f924092c6e55f8aad097a2752584c3c3134d20ae0f584da832f20ac3ee409b813613540cb4a21801e02a24e8ca2113b212e44e84a21897e5622307c5832b6910a62cb84290c1d0fae04583ea940f01148d349f3aa1e51524d2c5d51ff110b6216923e934321d4016954092bb25744d04837906e4e1a4d1c3152ba92686b16960e933b06042728c4e9337416484e86732141264e0b48f4c93130e9c1ef497d874e0f724aed62d041608144df4959818610424a0c13709211fe613c818906ce0d1a3e1c0c32ac11e0e096863c8cf7381490f93608c0b0d3459445318e365082284c71b097250f460e41d7a61e57fcb1341ab9ba2075c19c419da5f24a7202fd35b00bd05de76d80f91cd105d61af899c81634854a1140a3809608fa02fc05f25ae017caf596210dee017c0bd965b01460824b2f9661097e4c3caa480b1017a567c271930f0dfe17dc0ba8b371b8232648fc843d165d05d6155886d15de370496540bd86b627ca058d6210dee017c0bd965b01465984b2f80b1261e5524af78a1306ce02f2051c05f25ae017cb1086f702f6597c4cd80a30dee05ec4d8965b0dfe12fc321966f13325324a868655134a37044d040bda35a1bfc0c48345057a0aeca0785e104fe1c14114822b004a46fc2b896430b2e587428891b28147483cb30405fac421bfc37b870500be028c18f839724760e741a5836106de07fc0f081e306060acc90a817502ee287450b871b23f603f44e089f1017a287a0bbc17714ea29dc5258a6f0c861a8c25f86e109c2138c26d8a6a82ef05dc09f819d16422dd4ad995d709c2136c5b4419d86361c6c25f936501fa10f43fc4177827e2c943028b7882eb32540ba8a1d1282251c4aa8a170c861a8c27486e082eb05dc0ba89b10ee226a20bbc96712d2258c18d959f09c2138c26d896082eb26444d996492c21028e051805f2c420674b2d867b14aa597c0ba96212cb604fcb2f831b0a1205dc1a583692cc614c4588417594aa04fc18d96612c6a12fc0ba8b3703564d9421d843d28022cba0d5c34b2c1105d610484e50302350441a88330eea49040ba80f9035519eeb10965b2cbe028c02f819d06361c741558a3b05da4b2c33d966102ef14241b481768cf70d6438e831b097e4d9407e8a208a631474ac7419dac42596c05182092cbe017c18d930f2c521c54321819d14aa04fcaeb936f166e4f14965419d8e2a0c6c10482ab147604fc17695d725964f1457740a3ac42017c05189652c42597cb2d966f1336266417689a1033a05da176c4bd2c1906764cc83692c1214244d2966109ca12fcab6417782b61c1490292152c164842051d6212cb627fcb2f966f00be26c44cd864312ca58a409f95d726de26949e289a080bf58842fb805f069605dc1b0836f033a028c17689e906f6195c18789c113e2287c15a86a30e2a14c2176c2090cf62904587813f0ee2575c58582ed16111dc618d84bf2b9d19ee2fb837b062a195c33d8a7714961c5415a86a32af21eec3de87c31082076c19c467b862a082409f821f164e57bcaeb8b2105da2c6a10fc13f02960c5415a817f2b9255e437694ed0f75028e50e8b0d04120e1c53a80a3164a2de409f821f056a1816b2595b2833b06744a84531a3fa1f143e187bd10fe07746e8419d833a261a176c4f3191506760ce954f0dee0bb425f957d135a26344b1956712f90bb60a5819d0cae553c298895912d22574a9382b505d914c6af985308a6f138464545318402052c9d88992833b28744c48967132226cc100813f056a56cc2708c8b2c9105de02f834b2c42597cb2d8a130a6e06741b48177097e12f4b308531259505de104814b062a05dc52a813f02e61dc43dc9579056a2c420cec5372c42596cb2f8a1300be0d2c37b819d0b1f12fc503419d841206740bb8b408a6f5884b2d8a132cbe0c549af96788a63141437b87050a7214f40f184b507a60f2c1ea858e80bf56c402f419d8e2a195c18a94c92be629520bbc657062a54dc2d1814b062a5544a148061045e48a202fc6f700be0c241cb89e680bf33ec4d1822b0162588402f9661142e1bdc1cd81e3052617845378af112622c2c1be80cf0cae052c0bb9555257e32ec3074177827e1bdc1cd81e10412501c5b0817324661dcc3ba863f0f66524c17286e9033a1e0a02fccfb134608ac11480b12c421bdc0bb965b072e0e6c134825d03c2078c0f2853101fa03fc21e8e1b1c2622d44f189c1140a0d4c14b86050c12017c4f88e1504fe5942298c6f72cb60e6c0f182110e0a0a4c2f088b5138227a432b85312bca19ecaaa45318e3614dcae188350a62287a33dd2bf0ae114c6433867a82ef268c67d86ff02ee2d741089593106a1dd425f86ff2a5e54cc09f95c302ea05cc58780f92cea1384298417799f612fc4d180b12c42284c195952f2bde4a140bb930e99f7268c05896210dfe1bdc382965f143a33ec5b9839707360c240f1955d01f203f414985e126422dcc99a8b0d2cea052c2709534934708a405896210dee1c14aa7967d2806598450b896311320e6c10081e103c6079499d89a3096612d423b85970786) (ReplayFast.packedGroup 6 0x48b443044798242047c23c45178c4a188c23ccd1b2a5a376a21fc9d7027e28ca0d5c30f056a1a8c32181ab0f620b820d5c7b90f8206aa0eec4e9040e1b820edc1e32475075632f84ae832b1934ad5414f832a053c281851f0ef6146c21d8195169a14e20a7c43b032a053c0ee85630b0207540f081e308f214e40ed86f50de6137421f847f096a10541f083cb2ac111e627a819483ab10ec0ea819483bb10ec0ca81dd03aa078c95f843f887606543bd851f0a3a11e20eec43b032a053c0ee862d0c5e13ccac1853a83bb10ec0ca81dd075607540f086af0ae213cc43941dd83aa078427981db89b61bcc29c41d589e614ea0cac77b029e147c28e8519168e10fcad18a5d03ba0f24adb85a30a3e146c28c8b4b0a3a2d1c31f81db03aa1ba423992051606280c0ca86490c8e48fc5a98b5103d604fc1af867923e221ac27093e4832b146428f89190ae214745a3851b169611cc9028b030b461abc31f86ed0dd22a9c28b8b510cf2218c43287b910be48a41598b7b032a0ad458b4b7b92321abc26f84db2572138427c834916a62c5c1ab86c68a2f11cc28b865f0d1a1df45bd81eb0d12177c26f4193832656faadbc51d0a32147c3bd8b470a362d2c23981dd0796246421d83e12b72064c0c78025006e56daadcc51d0a32147c3bd8b470a362d2c239843f123207741e486af2bcd558601a9560954f0c2418a8311154e2d4459694178cbe1dde396869883bb1dec28f851b0a322d2c21d83db07ba018428e8b47134e2c0c2d1814f0c7e07540ee86e914062a9ca0b865f16a219e4435877702de11cc09d95b789ee123aa0bc51f0a3214745a3851b282e2d2a553c315154d56d61b69380ab471dec28f851b0a322d2c27f80cb2b0b10ec20a53e1832e13b29ebd1df07712d6e9eb86c68ef72d6c3bd843b09ee4f828d4c21b07292d6e3bd851b0a3a146421d8b5b287a2d625adc51d0ef61cbc28d8b5b0ef610eca1e477bab0a1dec0a7843b235156163bd83c30ef6489cac2877b2b46146c28c95b72b6a24b421d8609086e07cc1f8950f0ae156de0a7843b0b020f6aadac43b0819568e3bd843b08670fbc1e184328ef7568cac285190a3a146c5ac843b0ef5316e1908c5aab47561428e85190a3613dc5ac55858a0656128d4c4852351561621d85388d6f065435b834483630c5c0d852478cbe491a8d4c3c32b690ff61d491a8829f10ecad1814f2b0a0ff40a795a308761bd4279877d03c614eaa1ec6f70dea50f226ac5c50c390ff621d814f2b46147c28e83fd08f313cc29c872f16910ff60a78c932b45053e0a795b72b45053eadc95a3087e145c21d83ab029e0f7423d84790c1210c421b83fd09aa13440f281f924ce12520a7c3ab2b72568c21f843b078a1abc23c86090ae20fec3cb81ed029d56fe0c78024954f2a9c2e58b50aa63146428f851d2a622d1aadcc51f0a3214745a395312b4556de27b848cab5f0fd4afb55a38a3e146c28e85190876568cad78b5916965504adac4b1095e07cc3828436ab631cacabe55afab46140c24655a3ab46147428d95af2afa1cbc5ad55af8a3e568cad783c30a3655f45a6c72f169956be9f381e3096a1bd4abe55a38a32146c28f8b4b0a3a2d641d5843f0876550465d843703e6543c92387050cc610c48d4c3f10ae110ce21884330dfe46a20bec19502f91abe35786b30ae1564e06f8436ab1f4d5c2a485eeab03147c28d9580aaeb1cac29c55418a3e146c28e851916b20f0c5a54853852a3202401d54f2a8213aa21fd5750b06363c28f85191b2a10fc403884d1006214ca3c854926ad56261e183dcab031fa48ef87f30fb20fa4abcc003076955de2438c04aaeb15cc28f8519075a1f6c401843eaad3014c1ed55678a3614743118468901b146c28e862309d6203423444eb8a361464275556181260092aaec091004913ae35f84eaaaa3202440c554f8a3e146c2ea83e698eb147c28e8c74aa8f207426155438a361474090846aaa8347844145539808a0eea9c3c515270d54de3938396aa6b17541f655338052019aa4ec58b00861f64a4e952ba38a4ffaa93d313265f1574997530b84264c2a2ddc3830cc21c422d8c5bb0b6215c2a87c667096953fe31c82c4817305fc05c93608c6f18dc3198710a9db110c402c8050fb918ae316862b0e2153260a1814525b134fe39488489a7b34fc69e81fca3b71f443e98815107250a4aed94ab23b6218232dc65d0cb615c2082c20f020919fe32a84bd0cfd522e32f8690a8a3197ca1ec3c3248e1d9e0f98436820b1d9c0825429829a12f4abb54218e5a522aa0ec5b50b7e1a9a36bc7210dad48ae18e922a80db197c25a406b80da00040355407950225c41558aa0a80b166c3885403a1420b5482154018e5614f29fbc02525b2014415353b38752104a5fec49517fa123a9d8c50b04324fda9c3c3730dbd4d761ad871926ba504a9b2c5b30b7a1a9a9afc50f0dbd4d260ad89a7240a47a4aa3533b8c9631b23d2c6ff0de6186a14dc29b270e1ffc3d2533597c20332990c72b23d94c3e02285752ae933ee1d38cfa952328a4552835715214be61a88a76a5af1c5c5a04b6996d22dd42738a6ea51f00ac1da528d8af24c124ffc20913fd48fe33195aea4530c54abc52278cc6568a90fc5fb269148760168de4a3f71cac3c74db98d5e36e28fcc66b2ad147a62cf9542a35b)) (q (ReplayFast.packedGroup 6 0xf24ad085709bcf07941534de3aa7a26a26edcfc9052e406a240c3a7079205542404dd7a2423f246e6c57923b9120625984810ae136f62bc8db58b164f2a2a7c54f0929369628184149b331bd4ae94d938fb61f748e6921b2b1d057e2bc80fd02bd363607e8f029b17014c1d38187281201f26c0c0fd1af300c404280ab0eb21d8c8eb87e304ea15141da4d738062145c0554d5fa3d22c0497f921125b5345621e8a0499df48549084ce18c0258ea65ec65f09650306060931698ab0654a454c258cd656422a5c54b1be9302614086b5069129f613e91ce8f53162ca5a479b82da52423c8c04318f1169e53e92da86271e6c3d482ae8477162c2ba8237052e1e6c3c891cd0f5208ec2d3831329752eee14b8a808ef700a43bd4a45aa8e1faa008c3a5008a1264008881108d927ce0a59499245117ce2f987f724f106be0bf8357035d02c605892108c4b49dc3284237852e37c20f7c1ef0dd108d60d28231949e296452241ef9bda0e041c186251be607bca328d1483df18946f9825303ea07e40f381ef046232f411a82370f361e442c2803d0522357c166822d1a7a09ac1348cef1bce542c5dd4237846a08c465e8d730bae094c19994cb04e508d66048031046232f42be823503320a4c129838106fe0dd435d8e0719de214414b91c0846b094ca37875923ae532c6f84231846200c41468c08846308d46af86251be615f40fa81f903ce07bc118828d18124bcc6778237059a34f211bc25304d22eec02194f4846308d46af8385070251f46da8c55051a15f46048087034208c211ac385070251f43128df3051e08d461286d5082508d63128df3070a0e04a3e8db504a6088c14789f318aa17542be823519c2375c0f381ef090a072211ac385070251f44f98c55023e0a3c604834b0c4a37cc12984130daa30946c08237046a35e26c0c385070251f46da8087006215f41cf825304464f4a6bcc4e107020e0c1c2837f15922b54565850b0d462b3c10986e0984b0e041bf837493e736d43128df3290e378c2448dd7099227ca312c57d073e0e041c28c25197a51f46da85d5051a30241d887d90c4a315416f828b1abd18961298223007e52f468a86250f1a162c6f3858303ea07e40f381ef05a208b41358d3c984b30946bc8d811bad309662a82d7184a34526bccd8b1af230226c5c889090e378a6bcc57d04a635e4428885719de475c3f0829723a60ed26c0cc251a2a18942be8253024a36041da83b1181233bc14b91d323ae21446bc4d818bae15f41cf825304461f643ee91d70f1a486c6bc8c09010a37c411a80310e6d35e62eb91d11ae70a446af4c258bae15f41cf8253044652f46128bcd18aa375c01880850762048431187d90e6e475c3c682351be135961b7839a9aa30ad48554d2b8a4a4e2268dca1d26b6276233dd36102fe19ec3e3843b0efe046405093268f8703743e1433582fe0cd2684c5c90c2d33d610b95b488f7056c3359211060e090c197418f831e11ec26c4ce1873e4ba4314878a99873fcc81d8333209901d638c818109ce01d265ac665065e0c12375c5352756133a19cc6eb0671316e3988396988b0dbca9b4c1d86aa06aa608c72d18b52fd637f870b0dee37640ec4bc186422eae33086988b8316dc2e0857096f755cc0fe40a98eca02a25a6c57d0af215fc8d2415f82be02b2553c5650abe173253ed2051601280e4d391e923f121663308302847b535c11e46e984a60e041c1838519c2216465a86e914062fd45e68d09154e0a446a88333159229f4174826b1a552a9e5018bcd1a12338442c86e907021c3437d8383070a185c56d82b515a1280e42c8cb51b2633843748df10f361e4412994f11ae6216465a8d9319c21ba46f891d710a2175ca3c8d8d07ae216465a8d9319c21ba46f8879f0ec252840508bab295e483242ccce1051a2fd442c80f917560a2c6a88a031a122dec1698c4494bb00bc0d080ae90b30e141c0947d1af2364c1468bf50baa0a2c6a88a031a122a9ca578a5d29ca36643b1885923a12a9e553828b1aa22d345bdcb7b05aa36625bdd2f304d20b346954b4d870a0e04a3e8d791b260a345fa85d5188a00bca72876310b217ba553cd930af615d46cc8d8d297e34246cf8a5d870a0e04a3e8d79051a2fd4a5083a304a6088c5d594af008653943ac8737024a047c6c084891889280ea5f94bd1b320b7c6224873804200540a346e984a60a5c65a461d8416083c4a74479897e1f4443388150eea0c7438d9429029a19fc60e941f0aee01148ed441b883611e438586f908761874278870103d207c4374828d052235941a3839b0396580a374d5850835177601883ae8a2f1d941d744799bf6362c2be84791822145c3ee921b051a486466145179b1615f443a8d9f178111e620d843b27c5106e6e68d8b0dd203342bc800700660ed43ee921b0fb221cc6de847918220a34661808b083511e66c586e9019a15e40038033076a1f7490d887326f9106e6c586e9000e00cc23c80cd0a9a15e41cf82250bba1cdc3c6841b0a2e36946ff804b266921ce6c586e9019a15e44fc8cc3243237ea435c22510cb021439b46e99bf61ba46de8d8b1b3e2f042be85d510c721d43ee921b0afa17ba42fc30d14251ba66c58d9f178200b44fc8407198630446fd80850afa1ba4376477b81f24c3a376c7a310e91ba607c8cf48cf3) (q (ReplayFast.packedGroup 6 0x2c82400c4bf14ea2c945aa955916f11dde92b861912a2285c3bb8a1d100255541e18155247e281421e91170ce2446c2c28c450ca12006889910301fa375c76e828d1bb51dde1d3882e8c6b495c30c83a70eee27ac4078a170c6a1a5c93f942d0e5a18fc2c28217072e1a644e0834b06c21c142cd865f0cb6311414583d10bd20fec5698a1e8c6b00841d38a1d2a9647e443488012696017c15d86350dea166c1cb923b07a20d2c0f282170f2e08ac62289c10ae2287c1fd864315a750540ee480f93d6008430c83a7101e552c8fc886910024d2c02f812b05761bd42cd923b07a2079410b879728fa0c6c53a8af7027e3c62407c3a70d2e49fc3968ad30b0a0e5c34c849705161c142cd880e95ff19849a549eba4ae18644f58aff1b1a0c343968bc116152bfe30c84bb1b1a2b4e3968bc10d32197c1868b0693d7495c30c8a171b1a084434b942d0e5a18fc10b839713820d2c1b0836f13e2287c351817f2ab213a438b89d181fa2d6a417c69724fe1cb42c283970d320a2c382859b0cbe203e32d83d107e217a235cc30d15a50be601c805300f9041e029803904d201f408383d50d720be2086ca6f13822954532814d09764d3205cc0b916822d9c5ba8a1f0976557a05cc0b916322c844e889f0811b014c2cf925f01ba0e1401c83a7021a02340fe8025026a169c14692fe8d7349541489265051a1bdc98a42f984d21ae458082f9020e0ffc01c83d507ae186402983a7065e4cc48fd8c6d0d221bdc0529315051620bc375826906120f541eb8619101e2af45578ac51466274625d95ce905f11dc90246b9820e03741ff826907ae50ec153828b0e0a1bdc3489265065d041e1348107262511fe4e88b1a820f09a401c805300fa157413491e9012200841ff803907aa014c1d38107064e0cbc1c191bf0cc247044a08306820f086c1bf80530aba497c13491e9012200841ff803907aa0f5c1d389eb08fe1bd43968393275e0cb41498307020e55ba23fcccb043615741cd829106c21ae423f83d10cbe19ac19646b9905e046410a821b06ea0a4a23fc37f0aba497c01080170c320e9c34893af08fe1ae441791e709211ae6417813088ff157492f85610abe0f44a6284b30e2211fc35c49eb84d24c4c2af855d012200841ea8053051a0a2c4f595cd1bee499492a821b0232037c37a86f307a258bcafa49eb80a6024400b807c905f10bc208480f84d20f541eb861907fe005c4078a33270e2b141aa835b15322a840bd86f3235e503c095828d1b15203e1af835306b22b1454c8aa1100f1c9ca6e48018042005c9a247fd93d20c5c57f46f185d208fa212c031076a1f6c8e685a90b5e162c6c984251fd11bae03d89d687ef15e46c99304816b166c32f83d081230fdc04880b50a5b15e46c983ac888715e41d643f7816a02442bc83f71fd21094a5885ae884b19dc3388fcd07fe3fba1fbc0b501220bae2bc80e58b1652ca048c3d500a60e9c04880e5205e0bac1fb40e581223f9414b80b507aa45f41eb861900a60e9c01c8025084a3bd407e80e5150201ec4bf4425874e014c01c80251fca162c8c383d507ae1864ab0950722e62a0413491070cee16b4a7b884687ef00e4aa9802485d7014c1d380352ab9024617580b50aea1bac2c585a91096486c02983a700720244012809d246e45c2175c0b50dd615d42c585a9108e475c8e282af012240aa157c2970bae368c0058274812302d42ba86eb0b1616a4425921b108e475c1ea8053076e0e9c01c802500fe0abcab08091101e48dc17583f6855f15d42c585a91096486c42391d7055e3bc411b9029013a48948b742af80fe554c2ba858b0b52212c90d9237109e1eb442688070ec2211c8e282af28f10bae14b8274855f053c2e985d10bae3adc65980fd0be211040558443055e0ac40568425000214b41ae88010ffa08fc3ea86f105d620ba375c57500a60e9c7f08039004a1bac2d7884b243648dc7ee809d1f3a1fee2eb94788dd719dc3388fc31fce0ffe134945887ef00d402983a72ac20094048902681cb4b6413d82a0816b02d41d38053007200941ea83d70c3203944b880bb082210541f983f70a1e0f8c27085110a062aa455b8ac514662af40c086a104061c5c21e86ea81cb0f5c1ea83a700a600e401280b501ca09a405d83a7004a01fc1ff9105222e3b8407e87a3876200c43d143ff8c321ddc6b986190eee08ac1d380251b1a1fec1ff91f92b52029442fc85f2cb50ffe93f83ff0d321cac4f59661259612ecb2d43ff874e1c142cd865b07a20a0c1ff85e89b1b552c8fc955524ae55226b9cd8d23291fee11583a7285a1cb40f081e5072e1a64145859b0cbe196c04f83ff07a11dde4a8830d06360c5c4c389af133219843bb40e580fe18648c5919701ca09a489587fb1e1a03f46b947fb852202dcade916705b23e4a072cfed12e203f478680912a0e2eec81b40b5874e00e406d807b00a600941ea83d70c320edc94d80b5146625641f1809d01ca2a0420a83f307ee2aa455b842509c2143c3fd8ac5104649128edc3d10aca100a8e0c3a7238204b409481270256476c196832f184a086c6b483d0a3bb03f40d080aca3b732f41e88d6904360c9c3308306a3834a0406d929a8ecb00c41da87651bf537fe1d382a325fe0a8453e87052c76120496c4dfb806237ce07e948294fb15ac53e4ded874e) (ReplayFast.packedGroup 6 0x10648a640c18332140c5b3401f82a203a4060801f01ba4c0c48840dd81ba1f0c07440dd81d203040a8801f11f2245446183a9121e556421d8958803f008c00c8147003e4e6c465821b07361bdc98a82710ade158c396865124de4e6c9d181af01ba24d4499955b116506be1af8353120d03769d180dd120e24143b888a881bb086c06e867b1279007e9d1821b003e15a40d7942d247a096496a943b051e495421d8461120622fa0d7c56f0ac6194400c8023028e4b020a8c0e90752143c22b840c818303a410a80dd018103a60d78dff02a20de428888cb071a03a4301931919ea231446488bf087a22846b985c711990de60a881af1bfe1f1c1bc84b710d249ac45f44b7a4d623021bcc563274603a4270838d06f20064434822c86f3230447b88e9042e4d640bd836d19ea0d541ca88f10e5a362c18488f5097e14ba0a8c1af1bfe0e3427080e9074e0eac101888d27460544449889d0e8223b4474851f01a20d5409f837902fe1a8c0d687790efe1d2443d8149029a4a7447788f50cbe12da3a0c56f00460b2410180e9074e0eaca118869144e236446988d111aa0c6c25e851f01a20de40bf813f0e81227647b886911b5224e0a893a3071a03a44494899897e12ec48e8bc1122d224e011856f05ce0b2c0cc8893123e241c28f88ce9127080c270889311f6147c068835f0f0a060427b88fe8f0b052c1bd878527f5224e10184e116dd05461c680e902a203444564151871a05443e3c8a710d206ae2b180190459054607481ab274605440bf88a88357147c4564151a7460dec10188bd11520d5c0a881df0f8e36320a8c56f0ac615b42b483a7075605240a888af096e197c0d588b691231c14151488f874e0eac258488d8a1e37fa1c6c38d0a0622621c6c01f0ad20e9c1d5838d111a081c44d8731111e4b8c2d18891113e31141b78309270207948de826504b2508c190889702f22272448c731111e4e8caac8892911f10ec424438d911e3c3444e889b0e6249ac1c692dd1122227a786c72d02f522461a588910356224a447c869111d37fe0d78b6724d637fa75bc93b0e3624c26ffc2171bfe50b46f34dff99ea235a6f3c56f0ac60eac328848c86e3085c1b892aa9baf0dbc36f4b67804600641d58b669b1b0ad48fe4d8b887a246a6b9c3152a5d240e49e89032ab224c26afc6f30735332e25d88a0919f0ad44678023003222f40a3814b027e0c34ae48f2c99671c9c1b295c725592f0632f95ac91d70e9c1d586570caa23aca11890a835f24441d481af16e7115420641af8a2213840748909112a24445b9890f087a08444618bc110924e9c3898915035e14d25e0c45512212dce2818459075210325b3c147091d06be419924109d20ea41d581af08212d96287840c9683143c20941af814206bc47c817d121a0d7c626460d8c7e4b02074c60d01d12cfe47c86a102fa2432074c3a7075203a421c4b398c0210c2599c18b27dd2c9e2248430944f0c84330830303c648f2402d2fd08dd1106402844093df06444f74a25944e28dc60e8a249643081c27292d0963717ec2114b19862e0c3454346ef89ee1bba583c35f0ee12bfe6f3839a95a70f243358b26821b2a8c54d8351158d02e6b0180b902192aa6379863c8167061c10a81fd023202cc8df4a0b8cc250fa1a7c34f25f127b62af948c90032aa421e8abc8fef1ab4b3a478f92ca0aac51d4777984a1bae09b92048cb3079437b82a48c6b48643fb87ae85f7055465e42f9812a025c2f4421d8e0a1bdc34c410786da4a62048c72d1781023617c83d507ae186437582f900f6041c1ea83d70c3218d498985850bd61a5c04680911586551425f8155157a1e3c23b86f5096502361eb807b2626161434b85eb07aa18648f48b0101ba02346af9211051a555410e8118811b01ec1ea91e92662037458083d72626161434b85eb0abe186417d9503011a046410e9555082a104427b84910786100c90a827b06624a2409f8a75097e29ba31ac07b07ae4c4c2c286972a99163e500835513d90be631a82f904be0244010810700720f541eb861900a60e9c3bb858f23f24d2c2cd83d127da597cb2d9663063612f4400458f8eee0f541eb86192a96200417c83d507ae18643bb863504be024401c8053074e19641e48a050dea1c14331858f054608ac9b5458f8eee18d41ea83d70c32597c2c7965a8cb3555411586591416596a32cd55515a6597c4d78b3f161a2d946ff820904f22c949a7865916f12b4e25e9663141737fc1468da4940b0554b1847778c6a0be412f80910042041c01c83d507ae186402983a715fe1ff44008777105f055423b8cbc8ffb1ff4186830b13f9200608383d713d51dde34b85850c320e9c3bb93210e56079434c87050b36196c1e883f10f2d1dde34b8585074e1ddc9f68dff14fa56a41e8828b04f2196c2b3869927aa1c84162882f1666282c18b8800905f20bc25d895113fa27c44f48a1f04221962417cb390c3a2c2c5ba8659164120065998b0716320ad41a690aa8eef5984b2d84bb2cc518d608383d700a60e9c417863507ae0f5492b86190eee555231ac05307ae0f5401c810705f2097c048863513d51dde17c825f020e47e41e1805307ae0f5401c80910c6a1ddc92b8619100227ae88191230a5a4482400cc4502aa11dc25986f5072e05ec1b08801101f2dcc5858b75183a)))) (q (q (ReplayFast.packedGroup 6 0x6f4491892b0e2e05f44638207003e237c09180a109c215bc2b1856d0ad2225c067840b09ee249406e8921122e060421e88af237605a408041bd835a0304b33812282fb048c0de81c1038a06b406092c102fa0e9c3968399064a1a341ef83db021e4ada0d6c123035a07041f684e109f64b0431f873e87db144c0d6c7c3118e15b42b485630ade22bc10581230142138438c81b082fb15bc2b181c10a2620c2091c835024612e433784b70935048e41a852902460fb425b867a824712dc41a8123107e0eac1d4856f00460b240be82c70ac600641168323141606642b18019045a12dc41a852900460e9c94092c10c7e06b425d8741117a06142e584cc835b15bc2b1856d0ad217644574123833212dc21288350046048c4319281258218fc32581ad09761766495835f0bb106b60118199250215bc2b1856d0ad20e9c1d588af113606b416790b9093242da091c4b7106a20fc09184b7084a20d444e860d125612ec45e460d906a109425b819900460d7c44a84bb250218342ec489d8e42192ca6e489b8332008c94092c106be192c45e48958ac6006411683a7112a09a413583de824720d41038199096e1094270856f0046158c2b6856910c64a04960863f0c96227445788a9117a226c1a9817f0e2e1a8c5ad84c70245227625b8835097623f449583530bb1226e2b18019045a22c445488bd2a1a0d4c0608325112b0e9c1d590ab21d243bc9488499024a18a4aa8846c90c712dc41a883f925214be25d88b6884b20fc5e088350a520ea421292c10c7e192c43184bb117a0fb427b84110a5e1d02431c34b09c215bc2b1856d0ad222bc49585d9118e13ec1b6873f018120fe2b7842525821b5493a48358a06158c00c822d26b624c23bcd515075d1dc600f88a48bb7176c41a84bf0a2223222edc511119912de5e084b70bb61dc449d84bf12611dc61d383ab096211541ee877107b5176e1d485db08211dc62e495cd256d176e22a88b48bb3083438b84e1027e56743b8449b8ade158c2b68569125212fc45743ed8a22332c46441ad874e0eac7b284991ecd048e1d383ab10c6021c44a8031075e1f643ef91e11012216c1f695350a8a15442ec85db22b2081c28e84e10932126c2378d570242048c0d68f650ef2122c41f91490e2e191244ac3a7075644dc24c91309127115469f488f86ee38543e98e0a911b0e9c1ee83db0b964ada431c3a707520eac8a08499229520d628888a0896f56b437a83a7075612dc25848318756194424847c78cc21a523e1c50f12551dc627b89208e931a8438c86c68e8322c425d892c8e7f15bc2b1856d0ad222bc490892b0d424d72212c0230032109233dc511118d14be21d8184896f078c91844258386051a1bec661060106ae8e280a281d303a41be8425035609b4134825f20fe46148818fe1096e462416d852f227112de21280e90356097c7f08269220609b48c2907f06fa12dc297d187051608ec81544b7884a03a40d58269220641fc2b79139096e0e2433d44258ac6006411683a90a5e03a413691930af2097c212837c8cf70304a9b92748b8f09a492c452f81d214bc2be85791b3e467a297c52f06fa00c439f83b48a5f0df407481ab04da097c212919e8a5b15fc2bd9186883306241a0437d8ac6006411680e904d2097c20c8ef320fe440c7f08291051a44e41be902b07120a5c00f88e4899b10ec1ed44198832133429680cb1dd514b6074826d05223c0c2968f04899b03a41368023250213341488f031d4e3c142bc8d9326451336074826d22ba3da42bc93231b26457a20cc4cd01d209b41d383db04d215bc011834b0a5e10648d59537253249d494092c08a5f008c1d58ec50816032c940848e899b03a41348edd01d209b413491210af20e9c885828d2246406ca559351243111c628e851b08e112de89c841920fd127e90384d686fb0c241be913888c31c5cac6444b81f2021c2be86ec88330d2c1c480c1071b1cb41cb437d98b60e24060425984c209621bcc4910daa123a10ac48b082506be2be887482f348b41da40e981d20e9c1ef85c912fa115c44d85cb08a63adc222891b1262576c41a8867042224ec2d1843b075622d4ab888f32846249418d817882a315f443140e992fa115446b40d78dfa1bcc34a40a38b1a028a060c911018224541d4850f16e5030606088c30a22030406b88c281bb0e9c1d48b3881af032c9d940c18752037448780c10406225422d8958818303a406089130e2a06bc0a8801f11ba0df447580dd121e0854441817f01ad085628d851f121a324c48440e981d207fc06e93e7121d03a60d783ab075223e40be890d03020304489871511d6007c46e837d02a2146c44180d781ae1e1c10a80e9121508560a4888e835f0ea41d586a3167d03760a880c112261c54475801f11ba0df41d483ab0a32081c27480dd0a6620c441c8843289e2cfa0a8c01f11ba0e9c1d485f70bf62444593890881bb12fc45540c181ae007c46e837d0182243c28c8717040e13a45e0890b01ba24340c086a102a238540d789090bf6210c24d849f23fe13320d7c3a7088a0f6c2e2891082a32f04485801f11ba0df48f980e9829a22aa06bc01f11ba0e9c1d480cf01ae2254484844b2c6d0376060890f074e0ea41d5817d09ee135c9f786ff03da10e448488f906ae13a40cc86bb074e0ea41ba95592286) (ReplayFast.packedGroup 6 0x1584a3b48fd81a608bc99a826511f923ee2bc8ccc9077138c517463589c21494291852707c22ff4029802123b5072624c885481a723ec06981c8846b33fc6e28ccf052e18d20e4c26b09e24932069c8fb04d6001c27880cd04d208d441d81e903f60a4408a858509c207245d793230fb647345d7854d01a618920e4c4e103e207a40e4854d1212152c3378624921314842918ce517f2068c07c896912c2138c4b1483b83d2048c47d826b0c9613c427081f70a4a1c1c2918908846b23ec13584f109c21c040fb86f90a4a07a43838523073608d441d89098656241c183423591f609a40f4826b09e21be41cd84e103e2072c00387010a42149429189bd120a08d41a28907aa02123a482cba902d23582481c4e10e021be436e808e92032e6c6fa8d0c91ff36747088d411b8923ee47d88fda74a160c27085250a4608b400b8bfc91f713c427085250a4612545fe858528a523e669e8bbf02ce315a47bc5b90ae123d60b4816b174123ce0669335293a37d246cc20b11b123c6021826291df20b42774101829a0402476c20d06361422475cd2305ae3842474c49509961232473c043008a098a472cd852a5a343246fc50f0c964b0a46ec8a91181232e8f489a682ab232c0aa84b091b716043468bb291a74734a6d82e711a523660a68a148bb706042ed48d7897a566a3e7c4e70f9d235663891e123a9234ea3685aa91a3016c6d548cf8b7e16d42b843a78b8a0e9a466c22f2562165499a40e781ce009227cc4730efa13e48f747cf83024bec3e79562919712bc4d38663058d0c4e1898df0919309749c8822c918f13cc29e81e30ef922861b981ce8fdb1fb405145af8b2a22822d6c5af0a8616b2462c02b1c19230e2cb9404816711f431881388033006405948c180324fc245fc01914f922f600c8c548b8300642e0419580320652357c0190d5d064e00c8192916f00649fb48b5803253220c3c019030d196e00c865a916700649a548b180324d922d8c0190b6122be00c939c915b006465d460980321822052c0190149036e00c80da915700649b448a980324a4a453c01924cd229600c92cc914700648e746a780321a9a3e6c019237d056600c815880df00640374025803200922b8c0190ae11f06288929e85df1f443e687bd0f820bba450c0190d1217940ca489f8d7e17c244ec367028d226e2be91a691330ebc20b84408e5f15843974461840e118244bc36926e101d61ae8074912b1c345fa42ed8e3a0bb2446c72b267121262bf93048c3b1cc4424421384261872443c25f2a4d218e38f92d6829f053c6284841829e35fa41fc14f177120d60a78dce9063053c6e547c9829e32223e2c14f1a6d1f0e0a78c028f7f053c6e947bb829e36c23c5c14f1b8d1dc60a78dd48e93053c6e4474180324b6239fc71b1375087e1a9821e8e5f159cafd4171840e05c2394c20d2af51b2e1848b5c85db0c7417641b1841606c2364c6652c251a961af95ce8d3b138c3e4467b869a2962306d2ff2aad176e27393fa8bb30d341858d508adf1cbcabe456d806251ba2b4c30105fe1bd40f183988ac70c941c6455b842e4e5a29ac6f7273d14be15086f703ca48ea286c197075904160688104867310f498641db86020bfc37a81da85df0ce4177450b868207846af83428553181c15443a7874e1a5c330832689af1b2c37186c889ab12fcacf44cd8b2a099c95944b78032192c37e941d18d91096019842489371c1437b8690887319742d04425a4e60ed2206c6010e52112426a43ed82ce05ac72840e98032191c32693688033006407443ab864a31121d4d33d03da221a1d3c72918f90dc6330836b8e56569a171c661060907163968361072d06f60168bde83071a7c34e855a82fb04fc4ce4101841a4bba06ec579264616243c540c1a5da3262011c0cb29d1007e1ab92d28033008c00c83ab01ba123c09d814701ba04045e08de702022f041d383ab284603742b78023058e12341b5863f003e0c241b889e6803f03041d383ab020212c40f180dd2b5a1bd429e8705075207cc21c817d0dfa135c0a486531782508c0de88b711ea24bc482820d03060ad417787bf0f76326c3d988e705c60d3400f41bd81820e9c1d581010962078c06e95ad0dea14f438283a903e610e40be851f0dfa135c0a48653284612fc38d88a7116222a41bd86a5056a37443dd87bd0f66210417185fb069a1dc2060c3a70756040425881e301ba56b437a853d02922f04a118023003222cc49988f1062a1234247863f027646e40de8935028e0dac48082b51ba21eec3d982e3069a49ac06041bd81ba0eac0808bc1091a15bc2b18a18835b565c3e241238e4e3592080c0dd0202048c49181ad0a1a50d46f341ad81ba2d9a091c0dd16ce037409181bd0a1a379a091c0dd0752141c20684551261040606e83a7075614a4246863f020212ec0d68b670c962ccc45e874109c61c5c78680c104260d6c3a4887b114620e42e584cd0a69040606e83ab091a18fc2b785630ada15a445784bf12522d9c3258b3312562484271873f1e1a030206ec10101ba0fb409181c503590fb608080dd0a06048c45984bd126607160e2840b111907160618122837b22cc25e8932835b12e4297417d923222644564101820206645e0850b0bb504061d58bc1024615bc01185630a1e1944ade849081bb143c09180c3035a)) (q (ReplayFast.packedGroup 6 0x88c0218c79067a1d344328ca491f31da423380d308360b3c2458c308ed31be40f48309247618d46cf81fb03ee1c1c3b489071226045448b83031232315c5c38bd711f205b407c830b128924660fb83090e0e0c0c31a8d9f059e243c5cd80f902ce25141858948922f119c31a85830e1e1c2c38081fb0df2245c4668261045a004c00b8257267a1e2248bc4670c6207a431a81f706121be491d85830e0e0c144f382c7002e172c116491388ce18d42c183090e0207dc0f88707007a0a44146822d18860d1c13082cf060a519468349078ed2119c31a85831b3e0c2438081f703e21c1c1a582d9059a0e2461b863111f200f4146822d068e09845af48f9970e07a418486f9247607ec290852517ae045407c8997132a252425d88f88ed3103c23346938d76283a233c6350b06367c18481fb03ee1be40f487070ed208bc182869324b248ec23382d105b6241c148811512062fac66989131735240e06989030835244e07c85cb1305241e37c81e9061248ec38381f7060a367c38081fb03e22ea466f8d0727d60d1c1468115120e2fca233c6f903d20c2431a86932476034c20d84870e0e07dc3b4822f060a367c38081fb03e22f446f08cff08ce35c41668d2527d60d1c14681151846241e07c86951305119e1d28bd1008633fc11781fb0e160a9c111852503d2148c148828b022a308c6678e11005203e40428237052e1e7c4bd897908ce1d12349c3090e0e07dc3b4822f060a18d46cf86f903d2241c489869313920c2c91d89cc922718d42c18907045a00f400b83090e0e07dc3b4822f060a0b7416882db189230dc5eb8c4305860a2c1988c2d2426319a483c1e903ee18d418487070ed208bc18286f92476172c4f347698c6a034c20d876905ba0b4416d890111d231dc63f89038256070c94049018b061c2c0fd8c29188609842ca88f3851608b415288f18026095a3b4c6350b061c2c0fd8ca111d209842ca8c6b045a0b640098d712786095a31ac70b03f6033400382dd05b218d499a8a6904c635c4148828b184633fc1528e110ef6221c5e8463586121c1c0fb822f060a1be40f486992a51132e33b9384881f034c245841a81a7132c27880d30996001c207816b059e244a069c4cb000e034c27086f90e0e1a6424a84cb019a034c69793230fc61d8c01984e10c6a0a445f88413034627e4a378cac8c6b034c69482d31206340a207c8f111e62ebc265800709e223cc06984e103ee1c1c48b9335045e0c1448c80a1034600bc4808769238a241c1ea8635081d241e265933501a634bc27884e10a4a148c6bb80a305d2241c686491981a6132c00384f111e6138437c81e903e234bc5fc82910732072c6aa8ce5034a0e244dc49178996001c47980d31a5e0b746ce48f391e600cc2658006921f341c1488bea9203050408e811f024230048db8d1291e7132c0668579076a1f6c8e684f111e62404487931112271384247952d1a2d243e26584f101a613842928523120e340a480c4cb000e03342bc83b50fc61dbc069811f02820b3c16981a3120123ce26584f109c24cd424a48f18996001c09d890f11e654b426580cd01a623c46978d030af2047c21281a3034a24065f882911a5123c609d890f11e654b403084cb019a23c43ab87e3059e2402478c02b00d21dac47848f381a6132caf18d3b11e63612487c4cb0276034c23195e3266a243ca228d2e921f132c066813b00c2118caf19335008600ac034874d238a538448784c9122627e44798cb9052e3392489c4cb01a634d44798d7c921f034c2659335045e148c13789d28d27353c3498c6a91d3160c13092588d27059c5e8452b8a5600cc0168b868a5731240158bae899b1494293890c8997132c266952d0a561a4c62482cf1a191a4e349852509c2148c2958bfd023a1334a9684cb11d230dc0b580330fae0b643f18d070ede0a440a081a317d523a6349852509c2148c2958bfd003a07dc0698707099a54b418184cb059e09646cf8c2918c22e1a12cc59504b11a4e29584cd2a5a132c68b82cf18ad14ae266952d09121c1c06986f90d2a07dc18184cb01a61be40f49528899b132c06984e1091e12340fb86f903d21c1c979938b0b960c14a9441ab83561f62265c0d303f607dc0f481f11a7a243c4898d03099a31ec265890b1a75132e06984cd18f6243c2958d2f0912132c6a7856b0afe0eb43ec87e323be1d8c4748d39193e34d44fc8693195a2fc46fd8cda91d3034c29584890e0e1be434a81f103f607dc0f48d3d0a42149422a9554899b034c4898d0303ee1c1c181890f076e14ac69781f103f607a469e88e90df213341ee8ba108aa00b41d787d91012301c69d84890d2a245613092c8922714ac06981f709c2149438385232a0212348dc938b060924466568bf12426352a487c0d31a5e34cc1eb8ba107a634e42c9925f0082034c6a5857d2a32336a295c0d309c21494291852717fa00742958d33121b164c1e8452b81a634bc0f881fb03ee07a469e8c3f0fae1f8c3ab87d923be1384247952d0e0e0c0c019870b0df2148448683d9099a34e463d852b193e0a9c66d8d3513f232b430d829715e1243606981f103f607dc0f48d3d11ea52445d0490b89320724a2d946691f307ec0fb81e903e223e2474c58111d1242601b814691d313842b088e891fb4e9427840d381a6138447e849511d2) (q (ReplayFast.packedGroup 6 0x8cc06e8235000e00bc0d08399019a08f46f08ccf17a236741d28121044a021447393091be90e660fb83ff199e36740df8e10846b1c040f881c7068e03740fb80d308360e6413483ff00724c4c61188c90ae63844534840904690e6638081f1038e0d1c11980dd019a15340fb823d1bc2308c6678bd11b3a0e9401e8df5119238443ec8ca1238a24fc9ff862105ce0b1211ec1f701a6106c38586f90c6216143c482c5002e08b418f832324ea144c30b9602838f08cc06e81f711fa07a40f8828d038e08f406680070a9a0e641ff83a317062fe4207c57927290e8e0fd81f703d20ffc1468115000e03344fc83a3176e021c52e87630fc64c8c5d743a3a66a033400389f911ce103c1d18ce8881f001c0d0870b0df203e430b89648747021c1d1802f044633b409087370eb229721ccc9f911fd08f6146827101ba07dc47e86f903d2367c135852b073608f46068c2317a23674708844b19fd08f60fb868d065d08ce06e81f711fa034c20d8d5d188635c41d281210466143c46d423384660a345f989f91ab6021c0fb88fd188603746b883ff175200ac20e833d05c21ec43dc870b03f61be429281e9019a4cd42a688e7044608f43a282950f2a4ffc58e861719be0e6c08a9662846703746b885850c6207dc38587010df2148429281f1068e1e241628017045a09ac1918d610c2e555206ec1f711fa149429183992a0208cc00382df081e2fcc1468cb1044a148c29281f711fa0e64a808233000e0b7c6b68d5d0c460e94066854d09e224fc3ec80dd11e62ea206ec5230a4a07dc47e83992a0208cc00382df1aba188c1d280cd04d24c4c6aa855d01ba523c6ac440f8a4614940fb88fd07325404119800705be357431183a5019a15dc2a6840f19620894278878d0fb235541d88d6c89e3175c6b6440f8a4614940fb88fd07325404119800705be3554291852503ee23f41cc95010466001c16f89f91ab603342bb92e90fba486c9128d6c8733107468382df186d08ce2c181f704d608b400984cd007a367c47e852b04660b7c6ae8ba91aaa2fcc6ac83a5024215fc02283b50fb21f8c3b1886b196227e46ad94e719bd08ce0fb8d9f11fa14ac6218c490afe0ed43ee921b18ce15fc36091eb1c0e154a0fbc41d067a1c2c38081fb03ee1be429281e903e21c1c2918d032a0234ec1d283991a9e188c2078d2905be30fc0038d9f11d22e841828c7b054e336c9f58223068e27e41468d351a961b645f881150af6175436080f92222262c1198980881f0a2c19e840f1b3e2e8420e8d03120630fc01585230a4a540469d81210b060a445f883a50e1607ec6568d4b19b60a942338c7b04c21654478822c88cf021411280430ed1103e19e80cd05222fc41458cad1a960cf41cc8d4f0a9a148c292841d1a06540469d8623074a24fc3ec83b11a5d0e6619e841d1a0618c438381f707324cd41178305058e005c16280d308361be42c2822d081e1b5434c808e881f1c2c38081f10e0e0d1c23389f9051a15c413788b90b410e6619e841d1a06034c20d85810732143c5d94399867a34bc20e8d03081e30fc0f881fb03ee07a469e86311b3e23d4278833107320a44145891087331c040fd86f903d207c41cc834708ce0a3413c85b119b60454b2d44f18b0218c40fb87070f120b1400b830504c208b2233c70103e24eea20ec33d01a6106c23382d505a613c420e848b187d13c6635863509e11076003868d06961072233c33d08ce0b5c2938d291ae20ffc5d4802b109e033499a8043120a01a43ab87e311e737d46aa484f8d1a107613586f903d21072293c46705ae0acc19e81fb03ee07a40f88707109e0c0c6a785850a4e033469e88f318f6098412c8013045923ce19e8d9f1742034c20d84851a76010c479890b1a6523ce19e8d9f17420a445f88d2f07a634e407d96071a95149e19e80d308360b5c6a784851a7607ec0fb81e903e22f842938d33121634f2293c33d05222fc401785850b460cf4069841b0daa07ec0fb86f90a4a07a40f887070a4e34f434c86510ace34bca4783d10af20ed45d088f500822f4a427c46711e603342a682d7023e089c38581fb109e09a41ff828b26260a441528ccf1b3a15746118cff110e02141cf8033291e32846d78297009608f2427c46711e623e40f481fb05220454233813b266a03342a6852b120e0ecc5d787ab8af24f2a1d9c7ab00861534290852507662fe46c380f902d223144a7894b0eae12e442785aa920f03345cb8ce519e6010c2bc928f1203494446248f985ae2f4447980cd0a9a0b5c1598d9d11d637d43ed91cd26ad23ce16b82b30e1607ec6cf858304d60a2c148822d054a004c4798c23027614ac4758ccf19fe36745e8857d010a305a479c0d3083607dc38386d50d1a19441968567265921964a7894b0972254a233c33d08ce219461f88cd800e1c2c0fd81e91b3e09ac1458b87052224041528c2d17ae30c408a829701f225aa432c227067a034c20d848709e223f469d83a5024a367c4748ba105220a2c6a58c7b17e232b466d8043005202143b4d3cd046d1c3e00993e88c6b4e946a74467867a34a462193a5000d0cf6069841b08ce121431a85831b3e1c3c385870103f61be43b48b9719da0e9447c8cd30c62122c61882d9005604844898cdf17ca33cc19e88cd04c223ca19ec30903ee1c1c1828c73058a) (ReplayFast.packedGroup 6 0x2c52591c1590965026604c82888263123c0988bfc88bb11749d44b2188ba1862548ca4f15212c762e28618925724ac11e4aff8e461b7226dc40909b52b9e2de85708ed31da42b84a7f8d823a5a53ec5c529d529ae355823c94d31bfc36e45b1870616c2533c57d192a17ba52ccc2523d2508a465c8cb1849185637986ff0c2928be2bb88b889b339cc87381671ec5064e0c984d8944f07ac04f87cc815300c405485dc94330d1c0c6844b068528561c187cd004a07f40998306924715c43338922941753b498244418882498a503c3cb0049280602280431fa527e64e6831913b127864ed831b158d277639186d893a741d416b8f30937715e42ba9084933f199418142f783e60bdc15344f58822105427a88ba92c7199418346b992c60c6c35c496392c62792240cddf090246b24cec1d10921076627881d8932b27845738af293271c6c38a8b74930727a450f8a1d183a27c24bec3490d6224724bdc5810a4219424bcc5210a4612424b5c62709d2138c53546958e0a1bdc34a46eb8dd64842496c5932a1d098e1c0823d04c624b24b0c6fd12c125a632d869092c70c3c4ee49618bd219924acca17027e29ba4a7c58b0b123f124a6c13f1645252e1f9879689ab083426a411583ce07e408a493fa5b624f667792049277143c20a49359e0619cc78349338a4249d2498c8df267524be274951a82ab07440aa4925924a2cf2496c6b10ae124ae69586670ae124a68c4910305a2431a492ca0109762cd2491c3c90b4124865338068923f08344a4491d8d6a15c248dc0f900d5246626888ba922f143c24649139dba19c477046658cd219942b84865933e2192488c48b0829149e0da85268c17182c30381950935243e2f1823c920f193c2b8490588161252472c6850d1608f209cc1390e81107620e81bb036a239247ac8f511e705b447948fd91fa24148b4867522b92416339867722c118de31b90f69207561c76d48ff872a0e5c0f2937a91fb43e487a867121e123e647c8ee891cf162c47348f981fa03e473c48f59c5205ac73e48f382ce3da2478ce63132643c231bc63722cd072e0f681e5039523ae36184ee884b05a494784250fc600343ab88c491cf00cc3d548e582ba07f2160c2c10ae123463938afe919b04dc24948c9852e3732461c579279d046610d81189173010c2c594b6914f04ac0124885a50e520a427c19309b520de37a87050c3511be2a885cf08de131c201477b82b212c23bbc81d09811dae38486fb0d2908ce0ca82328ed347c42014745855629fa225c44b058d1c462f184028be7175c2f9470ba22a43b436291188e0f485498f950083230644380c18d00491be60b389a08d3700a4906468f906e3812344d523246a48aa142c4732b5d0166142819126c5015602c805503f918e609b863b29a918de7b78e83228e1dac3ab87e3227e37d474146358aee470a315c0370a550776351835703b9074e102831703a5187e0fe81870a5516ee32f86988b6319ac0ad93490eee009406d819103f912d61ea84b4800f001c46845af800e4eda2b6c0070b5d154e00388c28a9b001ca7f452b800e187a00cc0070031149e0038b7a8a4b001c6c84523800e18da290c0070c55144e00385ba89e3001c6ec44cd800e1a6a225c0070c711076003940a8837001ca084131800e04c21d9c007114d0e8e00393b88733001c442433d800e1a3a170c0070d11098e0039216847b001c38841fd800e07f211ac17f0d462d6a119c65b0d2907ee395948a83ef0144133932a83e30d7498541e983022c8206ec3dd0b261732066c5610b99001e00381e901ba07dc38581fb04d2367c145816514d20a94997400783d207dc06e834b11fa233438581fb000e0a2c135858305220a941168013099a4cac6478c73171a32746428bdd190e05a42be80f9140d001e0fb81e9000e037437c8707019a1a44534826304ba0a4419682f303e107a62918525083a08cc669950103ee23f40f44233845e07ec38582a7046a07dc47e804301ba0d2c4668007083a08cc0b4823d019a2314248875708c61f8c6fa88e4847b07dc47e800701ba1074145826b138e124414b952d195108ce0fb88fd000e107429285230466345a11ac22f03f61c2c15380dd03ee1be411e82691b3e0a2c11a8617177508f60fb88fd000e1074292852304662e6a11ac1f711fa001c20e85250a4632a4119d501092107c60fb80dd069623f44668007083a2e6c4758beb0ef6334a0f4c0070921034e3389384800f07dc06e80d308361b540f888db019a153499a800709160ffc148808f0a5619bc0f49385175d07a60f481fb022a03341d9890683e318fc20e833d01ba0d2c17087b510f2001c069841b0daa07dc0fd852103d2148c68b890f07fe0a445cd8cd3022a05a407c8955129a253c35087170d8d001e06e80d308361b5424581f7083a001c46d8c36838f0994a7740dd883a034c20d80dd038e1214a968d24838f03740fb841d038e34946898d0707fe16145cd81f1019a34342a6840e83e307dc47e841d186e00ac09083a504d608b46868013007a13345f58d0f0342011411e8ca913f23444691844b19a5071e06e81f711fa1c040f88233038e0d1c11a8d9f04d6160c116852b0026005c01e84cd0f1236bc6358de11846333c5e88d9d0742011409081a1047b21ac3ac856c846b1c040f881c7068e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x640239343015e0f541ec8bb708761254248850f0a22074401c931300fa1584027854f00da1a0419686f50d960e5c1b0810513c22afc54d955914690416797906105ae40ea057d45900320f54024c9a7176e153c2b09312808f00641ea83d9176e10ec0238049006e4b1c03e8445180e02bc1938a90815f104c026804f00820b9c33082e32a4a0c24057868b09121e24a208c2c815f4cec20983e300da24242838199006e018424d8beb091a1a4445b84390c76120c90a8713098e0fd420d8571037615cca078271015e066c14d8233075a41fc84090850d8a2494082898084671f643ef91c5105a0cf412082330b1a422a19ecfb31f5e1b1427742338b160902057d07320c641c475f90651f4e02bc1d88589053630043ec419b8336420c8458fb1077a0eb20cdc19b075a41dc840908510c21b1447787ea83371f643ef91df105a218484788eb211102be83a906320e23afc8328679109101260238049152102ae0df8ff2809300641ea8bb7064e269c98983ff0ac2153a023c01907aa0f6421d8061065e27e466c8cd5209e3af4828905f17ea0ec4018800b0082011c02487e300fa1d8c01b8f2f015e02ac101819b178900666cf80188437177c2f1833d154d037e14588fe81b7173c5b740199672037c00c84111d8641ec0188c1701da495406d91a911963fec84b81198afa2d8206dcd9f182e03b400c909520f6425c2be8ec321220ffc84c867101b5037e01c92af1672037c184803914d627e206fcc1701da006483d8ec320aa0cbc3378039255e425484b89bb01b70ffc84c8031076a1f8c3ef87dd0ec6216c90d94831ff60a2c83491d10d82154432240d98636275a03bc5b50465006600c807707e6305a03bc21b0032046406c80da80332f7460b8077003229ac60b868701be573498e845100322e344fc955520b11a1e3438bdd811a2e866cf83da952300e45354687982e006403b868714d74abc487d3130b0a1a5a343cc17003210444fc904f1d7a00c482f92630fc61d8c8278ebd006203b4055948300fe3fcc2f38b6e84372e346d2880081731c9c53540198822006460b80b90e5a086c08c80d906fe1a1a465c36128f91a1eae68df71ad201c4465868d0d0e16d44428ba108060cf427b84d30919232e1ed80b516de22162ef890e87470db42ad40b980320dfc5c680b907ae2a9c1d18df72b9a086c08c8d6901b22dba2d8c4f727f90e8e5c68019065a269c0668411176e16c41d183ef17fa153c28792f08b632e1c5c68bdc87e7037c08c43a3976e0dfc01b890900fa085c02683a3086e1bdc96e40dba626157c5b740b9865a006405c83db082210bc08c8c168173495c5c6880124aa086c1ed807700e247a42d894d30aba4c4a00ccd9f16720cbc00c841107e230c400c8c17065e126cac983c5064e1984348871318da2facae6807700e2104418483f3004a0e0c6fb8d6903fe491cae091fb171a01844a0830723d2183413880db027630a4270933f0171036e5ad933f1522274a00cc3ff064e0cbc60b95cd00ee01c41c184110936308c01280db013a006498a8909110a0f6c96d94d317f250e2442c09d07f201fc076806d197a0f245cd88cb27ba0cc45df85731109308e193832f182e573441783db25b6308ca694c3187b60f140ca42bf857e0c1a616c7111b66144a5dfcbbf006600c474f4885985a0ed476090851fee175c4424c2d8fc61f743b1921b01563b2c90c8eb4985330a424649f993f20c5c18d8aa2985304b44844c23a87225060958940815304fc0544c1780724abc5f84c0d8bca17844724c07976e14444844be58e0a2f5a4b4c80117c91c86390896898073c040d08f88980347141204bbb84fa2eea5b9c08d16e52fe6ad2854e97eb417c75e9059209e417482880310afa0ed42c487d923be0efc229849708fd2fce1f88a6297e355a403e4099831202625f5c6fd0de61a425efcbdf28f92f965458abd26a6275a5f0c657029628321ded22d07792f7e35b88ba9233104448c8414819b159c0664bdd954e2dba5ebcb87176e22dca03499b84fe0092365c6cb13364174338906097a7411c85382d71e752f4652f8965087a29ba400c80112e12f063048436977f3b040178f32917f1c7445f4bbb849e15c25dcc6651165274e4e9903c976f005c95a4baf892a12442798482975347a42cf860c971b11545c14a5b8baa299a3a3c7af0e8e31c21d1cb8d036a0e8a4b5d4471165235e294896a820312ec08048bf863a235a0afc03102bd1cbe2af88be837f00c40df46b38ad61cba142c03f14b50386359828480b3038402c49f380f201cc012473f897e1cfa447c4e7111d1e1610087848ddb00b437641518bae05421bdc37b13e52e8622e926c95a72b4c4d34b9b8cd64d225cbc43523d12e36484812907452e1e00a9252858306341604b839b3e18625bdc5d714cd2dce03e801b0d0211fa5b7c411080613dc20a494d8402253250ad52514292d760bf93fa967b2cf41ad8b5c96cf1f341814b5fac56295a52dca5b01a92d761af8a52967b29cc1ac8b3c86f30da490a837896b70a2cae242c185820d1a590c13303f91176590845c967f53949c692249643367c5904b39811a0f6a59ac0430b161562544ca8915822afc60e8a9696670c941ba4b27852e0c4a56ccaf5159e2bcc60e8ad8962b193c45242c185020b041a2467b8cf6) (ReplayFast.packedGroup 6 0x113450d458f8b1e0d341ad89f48cf7021c37642318462293c33d4a15a37207442474a038c761232073c9930e2e2de2071c0e301cd273e38783d084a3073c8da91b3028a50e4128861e939b1bdc2d049c9813e05624e3c0850dd925e63388d6692d71f34183496983423c22495d5ed285104d637a86fd0e0a24aa04dc1350135258653983551491249637e87050e1224aa2a8c0430b161542489c6750cee3c3a487c0d11635242607c904a920f413473180f91dad241648282dd05a23d0a482cf71059e430a47cce7301f23b9a477c033005a38a204ac00703fa025401248eb91f203f407f8e1a91973afc83480fb1c9522dea8f85f08a4b04ac2924865a4163b7242dc8a50c351b0e894912f0d86449a424ce3b052e391241dce8901f23bca3f6c29723b105d6b39817512bd02be97085c9015d1dde01894f88e8f175ca7c474583e6289a348c16728891a1e16a82df1e8119e606595988c8b139c5b545a989d220ea2a8d2a70b5113763248906818b031405b88b2836706cca8043bd86fa0ef206dc0db128512d63a28a9e815f15bc2e280ae81b7273415589c6815f115406d84b513f21cc441b861d0a4e27e4b2980ae896b16f422a8e6b20b212d487891132246440c01692630fc6496421a87631eb2477476e44b58516191223dcaa305562a0a06dc4b508aa036a21ac03d255d036e2de80db24b210d206dc5bd08fe562492c845d01b627544a189cf087a39a47e3944521fd036e9578015007a036c26e44358b7a0f748f493a72bfa117423d886525b610d4204817688f716f41ee91e9274e57f430e8603052a2c043d2829b1bda11ec90a84850b9e09f419885510cf2441c737911920be3b8c80f80ff1af119e653390ff1cca405c9178ed88c8b440c735912302a2406a26ec4dd14ce50aa315ce6902d23d522f0c44d01690fb694185e107d917d648683dc87db41641f68f368bd713243a34177a50a05dc82a45e589e215c2143c491092a13dca804071850e01c22f1c665060113163bc84c48bc305b40b58e248bbf574495145d9805a01922dac5790afa44aa2d7c02d0066389a2cecf5d225a0b5c8584551abc217a2170c8cf0bc217941704527a3d20f72277c7df0ce21dda26ed25d1cc913465cb92da896b16f42d989f90e6211fc0578a030cd64814908860304c64852258c9131dc911462c983dc861f162c2a540af815e276418789c8815f0c6c05743bd96320ef2154c44528a10a6e9028b01095e12c42ce85f4851f04cc1a341d580da0b220dcc35306be2ca20d9c49109a212520d5c4990fd9042e13e866480e31d041544051878a0ff2027c6ab2cf500669838018808f34544a84019808e030c00c4047808e06cc487404d8e0a2582023c0190186011a024c55d25c9011e00c803500fa0124023832d020e1c3c0278bb70356102c20381d5072a0e5c0f086f50de6137425a8bfc8093006401a8047065a27e4024804d171a114c5eb870516e60a6a026c019006a01f4028804d176e2e0ca0382a104f20a3c1618a8b1542176454c404993f2006401a807d008e0cb482e904f0522413403880490e1e102c2038f2f20b6417c82980332949012682c904f003200d403e80511f4a014c8288cd700923cbc99187d923be072482b81d105a640ea038c9f9008e0cb400c803500fa01448278291209a41742bc8fa500a6414482a80cb0e1e3cbc97487d90fba477c90d8c9f20a6102482d947120bd011e00c80c300e2023400c803500fa011c0ea80cb0e1e06e42058407134e042c383848e8217006401a807d0e1e2edca9286f50736078408543f591660a1637a839683ab0a4400c41b9967201c2023c32f008d01c600c80c30706006401a8b87176e01f43e6805100e206cc17f88b30dea1c141cb83610a4906ce00c803500fa032c38783ff120a06ae00c803517e104be4d88b75087a2d5a089cf3505be4262085c053134e2ff424784dd0e0e1bf4a924071803200d403e805100a62e1c3e68bb705ce0cbc4fc8cb505fe22cc82e904f1f4a414416486fd0af20a44038870f1e5e06ac974407180320a34a07406d825e2c82024c035036606e42d74047803200d403e8051009e2e1c182896b17c9006600c83d9050a00640368049008e0234396809107ea042c089807103aa50821fac06d00922edc0bd8908850b006422b806d009200dc5c38bb7258e01f4484804f009a085c083817b08360cb437a8285142901b60368b8d008e012401b8019176e0f64a038bd712121c1437b860b241e2dcc19789f905350fce3958baa87670ecc4ea43bd93920c2c4e643b3848226d219ecc0d03290a6e2f5931281b30db40e740498032115c0248a9128b20362120c9cb2ab2276a06cc0490032011c0468b8d00c209041ce9313158603642f5847f134e11144b4424180922edc4fc8241262615842f58baf08fd09060238b8d170e023401c8bd70e0a1a02024d459003201241ec849b28be2edc120872d291625e42a74241809200641ec849b008e2e3401c8bd680935164023808d00920cb2023c019008e115c5c341d5865a0c9c1bf872d073618ac29381d50912522a119c6cd0d561c44209406d88ae0062023c01908ae2edc023837f00da00dc963890900fa085c027804d0766106c0da81b725320e6c37a872d065a0c1c3c4819ba42a1232036d45900d902be1868a8c80db)) (q (ReplayFast.packedGroup 6 0x48aa1fec4490c020f0c1ed8431244e16f42d983fc900b0f7c5468445127d188e6f189ae8ac315842ae8a608007188c0078003100a0ed221bcc99086d014e22e80528a6312fc10686550a61279610584bd0caa0c746a64437889a0f0ca1e89e5086d326622683c30dee1c14ab24c93a66e006408b4173ab162af2060c4bf041a03040b945f58bea0f82560c3010c6215c213bc5d704ed0ef61de89f89577279c66b4a698dee29a2468c36f11a122f62df88bc83372aec5188ac1155a11cc0cd4abb992613a42728ab308e62aea649ca2d146e11cc2d44c8f88aa501a463c4f308e6231c29e86fd2b05322613680ae990f4714a844c859caa05a479d406780ce4a94a6c4aa98dea2aa263fc04d060d300e19586f51521165e2cb94251805165e7b48eeb0346456a216c597085931f602d815c98f704841d04c79895a057239dc1a11de90e861d080450e7531de26488d4934b15ec2ba90a68cdb162c11f46338bae2692255c4ab0b3618cc3364c73a92a16aa638c7250db131be2be86ec98db3094a1c83d098d7010c7314c6784ba0a341504ad380ba009255ac63102651d7e3af814094fb2d3453e918d0af6462a53ec5750aee463a4fdce9d05be38ba4efcf7705be463a4cbc64b26bd176601694430bb1247e2b5899491bf237ca1f461d93da2dba2ffd33b0a4f1bd437e938f09161b62292d47d16810e9e8d082d521ad084e109891e86c7084c4fd8209132d098e854904905ae3cf20cdc4e709d22ad2029c2630bfe319c4a080532502070c1b1819a84c7115443e83a680a7319c2ff845510fa29f402983a710fa18742938731297a16f42d9832d05ea098c2fe8ad30032277c1ee426384c614924efc73125ba277c30d4c6788aa21f41d385ff08aa21f40298a7d0c3a149c398887d0032186c1968c3107b917fe22a887d0bfd149e0fb85268bff17fc1d3c3a7065d17fe22a8731092221c430c8a7d23ea17f42ff85c90b7a15c49ee8475065a00641ee92db18611856458861498c300f411649fb8426247c4fd4c57a05e021477a4c5594ce44ea628c02108ee2c8a0aac9a702a931262e583e098873a7c76682d71d752baea9d8998923f084448f444b95d6112a61fcfb51e260b5c7d14c37836a051a618c705184a0c1c0ab8ce0985b347c4dc4b478a32147428f8b4698531a349734c17982e41b2611d03b209a0b4c7974c179e6e0b4c8214c07858a0c6c4de4bab80420b0414449cd8dea27325cbc57927691c061a094d10e0120ee41d907e937f26fca0d89c294f70aac53d4b71a2b642f48aa914312163f5a4efc70f19c1204e4ef8c07172d01de32d80770d310aee15d881294f31d141714a718b961a5a26ac31b09a9036606580d88ccf199c5d5480786c64dfa073c52901cd02e61bf80b886cb0d944034a6d80f658e250dc623002112062b084808ecb15fc3b244678052119a447c205111d252e50d826e81c71114071492388ea248a071c0e312950b161628a7114f2138c53649c984d609a41f043c784c20f82071c3c701c519661cb8659072919161cb83950dee51220e6c1eb03e627220d3cc0d034e06947504187830e0732163c14502860092162c64509d213945b8428f858e0a3c1624c0d9e9a43cc0d18ed6980f03fc07e8e2086071d141814c0182d605b47154133858e0b1409992a097f319cc31a4bc58e8222a415249258dea2492029c3db07c2014c96240dd81ba0f825d7cbc5175d2fd61ea89a6920b2414b0c4bf1858e0b041624be587be0f8422683d097af413483082d520752f165e28f3f05b241d25e2c2db05ba3cc25dbcc6f2cbd2ebe826906105be3cba036c06d05852eae1e484ae93fb287c4e0835d13f91f3e14f932a8f2f18243cb446388c61f3a409d1b1004912a625e8655029a204c2544b979ca603ec76340a5848a02925c3c0a504b52e0e838867120e92dde00b8b73a9aa159ca6f4b6b8b1623ea523c96106aa0d7c2718a4681c7038c21b41d7acbe075cb2d4aeb87020b0a526c07913e6290e13d89ac92970094071894a947f085c3e049e583ca47b203dc07b003126ae5808230928f251c1aa89b71ae628fa4cac48d1322120a4adc8a3268226b24a2d25b1c9914d615085350545036628880d891d725144ad89aa8973265457584b913c91cfe0dc873f12c1232e47588ca8273282409c4a2580ae03aa4d9d6612cbe12fcb2d4991acb212524c5c013255d259e5128a3492b7259c4d995591321251e4e28d73148525164a289471ae6256c583898a930b26148b08f8f05a6436a504c8a308fa26b63a082a0837306e453c8355149925864b08353141119163228b76931b2b1c55f84e9146926164c282df05ae42ea4c2cf4705aa3da24a3c9ad130a30744c64945928a254c4a38c1d12a9277e8498ef901f23a4a25cc4b9097e277a5b0d40320d92d7e92582a6923705a448d4b29892a1234590c12d2501075e25e966282eb075c0ba4a27944e0f8258cc00b0dd92c0601d95bd001204a41a04a9f807e51dc3c1430fa0e2392c831830f1f4d044e08990688e971d2ca6d4a91aa064a040938306912327b44b1832a82730a840f681f302710afe44882be951b1cf412d4a7387c210ac1ef460b8c160a8a3c1c2a311460a8438286ff0e8204ac3c14a6b8e820a92527cfa71c96511483142bf91460a840f982bf0e812926b028b5e944f) (ReplayFast.packedGroup 6 0x9741f2832b052241c47d380a105ce536c2de879487cb4e9414885c104ba09a4337830e83df170411582910076159c0f784190196540c94088730e1e049c1f2904d20c6137c33788590b9641c432988fb0b0e096a26fc9e70d922d9c293865087cb122c4398291051a2c04a81803b0462192c2938b6713ce137c7f98cc3209e416c1f2857d10a2215c8eb87e12af209da329d04d20da418c7d390710b1632a226fc4df209117fe82d82cd208917ae2be81bc88330a442b3841902de40f41488487a0ea0b44826441982de0a34148848708322c02243c29126be121a2dec7e11bea498226fc2cd20bd136e35784db09bd159e0fa80d703df032c14692ff0b8208ac148803b2502159c2de81ef0a4e4d7c32488a318a24e2c4a541ef8ace16f4940812d2a0607ba2dec5c1250204a409681270e1e21cca81828d25fe0a541158291007621143c188a30546122c32491f1247e36ccb1d89ab21d62dc480a85eb21dd159e2e09281051a4f1c01d89e7105e159c2de88450c1516f697f894a8acf08ac47485b70f061cbc0ca41ef8b824a04093828d052226ac11585bd11d2228c15081ef0ace48fc92545c181964bcc95e80190fca2ca22dec9ab21ea439c87b8c6f1cc5121e065823088b72f5c16682db081d07d6970935b00764aba06bc0d702df04ac49b40d7a80e08ac14682910276035c06581f508b6597c02f816f04c22edc243863f0912596c94089ff024e4fe4509814b0cae17042ff84070b7917fe31f940704da597c1ee83b72afa1c4c37a84a90966598a2e0d65b2cbe26ccb1a94928b7b501c2dc83d303de05d435385bc890f1b7c361846482df116cb2f81f50196035ca03828d052204ecb2d928116022edc59489ff024e18fc243806104be0bfc509814b0cae05bc50687732cc21eccabe82e50e4a05d2243c26f07c20f7c2cf880488b707d406582912cb64a0446f8127105e05d442c966310be43c425d95b12cc107d606580d703ea5984ad8940704ba114c601853883f34a04195812718fd07d606580d7052200ec29488730442501c135825d061204ecb2d928103ea04b419582fb0bfe598c232817528025984431892f0976236452a41f5acb60c24a03896b184a0c8c32986f5271e598cb2f81d70a7a11940a686432c6a524c109966083df43c48558fc121de242c87440d78916070414880d726be05d206bc2910a06138406b81ef26be11920f7d65f2cc21354b2d40d7a80e121c204822b051a035c13582690fc9035e34a80d70d2e17a432d863d0b81079e050837f070a1c2438683810e062aec65d86e9179a07d414682910ed61afc0f3840918e217a40fc8487280e18f40f786db045615c4b2f82310b7225e20fcccdd19fa33446518cf919ce15fc19986c10be5079e0fa81f903ce116c98d476b83ce07d437d81c10a7907d635f8cbb157607d4384848703de12ccaaa86db8ed651741358d968d7f02845e68cbb15761c0c37d838506fe0a4436d80c3199e119435f8dfd1a320b546b146bf87020dfc05e8d6f0d7e35aa667ccfd19a20b5466e4add86662b724bcc9791add32ee38686fb0c2e4e9438686fb0c360f640574abb8e1a1bec9798d0901864bcc65d826b03ea1c240f784890966172c1c1838506fe075c55d4cbb99760ffc146829100f60e0c8dc825307020e146658ccf1a0232ac6608cd6999f0e0c1c2837f10be33361668cd099970e0c1c2837f1a4e217c66e4cbb8186094c11792f304de0a341c191b904460dfc6488cf719a2328c67c858b0aea175c244832b19d619bc1d2862927b13246129838107060e141bf8a1319760a5c65382b516220aac6484cbb87060dfc1c28a1304a631ac15a8b991a4234742ba91d898d70e041c28ada986f51fc70049098bae533a361c6c321f243cc35f90f6913b478ca6d488184f60a7c382822911650f96148828d209a3fcc1f2905e902f40fc79982d7210d1f1e0948c368e8b31ac7e0473b8e763dda257c12b113a4faa225c1912541095e005804104ea0a5412b42f58dea0bd422540b786da085c0a282c7016e061a190c72d06421f1a253d3a1110104d609a84ae860b1d14026830483bf205c0ef94e3094d1be61989460881f43342078ed521ca0a345bd9012881f103c73086f904be3efc6cf90e3219a00c46de46f99b3e438c98990cd0ae600c41da87db239a412c04694ab21a1103e0148909216a439482580f9219a15f420790e319763efc47486f91e9532ee872904b219a32e607c961e931709844c5932a9963544ca414909a19a439448493a521c632b47308c6f805a103a484ccad1cc2439448490c305223b5414590132096433404280f918dd2426484803d196a438c65890cc996b09ac9574cb1a1ca32b47308f4b0056103a484cf4b195a39848728ed5034243342be88750fc61d8c48480ac881f15d42078549298d32b61348018995319dc47d4b898aea2e22652c2692c713286398832e993f00cc0188eaa9937097419746878826111445d45018d0e586c7b040b1a3f247a4058442787be109c1f040c58cc203148da82e286e74e1c1b980cb0526145445084890a02326c45d8c9d888a105264dc0cb168132663408a0798a2281a165c02504920b2a644c6a90511179636886cd0a4217924eec7a513b929861358c888b7b17a426e4197832e0ed2055d05f1d7a02ac827447988f2))) (q (q (ReplayFast.packedGroup 6 0x184c308897a8023135c65a802704d610d42c18d9f027a19f42078e5f21963b4c35b868d03460a2c86f904920221b5411280850ca2121431090d50242004486783d321a6145c6fd467d89ae09ac6cf945f196a009c00b8013086a160c5b9867d05161b6c78886d71d391b6e3c4836911b51b5e0b4918f1fde42a481c804301f254440328543190e1d3233ec6bf0a5a194e8b581a11e2114b617a863111b61b44366823d114a076209ec4d704d632d400b8013086a4e946cf813d0696068439d86b71c4648745b987e31d661d5c02188c4827b135c1358cb5002e004c21a8d9f0ca60a2c296867d034604f471146538d6e3a0c89f8eef0ca62dcc0b48fdb2a2203e4839452d89ae09ac21a8d9f051619f409e852d1d3519f672f90cb1da6412480881690afe03e43b291a721a601141e990ce8a5b0a2c26b826b1b3e32d400b8013086a2dcc09e8e8d1c46395c722884924121d943ec8e9523ae1ebc2028e8e827b32d4009801704d62dcc1458027086a05a4296813d0dae0214031413d81f242148028fb324120e7c02187d9027a21aa296cef51d664874021890080c705a436b86db0a5a018c33e8eb28db7421433e8fb28daf40bc7d0867d8afe5442296c1690a5a018e7f28043052e018c3a691d7238a09d42a495088a5b15fc37644d784d6367c65a8017002610d474c91871e0a06840d1915f233a427c07c84d721b22dcc7f480430cfa468c296949e8cfb1b5446d44d784d610d478281a122be367c74c909f01f2068c8ce830905ae468c36a868d1852117409f895508ba168c26b887910ce19f44a946c3a5c225c235fc6bf034a068478546bf9dde068c8b24687805e00ac343840b1d151ade86081a11da51abe07c8b3e8d2b1a540d281a31dd91a564b491628d0f00ac0198e1c8caf1a1c20a46538af615fc89f46279c9605a483645ff8ce23ec2033c04500cd0cce19985f28b87325470340dd81ba160c1f045bf8d4e1b72240c5d7005253e21d2c56b0901089e1d28226800715fc00145bd8afa48921b1c02d0f210bd638282f484270d8c29482128acf2ecc44844ff870228621d1c4ff01960e8a293c6b709ee540c7b5450b8c961b5a26fd2a51189136e2e188f688df080410182051291069e0d38c0d1dbe06847ad4193a88251f40c9446d8c9a16fc34b43a7a4fe08742f4400f805e0ed43f1876f001e0cea162c02f14ba0684007c00f028101fe03f8f9708da0b147188f3f1ef23e5c2be83a71d5603e4237407f80fe38c21d3c2c51c623e5c1d38f78890f19dc0b692a888db11b47ca446f9632527a236cc6f1ef10e9e2be802d298e175c1468f2a80ff3de479f82c51f2a15e47cb807f193e0a3479583a7243101fe1628f951f2e01fc7c18579076a531c3ee85d70baa486c7958f7d0be20a2c7b886c5080a3e4203fcf97058a3e5479f843b0af211b47558c9f01fa4c14a63844127a21f642eb85d5082e003c03f88091e563df448c846f1f0d11b61628f951e7e15e41468f2b0bae4864a6383a790a2475c8e291d3055e0a544438f1c858b0f647bc83d71ef63e5c2be8f3f1f1e0b141468f2b0bae4864a63885123ae474c14a829703ee3c72162cf831f2e3de42be8eab193e03f498294c708824f443ec85490bae105c00591df1e5624641df84991f0d0a1607d94c084e7235c5b44227844e525a0fad2db060107061ca8d99072d04a6134929881cb121c81e40d781ae0394096893681af00ec14885c101ae07e42b1926f045607d414681c10812122c940840b04b65554094425b98a21bf438285e9124904a6a81812904d209b43228a631252161c5a6825b29660e9a12dd54b21e104a638783e1274a19142fa40e581960a4406b828d007617040fc848d2372142c2b1926f045607d4940811d024e04a412d93a504ba09a429a828509b6555407282c504e611b47f440e5a272457c072915c89b7049c628923f0a4e49d2236c46d198239145cb903688db330481742738252047401d827309b63304815846d2059136e0948fe11fc611b6aaa86c518a21bbc293862684e715f407283ad0fb21f748eb8809243611b42eb8273299e3faa236d033206a18a423684972aa909ce2eb8297066609ca072c57d18de03945bd8e32858b0b1471b8fbb1f7a31bc7dc42c5858a438472f8b9721950b161628e5d2192402c1f2c5750fd90b162be83ad0fb61f748e6921b239615f486e8909201d0a1614284db058a41247f89045207e0f9472344db9c6a3ecc7cc8faf1f520f9601685d729450b16162909b210a427c8528e570c52110c2c59445005a0f92162c2c51c7a3ffc7fe8ff72006511401686290afa0eb42c583e58fb24e1440494f2858b089c2eb8b7b210641f484085750b160e9431486c522210a168398ff520d6418c81e8fa720e208942eb83a50c5215f463183ac84b71c3c8dc850b24de1964a9b80490ca2136c12d923f050a0b148378c0720990b162ff82c5148e26f458f831b19850a16aa59555223e43c4891901b215e376c3628adc83f30c7c94c88732a0607be18f828516cd035e2e081ef04ba08ac0fa828d00760f9406b8c6725fe2a7c15f88a30546541c06581ed091646e432391f11b6607e220cc7d90fb6471446943e587ca17040f7828d0522106419580cb132e26aa20cc25d051a0a440658a910a4e26aa1f2c5c103de09a41488e4b274a) (ReplayFast.packedGroup 6 0x49646cf828b14c2284c131822504b20ba41858ca717320a5c07c897684b3094c6808cab04b22e72131c253299a2f9a12bc07b022909563748cf704aa00c412b4259856e119a12bc25307020dfc1458e01198a15f411b879f23ae1d84428946f28c6381a12ac2911825089e021802d0af2162c639422584a652e469041558b2a177a0a0c4f10d31046e1af80ac810b3b2c07d909680cf24945914065a8ae005c3c4406380ca021403180672b2a3184149406780c6019c7bb82df227d029e0aa828680cf021403280630b820a4a032c08500c644fc008918b051a3bd40538e8d00ca4964aca908501f20b54865856100ce3f92032d187051a018c89f873b1eee3bd40538e8d005205a484280f900c9029e00c8085823640bc05382691d1a0214015813b04ba3f940218063227e0a3477a873b0281046e05382691d1a00448c5825d1fca162c02185592109029e008918b04ba3f941348e8d210a03e407f8ef522fa0a3481782972a161e4c3ce80a6810b09a474690851eee021407680f901ae3bd2042cf77010a12248c08269002209747f2806302363bd40e7c0c301ad046e746918b0b16010c050953305261d3408d91c523720b9c9ff411ba196462c74680432a661d348e294e1052a00a4113808722e6109c5ef40859eee09a4746825d1fca4214008918b231e329406b8ef501f2019e8c380430ce254cc952863480c70a2c0318cad1d19018e1488ef5005240bc1128c570022462c08d8fe504ba421407c806304aa47a4179916d21960e8408f8f7724b215ccaca91870ce2019a031c11b1fca421412e82911dea03e4014806118ae40bc03181cf04ae3ddc658808484af0974008918b24b24bccaca9187093619c4b1c8972839f4bfc8178225262a0a940e78f77007e49643a09595023a04b48c091870b4e286c8b641cf827e250a08dc2911dea0044842918b008600a481780f92832542a031c06305223bd2053c7af080e45ca031c063210a09a4746825d1fca00448c5828b005203e4050902f18ae542ca3480a680c700448c582911dea018c7bb925905160064842855d0ae656548178c571d1a03e401480a70eb21d6c8eb91c5239a1d3ca858fe5230e19c4a9985ab0a92095a031c0632196046c1ff82d7231d046e1458e8d05223bd40178c57210a03e4053875b0e9e0216842891b230d018e1488ef500220a2c842902f18ae0064112802f23163a3407c80a70eb24714a858fe50c7249248c08c7b22d900466cf826b196a10d40098017004e0ae40428e8d1dea0044145908518ae03e408d918f039e432c5b98063230d073e042811b231e0b5c15c411b84d610d404280110dd21a34131811b185204f420a411b8d1a19f2008c26b086a021437482b9002232d400b93a50b0644fc13a8259039e046a13ac9df227d096613584350525046e16990ca810b367c13584350236388c0088cb5004e004c72b825905163914042946f06761d642a291d704ea0a54995884884c732d400b86db0daa184212ccd9f02364e9474189fb04d610d4149811b1b3e3a0c5e382b9002232d400b93a50b06073c1698e5e839f14b43c488db039e0cfc57f8a32828352b4056411b8572004465a8027274a046c0a082f504b2133426b80f904c5133686c82d723450966135868d0d6e1a34135832f0d1a09ac9d2945f0b0632d400a84350526133412c8ca107360cb40f189630a1e27b2266c62514d20cbc93888d11966322217ac141274a09aca2f82b9002232d40138017086a160c28b82f52152427c36d816920e617743f1876f0ec60b1217ac2f501f2135c8d1852d0f12236c36d88a114d213345194517996a050408d82b90022009c2bf851701f2135ca608fe88a2f15fc84f8169001d050608d826b0572004465a8027002e10d47828eb3008605a446284250e9a1d4c2a1857f238a1db4788823f02820b9c08f91b71da5046e15c8cb5002609ac21a81c702363b4c16b8f110d1a0b4c35b8eee89af05a4032c4d700ca002c006875f014d135e3a987510eda1d745108140823732d401380110572046c07c909f02d21f5c3f1876f0ec64e640a042b9802209ac65a8027086a4e946cf8e2f1eee3aa479e80f90237145c056401184d610d49d28d9f002238bc754811b01f23cf212cc58304d61a3426b411ba74a00446cf8e2f196a009c08d8f1b0086529c7bb411b84d6160c9d28cb50026004421a8ea90a423dbc2ec8f291eee09640e3932b05ce3d245dd86210ca63e1409285dd0fb2046c1a982b88ca718bc309c2d500fd1766135843526e614861358435274a00447548f771b3e38bc65a801305163cf479480f91af20a5414b932b1e350ea607c80ff1df9004600882d704d610d436b83a90ca5135e9738895154e17921d4c26b196a004c346802728be135c0088d9f086a1b7435f82b30332160c14986ed0bb209643e7932b25922eec1d4827d0c5e14842f292050e62184c1189153119617d444c913e8ddb41cc0d08eca8dbb4b7c74145d982d21b740d080f91fb644fc02185d88dbb0b4c77746d780220acc13584350dae1b7478846d78516004415984d704d6367c65a802700261bb474e918f215240e407c86d726560a546bc46ed84d61b7634686b78c2219f61b7832e8c231a34145858304d6367ca2f8651185218bc09e83dd053632844bd8c3106590a6e14d8ba8827b)) (q (ReplayFast.packedGroup 6 0x147c28e83c08a9b147c28d851908a61114a988b4a8887147428c867109825454221454b95ae0eea277c51d0a3213ba295d22d18e913be2778de4835f383c0d787710a560f545e7452b8ee206bc6cd8c6f0a5514b6aa791c90b7906be6d681af179e152c8ef87d91b3614b41d88c208a97152c3b8452d835e2f3c3b8810f01ae01fc29687d923be152e63a83d91c1114b60199262835f147c28e80450776477c3ec81af1b3514ae1e98e088a47147c28e953883b330a436981d88a4315f458c96068a2f190c09f807e8a2b0d4c5ae44f1a71e16842df424f849e50e226bc0f911151336356967a889304fc04641418c020fbc22493de817b02f40a0413d817a04f2265c0bd0bc904d605e8134867b02f419e406d817a01b2128c0bd04a1025605e809483ab02f40ea421b817a086a264c0bd110904c605e8130894f02f44bd446f817a24ca20ec0bd0839119e05e88e480ab02f402a445b817a187a003c0bd000d0e8605e8552873302f42a64389817a14aa1c2c0bd0a450e0e05e84f0847b02f411e41fd817a07f21c0c07b258d0dfe3be847310550d0605e87390732137219fc0bd053e15b2170c0bd05c104ce09992ce86533004748430b85a6184a0ecc0bd03b21b3c61442fd802a008405242d5802a0b5217ac25d045608a411342d58042290a052c0a5118107c627481f08577197c3be42b9863e31120f6c1ed04610ade76081a120c50abea3e840705250966028879684ab3fec909909684a70b9c0e8422d983a29d2007c1a3001d089612e85610459035683d825921fe0954145913504a64bcc01f85850c62035411291b884ab43fc979902904aa44d41488ef122fa0abc74380f9164e3f7c47483e0855f09b42ab917b04763f7a12ad2f3007e16141a5825921fe09541c4863101aa46e4095848b03f245e41129029178a53f4244917510fa02f456f8b37052e3f7c26482fd049609248b7857105762212112c8af0492089212cc9c925e5095686282cd21fd094e16690c4811b3d8c12a8e2904b2094c04683da84a709647b6844304a63a8c7b7857d0fba486c90c828d1e45094e12c8f6d1ede0954714825304be00e41ea8f650b123da42be83b10fb647342d29457054b19c403f408d811a3cc2129cf311ede09647b68f170afa094c79191cb108e09d68eb91c5055d094e12c8f6d1e2e162c461825284c715c414486b11755096612a8d9f1c51095e136931284ab3dbc12a8c6f1ed909567988f6f0afa21d43f1876304aa3a8c07c869b0016581a12ac03d196a3dbc2be88750fc61d5c01682551e2e010c03488f31e990956130843484a70a3475142458b12132a113c27912b50896140827f177107b613c834103da129a0c6c58b1139016613c8059068e0634114802503cf09144d641bf864a048c93a40e588b6039208ac6eb15a503b623789ff185902f605e80ed19ae06fc5e68be319a2079c08a41bf817a1ba401881bf04a603b466b858b07060dfc4f3866f270904561678c2e81db06fc2d18257017a094c0df858b0dd20e0c1bf8b9328da152a05ec1bf0b461c3437d80bd01420a345e6811504ae185c64880bd05221c3437d81bf0b46045430b825704a61ba41c0838306fe03b405f832b0cde089cb018ba4822b045405e80a103ce2f3414681bf0b461c3437d8383070a0dfc1488617142608941298d2705d2341208ac0bd0142079c5e6828d08ba0a441128254817b096408a807b017909561c1837f0ffa349a05ec38507020954a3e870d0df606fc2d1861704b20dfc14584131996580c05e851508c909660df85a304ae1ba412981bf295e36f212ac255022a01ec12a825906fe06fc129858b07060e1442f8d47171232aa12cc1bf0b461c3437d8616822b06fc2d18253045e0e141bf826f015e0454a034255837e168c374825704aa2e3c6378cc884ab06fc2d1825504af09a41ff832884ab1c3437d81bf0b46185c12982970b161ba42bc839f07020e0c1c2837f022a31ac50982b504aa2dfc5e38b9929861e8212ac70d0df606fc2d186170dd2094ca1980f9179a3242112c2b718560b4c65341bf8dd206fc112825504ae33141468c130062380461b8693037e089412a82570702359c1bf82310dd206fc112825504ae3314700857d070a0e04a3e8dbf051a304c04381990675095e131828d04ae0a9415c8259297a349c13a8d0485730a9412b8c4104b2349c13a8d05297e0b746b742a5870a0e04a3e825707020e141bf841108aa0a941b980bd08c90a961c0837f168208c2131c29301422f3406182a484ab06fc67b8255274a337412a8cd7297a333212ac25904a9089613881bf044a079c149422584e206fc13182591ace317411280a1179a0b4c68e426384e206fc131822501422f3415b8c411a4e0b3c68242b784a60a5c15b8c3b05a6340215bc25307060e141bf838905b22b2c1748c3284c706fc12acc2f19ba0b6466b4225852606fe3748255044a098c2c182590522095c14581bf14c24c4c05742a584b2329c13a8caa837f09641c1838506fe596c42f8bed187632ac6a3813f037d09d61298383070a0dfc1748a1314c22a1c53d896c84c70894617825504c652fc67e82dd04b2335a131ccd1185e09641678cd684b309aca2f422584aa089467c828b1946367c5c981510dd108960f38257297a1ba41cf825307060e141bf8583274a) (q (ReplayFast.packedGroup 6 0x320c6718cb707ca3652020c5790fd900d60208c46801b0384037851d0a3200d4006803300fa024c05f8109178605a401e8b050986325c40f80432935042605f80e100de00f41359456817f00d403e80e1052202fc5cf82d9174d02fe01a800d0066147428c81ae812701f401a800d00660a6405f87d902d205ac5cf80e100de00f4582828d17162e545c88275179101f601a806f012601f441a83ff017e05ac3e240bf806a0034019851d0a32545c14c407d87aa01f2049c3d700fb001403e8bb1006a0034019806f0a3a14641ff8d3102d6065a03ec005006a0034019851d0a3205a4261881d0fbe0ed42be8da8801b00146ba884107aa2eb4006803502d2147428c95470fe900d601a8c47006a01bc244807d1082360c00687f50e8604942238d0a80fb03842058840806b01bc01a8489029e114c0028c4b2a8200d42398445029d00d60028035029e312c1ea8035000a312c0a7807d07a6317a03ec035170a1564629807d012605b461e409380de146c28e8df50fb24714404846b024a047461a91b705ce0bcc087407d8a3a1464261851b0a3a206440e88090fbe32bc234404181c200ee01d80d70222042405f8388806b073c0704005806a00141c091df0fb2010403e88351bea20fa03ec035000a01f41c04005806a00140378093026a37742448c5e826b024c002806f026a1e2c244814e826b31d403ec04101c2101c03e4093808200d404984431bd1024e020803500de147c28e851908860ffc6a1816b0a5501062388035806a010400687f10fce04d2020c0e1006a101c020807da3be1f6403e87e90fe6147c28d95810a8a0f9a03ed40d1b8501060708035080e147c28d851d0a460eec1dc800b0002150c1da87d923c20fa41ec8bb4806b038428f851d10821efc2be8093006a01ec1d687d923be0f041dd87c90082099c03e4093908220fc2be944b0a450036070840701263652002c00d10161f9c0028135908231d42608d8e801b0014aa18125001a311a087d4db184d003603788410346342a002c51f0a361474087846b08d20014006410f8a3e147440587430fce1f7c1dc83bb0a862b5a006c00d0a8e05e41dd40e18a9a146c28c851f021e13dc20983ef01c211cc24740e181c20854037410f89d62d2a070c10f088a043c276806f0912152c22992050a3e146c28c8b03169651040708b170a1a04d428c851f021e13b403784890a96114c28d8b4b28822c5c070920516060f240ca84dd09dd0dfe46386f506fd152e2a5854d88a6043a2a5c51b0a3a14645a383ef16b11436037851f0a32193432784ef96a230745a944ed880a043a0d1d1b903462082275c445021d068e037851f0a36147428c848b0345111e03788212372147c28d851d0a32068e2449441240a2d642238b44821f01bc0878911029d043e03784ef0f16121408784eb0062146c28c8831034613b441686e689df043c27595430e861f7c1d887be86ff1bcc1bf44eb9082111427588410a3e146422a8b4e89d7114c42044c18a460f645d644719b1e31d48ef88470b124d5c6ca438198ea148c5e1410f97ee11c41c08bfb09de3014605810f17aa01bc28d851d0a321614a818be928aa204440587430eae206c3ef850d0982305433b8df517de171c5c0447187022fec3e1819908e20ebc01684ea88e311c4607851b0a324f821c0c38123be1f643f58743021e2f54037851b0a3a1224602846908d6151c00283b48703043c5ea83c10a4631d45ed8b81182a099c1c0452b8a96130c2a193d710311436605810f17aa01bc1eb938b274a2e045ed836317dd11c60878bd5091601ba092c629024a11c2277c10f17aa1224037410f8f86147428c8c0b17ee00cc0878c150af20ed422187df17f62074261816909d70f545c0410f98161f0c1ec83d31702043c5fd44438a564c8a0d7c169032f1de4261410f8a3a14640b48a450a45024eaa78d7a80df024c0378553021d01be049806f0886065c0d7410f812601bc22181af021e065e5fb8d951b12200c2038d7a821f14340878093032e13ac06b8c5889d7024c6fc806f006615342b0419780de06bc2758033032e2f242b681af0066065c2778dee89d7043c28684eb01ae31922b6c3d91c0513ae0d7857f09d514360d7857f0126110c60d8c0f09d71434275410f821e030c221807b1701043e087809300de110c030855317ee311c08881090076588c1c445538aa600b403781af0ada15340cb8561880e36ea0cbc57f032d154e01681af1bde154c277816d1c0600446a4410f821e0184b1c410f812601bc2b080330ada043c5e4854d080e2ed22b6c1af0afe110c60d8c0f032f065c275456180de110c5fb810f1759156601680331709154e28e85192a2e48722a5c51f0a3a14642618819103a477c3ef854a8a9b1fbcaa7409380de110c0d7840b080a306c5fb8bff2a9e1fd48f087430fb248245ea95672aed01be420806f08861f0c3df81af012620fc016857b0a9a0ed2049c4430f8601bc0d787bf0126053c904854d8fb24784aa784090f75024e22187c300f6035a037c1af0f7e15ec22187c31062210440684eb0f1620a441691e10fbe553c1da92090f7600b40a78093107e035c096806f0031110e2a681af0f7e1d242bd884100620ed422187df106a207428e85190982130c33a87c51b3e4e9441f8169029d11ce2398b468783) (ReplayFast.packedGroup 6 0x1cc4078955880eb06a456381411536043451a835715462b0c19c810d0a5206a44c68ac700ea28d20a0c10d0a5206a44c68ac7146a10e41338aa3158611744b9847b00eb01d40a08ab884cf04340d4843915062b0c3988ac7146a072c22a80f11556186434783e304cd10e608693a315861174220897283532b0c2218aa30e3e043451a844706d22a6c4fc843902fe06a405084551275111e2218aa3021a28d44fc832f06b20ce4826444386de10c622a872313ba186c3248b1481e311740788972821b2b0c1fe810d08aa0372086c45519ea11744b9847b15460dcc3d287f9021a0ce21fec43b0cf10fbe2b78abe86730e1c22e897308f615bc55f871f041e115433c8619274e28d4220811b158e263454d830900a607c4351817f0c7e2742078c43d23ee2aaa03ac45d12e601d41ae930d257610f40788aab111e0ff45584141957e11744b98141158e0d7498692bb087610f4555860107de10c41e1847e828311744b984fd0d562bfc0a0834b06722aaa220cac30c06225c5638aa3146a0d7413c930103ca4bfc55589f908be2afc4c6843d261510e64ec813f1469106621a8618870715e41c143e993860c5c52b43e7a0be392482790530baa51321f2c4b70a1e142a1e7c5b315cd0d0e1408342878319844594115a3f2045434043bb9f1a3dd47168c6f1f150ee621d8c48875306e44b089470e520d4c1af89f4803f1a8c3c0801e860705fc9fa427384e6456a12ac04d0605071e10e843883470f3c90e4113831e127a06ec1131b3e0372089c0dd07723cd483d80330226426484890950af216140b290550706155c7d540dd87c242441dc8f351c9e05a483d83c1022642641d490410c62071c95780170f120cc406e8ec320f6044c84c82e104a903760d180dc875341ec0e38ec307723cd4727909705a61204834828b1ff5071e1dc8f35007a0a4465a906905b24152089c3b91e6a424483d8033022600e46cf90950ce20a6416b87db208247341d482250c6a3eaa089d07b0772424431f8e4f0776487484a87e30eae071c7d5836320aa32d401e8ec302260a2c7fd8481212d071e1dc8f3505ae410413092af0026071c1d443b987ce42641dc8e4f212241ec90e83bb0fc642543ab93a520aa0d8c1f243e78772393c84b909107ce42549d2938b20aa3eac0b680430bd641ea1f3c3bb077342446cf9095195a41541dc92f304be3eac83d9311108e47141f380010cda0b9c17491b920810f9e8488cad20aa0ee4979825f1f56367c84a907b262221343f09263212d0ee66568d9f212a0ee484c43c184c20f021f2c8e91f550f3e3f1875706c50f06a228faa8777168c1f043b9a0aa41ec2bc83a91e6a01ec06b8ec300620ed43ed91cd17f20e147d543a985ba41521d0c74b1be90e1603d884486533a44194862a87071ea49e482988187030c64943819ae62c3a1bfc2db05b201fa1bdc9eb06f6367c735437ba246440c016837b051a1d1c80d437ba2463b74014837b22420184432837f2216440c1c0901b07a6587c8898fc90882098420b89190b4d0e062be89c686ff011403088652c0e440a1bdd12318de440a023c047142d0cceaaa839d03ad07f608d92c8836b06d40dd81fc85e713cc1bf41f78e3a1c645bc411d87060e841ef402f805e00ac70d411b8b92046600c80ae800b3d3c7af8119000a3d5408d840b1d41046e08c80051eaa10145b18f5282333cbc7a78f5f0afa04647508031076a1f6c3ee91cd2436046cac78f5c823700147aa83d907a6389c08e8f5082333d6c7a78f5f0afa00147aa84071ea6175414682911e423d3436285f3066623545078c7706623d0426385af1eae2f645fa950080df51e42a488fa800b3d3c0028ea100de0a34790406f80de389c7af857d0bae17bc42891d71e5e04647ae94f923a60a5414b81f71e2904667af85d70afa0bcca6391d3052a221a037c02d0e8e3d7a002c0051c4e03ec08d8f5d0062028421d8f2f00de3d4408c8f211ebe1104b0f84171e2a246413085a68233360414a82971e2a09848f4406f9ebe0014713804501f600c4050843b0afa498ca7c889b082a282c3ec87dd0a9213848ef921b28d6546c2f8400582363d7401880a1087630e47af857d1e5e03f408c8f21260a53e4505844127a21f643f187dd0a9215542e885d3082e002c04091df0ec6486c1eb8919015a17c47a88f57040e1c5c1df84a100de128c24c800482374a343ee921b1ebe0dec7a685f1023603f4797411ba51a1f8c3b1811a86f74a343ee921b0ff60a2c79042f39e9e3c542c582f311863a82179cf4f1e2a0a3479788c91e41099e21a841083eb48441e8859b03e9077e36686d10479072e227860110e106be2ae855f1179068e97885810e46216a0cbc48d070a26520bcc25d23d1053e2cd83cf140a009209ac72f177104960598650810b0ea4042411d81f251d2088c36910420de2087c9c3063226e2002c00503bd0426002878481e700141bd40e1800a03ca05fc0050f0d024e002888280fb001443f406f800a210a020c6d30d9e08f201ad1b3039e072a006c58b0831001601a8005001a0f4c3a44005800a00346d0403581c20a44020806f1082354c69682d9006901be070800d0e92101c6db852d1bdd0106037800d07fe2ef4070806f051a00f4582800d00fa37a46468cf1008232fa03ec0e100de0a3401e8b051b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x974192831f1d0e3f7c2249029051a3bc407c8951135e261c6b9828b24de26a2224d4bb04ea1e9a098c0dd21fe11240988e8701f2117c77844a385b644d2098d0ff110e128c2b18397072a04c4aa54449873a041c62290ff018626c44b289a905b6556489a8361131d035603680dd22f6030c06a913505220a2c7789029089243fc2518e8701f2266418b965a889309a412e8e8708923f7a06ac06d01ba45ec8be857505b643fc134825d1d0e3f7c06a8f73005612f4146902904ea175c14b885115be0d6c2f644bd9d0e45ec8be85751de203e445c40d59d0e03748bd80c301ae0354778924f22fe03e451742db85b60b648bf80d51ee5014e00a8052896f2e841ee44a381ba221c136829105163f7c8be917b1de208ec8144441802a45fc9d28f73086a3bc48be82d705be431489a801305161104814446ba1fe117e061829101ae44d416c8f72889303e459a44419fbe010c01480dd01f208dcab5879e887f475c6f882d720190fa6118822702e90cfe047809128c90ca62ba80290d5d0c9e29c853b0dea57c2082c10505ba0b4479643078fb242c4859900904ea3eda170c3230496071a12cc441162108ce13395371765076629782a282ab0374194965a821f043c18d83e8821b172c3418015071a0a4c1708631021a0cfc0aa4173802a27e462292e682a700b4a82405b836a016c163413d976627b419341318dea3dfa05cc44504b100563468251002a1a3405c82bd04d64b9a05cc01502e61a342c0850f0e4e29a49c792710fee16fc05c96570b72164c2ca832d060e269c0f181f302a604c443995bd193a08ca00ac68d04d60a44a2b832f03b200541b78393027a47d430e4265807e0e220b9c51102e60db4346825184d60cba0b9c68d0b0205cc197826506e6159c06591b482e716043468173270609ac2e64173842e1a342dc832d02e64e4c3c480cb04a10e8eb30965f0a12598a1bbcb5517a2011c09f831b000904be5e8812f0302011a193c5e313cd0c0e36288b685df00845fe42059642245a049c4a32652011404941ad8b960c94a0b418382fe0c5c102835902960ad4177838b0dc61b940d6830281271c641bb867f2852279432a8577295616243208847239a477c3c6818310c217e4049432197060c3a0c0c35f089105f6396845e82e7085c9df4109820621ea036c9d7097a2af40b98ac5021201b425b410993ae28cc084806d00ea2a8418e84bd157a12fc197837a8213085c08487c1153104264eb806d00ea05cc5628643097a2af425f8a6d12e2084435183550dc2138c1d18ab680db05cc56284bd157a0c9c5508109146614441d180cb042e0db440391b523662adc6088a9900da138c545835527e504261938aa102e62b1425e8abd033213a40848e05106649040c0955915320d844eb843f02fa149c55b418182e60d7c562410982e62b141af84bd14da200421d8327154224e455b818102e62b143508abd09d21c5c4b8810310f61b1c31f83211516275c89281091532033c9d18a80864f05cc5628a6d097a2af4193843b100219e449c8a33156e0d7408187d30981040e3bf87cb189a040c9924327870e12f455e8173158a130c519835b09964c2c9bc84e3156e3c9c6dc89d709762abc46793c5064e11aa265c31713ad130e0b98ac5097a2af4702883d0faa13060b98ac52826275a0b9c3e513ae553425e8abd00ea12fc1bd8373146612f455e8075097e05cc197967b099a1aac54c8ab709ca11ca25ed347098212f455744c188a62b1426084e105e62adc9aa84e7146512f626084e108a6275c29f888d00ea2a845628a6d12e212f443644c188a6130c281853f1542223403a871d14da25c426080a10362275a261d3b11465130600c8812896f2c1c03a44a78cbe281a251c20b1256307a250c78f14a9110656d82ab131d042e9ea810b278d10c644093c6857b10c42e48cb50b0610d400a84550b8a17243d28293065e0cb4398839b10e207842fe9625114a0af4afa443180a610c43018893094e1724650407b803211041488269072a078c1cb86f52c86097c03d80d700fe367c2508fcf225a239c88444a18e5a552a220c019048a11041348a7104be367caa58fcf1dca44b42c59357109a1f841d8910888830064134825f020e076ca8184a103c6110437a849f072d128600c826904be076c0839503072a127e1b0928a826b4f1c13d8134848b463c6cf849f195a44bc03d80d71e2200c48d284a123320f548d182452321128624f90a9234a01ec06b8f11006203f46de86c304be3fba24fc3851fde01fc8d1918f00660064134826d225e0e0c8d2447f8d2e01d223dc8f511e111d64928067140a11d446e4225861a2542009c22500262dda239c20d0a66490c28a425984b22f02238c32306e111ae32f927d1b810d5e1ab890488d3162c5c4445f8cb61a6222ec0cb0ab5111e2eb947904ea2142220d643003110e6589860516850136026896a8837106c2be85752191106e031857921c10fbe16f8f2c86170c2c4e9406d883601b21dec00707bd0c0e1a98302862b0c545f043a586be176a0f3c01303cd02f632e80bc86af0dfc28043438cc60e9219cc6b50685099e0888bb284b7160c48a41f9802e096a0d4c03f03f105062c084ca821b0c241de407788da01da078c1e303e6075203acac307de2b0c03a810d146a050454d81a9158e) (ReplayFast.packedGroup 6 0xa347208e7311de1d1a01dc03b04d6398c1308e39000639f404080831d0a12241e98e7b1cea06ac17382e92372396a041c00308ae020406b8e1b1cfa00ec1358e6304c238e41688e5b07a639cc73a8e830762163402587d923be47140e4823f04a639ea040c03b0b92020400183d31cea3a0c1358e7d1c96098471c84571ce623bc2be83b50fb2477c8e2818a8103172c01dc00308aa00ec95e808d00060f4c0408e8505ae029c72d4081886a00540868e62807710d470d8e73255e005c95e858300060f4c96485cd019a39d471c858700963a0c1d887d923be0efc24b854f002a05cc73140038076000c72d8081002a4e9474282d70119020601d80031cc602040418c5b0b8a27e2041c0030076398c036808184c217242e5954b0ad2552201dc0371ce63a0c03e808111dd000e001803b01064e94731816f0b92045c4658225130e06a44cc831712a1020e0018e83010300dc739807d0062073c70d403b800600fc95792f31d0639cc01b8e850b82386c94680310fba331c90d8549113e4e1473f86730076392a001c003006e3a0c73988ef00fb498c3ee921b27b61eaa001c5831d0639cc47780030c6253e41ee85cf0b2615c2001ce7311de057c0b284091ce623bc742808d1d0639e4904816507c61f8c3b1815f09c2160c5d18e1b1c96232c6f987a3015a53e472080830102067c2e785d300fa02fc413886f000639ec31d891927ba05ac30485930ecd01f67418e85011a39cc90487dd2436057c47787d902ca17c435e94f90ba617442e78e1b11961e8c04183e3101213842c18ba3029205ac73d947324021294267882300f905ae31d813727ba24b42a741659d0639cca7d8e7682bf39cc74188ef082a1d1c1468e40826b115409a92e10a1e22c439c41538a1e115430a92e10b6620dc1a04135802a1862098c19d26cd024e1058c1f0fa2219c40a87750faa024a094d04f018b41741758fa4807700dc6378e8509c200c42ba80a129f253ec45b85491cee101409888cb02be282c9c282070ce2567a01bc03721ea32b47409167025208e47768407227a0a3411c80c500760232062d02520e200dc87a91670066498c3ee921b0fb2475c2be914f0472054c3d79169052e2df47ec4037847244f48b380371dda101c52d914e806f44f48b38135014200dc20980c520e100de89e9167006e023401992630fc604d47408763047210148b184d720e104d601b808d05ba45a489e8585059e42fc8ae816b22ce0c2411c80390aae04d4776829304ae101404e85e70d2a2ee424e816484af44f401b808d22ce00cca7d914e826b44f401b808d05ba45a483885571fb2459c01992630fb2475c11c8407051a453c4939024806f00dc8b38e8114da035c7768129a0e203e4290913c818b3a0407c82390afa101433d914e806f031401b92f322d20b44a8190be818b459c01b825f1fb229b406b8eed227a08e41ea83b1228a540c3ec804b0b1a42fc8e286f0806f0c2400c907102520e141b98b8d006e29b409a8585027a087412b885f0916031212bc8b5054d04d6184869711fa597c115813513cd08e68b38239167241c211cd151227a15f411c90f51d0221d43f187ad20e203fc1588317134108e665683e083fb05a4046416583a2455a0a9c40b080e458c8a794a922cd000630c887d08320002064c0c9196900060a98d9f0002046c4c58011196a009c06194f90bae037415e828b1f3e32e472141538c060a540a9800102ca009c01f80c30236004415e94f907620a2c2eb87d905463c948188013087d05962e492ae82a700542e49459015d00060008e1f02a63bec7788c6f1df900060a98efb02ca097c758858b04d23b6c01c80dd1de23bdc33b9297108e21f40008efd04ea0f5c75c400182ca09a476d825f02a6000443e95492a96287462281db011e240a0b2c2bb02a705940a993a51d4a005477f82d7133a3b420b2c58302a6059470f81fd1d62010c00a8eff196a009c9d28ea500020b9c16f8ee90516037475c8297124208e20fec153274a3a9400a8eff00260b5c768415383fa3bfc0a98ea505ba3b6a0fec25704c2160c6cf83dd082210540fe84850c8e01442d3425782a63a942c18eb106c6095c70f43639de23bdc0198043118a1d5c3f183b50afa3bf20a9cedb1dee367c70f8ef108be3bfc9c58eb106c6054c77e445f9b3e387c77881a311d23ac215dc61900d900060008ef680270974009400185763b6c0b68e1f1de20e14758801904da3bec2c593110706211c00091c5061a08fa15dc2bb195a387a15dc06102d23a949d283e083172154a788497052a0cca063c18b05761bbc0f180c68883084458d42f186220bc21ebc28d0516104476d838d013a0f043fe4243845208ac1218134862b04fc1a980e0862735cc07f831485b724fc640423b876221d470c41319d2a29fc73c40d5807e229a061c0c3096e0f5c74380d521fe09ac22040d5896e030c1eb8e8706120354057917702da275a06ac0dd096e030c1eb8e8722fa09847ef804305b645dc89a816d05220a2c778924f205203e4a908236818718640988ef1018645ec06a917b0aea45f206ac06d052a037406a90ff08be0a2c8be9029062608ec07c8fdf04be3a1a22fc4a321fd04c68bd80c300da11ac8be8575052a0356134825d1d0e47647ef40c381ba45f4036917b018603541c3813104d2)) (q (ReplayFast.packedGroup 6 0x2e02289bb0482421479e92e90fc61d8c3ab8e57005609745be8ecb023e5244034800f211a002c8518a5d20e60a2c242829a823f3cf41208e5702d2427a054c0451e7a047c009904901523b2c14882d320e502a61208e571376421479e949f1342002c054411f937609048428e5729823eca041c121023e426c0e89048808b427c1208e571e7a417c01580451f661e443ab87e3047901160298045211a417c041825b0cde3cf41208e5702ce020c1e99085059e412402e802b098a125c48682870d661604028826109a1020e79e90850482395c2cf805d02ce00ac852867701061312022c2411cae091402290a4848b3cf41208e5720be00ac4dd84868483427c8428f3d00660064656905f04be09b47d98383214908f63eb9084837b429484f8045a10a00b411e90a90afe0ed43f18757008a06f40b4879b1e7a4e9482f423d808a00b400a905f213e05b43cd81bd0e9a1d5c2a191df0fc651ac3eb84991e7a122484d4235805236f484240af8a9254aa029cb8d015e014c970421f865244ca101c3cd0b41080619589e706f507b621d8377189209d20d0c31b06f501e69ad84051276369420283e107b6068410e869700f219e427b846d0c8e122c028800529a64b6c45d8565054605f41df813f047101e634b80790792197c2428b2307f206520d0c40509c20decaaa83e90cf213dc1e188bb05260e1411583c523f20ba41b0880f045a08444c184bf027e2de458696451649028e04b83d68097021c0258bdd209d012e04383d521f60e147e1804b088a0f6488291070aea16241bd904f26ae111c423884b202e477c8e2921b051607246d180a3244a440414a82e721fa07445ef40879cca39bc0d081cf010d0686100828b000615f411d87dd2436021ca3892231cda122c7384087843e080410180051cca15f470c83b103421f8c3ee833b1c921d8c90d808723ba399c734947103d9087e73285af043e0a4473683030005087e732840914b6399a101c28b0005080670c8e3f0bae1ddc73241ed880a39b20f3c64b0d2d06762db865d0d31059611480a481b70594529843d14a2036c52a419b8a2608f427f82810cb5062e1a68359062e26da0b7c5b705c105ae22284328223044455a4159803a079a0a9c2451d39017e02f8000829b0d2c0f641358042098a08dc0330d0d04663328ac0822b19ac08a41138562190c11040e1a15a0b641668f44816312c4489893480eb197c340401f928a007c84e8b6b1f59007e64288fb0b1638d40b48f1280030004970806c800301b400f80010579007e08c806c800301b4000801f01620dcc1b380748163288c51482ab031501d600f8375068219e200fc001081a0d2c221873119ea0d844b389b5003e4c64518401f881a01d418d8a370e2a062c511852909aa12fc27085a923ee28ac21e85fb0a621084516819b07c6044c52c4001881a01d41a582570002007c221839d06c20804070864302361c544ea8a89063604fc9b780b11559046e20680750c86080438d8b0709d205bc4e5824101fa08d2070c40d00ea276c0b589e1153a087c18a8a8f029a02c455940db889e046a00fc40d00ea095c000815301c21c54321819906ea036c07689f9027e4dbc002801f007e2c84439950302b21f1c5918c09247e0f3ca234001881a000419740e1954a2a14155816a803f12d40ce4001881a095c1968309069604d41b0800113b605ac54e813f01c205345cd8ab2800308041b08309081a01d432187150002272c583894d027e4dbc54b8a9505e62a4a000c40d00ea1c54321825704020d8409a81990696007c09f816f040608d407e800108b20eca101c4e92632275200fc40d00ea1c543218257040204d4196830903320d2c00f84e9263227549b78aad03364812100c201040605ba12bc40d00ea0d2c12b836f06c22b1454c89d7160e04fc1008abd0a6e007a22ac62d1239071e0e38194881b01b422a8b1c878b0b5445182290685072e1e289cc8237186420685c90236072c197445d83220d1222bc4532ce10ef61de8be4853b0a74455443f94d213c221ac2590562088460e8252854b3cec1528f36883308e41df82b10a2e0882116ca4114ee08b452543e994da188a1bbca6d06ed09665368258866729b419943a394da0e8a1eeca6d07d105565368154825f29b409743d794da289219bca6d066d03b653680ec877f29b4250436394da217a1a0ca6d191d084e536821285d329b44d942d194da2baa0ebca6d03ad0aee5368bb6856329b4232429994da23aa023ca6d008d05d6536817481b729b406d427594da200212bca6d280d094e5368a12847f29b4b31423994da596a112ca6d2cc10886536965e841729b45aa40eb94da03aa0d5ca6d0441067e5368950833b29b44b7418b94da255a0b9ca6d130105be536894282d729b44ba416594da257a0afca6d12c9052653689b0822f29b44bf40bf89f61172040c5830b9901be0468fa720e24134836906300660e0a01dc6cb08fd000e73980811c363a0c1d887dd2436000c01d806f006d000e337803b006e39f43388e850b0a020470d8e8307621f6c8e680bf0fba486c01880030be253ec35d8e77080a57f205fc0bf1d0600ec01b94771c7204362c5935681af00c43a340bf9cc6020470d8031007600dc73e8677053202b63ed91cd0b59020e24b89888103000c741845701ae) (q (ReplayFast.packedGroup 6 0xa44287938f26be192405d8051132e0a3401e81cf003a00940358089196a022a044c291007a0114028850f26be192405d802500d64e3c1158997051a073c044808b9b4e04cc16180a08113143c9c78a6926be192412e826904061e64044406b845631143938cb504ba16fc1e6843e803b0a4414680450d76014400581cf00d6030c05c850f14d200f400e844b01a63114393831f196a09a41cc82d30116305c81f841b084a391a069c045052200f4146801d08961aec028800b039e01ac061850f06e6036c8408ff7034a034c06e840720f20b64169904f207e32d409b908320fa15d463b40d380a6034a06dc0530066283c2eb85d520023fe40d2840701ba034eb0080da81873fd483185d718d102e69a380448143279c611408b827e0d4c03ac05313e10146022807516ca0114148850f14d20a3405d935f00ea022c151938f007a515c3248585039e028405c85a1018601cc4f98c9900a216c48ed40c3a6be515c1f080b984da1142050c0530a1e4e3c9af94570c9216141b986a70ae24db4b3d83f1014232d413681ed02a9028664c8a62811700f4a2b825f078d01d602980450522143c534803d26be515c32485850176265c1b9828d039e101c0448075049a092c12e824708960444a9b8259077e279c12983531aa101d69af85850c92143c5348089271e515c4cb82a300ea16e42d08c99088a014c110863f06e6114c029823f087608944ae850907aa0c244a540898d4e17a42b840758a1e4d7ca2b938f0b0a18fc4cb8373070e49bc6228727196a09a42df8075006e000c0318c6f02423f4203ac58700a610ec64c9555077601d408d91830f56466a03ac053034a256453289c111da29d2022c053051a00f414881cf00da08ac03a80bb0196022c02281750142158c071404580a608ac022815907ba08c401282470111028602980c30116034c05c80cb017601d4036822b051a00f414881cf02ea158c1ca839703c2078c37983470142038413783f513e6552c092800505be01ea070c05302ea03fca4480e081ff1b240f78651119a0b2a050c05302ea0e540f083970de60d1c02f926f0142138420485e907521b241fa824b0ae1030e029808b01a602e406580bb00ea01b4115828d007a0a440e7826d04c20f742b183f52a960014043802b01fe030c88c8fc72032498c2eb87d9141e475c38589270812443a07fc1cf01c5022e06980b9019602ec03a806d04560a3414881cf011a022c1368261000603fc89f90f70d223f6a07fc291039e0234036828d045601d405d80cb0172034c045826d0006098407f80c321da1a447ea40ff839e09b40018261080e0f4c500847b0bd6408c7e89133238e44c2045c1cf011a00f401b80ff04be000c015812f0aea31bc26c80c32046101c90c913310a2215c04591d723c21d5413b8deb07d652441988295082e0b6c898412fa2a618dc203805d15a6167c0fc882481ff014c01b826f13e603fc8a9913f21ee3f6c203840b08a600cc1c1818f04e503fe07f902305d63e6a07fc5d7088e299c7e840d380ea01b4146803d052232d412e826901a6000c01b806318de408c2238fd081a7014c036826904ba00f405c80cb00ea08ac1468291039e0f749378563063e034c4ac811f06be27045208d7314e9034e06980e3881657f2069c0c31e4a38ac0a88f80817301b421d89c900a6032c05d807500da08ac146803d0522073c071825f01720f74046816321ce43dc06990148173014c03680e3017627cc21d80cb04560a440e7926f0ac60e5409781e103c6079405c864481c7014c06580bb00ea01b4115828d007a0a440e780ff0772038c93783dd02ea08c4123815901120092071c053087600f40e7812f25fe05d402f83950c8a038c0f081e303ca02e62048125017211f424940ff800605b4029808d0006059c07f819e82db439c87b8151202904a62ba88b882432e5c224902280c7018c5cb8fda823f014c50f838116f102a602980a9056101d6036803d0522073c05d80cb00ea140c2058409023d02260c88088823f014c06e811f024227241f0825f025e04a432281638ffa0f04aa4412180a6037465a826d07da07b432289fc823f002c04690631a82419a03ac00b051a0a440e78075011a3fd4069906280eb032c05d800b00da08ac146803d0522073c03a84072bfa014c2b1957504622cf4a7e88d72102400479c80d380661d1a03ac495091e18bcb238563046253f403a8707090600743804075894e01d2056c627011902a61aa825881134d049ba857080db014c036408593a60c2c1f7840e81071f3417f406b9e663c7c2be85c280d3014caa440458a6a097432c402d83560e22007c58b01a5002e0078e57070a427c7d9800f1cae002c0e78ecb210a00c4656905f0706367c852400f8016003c2c2806928ee011482f400f805a003c85290a90ce2427a034c00f1f66002c0e78ecb046a4292022c02d001e429433b909e805b003c8529085015a37d2007c5a3005a0f4c007402d8016073c016801120bd00b60429085005a0ebc3f18757213e05b4035400f837a4232005c04500160044852400b815226ec1209085073e011479e8e5700564ba43ec91c5001641240098fb30446010ca3d94db29c208d4a2282e7019e3b2c0b18083051a03cc39b80892009002e79e800b05ae42a2005c241210a395c0058b971f65) (ReplayFast.packedGroup 6 0x30e136825f003216141ff837d01860f5400e841101c608640be81ad0aca0fec53140e381c6090439793ed05aa100a071c17d035a15945f940c380320ffc13681e7043a097c1ed843b02720a2c1518241073a041c1b0819701c601fe061807f2ab204da0cbc30d022e025c099955900e904e6136825f00320ffc2b182410e5e071a03dc04b0b6a4ba4002403b929e16aa00cc039007601ec00c80730272002406a827f02a748549994139807601ec1c28cad1b3e1a5c14580e5027200844c8812d27f2054c47f81c10209054e00c822b070a007401c820102a61cbc23a8503037d054e01c8105047e1dec21b83d509e904e600c822b00e60e14656803913e6266c9408a4d05060dcc08385e304e501ee01d828b00f632b41ab410584c205d41bd407b807600e44a0801900e6266cb20403b995a00ec00e803900f612440e88019070a08ac8fc81b3060901ee143803b00720024a8e81c3140500ee00e8cad02a601ec6cf869700760aac000818f070a08ac152403b850e01ec0a98cad1b3e1a5c00e803900c20e1401d822b020a05d40258fa516d64172082c30524220c049fc80830bc61bd438292810802070c0cb407b995a01ec082803280f7054c656803900c2006412f826d045629c409c818f03b601ec0ba804b000a482416b830682a732b414380390cde0a4403d8153092a367c365801904be08ac09c829b0a2209a20a9c29100f601840a9866f195a00746cf86cb01620aac11a804b07ee44b2155c0390032097c11587828523006465682870522367c365866f0072097c11587830556044c1b9829b16510aae12f822b1b3e32b400e82a5873a041c0ed9281165205d41bd807903f206fa148ccad050e00e424a84911b3e1b2c00c825f04562824148829b89c219bc1a5836f06e614140d2819f048a064c11f82352c790a46365866f0226076c0ba837b0ce21672146c0d71ffd0a1e00e829284ef138c26a41a39d823b347628ebd1c2e068c756427584ba0034789422d8a22123a02bc37300ad014e029822c8227014c089427380a610d2134c05308310206029808084c7014c1f4425980a60962130c0530665096e02983a284af014c1ee425380a6203a03dc05300f507de02981f6849b014c4c1424b80a6096a122c053077d09060298362847f014c174423d80a60b420ebc05303ad08e6029842c846b014c15d422580a60ac2023c053008d039e02980e68447014c97340cd80a60332110c0531325086e029834e8433014c3fe420b80a6275a101c053154d07be029842883db014c30741cf80a6094a0dfc0532aa906f6029823e834b014c11c419f80a608920c9c0532c69063e029822082eb014caa5416d80a6082a0b3c0530e69058e029819e82bf014c592415580a62b7a0a8c05313c5053e0298b2e8293014c571414580a629ba09bc053161504ce0298a16825f014c574412580a62d22090c05302bd046e02989e8822f014c4e0411180a62bda07fc053029103de029811681c7014c57e40e180a62b6a06dc05315e1034e0298a3a8193014c52f40c380a6290205dc053142102e60298ad0816f014c5b640a780a6238a050c05311c1025e0298a1e8117014c5ba408980a62d5a03fc053161d01ae0298af880af014c5bc404580a62bba021c1cf008a010c979803f160a32b403580150e1e540c0a3848b024e015c2c38049064a01fc0d5845b011210ac20a4089864a19bc19b829505ea053459980370006018c47d857523b23f4203fccad002a54fa02bc489008601ac01f8147024e02243878cad002a015c03f845a811348fc17d927480ff29cc1e8405780d600fc3878147024e010c9798cad002a015c93a923f1311015e417832518920f4422681aa8087015c245804280af01ac387848b0c9612242c2803f00d6015c902807f0d4e59d4195407f90e6053a02bd2f30c92161402b88ab0916122401f83d12c76166c02082930326195a02bc6490c964bcc01f8b05195a01ac00a81e503e6015c0df9503065629cc636406b828a12242458373002a32b4582858500d6141c10c8c8b00920cac2b3920503d60ef2035c0cb042a01149798585028a2c1424480cb00d61a2c3428647064613242b8807f079a0b1a03fc01b013a025c1498667083901ae029848b06e649d44f68db925ee006c16a80b7085a1cd42374045995a00541ef4043a5ea0852009d0a70d8200da008c03305be0d2c5d780111e7602140098f130b162efc15293851e65009e6cf80430566009c5d782910516002c5df803300d60b747998e251d3e011478f406b810e413c75e805189023fca013c49100a6010c1358583019218ec05385930ae20f4c10d8410802300cc0088cb5004e010c06482b31b3e3ccc7128e9f07621f7490d80451e3e0a2c911808c808b0ec43ee921b0fc61d8c3ec91d70af62224627854128de381c07b95b28087367c0198085102e0414148828b0022310c0218e2502a23c7a021c2d71c8e12047f84033808600cc5d7808500263ed400e90a7210e162c4618ecc80670a2c803908700fe00cc3a3800a8087421c03f85831b3e39640218c611d9a002c1d884810fc6401c850876f0ec60a2c0b482c520e9010e6cf8e59210e01fc135826120c23ed40b380430bd6002a01ec58b0086137c2d540259f5a17fc7da401d808a0a4401e801d0a1e515c36f401d808a)))) (q (q (ReplayFast.packedGroup 6 0x3dc05380f901e6028406d819902a21c6418b813f0362001427084532a060c9a079c0a101b6054403683230222253417680f2814f028406d835d02a201b40538323022222fc4a680f2814f01b401c831d06e20442050c19902a21c6407b806d09d205f41918317036207c407d803881270d7407b809301b613a40c5930c812701b404984710221024e0a8831d014e0284049812f05e6056c33584b308c60112079c04505e604ba068c06b01820244070806d01a203dc0aa821b01a655640bf843b0292172c08193ad01fa04bc23084bb02a1034606080e1012205541a883fd004605441f183170d3a4de402284bb018e04ba048c15101c20674048819103422bec57a8173041201b49ac8a3d073a05fc18f8ad5056a03cc0689257089a2b920d0c19d01220644070806d268e2bcc15c836f159e0dcc14382b5147209c4914835328620cd20c8c06d26860eac57a4091812202d40b58190812300c403681ad0b960c940ce8aed097602441bd830d15a906769a186bb033a028c0d084b9035e24f456c41af80da0c7c56c41a181464d0c57986bb00da2b6418f81a0833b01b40cdc3250e5a06742e58091151a01ca0cbc035097604ba01ac035029106460518afa82d705ac08880b502a905ae088816b02a21c7ca91831d107a0dcc3ea95dd01a505ae07b843b029204440a880b5097e384c0aa80452782034c272956c8183028c03540b5814601ac0a8806d06e60ae435c80f701a6013c25f806d05721c6c108813f016a2b342728473099a2b2205ac4bf0e36052c4d180c10c7e13846eb40a381ee044405a80a302a2055418e8479097e1a241c7812f02921384271816b0089028e0be815100da041c18f80b9014635ca05ac17d00da02d40838151063e190c18980b8816b05f435d852902aa028c05a8319047e4de2051c0a3029105f60be80d2831710ec081814882fb04445838150829310f40a44171842208340b141039c160d743e98103127201120b7c373044504e62e5806c821710c408540418b220104111410f8cca25aa086c29528f904260e68cbc81e30694112819f04821a9412240c593ce0804828903b1f4a242c82b40c3844207dc0738b3a816b01ac1ad815481533b64a268ee28147111433c4035888a00d2003c00707a1021e1d3819480fb10bc051407b8d420d7c084929c80f3114c00e841480e70064137406f803a08ac3b4841280cb1374032824e80b3193c32488aa807700ec143404b84f20a1a01dc229133500e600c8086806b0aa4a1e81af115900c61b78996803301bc00c83ff00b20184025940d00de018400c83ff00b2012c6cf85b50aae00743ed91cd006a01f48e580311d5d00d600c83ff00b2030c2ab8d9f0fb6473401c87d91012475c01a803b00de51641bd801d1f963b8488e82371216515480e910d098e0f5432b8079082100d6037806100320ffc02c8d9f006a1224b23807b0d761f7490d85f080df018400c83ff00b2012c00e8ee30062367c89585571f9a16d46da403b8032367c2ab805907fe0184062804a807342cc7db810d216100d600c864b018601bc03083ff00b2012c2c2803928b2155c6cf807324fe00ec145845d0032516401c83ff0b0a0164030804b00de030c32585571b3e01cc01d828b0ac60074337807f043a16d405a8037015208c41538511006902d605a80311d5e3b5c8f28295015102d69c2947b0a9253e47e6403b803a19bc03f80f124fe038c01d407fa0ba3e94a408ebc80770874151807f043a0a8c2da866f003a09640be872d074e132403c83ad193a1f643ed80b523ae473401d912b1f963b8411b901c80ff007415a81cf073a041c0be83a700f2105421d807e81e33b3c7db94812161038e0c88348818701bc02c801d003216141ff80390c6251642ab91b928ca09b40028331044e065c071927f01e20a3c94a8367018503c600c80e307fe5164136927f043a01bc8db802128ca155c00e858505160a040cd82c1038e072c1ea8b6e81c70064037808f0a1e2852037c01907fe016400e8585007201bc31894590aae01cc1368243032e038c0478267052622bc29240e3803a0b8c07881e303e60a4c0ea951d06620d9c00292950187091409f81a480df00641ff801d0b0a00e41c280c280b301bc02c801d003216141ff80390aae030c337817481870bfc2f1808303d607cc2b2856b050604e404f406f80b219bc00c858507fe023c133953700d1016600e80190b0a0ffc01c80c328b2155c039826d032e016404780e313ce099c1b982932a06043c457806f0316585202cc01907fe5164136819700e6155c318801d0b0a00e410e927f02de0a4c078946517e201640cd89cd0396090439583d503860372078c2e3115e03c20b7c01907fe155c31880392a3a05bca32964100420f020b7c28b06ce06cc00c94590aae09b41ff821d054649fc0f381970c6200742c2803900c229e41e091f907e6144c09c816f03960f540e180dd048a08940cf81a5037a12ec0b841c3808e0c5c11e41b38032516413683ff0432065e2c28c450466071419f40c3803200e4061945682730fe42b840c380320ffc12f80c300d20df410c413796b606441ba40c3818609b412f80190b0a0ffc0ed8175071a05f414585cf0016299c8418fa908d23fda06fc0df03b1030e12f801907fe030c07181db02e9038e0c7824313cd) (ReplayFast.packedGroup 6 0x241c07c8073018e163c26e80b080eb06cc036405d809a0a2c003801d0072028c0b1820b1a3603e4039822b045206cc0ac80b1018e046c1338ecf056a01d422a80e2809b017464d801d00320cbc1958007009a0a1c04b810301fa27241ef843b076e01fc1b9811302d21c5425480230a22044404e85e7278a4bda03fc103003203b45908a910e1e48143348be500fd025e1438043065e08a41158c9b0656065c06080bb0cca043c0a98a90809b0174021832f045208ac64d80190656001c1458155020603f41ef83b7009a0dcc1b3811302d248e438a84a90221013643995030e1e1f34026842718d9017602e8287003a001c04b809b2b76063a04dc00700ba0a1c04b8103003a00640c081692a7e143c0c58596812f0cbc114822b19360cac0cb80c10176199408787cd0d6648540d08491091e077c2b3407f81fa064c07f8111035a0404089813f06e6063a02ec32f0452326c195822b051605441a58019000e27241ef843b076e01740c7837327620d9c0898213247206b202ec103027e025c78c93470315015e0c581bf018211dc0334025803a006401b828b029d004600c8e251e763a7c79982750761001e00580110d76001c01c801920ba00742ba8ebd0052413c11d8a0f0fbe175c4168ff305164134287865720b6131c910400780220094021801d000e00640058bbf06e61aec45b8f33128a0adc08b400780224d1c1b9832b004a010c00e8c9b0032193c0d5836904ce1b4c36786d5184a24ec5a08445091e0f7c08e809b000d00960088373040a00441978c9b26be002c00e8019006626941bc800f00190046008801d004a00fc02b848925e6122c93a8073002618b439e8287109e195a02bc01d00321b2c82783df00fe0174009828701ca413406a827f0871004e00e8012804b0074012808f0026308a012c01d175e004e14580ab0df24a52008c00b06560b9c00c801d19360044021816701ae004c02b80250ce2063202bc00b061e1b0402b8a48802726948418ec91caa3ec400983ad0052283c05787d881af006402181670016269400e828b01ae055c7d6818d9ca20e8483f41679cb2429c7da83a1210d055e06b867102ae19c41d688fb0fba15245e541579c9a06347d440d7a1063b2406b900280230cbc1158c9b065600440478567184a07ac0f18157009200646a283bd02ce11ba008c01d0022002c4d28033065e326c00c800d0642007400c800b0516053c338801f1a35053e8418ec91caa1204801409781fa10ec0b481130e2a0b943db87b510721ffc3e88e05243e577407f844d029d00ae53e8019000600dc046802b00c615446378fd0801f2efc5e98c3f001e205a025c295012d00d6025803483370a540cd4047852a011a078c29501e1042e085803480cb019401a4105852a041202cc0590069037e06f803480fb0a5403e4001852a00020e2c3c50069070e14e803482270a5408941bd852a09ca0b2c165006906ce121803483630a5416d41af852a09820d6c29504b5069623a803482f30a540bc41a1915200d20cfc29526ed067617e803483330a5415740a5814a00d20cbc2f5006905660ac8034829b053401a419185aa00d209ac2950269026614a8098831f0a54122418b852a08fa0c4c29517550616535803483070a540eb417f852a2a320beca09006905ce5af803482e30a5411c416b852a08d20b4c2950449056e305803482ab2a7c01a4151857e00d20a5c783006901c6038803482930bdc01a40e981d200d20a2c72f006904ce45a803482634fb401a412f852a07ba090c295039d017e14a805e82230a540de4103852a069207fc295033d03f614a818e81f721a401a40f78c1a00d207ac8ab006903ce97f803481d7228c01a40e1854e00d206dd24b0069034e150803481a30a8c01a40cf8c0e00d2064c29501d5031e1238034818309f401a40bb84f600d205cc29f006902d614a8288814f17841b540a3808a001204bc3df00fa104a049d27b06e9024604881210192033c220409186be081c07f890f0111022e045835f028901ee0fe800280f31a5c0438489240a480a03bc4531b49005600a93a5004d01ae9d18034809f234401a400da13a394483f825d10ea00347d6404780da013c9a1819b012e04cc68d806106c2011c0358a3f022d01ae321817109d20d7c0c2942f026202ec34f84f718a9011e04b81330876011c1fe8939022e26f403d80ba80c304cc68d80970c8601d4126831f020e045caac81dd008e2c240df404f86de0a1c266804f2cf6143c35494850cad00d601a850300f101161bd8169007100d601a8155008a0d84048404581b60114051806d0ac600d40aa4045806a011457080db132e05aa022c06d0ac6036c05a8af302d6030201ac03500d60f9401a806b268e05ac06d403580c2034c9d880db06b61aec068806101a60d9c0c493bd01460544036803501720c8c3308da7003201dc23d91b1058d00d6051866f00c2034c35d80d106ce054407b820f00da0c4443b87d10fa61dd43de88390b9600dc2d68847238a024c0978035286e031c02240938622052c25d82f129c2507a030c15101ee066404980b90622018406d817d03e2065cabf406181260e1c03095b1065501860a8809301720c44ab187d30efe1f443ba814b033204fc0c181d3074a00140708061008a1c3c07a82f30143114c2fa40938126)) (q (ReplayFast.packedGroup 6 0x21cc3879503007e311403980c707c20f7c008802b24e90046063822b1322004414581c315520e5a008c0f7080a07e2001c00f000e010c036887300060dbc393802306ca007c36c400380da08ac007803f000e051c096950310e60c7c0218309002249bc4e4848d07be10ec27083b7088a006c02380210672019c0df80030116039c01240218042094c08f84bf00a655640af401b801e010c003806d2a0600fc0a3812d04ba08ac008926f139210ec53e801d10e60c7c1c3806b028a0a6403381bf10760eb43f187ad055a2d82008c06d04ba08ac007803f000e21cc387804307220a2c132814b14e60322007c007001e041c00c800f00ba003c0038c4500da08ac114803100220a1c1c68395072e01244f6808f24ea07840f186f30dee267c1a280b302ca2e1c00d80b4802301b400380110336003c003806d05160d840188229045600746228049011e0034124921124060952008c06d000e00c4008942d03ca03a2008c06d000e03ec0ba800f000e0e7407d8c4506c20042018c00700da00c40198047006e0dfc47a4037800e00cc023800f014500ce0078007071a03ec0ba800701f601ac007838d188a0e74008c011000900c6007869700da003c0038c4506c200341458229045600742488b2907c248542028254801b00340ba800480570d0c4c4400f800e036400e8007001e0dbc143802b26be59ec35686cd021a104a015c007001e0dbc93481e3050e00c403580c100460cb4032935e80470974015402180a6094c352811e801f006400383e107be00bc011806d008e0c7c115800f009227b4328812f0c5a11bc389873307260a1c0c480212bfa138400c83df076e0f8421d844500060096048808a8007000c89c803718de457a010c1bf079600ec0108252801f001c00c83df005e008c0bc806d045608a418f849103a212ac007828724de261404281bf004a0a0c64c400f800e00641ef802f004605e4036831f0922074411595fd008e0f8421d801d06960d84145800f001a3c649a184f704a6039c25f805303d202da007c00b128a310c019800f051900be192806c8047001c035801907be0edc1f0843b003a0c24036825d063e08ac1148191026205140d295fd09c2008c31f8049176605cc07b85f70dee0a2c1cd926f03fe0a6401781bf2caa0ea44b081b901de039c2848423024900be60b873f015a293a011c191028a0694003806b092248540be828b24de008a015c12303ca0164919804e804b017c0e88923004706fc4c2402180f612fc0dc400d801a093200fc19f050d0046030800d827e014a003c01d000e003400886970c8e11b402e873d043a00fc00c945707be167c0ca801f009605fc163828300f1007e0ce80f5094e036a008c01d000e01b4191800d00862fac00c89c907be007c0108007001a010c0368011139200641ef825d0456126c01f866f033a02940aa814501c20694095814313220a2c202872101b6053401b8587000623ec031821f1dcd0046003806d064600340218beb002200644e483df003e008601f84450042050c011933300fa07442cc819900b606d400d8c7880431c3c43980c90059007e395850703f6113442e89ce8023010c115849b007e19bc052812b0286006412e8155028a0a2c390814d061d003600e800d00ba001c39e927f081a56a4008801904520f841ef859f032a2624222882f094e02941fc82f913de06c2008c0070d2e0036006801907c10036003866f001a103400c801d04ba08ac11480110c96007c143833d0b0e56ec12b808d006e000c01788fb00c623e40948fd0803f001c008864b00320f7c006840d045208ac12e801d06120a2c0ad810302d201dc07f801f091e08b4202818f021204fc4978110803f191c342868b090a104c0b884c908ce248c269848300424bda008c007001a1034114822b04ba007400c8323092207440088997130a56ec12b807b00550046003849103a2125424d8beb00320f7c20682290516034408189312b62144409b80f101fe0f2c026400d800e19bc00c801d07be0154325800d050e0cf42cf830f2b76007c022400d800e0154323864d003a0064005866f06960a2c01289bb00da004412e800d01d6015c24784050c66299c726803d1f51015e32686850d160f7c2428413088a05c426484671246134c177871080ab00740038a7d092201b401980190646097400681d1001d013625d811080970f841ef86970e1e029c245804b00590116b0b835b06b22712003c069000e013401c8045007e0dec02e822f00aa040c07e81830316058421b82f3268e044c02b82871176115a02bc13b06960b943d887b9284e048449e811506ce21ca02ac06d009a017402a8287017202ec022837b007e0064003822b02ca070c0938057247e289a02ac04d00ba01d402a405d80e601b202ac045007e12bc14580f30f8e0d2c09d801d003201741b98143026606ec0c281b500aa1c142fb86f70dfe033c16392eb02ba0f7c9078dc1013e08ac25683b719f6084caef80c307c618f431f82e50f6e1ed43ff87d1083e0e2c0448b2d16562cc413b89f680bb011401f84af009a0a2c00387c706f6007400c803910e62c8438792eb0456031c4be83750d764d1c0df80670b9e02a407c8262808b0134003800500ba0114081405d80ba0a1c0268007003a00d406080190072028c0b1820b1a36) (q (ReplayFast.packedGroup 5 0xc0008139000e01b4083803f00160e5c4398009028e1bd412581a901ca04b4591810501bd002e0038005007e0004622839d0006041c09c8361003a092ca8192810516037c0ed8873025a011c005810502ea094c3bd83c306f612fc1e9816d02ee0a62005c00b034605d400a4007800a000c0008139000e0dfc12580df008e05d447a8001000a000c09c824b093e076a003c0010006001409c824b01be028c02340058032000c0008139001e0a1c002801d0b06092c95e85b9000e00444f381190bce0852008c0050006000409c80070912092c00e837b002200e4005904f1d7a3e9482b857d050a08ec06e87d907a6477c0e49050800f000c09c806900020dec0038011803a000c09c801100ee062a008c00500064af409c824b003a00fc0078287028a064409884db068606fc22984f4800f000401c80030272092c00e800f0016068c827904d20c200a436088b6800b003c1438003000204e400e85830496001c00985b9000a279c09e81190bce2d02002c0030002003c143801d000e004c09c824b00720014051801102c6005c08180f905a606cc01a94651d9d004e09c89f9040607b4040816f0446028c1bd8591268e05040d3865709f226fa003c003000204e41258583001e01b411485b906ae009c09c8013000d005e87b87450bd6439a008c00b209e3e942be8c18801f000c0008139001e004401f8583255e005c4f3816b0215005e01f87c700064abc145858311d2000409c837b0036062c0d7934723f206f41b38016803700fc001813901a603440a581c503ca1bdc245853d037d005e049811320420a5c7e74011801e000c0008139007e23a42c1828b002e122413380110d764d1c1b9802d10e6020c32489e7018a03ac03e83e6802f003c001828b001623a400e80010272068c034801580720144827400f801e0a2c0368003000204e41258583002606cc0e2813102b2080405081be8027040c0b580a2801f000c00e8bbf004e000c0008139001e08a42dc858304ce092c005801d00221aec26e85cf141e2d041fc904f0106279a008c003000204e409e8012801f07b402080808003000c09c800f000609ac2c192af03da092c00a8203019a000400b814900d60b244b1832c801f000c135840d04a1001e24889412c8201c49ee40038032001c0018107000e003c0018217007e0db414380cb00da0c7c0bd86f70086050c05f816507be00441e58511030d00460a18c7d012a06dc48f809880070064007800700061cb401785bb0d2e49fc05e806d0ac60a2c3879203010d000e007800300da01cca81870f00220f841ef8853088a07d2008c00f0006001c0369281025a) (ReplayFast.packedGroup 2 0x19000a000c0008139000e16046228107001216e432889ed0c5e092c06f8119008e002c14381c1026a041494083ec8017000400280090452000c09c8007188a041c12585810b7227b408c8361001a1f1c439848b003a32740374009800200140018007188a04e41114007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34300 : (runProg 6 (evenMask 217) (s34300,get4 s34300 0) p34300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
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
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h56 h76 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,(R Z7407 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R Z5011 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1917,Z6072,Z1917,Z1917⟩,⟨(R u127 Z2840 127),(R Z6702 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R (R Z7527 u88 88) u98 98),(R u1 Z195 1)⟩,⟨(R u86 Z1058 86),(R (R Z5219 u20 20) u56 56),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2125,(R Z6254 u98 98),Z2125,Z2125⟩,⟨Z3097,Z6836,Z3097,Z3097⟩⟩,⟨⟨Z375,Z4500,(R Z7646 u98 98),Z375⟩,⟨Z1389,Z5606,Z1389,Z1389⟩,⟨Z2384,Z6402,Z2384,Z2384⟩,⟨(R u127 Z3255 127),(R Z7027 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4812,(R (R Z7757 u98 98) u118 118),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5955,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6546 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R Z7156 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7433,(R u65 Z28 65)⟩,⟨(R Z810 u76 76),(R Z5056 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2001,Z6099,Z2001,Z2001⟩,⟨Z2912,Z6727,Z2912,Z2912⟩⟩,⟨⟨Z247,(R Z4052 u76 76),(R (R Z7560 u88 88) u108 108),Z247⟩,⟨(R Z1176 u88 88),(R (R Z5265 u20 20) u56 56),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2203,Z6292,Z2203,Z2203⟩,⟨(R u63 Z3127 63),Z6889,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4676,(R Z7679 u108 108),(R u1 Z415 1)⟩,⟨Z1427,(R Z5702 u56 56),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6442 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),Z7070,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,(R Z4891 u56 56),(R Z7847 u108 108),Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5984,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z6583 u108 108),Z2645,Z2645⟩,⟨Z3525,(R Z7305 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R Z7494 u88 88),Z88⟩,⟨Z943,(R Z5124 u56 56),Z943,Z943⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6126,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨Z2966,Z6782,Z2966,Z2966⟩⟩,⟨⟨(R u102 Z288 102),Z4140,(R Z7586 u118 118),(R u102 Z288 102)⟩,⟨Z1280,(R Z5309 u20 20),Z1280,Z1280⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6332 u108 108),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3195,(R (R Z6949 u88 88) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z481 u42 42),(R Z4733 u76 76),Z7697,(R Z481 u42 42)⟩,⟨Z1494,(R Z5751 u56 56),Z1494,Z1494⟩,⟨(R Z2505 u108 108),Z6480,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3323,Z7095,Z3323,Z3323⟩⟩,⟨⟨Z715,(R (R Z4918 u56 56) u76 76),Z715,Z715⟩,⟨Z1791,Z6016,Z1791,Z1791⟩,⟨Z2688,Z6620,Z2688,Z2688⟩,⟨Z3589,Z7332,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z7511 u88 88),Z141⟩,⟨(R u82 Z1000 82),Z5178,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u100 Z2074 100),Z6160,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3051 127),Z6817,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4357 u56 56),(R Z7630 u118 118),(R u79 Z340 79)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5463,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2348,(R (R Z6362 u88 88) u98 98),Z2348,Z2348⟩,⟨(R Z3229 u118 118),Z6979,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z574,Z4763,(R Z7726 u108 108),Z574⟩,⟨(R u86 Z1528 86),(R Z5857 u56 56),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),(R Z6516 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,Z7117,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4962 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z6044,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R u113 Z2739 113),Z6672,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,(R (R Z7357 u98 98) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3697,Z7411,(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R Z5035 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1959 102),(R Z6082 u108 108),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2849 127),Z6707,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3885,(R Z7535 u88 88),(R u1 Z211 1)⟩,⟨(R Z1075 u81 81),(R Z5243 u20 20),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 Z2172 106),Z6267,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3108,(R (R Z6843 u98 98) u108 108),Z3108,Z3108⟩⟩,⟨⟨Z383,Z4524,(R Z7651 u98 98),Z383⟩,⟨Z1394,(R Z5644 u56 56),Z1394,Z1394⟩,⟨(R u102 Z2388 102),(R Z6410 u98 98),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3259 127),Z7031,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4836,(R (R Z7762 u98 98) u108 108),(R u79 Z647 79)⟩,⟨Z1617,Z5966,Z1617,Z1617⟩,⟨(R u49 Z2597 49),(R Z6555 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z7163 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,(R Z7446 u98 98),(R u1 Z36 1)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z5062 u20 20),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2009,Z6108,Z2009,Z2009⟩,⟨(R u49 Z2932 49),Z6737,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4076 u76 76),(R (R Z7566 u88 88) u118 118),(R Z269 u38 38)⟩,⟨Z1181,(R (R Z5289 u20 20) u56 56),Z1181,Z1181⟩,⟨Z2214,Z6300,Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R Z6899 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4688,Z7684,(R u65 Z437 65)⟩,⟨(R Z1442 u90 90),Z5707,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,⟨(R u127 Z3295 127),(R Z7080 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z692,(R Z4898 u56 56),Z692,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5988,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z6595 u118 118),(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨Z3546,(R (R Z7310 u88 88) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R (R Z7499 u88 88) u118 118),(R u1 Z103 1)⟩,⟨Z951,Z5134,Z951,Z951⟩,⟨(R u102 Z2059 102),(R Z6132 u98 98),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u106 Z2997 106),(R Z6794 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4176,(R Z7594 u98 98),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5431,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2300,(R Z6342 u118 118),Z2300,Z2300⟩,⟨Z3202,(R Z6956 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z512,(R Z4740 u76 76),Z7704,Z512⟩,⟨Z1499,(R Z5825 u56 56),Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z6487 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z7105 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z719,(R (R Z4924 u20 20) u76 76),Z719,Z719⟩,⟨(R u100 Z1799 100),(R Z6023 u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2692 100),(R Z6635 u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3596,(R Z7338 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3861,(R Z7515 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R u82 Z1010 82),Z5183,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2104 u42 42),Z6166,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3062 127),Z6822,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4424,Z7634,(R u79 Z346 79)⟩,⟨Z1343,(R Z5496 u56 56),Z1343,Z1343⟩,⟨Z2364,(R Z6372 u88 88),Z2364,Z2364⟩,⟨(R u63 Z3235 63),Z6985,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z580,Z4767,Z7731,Z580⟩,⟨(R u86 Z1535 86),(R Z5863 u56 56),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2532 113),Z6524,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,(R Z7123 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4988 u56 56) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1893 u38 38),Z6051,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2750 u118 118),(R Z6679 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3645,(R (R Z7390 u108 108) u118 118),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3706,(R Z7421 u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R (R Z5048 u56 56) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6088,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨Z2891,(R Z6712 u118 118),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z226 65),Z4000,(R (R Z7547 u88 88) u108 108),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5247 u20 20),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6278,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R Z3118 u108 108),(R Z6864 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z394,(R Z4544 u56 56),(R Z7662 u108 108),Z394⟩,⟨Z1400,(R Z5660 u56 56),Z1400,Z1400⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6420,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3263 127),(R Z7036 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4847,(R Z7796 u118 118),(R u79 Z658 79)⟩,⟨Z1644,Z5971,Z1644,Z1644⟩,⟨(R u113 Z2622 113),(R Z6560 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,Z7169,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z7473,(R u1 Z42 1)⟩,⟨Z934,(R Z5069 u20 20),Z934,Z934⟩,⟨Z2024,(R Z6116 u88 88),Z2024,Z2024⟩,⟨(R u113 Z2947 113),Z6747,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4104 u76 76),Z7575,(R (R Z273 u22 22) u38 38)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),(R Z5301 u20 20),(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨(R Z2237 u108 108),Z6308,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),Z6925,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4712 u56 56),(R Z7688 u98 98),(R u65 Z447 65)⟩,⟨Z1447,Z5730,Z1447,Z1447⟩,⟨Z2476,Z6459,Z2476,Z2476⟩,⟨(R u127 Z3299 127),(R Z7084 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z697,(R Z4902 u56 56),Z697,Z697⟩,⟨(R (R Z1735 u36 36) u38 38),Z5995,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2678,Z6603,Z2678,Z2678⟩,⟨Z3563,(R Z7317 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R Z7503 u88 88),(R u65 Z117 65)⟩,⟨Z963,Z5140,Z963,Z963⟩,⟨Z2065,Z6143,Z2065,Z2065⟩,⟨(R Z3013 u90 90),(R (R Z6801 u88 88) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4208 u20 20),Z7604,(R u15 Z309 15)⟩,⟨(R u26 Z1292 26),(R Z5440 u56 56),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2326,(R Z6350 u88 88),Z2326,Z2326⟩,⟨Z3215,Z6964,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4748 u56 56) u76 76),Z7715,(R u15 Z531 15)⟩,⟨Z1504,Z5833,Z1504,Z1504⟩,⟨(R u49 Z2518 49),(R Z6494 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,Z7109,Z3353,Z3353⟩⟩,⟨⟨Z723,(R (R Z4931 u20 20) u76 76),Z723,Z723⟩,⟨Z1817,Z6028,Z1817,Z1817⟩,⟨(R u49 Z2701 49),Z6644,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3616,(R Z7343 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3868,(R Z7519 u88 88),(R u100 Z174 100)⟩,⟨Z1023,Z5188,Z1023,Z1023⟩,⟨Z2109,(R Z6238 u88 88),Z2109,Z2109⟩,⟨Z3085,Z6828,Z3085,Z3085⟩⟩,⟨⟨Z357,Z4456,(R Z7638 u108 108),Z357⟩,⟨Z1366,(R Z5503 u56 56),Z1366,Z1366⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6383 u88 88) u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),(R Z6994 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z587,(R (R Z4781 u20 20) u56 56),(R (R Z7743 u98 98) u108 108),Z587⟩,⟨Z1542,Z5868,Z1542,Z1542⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6532,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3432,Z7127,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4999 u56 56) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),Z6056,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6684 u108 108) u118 118),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3663,(R Z7398 u88 88),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,Z7427,(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R Z5052 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,(R Z6094 u118 118),Z1978,Z1978⟩,⟨(R (R Z2908 u88 88) u118 118),Z6719,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z4036,(R Z7551 u88 88),(R u65 Z237 65)⟩,⟨Z1133,(R (R Z5255 u20 20) u56 56),Z1133,Z1133⟩,⟨Z2191,Z6284,Z2191,Z2191⟩,⟨(R Z3122 u108 108),(R (R Z6876 u108 108) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z403 u88 88),Z4636,(R Z7671 u118 118),(R Z403 u88 88)⟩,⟨(R u26 Z1407 26),(R Z5695 u56 56),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6434,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7063 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,(R Z4856 u56 56),(R Z7832 u118 118),Z671⟩,⟨Z1655,Z5978,Z1655,Z1655⟩,⟨(R u113 Z2633 113),(R Z6566 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z7293 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3762,(R Z7488 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z938 u20 20),Z5098,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2029,Z6121,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6768,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4117 u76 76),Z7582,(R u102 Z282 102)⟩,⟨Z1261,(R Z5305 u20 20),Z1261,Z1261⟩,⟨Z2248,(R Z6312 u98 98),Z2248,Z2248⟩,⟨Z3175,Z6939,Z3175,Z3175⟩⟩,⟨⟨Z455,(R Z4723 u56 56),(R (R Z7692 u98 98) u108 108),Z455⟩,⟨Z1470,(R Z5747 u56 56),Z1470,Z1470⟩,⟨(R Z2501 u108 108),Z6468,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3318,(R Z7091 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z708,(R Z4910 u76 76),Z708,Z708⟩,⟨(R Z1786 u36 36),Z6003,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2683 100),(R Z6612 u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3572,(R Z7322 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R (R Z7507 u88 88) u108 108),(R u65 Z128 65)⟩,⟨(R Z967 u81 81),Z5147,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z2070 102),Z6155,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z3037 63),(R Z6805 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4248 u20 20),(R (R Z7625 u108 108) u118 118),(R u79 Z328 79)⟩,⟨(R u26 Z1300 26),Z5450,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2343,(R Z6355 u88 88),Z2343,Z2343⟩,⟨(R Z3225 u118 118),(R Z6972 u98 98),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4753,(R Z7721 u118 118),(R u79 Z556 79)⟩,⟨(R u26 Z1512 26),Z5853,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2522 49),Z6500,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3372,(R Z7113 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4935 u20 20) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1863 100),Z6038,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2712 49),(R Z6656 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3632,Z7350,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3876,(R (R Z7523 u88 88) u98 98),(R u100 Z183 100)⟩,⟨(R u86 Z1051 86),Z5192,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2115 106),Z6246,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3093,Z6832,Z3093,Z3093⟩⟩,⟨⟨Z365,Z4472,Z7642,Z365⟩,⟨Z1376,(R Z5507 u56 56),Z1376,Z1376⟩,⟨(R u106 Z2380 106),(R (R Z6394 u88 88) u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3251 127),Z7018,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z591,Z4807,(R Z7750 u98 98),Z591⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5872 u56 56),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6538 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z7136 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z754 79),(R Z5007 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1907 102),(R Z6064 u98 98),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2820 63),(R Z6695 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3680,(R Z7403 u88 88),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R Z7408 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R Z5032 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z6075,Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R Z6703 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3882,(R (R Z7528 u88 88) u98 98),(R u1 Z199 1)⟩,⟨(R u86 Z1059 86),(R Z5220 u20 20),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2135,(R Z6255 u98 98),Z2135,Z2135⟩,⟨Z3099,(R Z6837 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z377,(R Z4504 u56 56),(R (R Z7647 u98 98) u108 108),Z377⟩,⟨Z1390,Z5628,Z1390,Z1390⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6404,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3256 127),(R Z7028 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4827,(R (R Z7759 u98 98) u108 108),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5956,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6547 u98 98),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3460,Z7157,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7434 u98 98),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5058 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2002,Z6100,Z2002,Z2002⟩,⟨(R u49 Z2920 49),(R Z6729 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z249,(R (R Z4056 u20 20) u76 76),(R (R Z7562 u88 88) u118 118),Z249⟩,⟨(R Z1177 u88 88),(R Z5266 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2204,(R Z6294 u88 88),Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z6890,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4680,(R (R Z7680 u108 108) u118 118),(R u1 Z424 1)⟩,⟨Z1429,Z5704,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6444 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z7071,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,Z4892,(R (R Z7848 u108 108) u118 118),Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5985,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z6584 u108 108),Z2647,Z2647⟩,⟨Z3536,(R Z7307 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R (R Z7496 u88 88) u108 108),(R u1 Z91 1)⟩,⟨Z948,Z5126,Z948,Z948⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6128,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u26 Z2978 26),Z6786,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4148,Z7587,(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5310 u20 20) u56 56),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6336,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3196,(R Z6952 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4734 u20 20) u76 76),Z7701,(R u106 Z492 106)⟩,⟨Z1495,Z5752,Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6483,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z7096,Z3324,Z3324⟩⟩,⟨⟨Z716,(R Z4919 u76 76),Z716,Z716⟩,⟨(R u100 Z1796 100),Z6019,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2689 100),(R Z6623 u118 118),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3591,(R Z7333 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,(R (R Z7512 u88 88) u98 98),(R Z162 u20 20)⟩,⟨Z1004,Z5179,Z1004,Z1004⟩,⟨Z2083,(R Z6162 u118 118),Z2083,Z2083⟩,⟨(R u127 Z3056 127),Z6818,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4359 u56 56),Z7631,(R u79 Z341 79)⟩,⟨(R u26 Z1311 26),(R Z5485 u56 56),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2351,(R (R Z6363 u88 88) u98 98),Z2351,Z2351⟩,⟨(R u63 Z3232 63),(R Z6980 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z576,Z4764,Z7727,Z576⟩,⟨Z1529,Z5859,Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z6518,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R Z7118 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4963 u56 56) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R Z6046 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6674 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,(R Z7358 u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3699,(R Z7413 u98 98),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R Z5044 u56 56) u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1965 102),(R Z6083 u108 108),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2850 127),Z6708,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R Z7536 u88 88),(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5244 u20 20) u56 56),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u106 Z2181 106),Z6272,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3110,(R Z6844 u98 98),Z3110,Z3110⟩⟩,⟨⟨Z386,Z4532,(R Z7655 u108 108),Z386⟩,⟨(R u26 Z1395 26),(R Z5647 u56 56),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u102 Z2389 102),(R Z6411 u98 98),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3260 127),(R Z7032 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4837,(R (R Z7766 u98 98) u118 118),(R u79 Z648 79)⟩,⟨Z1629,Z5967,Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6556 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z7164 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3745,(R (R Z7448 u98 98) u108 108),(R u1 Z37 1)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z5065 u20 20),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2010,Z6110,Z2010,Z2010⟩,⟨(R u113 Z2940 113),Z6741,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4080 u76 76),Z7567,(R (R Z270 u22 22) u38 38)⟩,⟨Z1190,(R Z5290 u20 20),Z1190,Z1190⟩,⟨Z2229,Z6302,Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z6900,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4692,(R Z7685 u118 118),(R u65 Z440 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5727,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2465,(R Z6454 u98 98),Z2465,Z2465⟩,⟨(R u127 Z3296 127),Z7081,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z693,Z4899,Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5990 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6596 u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3547,(R Z7313 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R Z7500 u88 88),(R u1 Z104 1)⟩,⟨Z952,(R Z5135 u56 56),Z952,Z952⟩,⟨(R u102 Z2060 102),Z6135,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u106 Z3003 106),(R Z6795 u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4180 u56 56),(R (R Z7595 u98 98) u118 118),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1287 u81 81),Z5432,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2313,(R Z6344 u118 118),Z2313,Z2313⟩,⟨Z3203,(R (R Z6957 u88 88) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z518 15),(R Z4745 u76 76),Z7706,(R u15 Z518 15)⟩,⟨Z1500,Z5828,Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z6488 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,Z7106,Z3328,Z3328⟩⟩,⟨⟨Z720,(R (R Z4925 u20 20) u76 76),Z720,Z720⟩,⟨(R u100 Z1800 100),(R Z6024 u118 118),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2693 100),Z6639,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3613,Z7340,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3863,(R Z7516 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨(R u82 Z1011 82),(R Z5184 u56 56),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2105 u42 42),Z6168,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),(R Z6824 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,Z4428,Z7635,Z349⟩,⟨Z1350,Z5497,Z1350,Z1350⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6378 u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3237 63),(R Z6987 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z581,(R Z4769 u20 20),(R Z7732 u118 118),Z581⟩,⟨Z1536,Z5864,Z1536,Z1536⟩,⟨(R u113 Z2534 113),(R Z6526 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z7124,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z747 79),(R Z4989 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),Z6052,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6680 u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3647,Z7392,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z7422,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R Z5049 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z6090,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨Z2902,Z6715,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z227 65),Z4004,(R Z7548 u88 88),(R u65 Z227 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5252 u20 20),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6280,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3119,Z6865,Z3119,Z3119⟩⟩,⟨⟨Z397,Z4548,(R Z7668 u108 108),Z397⟩,⟨Z1401,Z5661,Z1401,Z1401⟩,⟨(R u106 Z2393 106),Z6428,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3264,(R Z7054 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),Z4848,(R Z7809 u108 108),(R u79 Z659 79)⟩,⟨Z1645,(R Z5974 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2623 113),(R (R Z6562 u98 98) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3501,(R Z7170 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7476,(R u1 Z44 1)⟩,⟨Z935,(R (R Z5070 u20 20) u56 56),Z935,Z935⟩,⟨Z2025,Z6118,Z2025,Z2025⟩,⟨(R u113 Z2952 113),Z6764,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z275,(R Z4108 u76 76),(R Z7576 u118 118),Z275⟩,⟨Z1235,(R Z5302 u20 20),Z1235,Z1235⟩,⟨(R Z2238 u108 108),(R Z6309 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6930 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4716,(R Z7689 u98 98),(R u65 Z449 65)⟩,⟨Z1452,(R Z5740 u56 56),Z1452,Z1452⟩,⟨Z2477,Z6460,Z2477,Z2477⟩,⟨(R u127 Z3300 127),(R (R Z7085 u88 88) u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z702,Z4903,Z702,Z702⟩,⟨(R (R Z1736 u36 36) u42 42),Z5996,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u100 Z2679 100),Z6608,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3564,(R (R Z7318 u88 88) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R Z7504 u88 88),(R u65 Z118 65)⟩,⟨(R Z964 u81 81),Z5144,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6147,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z3018,(R Z6802 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),(R Z4224 u20 20),(R Z7616 u118 118),(R u15 Z315 15)⟩,⟨(R u26 Z1294 26),Z5441,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2338,(R Z6352 u88 88),Z2338,Z2338⟩,⟨Z3216,(R Z6969 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z550 79),(R Z4749 u76 76),(R Z7716 u118 118),(R u79 Z550 79)⟩,⟨(R u26 Z1506 26),Z5834,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2519 49),(R Z6495 u98 98),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3355,Z7110,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4932 u20 20) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1850 100),Z6030,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2705 49),(R Z6647 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3618,Z7344,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3873,(R (R Z7520 u88 88) u118 118),(R u100 Z177 100)⟩,⟨(R Z1045 u22 22),Z5189,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2110 106),(R Z6240 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3086,(R Z6829 u98 98),Z3086,Z3086⟩⟩,⟨⟨Z359,(R Z4460 u56 56),Z7639,Z359⟩,⟨Z1369,Z5504,Z1369,Z1369⟩,⟨(R u106 Z2375 106),(R (R Z6384 u88 88) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3248 127),(R (R Z6996 u98 98) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z588,(R Z4782 u20 20),(R (R Z7746 u98 98) u118 118),Z588⟩,⟨(R u86 Z1546 86),(R Z5869 u56 56),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2541,(R Z6534 u98 98),Z2541,Z2541⟩,⟨Z3433,(R Z7130 u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z751 79),(R Z5000 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),Z6060,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6686 u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3665,(R Z7399 u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R Z7429 u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),(R Z5053 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1980,(R Z6095 u118 118),Z1980,Z1980⟩,⟨(R (R Z2909 u88 88) u118 118),Z6720,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4040 u56 56),(R (R Z7555 u88 88) u118 118),(R u65 Z238 65)⟩,⟨Z1153,(R Z5256 u20 20),Z1153,Z1153⟩,⟨Z2192,(R Z6286 u118 118),Z2192,Z2192⟩,⟨(R Z3123 u108 108),(R Z6879 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4640 u56 56),Z7672,(R Z405 u88 88)⟩,⟨(R u26 Z1410 26),(R Z5699 u56 56),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6436,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7066 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z676,Z4857,(R Z7843 u108 108),Z676⟩,⟨(R Z1656 u88 88),Z5980,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2634 113),(R Z6567 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,Z7296,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R Z7489 u88 88),(R u65 Z66 65)⟩,⟨(R Z939 u20 20),(R Z5099 u56 56),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R u113 Z2958 113),(R Z6777 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4119 u76 76),(R Z7583 u108 108),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1273,(R Z5306 u20 20),Z1273,Z1273⟩,⟨Z2249,Z6316,Z2249,Z2249⟩,⟨Z3177,(R Z6946 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z459,(R Z4724 u56 56),(R Z7693 u98 98),Z459⟩,⟨Z1471,Z5748,Z1471,Z1471⟩,⟨(R Z2502 u108 108),Z6472,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3319,(R Z7092 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z709,(R Z4915 u76 76),Z709,Z709⟩,⟨(R Z1787 u36 36),(R Z6010 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2684,Z6615,Z2684,Z2684⟩,⟨Z3574,Z7329,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R Z7508 u88 88),(R u65 Z129 65)⟩,⟨(R Z969 u81 81),Z5166,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z2071 102),Z6156,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z3045 127),Z6807,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4252 u20 20),(R Z7626 u108 108),(R u79 Z331 79)⟩,⟨(R u26 Z1301 26),(R Z5451 u56 56),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2344,(R Z6356 u88 88),Z2344,Z2344⟩,⟨Z3226,Z6975,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z557 79),Z4755,(R Z7723 u108 108),(R u79 Z557 79)⟩,⟨(R u26 Z1513 26),(R Z5854 u56 56),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2524 49),Z6504,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,Z7114,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4936 u20 20) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z6039,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u49 Z2717 49),Z6660,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3633,(R Z7351 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3878,(R (R Z7524 u88 88) u98 98),(R u100 Z186 100)⟩,⟨(R u86 Z1052 86),(R Z5209 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2116 106),Z6248,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3094,Z6833,Z3094,Z3094⟩⟩,⟨⟨Z366,Z4484,(R Z7643 u98 98),Z366⟩,⟨Z1381,Z5508,Z1381,Z1381⟩,⟨(R u106 Z2381 106),(R (R Z6396 u88 88) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3252 127),Z7019,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,Z4808,(R Z7751 u98 98),Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5907,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6539 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7144,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z755 79),(R Z5008 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,Z6067,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z6696 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3682,(R Z7404 u88 88),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R (R Z7409 u88 88) u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R (R Z5033 u56 56) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1952 102),Z6079,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2846 127),(R Z6704 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R (R (R Z7529 u88 88) u98 98) u118 118),(R u1 Z200 1)⟩,⟨Z1063,(R Z5221 u20 20),Z1063,Z1063⟩,⟨(R u106 Z2168 106),(R Z6256 u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3101,Z6838,Z3101,Z3101⟩⟩,⟨⟨Z378,Z4508,(R Z7649 u98 98),Z378⟩,⟨Z1392,Z5639,Z1392,Z1392⟩,⟨(R u106 Z2386 106),Z6406,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3257 127),(R (R Z7029 u108 108) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4834,(R (R Z7760 u98 98) u108 108),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5959,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6548 u98 98),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3462,(R Z7161 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3739,Z7441,(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5060 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2003,Z6106,Z2003,Z2003⟩,⟨(R u49 Z2921 49),(R Z6734 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,(R Z4064 u76 76),(R (R Z7564 u88 88) u118 118),Z258⟩,⟨(R Z1179 u88 88),(R Z5267 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2205,(R Z6296 u88 88),Z2205,Z2205⟩,⟨(R u63 Z3140 63),Z6894,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4684 u56 56),(R Z7681 u108 108),(R u1 Z426 1)⟩,⟨Z1438,(R Z5705 u56 56),Z1438,Z1438⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6448,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z7075,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z690,(R Z4895 u56 56),(R Z7852 u118 118),Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5986,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6588,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3542,(R Z7308 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7497 u88 88),(R u1 Z92 1)⟩,⟨Z949,Z5127,Z949,Z949⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6130 u98 98),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R Z2986 u42 42),(R Z6791 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u86 Z290 86),Z4160,(R Z7590 u98 98),(R u86 Z290 86)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5311 u20 20) u56 56),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6338,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3197,(R (R Z6954 u88 88) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z503 106),(R Z4738 u76 76),Z7702,(R u106 Z503 106)⟩,⟨Z1496,Z5823,Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6484,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z7100,Z3325,Z3325⟩⟩,⟨⟨Z717,(R Z4920 u76 76),Z717,Z717⟩,⟨(R u100 Z1797 100),Z6020,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2690 100),Z6628,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3593,Z7334,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3859,(R Z7513 u88 88),(R Z163 u36 36)⟩,⟨Z1005,(R Z5180 u56 56),Z1005,Z1005⟩,⟨Z2095,(R Z6163 u118 118),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R Z6819 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4360 u56 56),(R Z7632 u118 118),(R u79 Z343 79)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5487,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2352,(R (R Z6364 u88 88) u98 98),Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z6981,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z578,(R Z4765 u56 56),(R Z7728 u118 118),Z578⟩,⟨Z1530,(R Z5860 u56 56),Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6520,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7119,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),(R Z4964 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1886,(R Z6048 u88 88),Z1886,Z1886⟩,⟨(R u113 Z2744 113),(R Z6676 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,(R (R Z7360 u98 98) u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3701,Z7416,(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z5046 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R Z6084 u108 108),(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u127 Z2852 127),(R Z6710 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3980,(R (R Z7537 u88 88) u118 118),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5245 u20 20),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6275 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3112,(R (R Z6846 u98 98) u118 118),Z3112,Z3112⟩⟩,⟨⟨Z390,Z4536,Z7657,Z390⟩,⟨(R u26 Z1397 26),(R Z5650 u56 56),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2390,(R Z6412 u98 98),Z2390,Z2390⟩,⟨(R u127 Z3261 127),(R Z7034 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4845,(R Z7767 u98 98),(R u79 Z656 79)⟩,⟨Z1630,Z5968,Z1630,Z1630⟩,⟨(R u49 Z2610 49),(R Z6558 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R (R Z7165 u108 108) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R Z7449 u98 98),(R u1 Z39 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5067 u20 20),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2015,Z6112,Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z6743 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4092 u76 76),Z7571,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),(R Z5299 u20 20),(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨Z2230,Z6304,Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R Z6918 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4696,Z7686,(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5728,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2471,(R Z6455 u98 98),Z2471,Z2471⟩,⟨(R u127 Z3297 127),(R Z7082 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z694,Z4900,Z694,Z694⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5991 u98 98),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),Z6599,(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,⟨Z3551,(R (R Z7315 u88 88) u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R Z7501 u88 88),(R u65 Z115 65)⟩,⟨Z953,Z5136,Z953,Z953⟩,⟨(R u100 Z2061 100),Z6136,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u106 Z3005 106),(R (R Z6796 u88 88) u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4184,(R Z7596 u98 98),(R u15 Z305 15)⟩,⟨(R u26 Z1289 26),Z5438,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2318,Z6346,Z2318,Z2318⟩,⟨Z3209,(R Z6958 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z519 15),(R Z4746 u76 76),Z7708,(R u15 Z519 15)⟩,⟨(R u26 Z1501 26),(R Z5829 u56 56),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2516 49),Z6490,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3351,Z7107,Z3351,Z3351⟩⟩,⟨⟨Z721,(R (R Z4926 u20 20) u76 76),Z721,Z721⟩,⟨(R u100 Z1801 100),Z6026,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2695,Z6640,Z2695,Z2695⟩,⟨Z3614,(R Z7341 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3864,(R (R Z7517 u88 88) u108 108),(R (R Z167 u20 20) u36 36)⟩,⟨(R u82 Z1012 82),Z5185,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2107 u42 42),Z6234,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3068,Z6825,Z3068,Z3068⟩⟩,⟨⟨Z353,Z4440,Z7636,Z353⟩,⟨Z1362,Z5498,Z1362,Z1362⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6380 u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3239 63),Z6989,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z585,(R Z4771 u20 20),(R (R Z7739 u98 98) u118 118),Z585⟩,⟨(R u86 Z1540 86),(R Z5866 u56 56),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2535 113),(R Z6528 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7125,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),(R Z4991 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),Z6054,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2775 u22 22) u56 56),(R (R Z6682 u108 108) u118 118),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3649,(R Z7395 u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7423,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z5050 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z6091,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R Z2906 u118 118),Z6716,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4008,(R Z7549 u88 88),(R u65 Z232 65)⟩,⟨Z1129,(R Z5253 u20 20),Z1129,Z1129⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6282,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R Z3120 u108 108),(R Z6867 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z400 u88 88),Z4552,Z7669,(R Z400 u88 88)⟩,⟨Z1404,Z5662,Z1404,Z1404⟩,⟨(R u102 Z2394 102),(R Z6430 u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3265 63),Z7056,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4853,(R Z7824 u108 108),(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),(R Z5975 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2624 113),(R (R Z6563 u98 98) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,Z7171,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R Z7480 u108 108),(R u65 Z62 65)⟩,⟨Z936,(R Z5071 u20 20),Z936,Z936⟩,⟨Z2027,Z6119,Z2027,Z2027⟩,⟨(R u113 Z2953 113),(R Z6765 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4112 u56 56) u76 76),Z7577,(R u86 Z276 86)⟩,⟨(R u26 Z1236 26),(R Z5303 u20 20),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2240 u108 108),(R Z6310 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6932 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4720,(R Z7690 u98 98),(R u65 Z450 65)⟩,⟨Z1468,Z5742,Z1468,Z1468⟩,⟨Z2478,Z6464,Z2478,Z2478⟩,⟨Z3316,(R Z7088 u88 88),Z3316,Z3316⟩⟩,⟨⟨Z703,(R (R Z4904 u20 20) u76 76),Z703,Z703⟩,⟨(R (R Z1737 u38 38) u42 42),Z5999,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u100 Z2681 100),(R Z6610 u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3566,(R Z7319 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R Z7505 u88 88),(R u65 Z126 65)⟩,⟨(R Z965 u81 81),(R Z5145 u56 56),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R Z6150 u108 108),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u63 Z3024 63),(R Z6803 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4232 u20 20),(R Z7621 u118 118),(R u15 Z318 15)⟩,⟨(R u26 Z1295 26),Z5442,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2339,(R Z6353 u88 88),Z2339,Z2339⟩,⟨Z3222,Z6970,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z551 79),(R Z4750 u76 76),Z7719,(R u79 Z551 79)⟩,⟨(R u26 Z1507 26),(R Z5835 u56 56),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2520 49),(R Z6496 u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3357,Z7111,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4933 u20 20) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1851 100),Z6031,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2706 49),Z6651,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,Z7346,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z179,Z3874,(R Z7521 u88 88),Z179⟩,⟨(R Z1046 u22 22),(R Z5190 u56 56),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2112 106),Z6242,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3087,Z6830,Z3087,Z3087⟩⟩,⟨⟨Z363,Z4464,Z7640,Z363⟩,⟨Z1371,Z5505,Z1371,Z1371⟩,⟨(R u102 Z2376 102),(R Z6388 u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3249 127),(R (R Z6999 u98 98) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z589,(R Z4783 u20 20),(R Z7748 u98 98),Z589⟩,⟨(R Z1549 u90 90),(R Z5870 u56 56),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2542 49),(R Z6535 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R (R Z7132 u98 98) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z752 79),(R Z5001 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),(R Z6062 u98 98),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6688 u108 108),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3666,(R Z7400 u88 88),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,Z7431,(R u65 Z25 65)⟩,⟨(R u79 Z793 79),(R (R Z5054 u56 56) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1993,(R Z6096 u118 118),Z1993,Z1993⟩,⟨(R Z2910 u88 88),(R Z6721 u98 98),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4044,(R (R Z7558 u88 88) u108 108),(R u65 Z239 65)⟩,⟨Z1167,(R Z5257 u20 20),Z1167,Z1167⟩,⟨Z2193,(R Z6288 u118 118),Z2193,Z2193⟩,⟨(R u63 Z3125 63),(R Z6883 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z406,Z4644,Z7675,Z406⟩,⟨Z1413,Z5700,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6438,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z7067,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z679,Z4858,(R (R Z7844 u108 108) u118 118),Z679⟩,⟨(R Z1657 u88 88),Z5982,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2635 113),(R Z6568 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R Z7297 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3764,(R Z7490 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z940 u20 20),Z5101,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2039,Z6123,Z2039,Z2039⟩,⟨Z2961,(R Z6779 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z285 86),(R Z4120 u76 76),Z7584,(R u86 Z285 86)⟩,⟨Z1274,(R (R Z5307 u20 20) u56 56),Z1274,Z1274⟩,⟨Z2252,(R Z6330 u108 108),Z2252,Z2252⟩,⟨Z3188,(R Z6947 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u26 Z465 26),(R Z4728 u56 56),(R Z7694 u98 98),(R u26 Z465 26)⟩,⟨Z1478,Z5749,Z1478,Z1478⟩,⟨(R Z2503 u108 108),(R Z6474 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3320,(R (R Z7093 u88 88) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z712,(R Z4916 u76 76),Z712,Z712⟩,⟨(R Z1788 u36 36),(R Z6011 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2685 100),Z6616,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3575,(R Z7330 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7509 u88 88),(R u65 Z130 65)⟩,⟨(R u82 Z998 82),Z5168,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z2072 102),Z6158,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3049 127),(R Z6808 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4328,Z7627,(R u79 Z334 79)⟩,⟨(R u26 Z1304 26),Z5453,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2345,(R Z6358 u88 88),Z2345,Z2345⟩,⟨(R Z3227 u118 118),(R Z6977 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z562 u76 76),Z4756,(R Z7724 u108 108),(R Z562 u76 76)⟩,⟨Z1516,Z5855,Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6512,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,Z7115,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z737 15),(R Z4953 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6040,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u49 Z2719 49),Z6663,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,(R Z7354 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3879,(R (R Z7525 u88 88) u98 98),(R Z188 u76 76)⟩,⟨(R u86 Z1053 86),(R Z5210 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2119 106),Z6250,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3095,(R Z6834 u108 108),Z3095,Z3095⟩⟩,⟨⟨Z369,Z4492,(R Z7644 u98 98),Z369⟩,⟨Z1382,(R Z5595 u56 56),Z1382,Z1382⟩,⟨(R u102 Z2382 102),(R Z6398 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3253 127),(R Z7020 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4809,(R (R Z7752 u98 98) u118 118),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5942,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6540 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,Z7151,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5009 u56 56) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,Z6068,Z1912,Z1912⟩,⟨(R u127 Z2834 127),Z6698,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3684,(R Z7405 u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R Z7410 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R Z5034 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1954 102),Z6080,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2847 127),Z6706,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3884,(R (R Z7530 u88 88) u98 98),(R u1 Z201 1)⟩,⟨Z1064,(R Z5236 u20 20),Z1064,Z1064⟩,⟨(R u106 Z2169 106),Z6260,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3106,(R Z6841 u98 98),Z3106,Z3106⟩⟩,⟨⟨Z380,Z4512,(R (R Z7650 u98 98) u118 118),Z380⟩,⟨Z1393,(R Z5640 u56 56),Z1393,Z1393⟩,⟨(R u106 Z2387 106),Z6408,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3258 127),(R Z7030 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4835 u56 56),(R (R (R Z7761 u98 98) u108 108) u118 118),(R u79 Z646 79)⟩,⟨Z1606,Z5960,Z1606,Z1606⟩,⟨Z2594,(R (R Z6552 u98 98) u108 108),Z2594,Z2594⟩,⟨Z3463,Z7162,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R Z7445 u98 98),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5061 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2004,Z6107,Z2004,Z2004⟩,⟨(R u49 Z2926 49),Z6736,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4072 u76 76),(R Z7565 u88 88),(R Z268 u22 22)⟩,⟨(R Z1180 u88 88),(R Z5288 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2212,Z6298,Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z6896 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4685,(R Z7683 u118 118),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5706 u56 56),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6450,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7077 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z691,Z4896,Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5987,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2669 u20 20) u56 56),Z6592,(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3545,(R Z7309 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R Z7498 u88 88),(R u1 Z101 1)⟩,⟨Z950,Z5133,Z950,Z950⟩,⟨(R u102 Z2058 102),(R Z6131 u98 98),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u106 Z2994 106),(R Z6793 u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u102 Z291 102),Z4168,(R (R Z7592 u98 98) u108 108),(R u102 Z291 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5312 u20 20),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2295,Z6340,Z2295,Z2295⟩,⟨Z3200,(R Z6955 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4739 u76 76),(R Z7703 u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨Z1497,Z5824,Z1497,Z1497⟩,⟨(R u49 Z2511 49),(R Z6486 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R Z7102 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z718,(R (R Z4922 u20 20) u76 76),Z718,Z718⟩,⟨(R u100 Z1798 100),(R Z6022 u118 118),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2691,Z6631,Z2691,Z2691⟩,⟨Z3595,Z7336,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3860,(R Z7514 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z1006,Z5182,Z1006,Z1006⟩,⟨Z2096,(R Z6164 u118 118),Z2096,Z2096⟩,⟨(R u127 Z3061 127),Z6821,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4364,(R Z7633 u98 98),(R u79 Z344 79)⟩,⟨Z1341,Z5495,Z1341,Z1341⟩,⟨Z2358,(R Z6370 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R Z6982 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z579,Z4766,(R Z7730 u118 118),Z579⟩,⟨(R u86 Z1534 86),(R Z5861 u56 56),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2531 113),Z6522,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z7122,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z745 79),(R Z4980 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),Z6050,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6678 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,(R Z7361 u98 98),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,Z7420,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z5047 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6087,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z2855,(R Z6711 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z225 65),(R Z3984 u20 20),(R Z7538 u88 88),(R u65 Z225 65)⟩,⟨(R u86 Z1110 86),(R Z5246 u20 20),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6276 u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3115,(R Z6861 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z392,Z4540,Z7660,Z392⟩,⟨(R u26 Z1398 26),(R Z5651 u56 56),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6416,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3262 127),Z7035,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4846 u56 56),(R (R Z7768 u98 98) u118 118),(R u79 Z657 79)⟩,⟨Z1631,Z5970,Z1631,Z1631⟩,⟨(R u113 Z2621 113),(R Z6559 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R Z7166 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R (R Z7451 u98 98) u118 118),(R u1 Z40 1)⟩,⟨Z917,(R Z5068 u20 20),Z917,Z917⟩,⟨Z2016,(R Z6114 u88 88),Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R Z6746 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4100 u76 76),(R Z7573 u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R Z5300 u20 20) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R Z2236 u108 108),Z6306,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),Z6920,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4704,(R Z7687 u118 118),(R u65 Z446 65)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5729 u56 56),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2475,(R Z6456 u98 98),Z2475,Z2475⟩,⟨(R u127 Z3298 127),(R Z7083 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z695,(R Z4901 u56 56),Z695,Z695⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5992 u98 98),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),Z6600,(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,⟨Z3553,(R Z7316 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R (R Z7502 u88 88) u98 98),(R u65 Z116 65)⟩,⟨Z961,Z5137,Z961,Z961⟩,⟨(R u100 Z2062 100),Z6140,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u106 Z3008 106),(R Z6799 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4188,(R Z7603 u118 118),(R u15 Z308 15)⟩,⟨(R u26 Z1291 26),Z5439,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2319,Z6348,Z2319,Z2319⟩,⟨Z3210,Z6959,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z529 15),(R Z4747 u76 76),Z7709,(R u15 Z529 15)⟩,⟨Z1503,(R Z5832 u56 56),Z1503,Z1503⟩,⟨(R u49 Z2517 49),Z6492,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3352,(R Z7108 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z722,(R (R Z4929 u20 20) u76 76),Z722,Z722⟩,⟨Z1811,Z6027,Z1811,Z1811⟩,⟨Z2700,Z6643,Z2700,Z2700⟩,⟨Z3615,Z7342,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z173,Z3866,(R Z7518 u88 88),Z173⟩,⟨(R Z1021 u88 88),(R Z5187 u56 56),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2108 u42 42),Z6236,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3071,(R Z6827 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z356,Z4448,Z7637,Z356⟩,⟨Z1364,(R Z5500 u56 56),Z1364,Z1364⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6382 u88 88) u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3241 63),(R Z6990 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z586,(R Z4778 u20 20),(R Z7741 u98 98),Z586⟩,⟨(R u86 Z1541 86),(R Z5867 u56 56),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2537 113),Z6530,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z7126 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),(R Z4996 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),Z6055,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6683 u108 108) u118 118),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3661,(R Z7397 u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z7424 u98 98),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R (R Z5051 u56 56) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z6092,Z1977,Z1977⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6717 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4028,(R (R Z7550 u88 88) u118 118),(R u65 Z233 65)⟩,⟨Z1130,(R Z5254 u20 20),Z1130,Z1130⟩,⟨Z2189,Z6283,Z2189,Z2189⟩,⟨(R Z3121 u108 108),Z6868,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z402 u88 88),Z4628,Z7670,(R Z402 u88 88)⟩,⟨(R u26 Z1406 26),Z5683,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2401,(R Z6432 u108 108),Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z7057,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,Z4855,(R Z7830 u118 118),Z669⟩,⟨(R Z1654 u88 88),(R Z5976 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2632 113),(R (R Z6564 u98 98) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z7172 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R Z7486 u118 118),(R u65 Z63 65)⟩,⟨Z937,(R Z5072 u20 20),Z937,Z937⟩,⟨Z2028,Z6120,Z2028,Z2028⟩,⟨(R u113 Z2955 113),Z6766,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4116 u76 76),Z7579,(R u86 Z281 86)⟩,⟨(R u26 Z1238 26),(R (R Z5304 u20 20) u56 56),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2241,(R Z6311 u98 98),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z6936 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4721 u56 56),(R Z7691 u98 98),(R u65 Z452 65)⟩,⟨Z1469,(R Z5744 u56 56),Z1469,Z1469⟩,⟨Z2479,Z6467,Z2479,Z2479⟩,⟨Z3317,(R (R Z7090 u88 88) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z704,(R Z4909 u76 76),Z704,Z704⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨Z2682,(R Z6611 u108 108),Z2682,Z2682⟩,⟨Z3569,Z7320,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z7506 u88 88),(R u65 Z127 65)⟩,⟨(R Z966 u81 81),Z5146,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6152 u108 108),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u63 Z3025 63),(R (R Z6804 u88 88) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4244 u20 20) u56 56),(R Z7624 u108 108),(R u15 Z320 15)⟩,⟨(R u26 Z1298 26),Z5449,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2342,(R Z6354 u88 88),Z2342,Z2342⟩,⟨(R Z3224 u118 118),Z6971,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4751 u20 20),Z7720,(R u79 Z555 79)⟩,⟨Z1510,(R Z5836 u56 56),Z1510,Z1510⟩,⟨(R u49 Z2521 49),Z6497,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3359,Z7112,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4934 u20 20) u56 56) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1854 100),Z6032,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2707 49),(R Z6654 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,Z7349,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3875,(R (R Z7522 u88 88) u98 98),(R u100 Z180 100)⟩,⟨(R Z1048 u22 22),(R Z5191 u56 56),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2113 106),Z6244,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3091,Z6831,Z3091,Z3091⟩⟩,⟨⟨Z364,Z4468,(R Z7641 u118 118),Z364⟩,⟨Z1375,(R Z5506 u56 56),Z1375,Z1375⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6390 u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3250 127),(R Z7017 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z590,Z4802,(R (R Z7749 u98 98) u108 108),Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5871,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6536 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R (R Z7135 u98 98) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z753 79),(R Z5004 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1906 102),(R Z6063 u98 98),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,Z6692,Z2806,Z2806⟩,⟨Z3668,(R (R Z7401 u88 88) u98 98),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3732,(R Z7432 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),(R (R Z5055 u56 56) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1998,Z6098,Z1998,Z1998⟩,⟨(R (R Z2911 u88 88) u118 118),Z6724,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z244,Z4048,(R (R (R Z7559 u88 88) u108 108) u118 118),Z244⟩,⟨Z1168,(R Z5262 u20 20),Z1168,Z1168⟩,⟨Z2199,Z6290,Z2199,Z2199⟩,⟨(R u63 Z3126 63),(R Z6887 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4648,(R Z7678 u108 108),(R u1 Z414 1)⟩,⟨Z1425,Z5701,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6440,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7068 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z682,Z4890,(R (R Z7846 u108 108) u118 118),Z682⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5983,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,Z7300,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3765,(R (R Z7491 u88 88) u98 98),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z941 u20 20),Z5115,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6124,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨Z2965,Z6781,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z287 86),(R Z4124 u20 20),Z7585,(R u86 Z287 86)⟩,⟨Z1277,(R Z5308 u20 20),Z1277,Z1277⟩,⟨Z2261,(R Z6331 u108 108),Z2261,Z2261⟩,⟨Z3194,(R Z6948 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u26 Z471 26),Z4731,(R (R Z7695 u98 98) u118 118),(R u26 Z471 26)⟩,⟨Z1491,(R Z5750 u56 56),Z1491,Z1491⟩,⟨Z2504,(R Z6476 u108 108),Z2504,Z2504⟩,⟨Z3322,(R Z7094 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z714,(R Z4917 u76 76),Z714,Z714⟩,⟨(R Z1789 u36 36),(R Z6012 u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2687 100),Z6618,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3578,Z7331,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3847,(R (R Z7510 u88 88) u118 118),Z139⟩,⟨(R u82 Z999 82),(R Z5169 u56 56),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u100 Z2073 100),Z6159,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u127 Z3050 127),(R Z6816 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4348,(R Z7628 u118 118),(R u79 Z335 79)⟩,⟨(R u26 Z1307 26),(R Z5461 u56 56),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2347,(R Z6360 u88 88),Z2347,Z2347⟩,⟨(R Z3228 u118 118),Z6978,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z569,Z4757,(R (R Z7725 u108 108) u118 118),Z569⟩,⟨(R u26 Z1519 26),Z5856,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2526 113),(R Z6514 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3376,(R Z7116 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z741 15),(R Z4960 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z6042,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u113 Z2738 113),Z6664,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,(R Z7355 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z194,Z3880,(R (R (R Z7526 u88 88) u98 98) u108 108),Z194⟩,⟨(R u86 Z1057 86),(R Z5216 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2122,Z6252,Z2122,Z2122⟩,⟨Z3096,Z6835,Z3096,Z3096⟩⟩,⟨⟨Z372,Z4496,(R Z7645 u98 98),Z372⟩,⟨Z1388,(R Z5605 u56 56),Z1388,Z1388⟩,⟨(R u102 Z2383 102),(R Z6400 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3254 127),Z7021,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4810 u56 56),(R Z7753 u98 98),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5954,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6543 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z7153 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z5010 u76 76),Z758,Z758⟩,⟨Z1913,Z6071,Z1913,Z1913⟩,⟨(R u127 Z2837 127),Z6700,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3686,(R (R Z7406 u88 88) u108 108),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34300 ok34300)
