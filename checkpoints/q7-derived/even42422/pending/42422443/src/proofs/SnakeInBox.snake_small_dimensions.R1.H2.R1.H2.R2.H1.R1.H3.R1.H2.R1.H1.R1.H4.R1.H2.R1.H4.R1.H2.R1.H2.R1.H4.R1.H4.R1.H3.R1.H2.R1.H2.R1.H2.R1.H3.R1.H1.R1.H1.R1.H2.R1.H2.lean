import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s19425 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107214598209590) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 909834883244310596) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357895706) (lf 9002920943954426413126) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141304224653501)) (node (node (lf 13624270987) (lf 8855446040869469945872) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 738671708118220820) (lf 1531963) (lf 1531963)) (lf 1892547) (lf 3490077)) (node (node (lf 10182981044251920580612) (lf 119858981978166) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1477237858288402502) (lf 90165322645540) (lf 1477237858288402502) (lf 1477237858288402502)) (lf 16980484331) (lf 3293523)) (node (node (lf 778267) (lf 1135030259721961556) (lf 778267) (lf 778267)) (node (lf 981902380672499858) (lf 972875381952938034) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980549861) (lf 878301992559493136))) (node (node (node (lf 1597579) (lf 1135020368882270286) (lf 1597579) (lf 1597579)) (node (lf 130853629149326) (lf 945866978798223434) (lf 130853629149326) (lf 130853629149326)) (node (lf 53332555767837) (lf 8117540281008563880010) (lf 53332555767837) (lf 53332555767837)) (lf 2105567)) (node (node (lf 10537279629) (lf 16912449560) (lf 10537279629) (lf 10537279629)) (node (lf 173731159187484) (lf 9002812830075578630164) (lf 173731159187484) (lf 173731159187484)) (lf 7315693605) (lf 3244331)) (node (node (lf 14429905047) (lf 138552290541646) (lf 14429905047) (lf 14429905047)) (node (lf 15906611403) (lf 1098968476817162276) (lf 15906611403) (lf 15906611403)) (lf 16040943791) (lf 3440993)) (node (node (lf 2214797329) (lf 972854491702034444) (lf 2214797329) (lf 2214797329)) (node (lf 64327403610133) (lf 1098986069003108408) (lf 64327403610133) (lf 64327403610133)) (lf 16577650871) (lf 117658683621400))) (node (node (node (lf 11074117765) (lf 1135026965952036954) (lf 11074117765) (lf 11074117765)) (node (lf 16308986035) (lf 1098993765584724050) (lf 16308986035) (lf 16308986035)) (node (lf 794719) (lf 972892975212986450) (lf 794719) (lf 794719)) (lf 17249018097)) (node (node (lf 13892968591) (lf 10469670940) (lf 13892968591) (lf 13892968591)) (node (lf 565315) (lf 7969876226739257507860) (lf 565315) (lf 565315)) (lf 16577781959) (lf 3211577)) (node (node (lf 12550627475) (lf 138553498501216) (lf 12550627475) (lf 12550627475)) (node (lf 100949364644900102929465358) (lf 9002893906963499352106) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140753663541484) (lf 3285391)) (node (node (lf 1466531) (lf 891802892548751396) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061472918) (lf 1098997064119550008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140754200461528) (lf 11275624488))) (node (node (node (lf 92368641507460) (lf 123154966773776) (lf 92368641507460) (lf 92368641507460)) (node (lf 134153036398740) (lf 76971183046668) (lf 134153036398740) (lf 134153036398740)) (lf 1153045214564942040) (lf 3293453)) (node (node (lf 12013707411) (lf 11274977320) (lf 12013707411) (lf 12013707411)) (node (lf 118211393151111) (lf 1098959680724140052) (lf 118211393151111) (lf 118211393151111)) (lf 15906726091) (lf 3162443)) (node (node (lf 121506572230805) (lf 8265123242996786741326) (lf 121506572230805) (lf 121506572230805)) (node (lf 62127843434513) (lf 107759119401008) (lf 62127843434513) (lf 62127843434513)) (lf 16309182643) (lf 3187075)) (node (node (lf 127005875314855) (lf 6375997488) (lf 127005875314855) (lf 127005875314855)) (node (lf 66526426865689) (lf 8117477227315245695044) (lf 66526426865689) (lf 66526426865689)) (lf 68727732084845) (lf 16107044899)))) (node (node (node (node (lf 286739) (lf 1135014320695902262) (lf 286739) (lf 286739)) (node (lf 102816082649227) (lf 990899676537126980) (lf 102816082649227) (lf 102816082649227)) (node (lf 8191345281055680184474) (lf 1098987168514834502) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445872513900345131228)) (node (node (lf 7453250302387237781643) (lf 1080949679992307736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558541550665754) (lf 9002749779680795328532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925283) (lf 3490079)) (node (node (lf 10537312389) (lf 138550679928886) (lf 10537312389) (lf 10537312389)) (node (lf 12175256455500754599946) (lf 7969840206738331500580) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1135039063399416036) (lf 3424599)) (node (node (lf 1319067) (lf 9298140915524447191126) (lf 1319067) (lf 1319067)) (node (lf 64327403610195) (lf 891810588123512882) (lf 64327403610195) (lf 64327403610195)) (lf 8121147495) (lf 963877532305375248))) (node (node (node (lf 1089541) (lf 131954482479188) (lf 1089541) (lf 1089541)) (node (lf 62125695688721) (lf 1062960569982378058) (lf 62125695688721) (lf 62125695688721)) (node (lf 12839366271999406669852) (lf 1062964968028782672) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1958111)) (node (node (lf 3154255887) (lf 119852807913496) (lf 3154255887) (lf 3154255887)) (node (lf 16980091067) (lf 81369229623316) (lf 16980091067) (lf 16980091067)) (lf 16443613413) (lf 3506479)) (node (node (lf 10330573015638421454868) (lf 16643981396) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14832672909) (lf 1062939679261524004) (lf 14832672909) (lf 14832672909)) (lf 8855513644349823500462) (lf 3539297)) (node (node (lf 1319069) (lf 1098955282677751820) (lf 1319069) (lf 1319069)) (node (lf 64327135043605) (lf 111056043720760) (lf 64327135043605) (lf 64327135043605)) (lf 66528306077753) (lf 136352529055768))) (node (node (node (lf 13221798021) (lf 1135030264486920288) (lf 13221798021) (lf 13221798021)) (node (lf 12685041813) (lf 1098997064119607384) (lf 12685041813) (lf 12685041813)) (node (lf 1843423) (lf 1062968266563846232) (lf 1843423) (lf 1843423)) (lf 2105585)) (node (node (lf 10035389081661512728588) (lf 131951865233436) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1614019) (lf 891794095449096212) (lf 1614019) (lf 1614019)) (lf 7047274537) (lf 3522875)) (node (node (lf 14698373275) (lf 8855274920576303972398) (lf 14698373275) (lf 14698373275)) (node (lf 131405532717199) (lf 9002956957358282653738) (lf 131405532717199) (lf 131405532717199)) (lf 17181843692) (lf 3539313)) (node (node (lf 10773348921001831055364) (lf 972867685841567780) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 66526426882133) (lf 972880879511273532) (lf 66526426882133) (lf 66526426882133)) (lf 8389615675) (lf 11677491246))) (node (node (node (lf 11275468934) (lf 8043600150440423374864) (lf 11275468934) (lf 11275468934)) (node (lf 93696104730989123407855638) (lf 882782498147827724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 876645) (lf 3457297)) (node (node (lf 12013756563) (lf 138549740404776) (lf 12013756563) (lf 12013756563)) (node (lf 1035945575395639430) (lf 8117540251321749930004) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16846250155) (lf 3293515)) (node (node (lf 103914654638229) (lf 8855446074954330406990) (lf 103914654638229) (lf 103914654638229)) (node (lf 62128917192721) (lf 108858631045168) (lf 62128917192721) (lf 62128917192721)) (lf 68727329415253) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 97862910869554) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8120901657) (lf 1062957271447371844) (lf 8120901657) (lf 8120901657)) (lf 68727329235005) (lf 16644595832)))) (node (node (node (node (lf 1204357) (lf 1008913531397734458) (lf 1204357) (lf 1204357)) (node (lf 8633913991695749628042) (lf 909835982755938374) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810525) (lf 972886378143219782) (lf 1810525) (lf 1810525)) (lf 1007727)) (node (node (lf 1206980094371930122) (lf 12482723864) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 846779546229620890) (lf 9002776801278559600660) (lf 846779546229620890) (lf 846779546229620890)) (lf 8929278100447367282850) (lf 3227941)) (node (node (lf 1677910023) (lf 131953878499386) (lf 1677910023) (lf 1677910023)) (node (lf 14698537163) (lf 891802891542118436) (lf 14698537163) (lf 14698537163)) (lf 7584210991) (lf 3178845)) (node (node (lf 1269911) (lf 9150666044325327929434) (lf 1269911) (lf 1269911)) (node (lf 64327135158341) (lf 9003001997752602951730) (lf 64327135158341) (lf 64327135158341)) (lf 7986798647) (lf 107212852920344))) (node (node (node (lf 2483200005) (lf 1080981571400237142) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 120952655151184) (lf 1466419) (lf 1466419)) (node (lf 16980353243) (lf 1062968266563715152) (lf 16980353243) (lf 16980353243)) (lf 8658067569)) (node (node (lf 9731956875) (lf 1117010363385823256) (lf 9731956875) (lf 9731956875)) (node (lf 16980091037) (lf 81370840236052) (lf 16980091037) (lf 16980091037)) (lf 16443547813) (lf 3309873)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (node (lf 120959836651660) (lf 882796791798988838) (lf 120959836651660) (lf 120959836651660)) (lf 70926084186161) (lf 3342691)) (node (node (lf 1843361) (lf 909808494965243924) (lf 1843361) (lf 1843361)) (node (lf 103367511432038939215052822) (lf 120952453726264) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 113643749955258445950812216) (lf 878301993364799516))) (node (node (node (lf 1368199) (lf 85771570872336) (lf 1368199) (lf 1368199)) (node (lf 16443138197) (lf 129749620686943) (lf 16443138197) (lf 16443138197)) (lf 1843297) (lf 3219847)) (node (node (lf 10805715085) (lf 8265069172313467502620) (lf 10805715085) (lf 10805715085)) (node (lf 1613893) (lf 909808493958610964) (lf 1613893) (lf 1613893)) (lf 7584161833) (lf 3178821)) (node (node (lf 33537050976269) (lf 981886979388637242) (lf 33537050976269) (lf 33537050976269)) (node (lf 1071978770998050958) (lf 97861903990832) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8255332403) (lf 3277173)) (node (node (lf 1026913085091496068) (lf 1098968476817285156) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8120901719) (lf 891820483728162884) (lf 8120901719) (lf 8120901719)) (lf 16980599003) (lf 13826023502))) (node (node (node (lf 5033271307) (lf 9150512881256066826256) (lf 5033271307) (lf 5033271307)) (node (lf 135252212498582) (lf 972854491232206860) (lf 135252212498582) (lf 135252212498582)) (lf 106994141370981130044981282) (lf 3277077)) (node (node (lf 1220629) (lf 11677630510) (lf 1220629) (lf 1220629)) (node (lf 5973352519) (lf 1062930883168501780) (lf 5973352519) (lf 5973352519)) (lf 68727060930661) (lf 3457359)) (node (node (lf 121506572181645) (lf 1008923970718318676) (lf 121506572181645) (lf 121506572181645)) (node (lf 102158438020456222141603906) (lf 120952453726256) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 13724918087124272316500) (lf 3383707)) (node (node (lf 31339370061863) (lf 6375997496) (lf 31339370061863) (lf 31339370061863)) (node (lf 16644776150) (lf 9002956971651933814852) (lf 16644776150) (lf 16644776150)) (lf 114852675792889672121417788) (lf 107214061338670)))) (node (node (node (node (lf 1204359) (lf 963883583041880142) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 1062958370959122502) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605909) (lf 111057654382666) (lf 68725718605909) (lf 68725718605909)) (lf 115457138689183988937637950)) (node (node (lf 9731940491) (lf 14630469656) (lf 9731940491) (lf 9731940491)) (node (lf 1126002723126591642) (lf 945837291111579668) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047258181) (lf 3162407)) (node (node (lf 12282159251) (lf 119860592590926) (lf 12282159251) (lf 12282159251)) (node (lf 8634058124478159274122) (lf 972867685371740196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194343) (lf 3342685)) (node (node (lf 1318945) (lf 891789698409218060) (lf 1318945) (lf 1318945)) (node (lf 64327672078421) (lf 107757508788280) (lf 64327672078421) (lf 64327672078421)) (lf 16712130775) (lf 1597464))) (node (node (node (lf 1220741) (lf 1008926176385433690) (lf 1220741) (lf 1220741)) (node (lf 12550856883) (lf 972892974609006674) (lf 12550856883) (lf 12550856883)) (node (lf 139103322218653) (lf 1098999263142838352) (lf 139103322218653) (lf 139103322218653)) (lf 8657969249)) (node (node (lf 11745222795) (lf 95667980976156) (lf 11745222795) (lf 11745222795)) (node (lf 1540256) (lf 7305793440084505690132) (lf 1540256) (lf 1540256)) (lf 7047274535) (lf 3326259)) (node (node (lf 10537361555) (lf 136354072559706) (lf 10537361555) (lf 10537361555)) (node (lf 1695823) (lf 93463857463338) (lf 1695823) (lf 1695823)) (lf 111225344864161882050265136) (lf 3178861)) (node (node (lf 417827) (lf 81370840555540) (lf 417827) (lf 417827)) (node (lf 119311441649815) (lf 1098993765584617528) (lf 119311441649815) (lf 119311441649815)) (lf 140754200477940) (lf 981891931620196380))) (node (node (node (lf 13355901063) (lf 102264245534736) (lf 13355901063) (lf 13355901063)) (node (lf 16443023509) (lf 666609714423037964) (lf 16443023509) (lf 16443023509)) (lf 106390194929471084095471648) (lf 3293443)) (node (node (lf 5570207763) (lf 95668786282536) (lf 5570207763) (lf 5570207763)) (node (lf 1630279) (lf 972858889278717972) (lf 1630279) (lf 1630279)) (lf 7315742763) (lf 3342661)) (node (node (lf 85837127663781805736280084) (lf 1008919572671791182) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7583965263) (lf 891820483057057840) (lf 7583965263) (lf 7583965263)) (lf 16443662547) (lf 3375481)) (node (node (lf 100617059377319) (lf 93464864358442) (lf 100617059377319) (lf 100617059377319)) (node (lf 66526963769429) (lf 891820485338775620) (lf 66526963769429) (lf 66526963769429)) (lf 16846250203) (lf 1597524))) (node (node (node (lf 10403029131) (lf 8043744265628499492880) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136281) (lf 1098955282677628940) (lf 66524279136281) (lf 66524279136281)) (lf 1876163) (lf 3424537)) (node (node (lf 46731190542357) (lf 138550143057966) (lf 46731190542357) (lf 46731190542357)) (node (lf 7047094341) (lf 7969741127546529169444) (lf 7047094341) (lf 7047094341)) (lf 1639378441600868458) (lf 3162451)) (node (node (lf 270359) (lf 1080983764853276756) (lf 270359) (lf 270359)) (node (lf 102158438020456222074355730) (lf 1098993765584617520) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712114419) (lf 10939924496)) (node (node (lf 57728185999397) (lf 129749620613176) (lf 57728185999397) (lf 57728185999397)) (node (lf 51133398278219) (lf 9003002007648207601732) (lf 51133398278219) (lf 51133398278219)) (lf 139105067180221) (lf 1080959575597277230))))) (node (node (node (node (node (lf 155653) (lf 981891933365026870) (lf 155653) (lf 155653)) (node (lf 32438747488267) (lf 107758515519556) (lf 32438747488267) (lf 32438747488267)) (node (lf 121510733439179) (lf 972886377069412422) (lf 121510733439179) (lf 121510733439179)) (lf 139104664527069)) (node (node (lf 11476885643) (lf 9150593946049359642640) (lf 11476885643) (lf 11476885643)) (node (lf 33539064487979) (lf 7969732111551181389844) (lf 33539064487979) (lf 33539064487979)) (lf 1892515) (lf 3522845)) (node (node (lf 10182981046450943836164) (lf 123157516910646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1477237858288402500) (lf 972867685371543588) (lf 1477237858288402500) (lf 1477237858288402500)) (lf 16175177957) (lf 3342675)) (node (node (lf 188431) (lf 8265123247394833252438) (lf 188431) (lf 188431)) (node (lf 1089988771729391762) (lf 97863514652722) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1135043461982863588) (lf 878304191582781456))) (node (node (node (lf 1335443) (lf 117660831105108) (lf 1335443) (lf 1335443)) (node (lf 130853629116558) (lf 972888576562495562) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725987057693) (lf 9003002010946742485066) (lf 68725987057693) (lf 68725987057693)) (lf 2056439)) (node (node (lf 702640716170477700) (lf 1080959575597105176) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1548475) (lf 882786895388934164) (lf 1548475) (lf 1548475)) (lf 7852564549) (lf 3309867)) (node (node (lf 963870385950048390) (lf 14630469716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14832722061) (lf 8117540260117842952228) (lf 14832722061) (lf 14832722061)) (lf 16040911055) (lf 3473761)) (node (node (lf 6509830169) (lf 990868890211549196) (lf 6509830169) (lf 6509830169)) (node (lf 64327672045637) (lf 108857020432440) (lf 64327672045637) (lf 64327672045637)) (lf 2039929) (lf 117660831105048))) (node (node (node (lf 13221601413) (lf 1080987066810892384) (lf 13221601413) (lf 13221601413)) (node (lf 133603213598867) (lf 990910671653404760) (lf 133603213598867) (lf 133603213598867)) (node (lf 778331) (lf 9002984000946279481426) (lf 778331) (lf 778331)) (lf 17249018081)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (node (lf 581699) (lf 8117450179329202356244) (lf 581699) (lf 581699)) (lf 16577781927) (lf 3277113)) (node (node (lf 14698111123) (lf 136355548954736) (lf 14698111123) (lf 14698111123)) (node (lf 100949364644900102929432590) (lf 93465468338218) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175186156) (lf 3457393)) (node (node (lf 1351717) (lf 909817291058266148) (lf 1351717) (lf 1351717)) (node (lf 9076798001593970114710) (lf 129749620686904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056315) (lf 13087604776))) (node (node (node (lf 9664774276) (lf 131951059927056) (lf 9664774276) (lf 9664774276)) (node (lf 1499191) (lf 76971183112204) (lf 1499191) (lf 1499191)) (lf 1013431976714764448) (lf 3326221)) (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (node (lf 1035945575865442498) (lf 7969939277134040809492) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 15906726059) (lf 3195211)) (node (node (lf 103914386186381) (lf 8855419053356566134862) (lf 103914386186381) (lf 103914386186381)) (node (lf 7584096337) (lf 1098986069003108400) (lf 7584096337) (lf 7584096337)) (lf 9224480056519836713138) (lf 3219847)) (node (node (lf 100617059360903) (lf 129749620613168) (lf 100617059360903) (lf 100617059360903)) (node (lf 8120967257) (lf 9002920942854914785348) (lf 8120967257) (lf 8120967257)) (lf 68727732019293) (lf 16107462768)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848738104918074) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944579064422562) (lf 107759119622212) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9224371956933029675162) (lf 7969939304621831503942) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345000124)) (node (node (lf 1155085) (lf 11274616856) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550600218) (lf 747678905762365460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1990851) (lf 3522847)) (node (node (lf 85771907383428) (lf 113262180548666) (lf 85771907383428) (lf 85771907383428)) (node (lf 12175328513094792527882) (lf 7305793448880598712356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1957999) (lf 3359067)) (node (node (lf 1319063) (lf 9298167937122211463254) (lf 1319063) (lf 1319063)) (node (lf 51132995625029) (lf 972875381953134642) (lf 51132995625029) (lf 51132995625029)) (lf 8121147479) (lf 981891930814890000))) (node (node (node (lf 1409392645) (lf 136352529055828) (lf 1409392645) (lf 1409392645)) (node (lf 62125695639569) (lf 1098989367538212938) (lf 62125695639569) (lf 62125695639569)) (node (lf 12839492374438441861148) (lf 1098993765584617552) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153058960071049438)) (node (node (lf 5301739535) (lf 131948912214040) (lf 5301739535) (lf 5301739535)) (node (lf 1548445) (lf 945837291111645204) (lf 1548445) (lf 1548445)) (lf 15906676933) (lf 3178801)) (node (node (lf 84628054252200188107210772) (lf 16912449620) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15906414733) (lf 91264834207782) (lf 15906414733) (lf 15906414733)) (lf 62129856913457) (lf 3162467)) (node (node (lf 15100813469) (lf 738671709124853780) (lf 15100813469) (lf 15100813469)) (node (lf 1761367) (lf 972888576092618808) (lf 1761367) (lf 1761367)) (lf 66528305946681) (lf 138551552344088))) (node (node (node (lf 4765048839) (lf 1135039060579942512) (lf 4765048839) (lf 4765048839)) (node (lf 16443220147) (lf 120953259155548) (lf 16443220147) (lf 16443220147)) (node (lf 1827035) (lf 1098997064119681112) (lf 1827035) (lf 1827035)) (lf 2105569)) (node (node (lf 10035389090458612408334) (lf 136349911810076) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1630403) (lf 7748524305053594992660) (lf 1630403) (lf 1630403)) (lf 8121032805) (lf 3277117)) (node (node (lf 8043618171440365453450) (lf 981884780365381686) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 131405532684431) (lf 8117540263416377835562) (lf 131405532684431) (lf 131405532684431)) (lf 1990771) (lf 3178869)) (node (node (lf 10773348921001831055364) (lf 990882084351082532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510288983) (lf 1062952873400860732) (lf 6510288983) (lf 6510288983)) (lf 8255135803) (lf 13087653934))) (node (node (node (lf 11275468932) (lf 927820693713305616) (lf 11275468932) (lf 11275468932)) (node (lf 93696104730989123407757334) (lf 891789697402585100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 942181) (lf 3490065)) (node (node (lf 14161240211) (lf 9150566937645734903848) (lf 14161240211) (lf 14161240211)) (node (lf 5436399685) (lf 972858890352525332) (lf 5436399685) (lf 5436399685)) (lf 15772246187) (lf 3342667)) (node (node (lf 121506840682645) (lf 9298167932724164952142) (lf 121506840682645) (lf 121506840682645)) (node (lf 12396716473473078771728) (lf 111056043720752) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 68727597867093) (lf 3506557)) (node (node (lf 1384489) (lf 972875382422962226) (lf 1384489) (lf 1384489)) (node (lf 136904298930391) (lf 1098986069003206724) (lf 136904298930391) (lf 136904298930391)) (lf 68726792364093) (lf 16913031292)))) (node (node (node (node (lf 1335429) (lf 1080971125435793466) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 108858027147334) (lf 1433647) (lf 1433647)) (node (lf 53332555817045) (lf 9002983994349209714758) (lf 53332555817045) (lf 53332555817045)) (lf 1007711)) (node (node (lf 1206980094170578948) (lf 13825064984) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1126003273486450858) (lf 81367618945044) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1876069) (lf 3260709)) (node (node (lf 3691192343) (lf 136351925076026) (lf 3691192343) (lf 3691192343)) (node (lf 15772278987) (lf 891802893152731172) (lf 15772278987) (lf 15772278987)) (lf 7449927727) (lf 3244381)) (node (node (lf 1269903) (lf 9298239996915272777818) (lf 1269903) (lf 1269903)) (node (lf 46734814781461) (lf 1062947375842918450) (lf 46734814781461) (lf 46734814781461)) (lf 7986667575) (lf 286744))) (node (node (node (lf 4630683653) (lf 1117010368419266646) (lf 4630683653) (lf 4630683653)) (node (lf 63225878470707) (lf 6980100176) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832853149) (lf 1098997064119550032) (lf 14832853149) (lf 14832853149)) (lf 8658067553)) (node (node (lf 9731956871) (lf 1008926169741606936) (lf 9731956871) (lf 9731956871)) (node (lf 516155) (lf 1062930883168108564) (lf 516155) (lf 516155)) (lf 15369543845) (lf 3162419)) (node (node (lf 3959660571) (lf 136353804124246) (lf 3959660571) (lf 3959660571)) (node (lf 129755929673868) (lf 91266445082662) (lf 129755929673868) (lf 129755929673868)) (lf 62129722499121) (lf 3178857)) (node (node (lf 303139) (lf 81370236452884) (lf 303139) (lf 303139)) (node (lf 119311441748167) (lf 6979977272) (lf 119311441748167) (lf 119311441748167)) (lf 113643749955258445145505848) (lf 878304192388087836))) (node (node (node (lf 1630343) (lf 92368640737296) (lf 1630343) (lf 1630343)) (node (lf 12684927125) (lf 134148204068927) (lf 12684927125) (lf 12684927125)) (lf 106390194929471084095537232) (lf 3252619)) (node (node (lf 87970662170764) (lf 981870486714220572) (lf 87970662170764) (lf 87970662170764)) (node (lf 11953940565910645915652) (lf 7748542319452104507412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8121032745) (lf 3227973)) (node (node (lf 51129237020685) (lf 1008908577555513402) (lf 51129237020685) (lf 51129237020685)) (node (lf 1071978770998018190) (lf 5369167920) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7718199347) (lf 3309941)) (node (node (lf 1368103) (lf 882796792805621798) (lf 1368103) (lf 1368103)) (node (lf 5973401625) (lf 7748524331441874059332) (lf 5973401625) (lf 5973401625)) (lf 16980598971) (lf 688163))) (node (node (node (lf 5033385995) (lf 981863889644453904) (lf 5033385995) (lf 5033385995)) (node (lf 1107986125593821334) (lf 990868890010124300) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1892581) (lf 3293461)) (node (node (lf 15944596496403) (lf 123156980039726) (lf 15944596496403) (lf 15944596496403)) (node (lf 7047094343) (lf 1098959680724336660) (lf 7047094343) (lf 7047094343)) (lf 13429788193594314408036) (lf 3211601)) (node (node (lf 121508719730837) (lf 1080981565829988436) (lf 121508719730837) (lf 121508719730837)) (node (lf 102157552558725185994768402) (lf 6979977264) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 13724936101522781798484) (lf 3441023)) (node (node (lf 57727649128487) (lf 122610042732600) (lf 57727649128487) (lf 57727649128487)) (node (lf 136354476007638) (lf 8117540277710028996676) (lf 136354476007638) (lf 136354476007638)) (lf 139105067245805) (lf 981891932828155950)))) (node (node (node (node (lf 1335431) (lf 981897981551394894) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 1098987168514752575) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398294557) (lf 1062960569982255178) (lf 51133398294557) (lf 51133398294557)) (lf 2105595)) (node (node (lf 10537246859) (lf 15033171992) (lf 10537246859) (lf 10537246859)) (node (lf 1548349) (lf 972858889278455828) (lf 1548349) (lf 1548349)) (lf 7047258149) (lf 3211559)) (node (node (lf 14429642899) (lf 123159127523406) (lf 14429642899) (lf 14429642899)) (node (lf 14832722117) (lf 990882084149657636) (lf 14832722117) (lf 14832722117)) (lf 16175194319) (lf 3318163)) (node (node (lf 2214830105) (lf 909804096918732812) (lf 2214830105) (lf 2214830105)) (node (lf 51133264076821) (lf 945863679390810168) (lf 51133264076821) (lf 51133264076821)) (lf 16712130743) (lf 107214597963800))) (node (node (node (lf 1351813) (lf 1080983764853276707) (lf 1351813) (lf 1351813)) (node (lf 12282388627) (lf 990907373118521426) (lf 12282388627) (lf 12282388627)) (node (lf 16980353181) (lf 129749620686928) (lf 16980353181) (lf 16980353181)) (lf 17249050873)) (node (node (lf 13892706443) (lf 100066027552796) (lf 13892706443) (lf 13892706443)) (node (lf 2097340) (lf 7453367392674450538516) (lf 2097340) (lf 2097340)) (lf 6912794663) (lf 3359031)) (node (node (lf 10537361547) (lf 138553095848026) (lf 10537361547) (lf 10537361547)) (node (lf 44535523139655) (lf 972870983906426922) (lf 44535523139655) (lf 44535523139655)) (lf 111225898279995991730552880) (lf 3244397)) (node (node (lf 1351843) (lf 1098959680724262932) (lf 1351843) (lf 1351843)) (node (lf 9076798002144061571270) (lf 990910671452045368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153058410315284696) (lf 1008895937198424092))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (node (lf 134153036513444) (lf 666609716033650700) (lf 134153036513444) (lf 134153036513444)) (lf 106390194929471083827036192) (lf 3318163)) (node (node (lf 5570453523) (lf 100066832859176) (lf 5570453523) (lf 5570453523)) (node (lf 5839118407) (lf 990873288056635412) (lf 5839118407) (lf 5839118407)) (lf 7181262891) (lf 3162439)) (node (node (lf 85837127663781805736280076) (lf 1080977167783460942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436465169) (lf 107757508788272) (lf 5436465169) (lf 5436465169)) (lf 16443662515) (lf 3424633)) (node (node (lf 96218610196615) (lf 972870984376451114) (lf 96218610196615) (lf 96218610196615)) (node (lf 53332287332377) (lf 9002902928456405270596) (lf 53332287332377) (lf 53332287332377)) (lf 16846119099) (lf 14631329882))) (node (node (node (lf 11476770955) (lf 8265123208911926280208) (lf 11476770955) (lf 11476770955)) (node (lf 66524279021593) (lf 1062926485121990668) (lf 66524279021593) (lf 66524279021593)) (lf 1876131) (lf 3490073)) (node (node (lf 46730922074117) (lf 113261912113206) (lf 46730922074117) (lf 46730922074117)) (node (lf 7047159877) (lf 747687705076613156) (lf 7047159877) (lf 7047159877)) (lf 1639378441399517284) (lf 3195219)) (node (node (lf 778273) (lf 1117012562409111636) (lf 778273) (lf 778273)) (node (lf 133605361377491) (lf 990910671452045360) (lf 133605361377491) (lf 133605361377491)) (lf 16980549875) (lf 9664225296)) (node (node (lf 57728186064937) (lf 882808887433527356) (lf 57728186064937) (lf 57728186064937)) (node (lf 67626072694859) (lf 1062957271447568452) (lf 67626072694859) (lf 67626072694859)) (lf 141304224719085) (lf 1080971124630487086))))) (node (node (node (node (node (lf 90119) (lf 1008913531129298998) (lf 90119) (lf 90119)) (node (lf 10994736874783047434250) (lf 945863680263340100) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139091) (lf 108858631127110) (lf 138003542139091) (lf 138003542139091)) (lf 139104664527037)) (node (node (lf 13624369291) (lf 9150666003643397701648) (lf 13624369291) (lf 13624369291)) (node (lf 32439015923739) (lf 738671709728833556) (lf 32439015923739) (lf 32439015923739)) (lf 1990891) (lf 3359007)) (node (node (lf 10182981046451145187332) (lf 131953610063926) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1663051) (lf 90166933258276) (lf 1663051) (lf 1663051)) (lf 16980517101) (lf 3359063)) (node (node (lf 778263) (lf 8855419057754612645974) (lf 778263) (lf 778263)) (node (lf 1089990970752647314) (lf 882803388868755506) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2023543) (lf 927848735286345744))) (node (node (node (lf 1597587) (lf 123156241842260) (lf 1597587) (lf 1597587)) (node (lf 26941189333009) (lf 990902975072010314) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725718556701) (lf 990907372917112912) (lf 68725718556701) (lf 68725718556701)) (lf 2056431)) (node (node (lf 1140973579) (lf 1008919572671741976) (lf 1140973579) (lf 1140973579)) (node (lf 12685107357) (lf 891794094777892884) (lf 12685107357) (lf 12685107357)) (lf 7852564517) (lf 3326251)) (node (node (lf 48929945346069) (lf 15033172052) (lf 48929945346069) (lf 48929945346069)) (node (lf 15906463885) (lf 972867686445547556) (lf 15906463885) (lf 15906463885)) (lf 16040911023) (lf 3490145)) (node (node (lf 6509830161) (lf 76972794044428) (lf 6509830161) (lf 6509830161)) (node (lf 51132995510293) (lf 972886377069330488) (lf 51132995510293) (lf 51132995510293)) (lf 66528440393785) (lf 123156241842200))) (node (node (node (lf 11074183301) (lf 1080987068958376032) (lf 11074183301) (lf 11074183301)) (node (lf 8929061901273685835922) (lf 118754235899992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 9003002015344788996178) (lf 778327) (lf 778327)) (lf 2105593)) (node (node (lf 26939175854093) (lf 119857237147676) (lf 26939175854093) (lf 26939175854093)) (node (lf 614467) (lf 882786897804951572) (lf 614467) (lf 614467)) (lf 15503777959) (lf 3359035)) (node (node (lf 12550627467) (lf 138554572243056) (lf 12550627467) (lf 12550627467)) (node (lf 131405532717255) (lf 1062942977796210730) (lf 131405532717255) (lf 131405532717255)) (lf 140753663541484) (lf 3482023)) (node (node (lf 1315073083908046852) (lf 90166329475108) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1777753) (lf 134148204068920) (lf 1777753) (lf 1777753)) (lf 8389615731) (lf 11677319203))) (node (node (node (lf 92368641507460) (lf 136349106503696) (lf 92368641507460) (lf 92368641507460)) (node (lf 31339772796967) (lf 972854491232010252) (lf 31339772796967) (lf 31339772796967)) (lf 1153045214564941984) (lf 3375377)) (node (node (lf 12013723795) (lf 131952670539816) (lf 12013723795) (lf 12013723795)) (node (lf 963883583311200390) (lf 8117513229723985657876) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040943787) (lf 3244363)) (node (node (lf 121506572230797) (lf 9150566958536455831630) (lf 121506572230797) (lf 121506572230797)) (node (lf 6510223377) (lf 108857020432432) (lf 6510223377) (lf 6510223377)) (lf 2007157) (lf 3375485)) (node (node (lf 8486285992611741450374) (lf 134148203995184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510288921) (lf 972885277557784644) (lf 6510288921) (lf 6510288921)) (lf 68727329366109) (lf 16107044931)))) (node (node (node (node (lf 1106053) (lf 981891933633462330) (lf 1106053) (lf 1106053)) (node (lf 1053937981793255562) (lf 1062957271447494724) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9224371956933029609626) (lf 9002956972751445442630) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056879)) (node (node (lf 15944059559947) (lf 11677319192) (lf 15944059559947) (lf 15944059559947)) (node (lf 103916399648939) (lf 9002758786880050085908) (lf 103916399648939) (lf 103916399648939)) (lf 1990819) (lf 3178789)) (node (node (lf 1237015) (lf 12482936890) (lf 1237015) (lf 1237015)) (node (lf 12175328519691862294538) (lf 882795692287361060) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7584211047) (lf 3391835)) (node (node (lf 1319055) (lf 8855446081551400173658) (lf 1319055) (lf 1319055)) (node (lf 64327672045651) (lf 97863514849330) (lf 64327672045651) (lf 64327672045651)) (lf 8121147447) (lf 1008895936393117712))) (node (node (node (lf 2483134469) (lf 981902379597906006) (lf 2483134469) (lf 2483134469)) (node (lf 1369155862660497448) (lf 115455096930384) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 15101305051) (lf 990910671452045392) (lf 15101305051) (lf 15101305051)) (lf 2105473)) (node (node (lf 3154239499) (lf 136347495596056) (lf 3154239499) (lf 3154239499)) (node (lf 2072765) (lf 972858889278521364) (lf 2072765) (lf 2072765)) (lf 15906676901) (lf 3211569)) (node (node (lf 10330573028833030774806) (lf 119861129461846) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 15906611341) (lf 972868784883171366) (lf 15906611341) (lf 15906611341)) (lf 62129722695761) (lf 3228003)) (node (node (lf 1319057) (lf 882786897200971796) (lf 1319057) (lf 1319057)) (node (lf 103366625961301253300994070) (lf 115454224498744) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 66527500640313) (lf 10940022812))) (node (node (node (lf 1171591) (lf 9663873040) (lf 1171591) (lf 1171591)) (node (lf 12013838485) (lf 1062970465587028060) (lf 12013838485) (lf 12013838485)) (node (lf 1827031) (lf 1099008059235991656) (lf 1827031) (lf 1827031)) (lf 3162371)) (node (node (lf 10035389090458612408332) (lf 138548935098396) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1663171) (lf 891794097059708948) (lf 1663171) (lf 1663171)) (lf 8121098345) (lf 3350935)) (node (node (lf 1286173) (lf 8855419040162426601526) (lf 1286173) (lf 1286173)) (node (lf 1071978770998051014) (lf 9003001993354556440618) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7852679251) (lf 3195253)) (node (node (lf 1315106069256880132) (lf 90166933577764) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 66526963769431) (lf 9002983988851651575868) (lf 66526963769431) (lf 66526963769431)) (lf 16980599027) (lf 13087719478))) (node (node (node (lf 1138699) (lf 8265069165716397735952) (lf 1138699) (lf 1138699)) (node (lf 135252212596902) (lf 909804095912099852) (lf 135252212596902) (lf 135252212596902)) (lf 876647) (lf 3522833)) (node (node (lf 14161436819) (lf 100067235512366) (lf 14161436819) (lf 14161436819)) (node (lf 5973270597) (lf 9002983966861419020308) (lf 5973270597) (lf 5973270597)) (lf 1941613) (lf 3359055)) (node (node (lf 103914654638221) (lf 9150666037728258162766) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728595) (lf 115454224498736) (lf 1728595) (lf 1728595)) (lf 13724936103172250681444) (lf 3539325)) (node (node (lf 26940786663461) (lf 97863514972210) (lf 26940786663461) (lf 26940786663461)) (node (lf 15034163414) (lf 7969939303522319876164) (lf 15034163414) (lf 15034163414)) (lf 114852675792889672658419804) (lf 878301994572759086)))) (node (node (node (node (lf 1597573) (lf 1135014320964337722) (lf 1597573) (lf 1597573)) (node (lf 26941189349415) (lf 990900776048754758) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057755) (lf 9003002008747719229510) (lf 68725987057755) (lf 68725987057755)) (lf 974943)) (node (node (lf 1206980094371930116) (lf 688152) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1126003273486450842) (lf 882786895388868628) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7315726437) (lf 3309861)) (node (node (lf 5838675991) (lf 13825114190) (lf 5838675991) (lf 5838675991)) (node (lf 13893197963) (lf 909817290051633188) (lf 13893197963) (lf 13893197963)) (lf 7449731119) (lf 3277149)) (node (node (lf 1237135) (lf 9150666047623862812768) (lf 1237135) (lf 1237135)) (node (lf 64327135158293) (lf 972880879511109688) (lf 64327135158293) (lf 64327135158293)) (lf 16712130803) (lf 1335320))) (node (node (node (lf 4630814725) (lf 1135024766928781398) (lf 4630814725) (lf 4630814725)) (node (lf 11289920813158002606098) (lf 129749620613200) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980386013) (lf 120953259130960) (lf 16980386013) (lf 16980386013)) (lf 8658034801)) (node (node (lf 11745239183) (lf 1080983764853276696) (lf 11745239183) (lf 11745239183)) (node (lf 516151) (lf 1098959680723943444) (lf 516151) (lf 516151)) (lf 1099008066820014244) (lf 3277107)) (node (node (lf 6107144219) (lf 123159932829786) (lf 6107144219) (lf 6107144219)) (node (lf 129757137682572) (lf 8117540261217354580006) (lf 129757137682572) (lf 129757137682572)) (lf 62129454063665) (lf 3211625)) (node (node (lf 319523) (lf 945837291984273428) (lf 319523) (lf 319523)) (node (lf 119311441748119) (lf 134148203872312) (lf 119311441748119) (lf 119311441748119)) (lf 136905775554777) (lf 927848736091652124))) (node (node (node (lf 11208351879) (lf 95667175669776) (lf 11208351879) (lf 11208351879)) (node (lf 16443220133) (lf 134148204068959) (lf 16443220133) (lf 16443220133)) (lf 106389051217826615441096736) (lf 3260675)) (node (node (lf 1204243) (lf 1008892084881096732) (lf 1204243) (lf 1204243)) (node (lf 15369543813) (lf 9002920916466635718676) (lf 15369543813) (lf 15369543813)) (lf 108807751488355205487820840) (lf 3260741)) (node (node (lf 51131384569877) (lf 8855419042361449857082) (lf 51131384569877) (lf 51131384569877)) (node (lf 8781650092016033906830) (lf 118753161838640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577896691) (lf 3342709)) (node (node (lf 56628540137479) (lf 91265841102886) (lf 56628540137479) (lf 56628540137479)) (node (lf 66526426882073) (lf 7969885260326791331908) (lf 66526426882073) (lf 66526426882073)) (lf 16846315739) (lf 1335380))) (node (node (node (lf 5033517067) (lf 1008885487811330064) (lf 5033517067) (lf 5033517067)) (node (lf 31339772715033) (lf 76972793921548) (lf 31339772715033) (lf 31339772715033)) (lf 1925349) (lf 3326229)) (node (node (lf 46730922074131) (lf 131953073193006) (lf 46730922074131) (lf 46730922074131)) (node (lf 7047159879) (lf 9003074038853966594068) (lf 7047159879) (lf 7047159879)) (lf 13429788193594314408036) (lf 3260753)) (node (node (lf 8117414157133615939732) (lf 1117010363385823316) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 102158438002440724053245970) (lf 129749620490288) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 13724936103172250566740) (lf 3506559)) (node (node (lf 31339370061861) (lf 6979838008) (lf 31339370061861) (lf 31339370061861)) (node (lf 16644833497) (lf 972885278631592004) (lf 16644833497) (lf 16644833497)) (lf 139105067245789) (lf 1008913530592428078)))) (node (node (node (node (lf 1597575) (lf 1008919579315667022) (lf 1597575) (lf 1597575)) (node (lf 96218677297294) (lf 1098987168514957382) (lf 96218677297294) (lf 96218677297294)) (node (lf 68725718605853) (lf 1098989367538090058) (lf 68725718605853) (lf 68725718605853)) (lf 2105591)) (node (node (lf 86321394720901) (lf 16107044888) (lf 86321394720901) (lf 86321394720901)) (node (lf 68723570860061) (lf 1098959680723877908) (lf 68723570860061) (lf 68723570860061)) (lf 7852630117) (lf 3162411)) (node (node (lf 12282159239) (lf 131955220676686) (lf 12282159239) (lf 12282159239)) (node (lf 15906463941) (lf 90166933454884) (lf 15906463941) (lf 15906463941)) (lf 16175194287) (lf 3375457)) (node (node (lf 2214830097) (lf 76972189941772) (lf 2214830097) (lf 2214830097)) (node (lf 64327403610181) (lf 972885277557686328) (lf 64327403610181) (lf 64327403610181)) (lf 16577880279) (lf 113262784528408))) (node (node (node (lf 1613957) (lf 1080983764853276739) (lf 1613957) (lf 1613957)) (node (lf 16308953267) (lf 115455701016658) (lf 16308953267) (lf 16308953267)) (node (lf 1135030266232520860) (lf 134148204068944) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050849)) (node (node (lf 11745222791) (lf 102265050841116) (lf 11745222791) (lf 11745222791)) (node (lf 17181409440) (lf 882786896194338836) (lf 17181409440) (lf 17181409440)) (lf 16040911047) (lf 3424567)) (node (node (lf 12550643867) (lf 131956428636256) (lf 12550643867) (lf 12550643867)) (node (lf 61028331806795) (lf 93465468141610) (lf 61028331806795) (lf 61028331806795)) (lf 111225898279994892218925104) (lf 3260781)) (node (node (lf 1368227) (lf 846766896274964516) (lf 1368227) (lf 1368227)) (node (lf 8191327264458147414166) (lf 118754235842616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905708437720) (lf 1008913529384468508))) (node (node (node (lf 11342585991) (lf 9664364560) (lf 11342585991) (lf 11342585991)) (node (lf 134153036513428) (lf 9002677717688710758412) (lf 134153036513428) (lf 134153036513428)) (lf 141302345474265) (lf 3178765)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821735768159698950) (lf 81370840432660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040960235) (lf 3424585)) (node (node (lf 86322065875085) (lf 8043744299713359953998) (lf 86322065875085) (lf 86322065875085)) (node (lf 62128917192783) (lf 945863679390810160) (lf 62128917192783) (lf 62128917192783)) (lf 16577880275) (lf 3449251)) (node (node (lf 127005338443943) (lf 93465468461098) (lf 127005338443943) (lf 127005338443943)) (node (lf 8120901717) (lf 909834882237677636) (lf 8120901717) (lf 8120901717)) (lf 9298289549712696230074) (lf 15033720928))) (node (node (node (lf 13624254603) (lf 9150566924451595370512) (lf 13624254603) (lf 13624254603)) (node (lf 1405189058262908968) (lf 738671705970737172) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 1925351) (lf 3375389)) (node (node (lf 10182728842672787832836) (lf 12214501430) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7047159889) (lf 765702101975515172) (lf 7047159889) (lf 7047159889)) (lf 1639378441600868452) (lf 3227987)) (node (node (lf 221207) (lf 1135026961187029076) (lf 221207) (lf 221207)) (node (lf 133605092909203) (lf 118754235842608) (lf 133605092909203) (lf 133605092909203)) (lf 139104933028069) (lf 13087408144)) (node (node (lf 11342766245) (lf 103360469008444) (lf 11342766245) (lf 11342766245)) (node (lf 104576584825608357357961290) (lf 1098986069003403332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141304224719069) (lf 1135014320159031342))))) (node (node (node (node (node (lf 155659) (lf 1080971125167358006) (lf 155659) (lf 155659)) (node (lf 10994736881380117200906) (lf 972885278027612228) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9224371956933029675210) (lf 1062958370958999622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139104127525053)) (node (node (lf 13624500363) (lf 10469212184) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550665770) (lf 8707601874500905631764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1925315) (lf 3440927)) (node (node (lf 10537312403) (lf 136351656640566) (lf 10537312403) (lf 10537312403)) (node (lf 12175328519692063694914) (lf 846766895268331556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980484325) (lf 3408215)) (node (node (lf 86441664369572614215221262) (lf 9150566962934502342742) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8929206034056095482002) (lf 9002893911361545863218) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8121147507) (lf 107212048072720))) (node (node (node (lf 7158066364012550996100) (lf 123158389325908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688745) (lf 111057654505546) (lf 62125695688745) (lf 62125695688745)) (node (lf 12839492374438441861204) (lf 115455700910160) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2023663)) (node (node (lf 1140973575) (lf 117653516222488) (lf 1140973575) (lf 1140973575)) (node (lf 12685107357) (lf 909808493555810324) (lf 12685107357) (lf 12685107357)) (lf 6778560549) (lf 3359023)) (node (node (lf 48932092846101) (lf 16107044948) (lf 48932092846101) (lf 48932092846101)) (node (lf 15906611397) (lf 9002983975657512042532) (lf 15906611397) (lf 15906611397)) (lf 16040714415) (lf 3514795)) (node (node (lf 10805813393) (lf 1062926485121916940) (lf 10805813393) (lf 10805813393)) (node (lf 64327672045589) (lf 108858631045176) (lf 64327672045589) (lf 64327672045589)) (lf 66528306077785) (lf 123158389325848))) (node (node (node (lf 13221666949) (lf 1135030262339436640) (lf 13221666949) (lf 13221666949)) (node (lf 12685041829) (lf 1062968266563772504) (lf 12685041829) (lf 12685041829)) (node (lf 778319) (lf 9003002018643323879512) (lf 778319) (lf 778319)) (lf 17248952545)) (node (node (lf 44533509398541) (lf 123155772080156) (lf 44533509398541) (lf 44533509398541)) (node (lf 680003) (lf 9002893894868871446548) (lf 680003) (lf 680003)) (lf 8121032807) (lf 3506491)) (node (node (lf 14698111115) (lf 138555109113976) (lf 14698111115) (lf 14698111115)) (node (lf 113813078204559) (lf 1098971775352045610) (lf 113813078204559) (lf 113813078204559)) (lf 17181843694) (lf 3506545)) (node (node (lf 1315106069458231330) (lf 945846088077295652) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 5973401685) (lf 909830484191166524) (lf 5973401685) (lf 5973401685)) (lf 8389615707) (lf 11678277678))) (node (node (node (lf 11275387012) (lf 138548129792016) (lf 11275387012) (lf 11275387012)) (node (lf 65424767508531) (lf 846753701128798220) (lf 65424767508531) (lf 65424767508531)) (lf 1153045214564909216) (lf 3440913)) (node (node (lf 14161207443) (lf 136350717116456) (lf 14161207443) (lf 14161207443)) (node (lf 1035941177349128326) (lf 9002956945263654748180) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846250187) (lf 3260747)) (node (node (lf 88521223348365) (lf 9298140911126400680014) (lf 88521223348365) (lf 88521223348365)) (node (lf 7583965201) (lf 972886377069330480) (lf 7583965201) (lf 7583965201)) (lf 68727597867123) (lf 3391869)) (node (node (lf 8486322021408760414342) (lf 882803389875388466) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 66526963769369) (lf 107759119499332) (lf 66526963769369) (lf 66526963769369)) (lf 68727329366077) (lf 16107724912)))) (node (node (node (node (lf 1138821) (lf 1008908582051905594) (lf 1138821) (lf 1138821)) (node (lf 1053944578863022218) (lf 1098986069003329604) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956382669815962) (lf 8117540278809540624454) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056863)) (node (node (lf 1206973497100812292) (lf 12214255640) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103916399583387) (lf 765693304271880212) (lf 103916399583387) (lf 103916399583387)) (lf 1597603) (lf 3195173)) (node (node (lf 1677910035) (lf 123157785346106) (lf 1677910035) (lf 1677910035)) (node (lf 99740291233317385788735498) (lf 882795693897973796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584211023) (lf 3490139)) (node (node (lf 1826977) (lf 9150593986731289870426) (lf 1826977) (lf 1826977)) (node (lf 51132995624981) (lf 9002956961756329164850) (lf 51132995624981) (lf 51132995624981)) (lf 7986896951) (lf 1135014318145765392))) (node (node (node (lf 4630618117) (lf 1008923977362178134) (lf 4630618117) (lf 4630618117)) (node (lf 11216124826914795094032) (lf 118753631862864) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709890977949) (lf 118754235842640) (lf 123709890977949) (lf 123709890977949)) (lf 8658067577)) (node (node (lf 5301985295) (lf 1008923970718318616) (lf 5301985295) (lf 5301985295)) (node (lf 16980091037) (lf 990873288056438804) (lf 16980091037) (lf 16980091037)) (lf 16443547845) (lf 3244337)) (node (node (lf 10330573028833030774804) (lf 123159664394326) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 129757137682628) (lf 91266444886054) (lf 129757137682628) (lf 129757137682628)) (lf 62129722695729) (lf 3309923)) (node (node (lf 15100813457) (lf 891794096455729172) (lf 15100813457) (lf 15100813457)) (node (lf 103367511432038939215151126) (lf 118753162035256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113643749955258445950943320) (lf 13087506460))) (node (node (node (lf 1237127) (lf 981863889643962384) (lf 1237127) (lf 1237127)) (node (lf 16443138213) (lf 1098999263142862940) (lf 16443138213) (lf 16443138213)) (lf 1827023) (lf 3187075)) (node (node (lf 9731956877) (lf 8043600157037493141532) (lf 9731956877) (lf 9731956877)) (node (lf 1728707) (lf 9002902902068126203924) (lf 1728707) (lf 1728707)) (lf 66528037642281) (lf 3547567)) (node (node (lf 15944730714125) (lf 8265069188806141919290) (lf 15944730714125) (lf 15944730714125)) (node (lf 999912930287337614) (lf 1062942977796407338) (lf 999912930287337614) (lf 999912930287337614)) (lf 7852679219) (lf 3228021)) (node (node (lf 15369314469) (lf 1062939679261450276) (lf 15369314469) (lf 15369314469)) (node (lf 53332287348761) (lf 9003002003250161090620) (lf 53332287348761) (lf 53332287348761)) (lf 16980599019) (lf 13087752250))) (node (node (node (lf 2885787659) (lf 8855364976076177129488) (lf 2885787659) (lf 2885787659)) (node (lf 135252212596886) (lf 945832893065330700) (lf 135252212596886) (lf 135252212596886)) (lf 942187) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 102266258800686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7047012421) (lf 9003001981259928535060) (lf 7047012421) (lf 7047012421)) (lf 68727060930667) (lf 3440975)) (node (node (lf 103914386137229) (lf 981902372551442516) (lf 103914386137229) (lf 103914386137229)) (node (lf 50033618231379) (lf 118753162035248) (lf 50033618231379) (lf 50033618231379)) (lf 13724936103172250681428) (lf 3359103)) (node (node (lf 57727112241189) (lf 107758515421240) (lf 57727112241189) (lf 57727112241189)) (node (lf 136354476007638) (lf 8117513256112264724548) (lf 136354476007638) (lf 136354476007638)) (lf 114852675792889672658288700) (lf 927848737299611694)))) (node (node (node (node (lf 1138823) (lf 113262784577614) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122137102) (lf 108858631249990) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555816989) (lf 1098987168515031110) (lf 53332555816989) (lf 53332555816989)) (lf 909375)) (node (node (lf 86321394720907) (lf 14362001432) (lf 86321394720907) (lf 86321394720907)) (node (lf 1126003273486385306) (lf 81369229557780) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 7852597349) (lf 3326245)) (node (node (lf 5838921751) (lf 117661569302606) (lf 5838921751) (lf 5838921751)) (node (lf 15772377291) (lf 945846087204864036) (lf 15772377291) (lf 15772377291)) (lf 16175194347) (lf 3293533)) (node (node (lf 999887088542466190) (lf 882782499154460684) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51133264076869) (lf 891820483057057848) (lf 51133264076869) (lf 51133264076869)) (lf 16712130791) (lf 548888))) (node (node (node (lf 1155205) (lf 1008926174237950042) (lf 1155205) (lf 1155205)) (node (lf 11289920815357025861650) (lf 134148203995216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101304989) (lf 1062970465587003472) (lf 15101304989) (lf 15101304989)) (lf 8658034785)) (node (node (lf 13892722831) (lf 92369446043676) (lf 13892722831) (lf 13892722831)) (node (lf 516143) (lf 7969840197942238478356) (lf 516143) (lf 516143)) (lf 7047274567) (lf 3309875)) (node (node (lf 6107389979) (lf 131956025983066) (lf 6107389979) (lf 6107389979)) (node (lf 129757137633420) (lf 972868785957175334) (lf 129757137633420) (lf 129757137633420)) (lf 111225898279995991999184976) (lf 3309929)) (node (node (lf 352291) (lf 972858889748545556) (lf 352291) (lf 352291)) (node (lf 135804250415303) (lf 972892974139195448) (lf 135804250415303) (lf 135804250415303)) (lf 141303956283609) (lf 107212853379100))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (node (lf 16443220117) (lf 1099008059235991647) (lf 16443220117) (lf 16443220117)) (lf 106390194929471084095537184) (lf 3285391)) (node (node (lf 3422724115) (lf 8855419025868775440412) (lf 3422724115) (lf 3422724115)) (node (lf 125357547602052) (lf 945837291111841812) (lf 125357547602052) (lf 125357547602052)) (lf 7315742795) (lf 3293509)) (node (node (lf 51131384569869) (lf 981897974504915022) (lf 51131384569869) (lf 51131384569869)) (node (lf 6510223439) (lf 103359462211632) (lf 6510223439) (lf 6510223439)) (lf 16846332147) (lf 3252619)) (node (node (lf 88859811084653856798556166) (lf 882798991828877354) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510288981) (lf 8117459212916736180292) (lf 6510288981) (lf 6510288981)) (lf 16846315707) (lf 688195))) (node (node (node (lf 9597722763) (lf 1080943082922999824) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136297) (lf 1062926485121794060) (lf 66524279136297) (lf 66524279136297)) (lf 1990885) (lf 3408153)) (node (node (lf 15944596496389) (lf 136351119769646) (lf 15944596496389) (lf 15944596496389)) (node (lf 5973352517) (lf 747687701855387684) (lf 5973352517) (lf 5973352517)) (lf 1639371844329750628) (lf 3293521)) (node (node (lf 8117414157133615939724) (lf 1008926169741606996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102158438020455122562727954) (lf 134148203872304) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 139104933028083) (lf 9663963152)) (node (node (lf 57727649128485) (lf 6980100152) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794139) (lf 9002983993249698086980) (lf 1794139) (lf 1794139)) (lf 139105067180253) (lf 1080959575597105187)))) (node (node (node (node (lf 1204363) (lf 1080977173353726030) (lf 1204363) (lf 1204363)) (node (lf 130853629149350) (lf 111057050402890) (lf 130853629149350) (lf 130853629149350)) (node (lf 68725987057749) (lf 8117513259410799607882) (lf 68725987057749) (lf 68725987057749)) (lf 2105583)) (node (node (lf 9731940485) (lf 16643981336) (lf 9731940485) (lf 9731940485)) (node (lf 1423205656064114716) (lf 7748434233061047418900) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 7315693637) (lf 3195179)) (node (node (lf 14429642887) (lf 136353267253326) (lf 14429642887) (lf 14429642887)) (node (lf 13624713357) (lf 1062939679261327396) (lf 13624713357) (lf 13624713357)) (lf 16040943823) (lf 3408225)) (node (node (lf 6509830173) (lf 945832893937762316) (lf 6509830173) (lf 6509830173)) (node (lf 48933972254741) (lf 107759119401016) (lf 48933972254741) (lf 48933972254741)) (lf 16577781975) (lf 13086916632))) (node (node (node (lf 10000375941) (lf 1080983770423492698) (lf 10000375941) (lf 10000375941)) (node (lf 12550824083) (lf 1062964968028889170) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 1099008059235991632) (lf 1826911) (lf 1826911)) (lf 2105597)) (node (node (lf 13892706439) (lf 113260167282716) (lf 13892706439) (lf 13892706439)) (node (lf 2097312) (lf 7748515297854340235284) (lf 2097312) (lf 2097312)) (lf 16040911015) (lf 3506487)) (node (node (lf 14698127515) (lf 136354475212896) (lf 14698127515) (lf 14698127515)) (node (lf 61028197556295) (lf 882798990822244394) (lf 61028197556295) (lf 61028197556295)) (lf 140753663541484) (lf 3342701)) (node (node (lf 1400995) (lf 882795693293994020) (lf 1400995) (lf 1400995)) (node (lf 9076798002144061571222) (lf 1062968266563715128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140754200477912) (lf 1135014318951071772))) (node (node (node (lf 11342585989) (lf 117657408552976) (lf 11342585989) (lf 11342585989)) (node (lf 134152365310100) (lf 738667310071709708) (lf 134152365310100) (lf 134152365310100)) (lf 123709890961569) (lf 3244301)) (node (node (lf 10403094675) (lf 113260972589096) (lf 10403094675) (lf 10403094675)) (node (lf 127008023109831) (lf 1062930883168305172) (lf 127008023109831) (lf 127008023109831)) (lf 16846266603) (lf 3457353)) (node (node (lf 103914386186389) (lf 8265105228598277226574) (lf 103914386186389) (lf 103914386186389)) (node (lf 53331750412305) (lf 972885277557686320) (lf 53331750412305) (lf 53331750412305)) (lf 16846315731) (lf 3506553)) (node (node (lf 100616656707719) (lf 107758515421232) (lf 100616656707719) (lf 100616656707719)) (node (lf 5973385241) (lf 7748542345840383574084) (lf 5973385241) (lf 5973385241)) (lf 2072701) (lf 15033983072))) (node (node (node (lf 11476787339) (lf 9298140877041540218896) (lf 11476787339) (lf 11476787339)) (node (lf 1405189058262794264) (lf 738671706507608084) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1990887) (lf 3391773)) (node (node (lf 10182981046451145187346) (lf 117659958689846) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1477229061658427460) (lf 90165322580004) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 16175177963) (lf 3277139)) (node (node (lf 221199) (lf 1080987063388209236) (lf 221199) (lf 221199)) (node (lf 1089990970954113218) (lf 1098997064119550000) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16712114405) (lf 878297594512916496)) (node (node (lf 11342758052) (lf 891820484734795844) (lf 11342758052) (lf 11342758052)) (node (lf 104576584825608357357961242) (lf 7748542346939895201862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224653533) (lf 927848737836482614))))))
set_option maxRecDepth 524288 in
private def p19425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb14184430d858a0c32183c2c5060d0dde163837688af110422b44538882114a22ac44108a90b5e16482d680c307f40304c9f8362327a261c1bd09851cc60df873099830b3c6604bb7834a2eda5dec1ad177932161608c84995f12846474355889e0d52106c1bf0419082e0df820a880f112c2034319859a0c621a7c44f069d0d36227834c86a7113c1a9437f859e0dfa0f4c1bd03d1083e0df820e870f0b3c1c34381859e0e02174c2cb05d10f0e22683c2878311341e043bf889a0efa122c1c1048908460df821085cf0b2c17342e385960b8a172c2cb05c90e161678384877711341dd43bd889a0ef2207c44b081d102e225840a8813112c204440d88961032231c44908c51186224846088cb11242324b55895a2d52247c1bf195d079e24781e6855f06a41574c7f889a31fa66fc12b19bb1c8433cc75d0cf11af63ae86bc99b71b5c3a94cd983520af25f6c6730ea52b8e05e80b9004d2b06560838907420e7455f4ac195c60e541c88ac095c72b8c1d48bec87070b3c1c14cd78266056266ac39517dd33360a380b1032d05e631b8445199a0dbc385870d0ee21da438e870718e205e41d74cd38c6e0f642108cc519a3067c667c72902b21a0e3678682999b04dc2e5836f07fd332e2e9829288b7110422d42d7807a0b5a664c5190a2e1242663c7210eb71d743ad4cc58882067c2108456991712cc6454cc395de2fe41c98c44870715841c14b7996c62a741c98b78870703b41c14731859a13ac24841e7890200740f340618076014403046a589b201bc23882050e621b343524cc181c60e1265fc015003a018265ec0390216006403044c380a2079a25fc4c3097e18aa11ac1b9046932ee16780e3070532e62e98294996f0b3c1c14cb58072019a659cbdb17c60cec5f542178152085a658c13d02ed32be2758087041d32b60d482b89957087c652c5250a42124264fc64b057d3266311861b0b7d318e16284db18c6326264ec02f192132660db8075040d324624f82d28daf1c6c36b46738e3619ca646c27b0ae119d63668674991701240e84b2d898a2cb2638c3d908ad0d4622480b706a1314e325846497830da40d280a90cd31c8c3a2866901952efe32581b105792ef605a80d2855f0abc5ddc63f05792ede220863906d211625d5c1ad05792e9625084d9036e01bc647820518ca1a325cac54f0742035c08082350d6619ba31dc5cd0c7618aa233c64b08cd2e0603a82048d671d843594467889206c42334269856a09a25aac04103a12cee226811f004e04e40cb46a78ee21a9a33fc71f0b9f1da433f45cd8b9e173424841d1837607420f2c1bd03c92cb60de8c529607191415f4a65889e030463847258e4e1c9239dc44b0bb618aa32dc1b1057d193e1d480d70205072e24d81ca8b83193c5de45bd8b8218742de465799461a42327c64f177e12ac64c464f8c9e2c0c2598c988c9f13b43278c9f038612d432b84d71919195e3278bab00fa29940438b3b09b213b464f81c3096a06cc2498c9119161a42329c52f09ed193e64f8bc1174a11ec23c8c9d1606196c5ce803d004e194c5aa864e8ca715342a78bb701da2e02327cc9d1606193c5568031193e2f040d9849303961a4c32b87510d22194c39d865b173a12ac5df8bbb13e717941d385728d3b030c031464f993a2c0c64f8bc1174a196c5ce84ab177e11ec23c803d004e03845c080d50366153c2498cab038e1a3432786b3046e0a0411a82630e561a740718bb7058e11d423989f3041e2cec26c828308e22e5425c8ca5165a29940f4806f042608120e3c1b3038d32ae64e8b551605323e0d98c8e97772eec18d8baf175632a62968c9b89ae13da32dcc9d160600d416081b3193e2f042498c9b00722ab432d8c8499373274581803503662e9464f8bc1092611ec23c80271952196e36b865b0d2a326a654c2c1190a0b4c556839101c62eda653c4d909ed32762598c9c994b05b40b78c75019e028a651c7570e7505b60b680d101452e960298ba505e62eba650c14d0215327e2578c9d973a0be45d74c9b96aa072a64ccc9517392d560fb8b54992f1684090826e839b06cc0e64c95975e324e17c8bbc8dc31b843b086d09917194c39d8c8a992312cc5818c8f805a0732646c4ab177e2ef4249847300da0b145d7852d191a13dc62f830a991b008400b833906760b9c5d24c8b89ee14bc5aa4c89802e003c0314c878dc21d843464c85894600cc1d482d299070e5406c8102990312940e64c7f8b4204841df467182061a4c3a0867098fb1b843b0865c98f704b42d985498cf61c9c3af45458a36151227ec18d0316088c313827080d70ad4089858d04d616cc35d87710eb101a6035800d00d113e6224846688d313f423484f88a87150c30f854898f3135c27d4c7784aa091c5504c7581be03740cb4c738d661d843a54c718a4e0d42637c44f0a4e0d52636c44f06a131ae3b086e08db7193c36d4c6986562c7a632c7610d391cd626c8c648dff195c37f46518ca21cd235ac6570d69319e37287570df9319639c84fa98c70c2c37486a298c313ec62fc6e10ec21ce262ec4b3095a2fea374c65b0dd11a6e34d87630d3d1a663b0869898b70b2416b46a18eae1a8262cc72318af1d14334411f8236047c0134c55823a04640134c5380b6079a628c44b06220d42627c05d00be009a0e4c1b30391) (ReplayFast.packedGroup 6 0xa523b1c28b177a01ec05a82a319fa083c23e84c285172ef403d81ad05720a8c1078487016a0afc30f822303b6074c155829b0c921914310861b0c5a327c3638201037e022c6ae8037189e35ac6be828b1b0224fa145c28b07c61d8c44388bb11920d8c6b6476392aa36143b18d6d12010a2e48988cb051624e24aac19f1b0a361c21184570e3a1b14688836312a9361e1b189929b0b067c09a841719c7338c22b428b833e0a2a6b6c2791ad936066c18d808ec7224444388a10266067c68b85c90ec5075e13c81130b1a075a6c1c93f07d2226a6c0c89b127a240c266806a9aff35fc49d8417119935fe20a8423118935f624781bf081e020c0a1820f090e009a6bac3e51ae935ee09083c29a03068c6804d798b8e33d26bbc1a3025935d61f183cb116135ce2c585b09ae30b6c6084d6f8226045447f4d6d8226358a6b5c0eb01ce065a6b4c4d10601359e01c810a9acb003c00b80669ac718dc0d183e71a0135860d68d5f8c920afa6aec2ad1775356e1108d598c3e0afa4b6c2ad0575221609e819690e321c41ad836712d921c6442835910e1355e09f83170819355629380c106a535466a889429a83045c6a04d5380f61a026a8c93f06d22192340c4e304190a2e09985cb082e0a2c340815a83c702f40f18222824b069422080cb0cca315c32c8723024a116a6a7c0370145350e2938d428d7f04b433d86be9a9b00e403146f18e92018a1a0c3410de21c8a6a4c41f034635226a5c22b11cd35261ed8b9588ae2e542f74cf58c6633d26a3cae30445351616782cd0811350e06082229a83164c1344d3f94ca123c63b4d3b862234ea682cd050ddd34f60a181969a77186c30f840d1a63064c63646c7857e187430f8d308d031a0436346858cf21a1269cc6830bdd34de01f80a29a6b0acc362865905120434118826e9a67064c2064d3183b2088c0ca82709a5f131402d82e898ef030463b4d2d811e1a8e33186d88017002c3514cf180721d240134bab972a115a59dc5d119e11c16386871e87fb0dbc1fe44398c7a10e235ac7050e3a116a32ac6491755044609c813b189d027604e8b3a821f044408782350d6a1952694c1331a5134ae09c813b004d34a614e8d0e9a4f044c0964bbb835a2eea638c4d118e104be22d8cdd025d34962ce862a9a4706a4690c649057932c60d48cb09a3f1ba43444d1d80a6018a68dc6dd0601346614e85129a2f108c68ac63304d5344e3918c5704561dd25e0c229178134460998d0f8b920a2a686c4e30415342e2578c5a9a13191c5c04d078c92151a36fc6df0e45341638483b09a0706941f28d0188b633740964c538c72314c5db4cff8c7a10d46664cfd843a088c290820e819b0f940668c5998b2116a67dc0af068533e62ed840e99ef0f2c16d8593022e0ec2289c5c902660acc2118633033e110438e871f0d8a173c3a0828b051205640ad85f10bde1d8403784d90a9e035c27b873918ca1acc3458205046a1644289872a85331acc34582350b22143439542438bae050412182988edb0c6419946838d061db267acc5304d510e60d5843908c92e060d58b80992332440944cf38b8e1002678c311081933be2508caf19db195c27d4ce5833e3392675c31114c933a605080d28c1b05242ed840c8a7b03e40ac45398a7a183429c4ce7816e034a672cbb719c719fc0ad4ce18a0a1512666c1af08c932462e7867699031c943a3466d8cda032a63bc527044131c6065866d0a75318e37f86d487ff171c1ff4c538be22e563a0871e8cd319a45db4b81886e11924f9c72b0e391dd605480ca8ee706a415f4749809a013c0cb466d8cda1d223b8c0ab01951dbe31987698846115a3b3c39115291d8e14586c98d921ca23b0c5ef093a17c2352c1b70d4905e62c581788ebb06e45ca47578c6e31c2035c27900d51d4624e89f28e8b112c666472780ea318a10bc2b7042d11262248c528e370b04648470f89b62e0232dc6470cb51b3e0188c808c9f12940e641cb8366072a0b6c03702d91166019864e86eb094c63b41c583660712103c1b7040d08160db8204861f0b14187426b888211620ebc2b504d506d60da81d686170b14185428785660a1a11bc1b9046d0b4e16082d285bb0b1c1ba42c385860b721b8c2c706e10de6163837886e70b1c1b94401888610021a0c44706810ff622183fc8d0f1b3c34346c98d9e1b22336c6cf0cd9061e39381868d031c9c34046cd8e4e1c3a335c7270cd519ee393867a8d2f1b3434b46638d9a198a35cc6cd0d71002e38d800a8e2f1c6c38b46f78e361bda330c71b0cc11c0638d87008e871d143a146f18e8a1bc236fc7450dbd1c263ae87088dbb1d7436e47418ed21d9a386c7690e191cae3b8872a8cb31dc432c470b8ee21c2a382c7710e091bb63b886ec8d8b1dc436246bb8ee21aea397c7410ea11c563a087148d971d0436546c38e821b0a389c7570e251b963ab86e48d5f1d5c357465f8eae197a379c7630de51b063b186c08d5b1d8c356468b8ec21a2a326c7610c991be63b086f88c331dd430c472d8ee61862395c76f0c3111c639684708d171cac23846898e5e11c20c3c689030d1a1e34581868d0b1a1c0c346598d0a061a005c6590015195632a800a8c9b1934005428985660a22145c2b305150ffe22183fe875f11141d743ad888a0eb21d8c44507610d0e22383428613)) (q (ReplayFast.packedGroup 6 0x2f145cf8ab10752249a036c2850cfa393430f82bf031606642f08c9f0962189c2dc84b30536073c129824705460ab45e1826f020201b44fa884d0456222a036c4ef08ea124c2858bc5173e2ac45c180c50ace0b040198c850372035c720820f0da22cbc03686b30d1619340ea823493eb09e413d88da818b27d45e289f7173e2ac45c180c51679317603d821c989b337c22d4bc39a96219233ece4d050a19f25c9c27b113919f625886270c3e16e46268c5d0926073c30f8627057e062c5e18253048e2bc45c9826f00660ea413a88db11ce09e44454285850a073c30f84b10c4e16e44a184d311c919d605b8528850b187c14285e1835a0afa142c4b1039e189c30f85b9050914c64328459845223da14cc8f90452219a142ce470456133c432423782420764138409584562142048c58d0b65000604a8001012106de1af891c830f04f414a410191d208ac43340c581ae153c26c81b70a6214cc1d48033058217942f08c850da21b6435982990d1619d435a82370e3a19f42c8845902020a1413586190226056c0c380c510c12ca62588b289c9f02d410e45378e461d0c29b4e4d8c3e0aea725c535163d392602982e69c8f133447341038206001c0494e4581ae1ad2721c7590b61390610c820a9b9f214442c829d10cd04be0d1812e819b06840664dcd892e373a654c4a1195136ce0198dcc998f18bc6634d9b892a36ca6bcc1f71b35352620a8d7886830d7c1a0428b833e0a2a693c6331a91340e0d08d26879b0d946814179879a05e20f3c3cd03cd38fe01681c89c7b00c40e44e3b805e0b4a3abc49519511676220875683bf04740ef437d8b3a0df24aac29d12a9355e2198d569a2f067c68b4b3b88622cea64ec2c1193911260d684488e1f06dc38746cf83661b3a71cc1890326034a585c2f305f22c2a3e0c2250f8138de03784d90409385624c80351c2938d62118c52998f0f6466342698b1a09a2719c07b00ee0882440c1ab08c521be01e80628817175409f837b0866102a436c86f10da0d6c1b3896890db21bc4368359110121be1b2836306ae21ba718c4bd05cd38be02b819683bf077c1384b1185de0be45884c17982e0bbc1758c3c982f305c17c8c08836b12e40da444f889e02dc0cb47a3837a0b2c26285cc8f431e843d184909c5b1c4c37e48838342068c4414e2b8a3e1242714c42d062234ec2328189031a10343128c6c9c4f02ac1b0850f068534f603d820e8897112c69e4e25835e034a711c9250ad624fa710c19f02b11ad62a7823483cf18dc0d186b503cd387e02880629b0b08ac0654671806219c40e4495b8c6e361243bc95b12fe0d7c43b4e1d89a615c270dc05103fa00ec0334e19872a15c270bcd95039138560fc81c89c2701ec1064e118a9a15c2707c02d093607dc0e446a38d46024a706cc6b0615382e0a685df08793826271820e8d0b1a140944c5986be02ac0d28c59019532d60298cb49c0f011c702c4ab18b5380e27185088e5b126c64745af8b5e1d6c3964e01810e13ac18c4de5806637946424dff889a113c17241e183c212426fec2b10c1537966f286d89903320429d48af87a20f8c1f488ae9bf7014403342e580a60b926fcc50909c20cc214bc5db02920a5a2a8c5510b9208da6fbc1bd037607fa663c441083e15ac3ab8cc70b6137d61548cb89be719042df4df18c8633326f7c04b036919be37c866e9bdb179439fc4690e7e366634b8cae89eb366427a4deb80e2023a6f4c13f081d379e1fa859907d90c2e03884d70615379633a81009bc7153406c81b30d9e1a3434986f90e5e0b742b883ab0b460fc26bdc5a11af5318603884d718c20c2a6f0c035094e0b4a676cced0391073625380350399377e00382369bbb00fc6edc0e30215376624285829baf136427d4dd58daa32126d4c0351b51374e008801900c536a66d481c89ba30e442b84dcf8b5215c26e6c39305a536a66d4869489ef195c27b4dcb8ab232da6e4c1730215371e32884d49b8b15240954dc38952180c2c14dc18e5e15c26dfc40306fd36f6037808e9b7736543a84db98e021a526dbc4c500b607a26dac035094e0b4c36c8697039936ce29684f69b630ecc6d7c05305d136b603a84db061936ae03880929b531b5c1694da78d2a1984049456d8d261cbc2b64da58ab2160a6d1c0ed0ac209126d0cca309e932360e286b79b3e023a024c04904ef12cc62d42758a9e035c13a82350d6e1acc339874b191a040213ac27504ee04045f685708ca712543294d9f8cbe1a426cec0471a15366e34786510d22328c24d852f09ee366623684d49b2f0ecc65d4d958e5e1a4a6c9c04718b5364625782d69b1f153c2b84d8d8ab233020f3c3d503cd362e15985c90e5536260df81bd043d0df61be83c29b0f17242f84d818c8e33326bec18d18d9356e0c8840e86830694055834108b5344605081a702ed33f60a485db08152e563198b94816702c4059802692ab04cc480c5c905111d8e0d88448829f067438e87230cb2315c0a780c8898706b458141e3835a02d40f18d5a8517108c0ad41e7822a162c1d741e3835a02d45de807b051608640df81e703c60afc15c861d0546083c243809f04773154013823b04dd0a2e111861f057a08fe1518cfc83cf0a2c5de807b037e02d40d68763057a186c30f822303ce00dc02884c3004e11f41078141047e) (q (ReplayFast.packedGroup 6 0x8fc1fa83c08d8f164c6c544fd8d8e076427e423f85ce005c0ed823e9cab39045a788948f2b1e543cc84908fbf1f743ef84908fab1f543ec84909ca708f41374e51885a1192727c03700cd0db630f86270af216e208bc593022e189431387090d7a0db2457c3db034603e466f8cc483cf0f6c08a81e71ae60e5462643cf915e0f3a726c1e300d1392e25081c89c8f0f7c6a0c3e512492cde0df81bd1c9d27de4fb81f7166d0db61d78d4106da08c42b14e4187c20f6444d4b3783da2cda71ac77d0ef2124270fc2a30575334666888e28dbf1b7c45b4def86ae216a470c85d044a23826a5c3c11a960eea6dec07f041934066178be505de300a62ec40f03220f0a60bc5cf1c4102be0578343822e0d0a341c5ef0d0605625d5cbab1b0d0d0e16d859306852ff63198d0097472ecc62e8ba297b7305c5fe82f317b501ae6de806a9b8b37142d84dbd8a06150a667c929122610840998ccf08a936d611c8c969a470aac6914cd190c208944794bc3909a089444646df90a2089445c406d987a07dc590406b80da01ac44e406d80d601b4276861f0bc20aec64f829b05460ab415586de961f241433a8d6d1285265649f8279120521c6668826a8ceb06dc431406b993e01aa294c2a3048a097a035c06d00d623742548da1132a187c313893d10c6250c0d183650c6e35b422d890505760afc38e818b03521b1413788c904620ab44a2895505462442035c52900d601a2294c06d00d606b423a847303c614a405b8675006e0c940338053069d01ae03684ad095223740358b0f1b42327c298852710e214c4293861f057e06a4441c88310ca24fc4838bc3123e232c220863908b60ad408980ab0e42053c6d9c67902512c3e30f862703fe16e40ec853080d7237403684ad09da327c035453785d62c3a035c5370a1601ac0e981fe8a6f187c28581ff057e07640cc8d0506c614da682c861045223ca035c06b10ae240c1b381a10a6d33a60d38ce8868734141a14da18c4e187c2dc499587ca0fa44ca4d9f96222c726a7c2f317a9352e08d83849a9338941968ccc9a3707640ff4ce586b2246a643cc1717d52c465888b0c98f7044c6804c5d85de2e625d2c3e9022a2e925e2c11304d12e9616d83b18b160ec25c1c63908b514de266853680d713341f4806a8a6f0f8c29b45b38b1a09e42d945378c7214dc22d4b4f87b60f9c4944b4381d2065a57cc0b715f12cf61ac836312352cce2c6811318f501b630f85e100d92be603c807d089e134c1a7469b87ea17022a4c21517061a6c38744bb89760b0a0efc14902820e12080c12d0a9216c2036c06d02022be40ef4afb9ada241257cc5270c3e070c239862703fe0aec15f805103162be40f44a7b993e0fd2378c12104e11abe1f585be83bf01b408086f103be218c48e835b08e6392423a8529042607ac2498a7b1c7e1a44357822c94f7187c3138a6b14ea298c1778a69095e16e453c85a9128523fe1b1886083bf07ac24981df11fe00b471f868d0d2a319434c86610a5e14cc644847514f6149c1068b4300de38dc114808e94f711d423985291c92084c6028e37168608645c18b3291ff14bc2998a7483bf32240f584750926077c53d802d03921a543308c3b167a031c2938dbd041a2d3a0efc1c315f6383c34a86d7178a14d42498473174a23fc17d805305d230c403183b3007230a46d981de98a7018c02881fe80d718d40354bc583fe00f470f48ff974a30ec1778c068de3187c3788c8919b2353a47dc8fb11fe0b6c7134bc387ca360a5d2cbe90a6a2fea5c9cda10d212e0e25d8dee967b0d9c1ac885a8ad315a43454b29805a2c946de4001805a0004592cd9f0391237630f85e08203187c2f08100844f321c186410180da040411385270366187c431891d0576327c15f893d03520d7c464829b0fca0a8c1568911128a214e2898d168203214c11385270426187c115885b11ba025415d8c9f057e21840cc835d05360a8c1568859020204cc2e484231a2e33d438e871f0d8a173c6948ba505152bee29a8a7691bb187c3b94853844e149c30f82bb193e0afc0d4829b044e084c15182ad11ca02544298afb11c6237408084231a2e04cc2e4871d19ca314c3628ba51a512bee429836111bd23d61d48db4812b025445b4227844e2394431822511e902f617380bd0439229e0a08c4e851b0a3412f41f183f607c457d43d187a20f74453467588ea11cc5de867501a5058e03c81628de3322401b8163191218a401b816d0de12bc60d18d4895bf016c0f240b981723172269c05907720ba2142c52f17d1077e14281de858330bc2978c30850b14d42998af083bf2b7c2978adc80db3934036828509a6187c3138c9f057e178449e818b10c622741b282c1128635b448281df15f309bc031803d049612d2269c8e50582250c5c9894311ca134c58249f7964a07cc57c49338c6e068c1f3845a879f227c49f83cf1265058e0b180a2844f27dc113822b10a927de429822911b10a16036861f0bc20a1403449f5909a08a4446464d91da08a442b428583fe0144142864c8dbf213444888a1110e1b7c44d464d80c600f432684b48dbf172471a467d9a361bba326ce4b16510b06313861f0afe16e2147c6df08b50a16299852f163907560d784f8818b0a3c107406d80da0a1472684b10966187c31381cf04a623942dc89431726) (ReplayFast.packedGroup 6 0xe406f810a8d572ecc2d38bb48d0b2ebc289cc330b5230ba25dc513004d03b60768384847b08e411e82948097012c25d4683806e018a33ac6250c4e3172314c4231755144e31480e5168505160a288a687c306bc673428f851e0c021e8c1c101d2313a1a1c0b7069d0b0616085350a66312217fc2ff07a60fa41ef897485ff0f4445683c711610a6631286290c3e0a6203bc07900ee065a02bc05705cd0b8e272820c853312fc0f4423d832209ba112c1e903fd079600f810a833309e406441878316144a08ec2cf19fa2102064c62f03360f8407c856b068502561538241030d024604a88c880e70d6c0d082fe80d701ac0cc809100e6146428b861f05760a6c6fb8b030352217c261836d0faa1f7c3ca8e35092219343d7407391ba01cc0648c9f19a103260398299023a0b8c03982250226068c048851b0c3e0f6c30480c90ee61b7a08ec0730122079428c8627047a0472048c8dd01210bfe16d811507be33ec37786790dba1c2409482ff07260eb2048c091124e22740cc861f10c62c0c42f81a9127a0aec464829b0c9b108407c83db03420d9422a80c90e3e05f460b460986ca37ba2a8cbdb190d089647688db044a215a1e4c32b0a8508de312861f082208da0f2c06b0a2e146471a8073079207921a1c1130b1a37120f2c5190a2e01cc0358e35068633220cccc9f03310476137826d023a0792298c1450419066630f85e10331144e0ca80d28a0b062415e43c98f9608943e143438f821f1a11bc5050c11066630f87730682024430f82bf0576066414d82371286219444f8929127e232c28d80f9123e0d7c1518cce846f187c15d829b057e066411b889b124a231c07c82a3055a243c4a081330b9218bc71184250d0508de30f82bb05360d040488637046e1e4c3cb8895110e331415182ad1122144c45042378c3e0aec14d834311820ab415188cd117a15ac11b43438c6e187c15d829b057e0664048834301f23314669872102fa36ca1a1c29b124e21743e987d70a360a8c1568915121a24ac1af885286830d0444f8b4f127d0d067208e5512490b8e47088f085332f0c44542738346331a134c4dd0a1108de2e48d26829f06f40e0826c8123237404841178a4638aa07dc22911dd0246039861f13ea024407d8b0310be06640d482bb1a0a0a6c31c83db022e108407c8cc50e421c7c33c85cf1c4205f40944117917208a442840fb993e01cc30f89f51a0a068c048853101f60fbc08b80730122187c4fa853107c2189c15f82bb031606a414d826f055a0a8c1258249053215ac6938aed0b9203e445e40fb80e614c4048861f1a0a068c07d81178c9a09e42c68cc712da0a6207dc0730a62024430f8627024209bc15d829b055a08e414c856b1a4e172447780f584522162048c8f104522172039c073098614740488e4d03d6084c03980c3045e1aac359806b029e227428e8943124e24c430f80f5127a06bc1f884f881eb04541e485270a3a247422387e30fce3294312861f0a16068c31b80fb120a09e407a8117115e251439088c90af6115c15884110c15053e28e8091113a14740488e4d00d6148429285270c4e053c116cc9f127903d61f081130b1a0ad40f3875f0eb219ec35d872b025609a407a8550829f250c48e814f06ae2bea039cc9f00e5079e317856b0b6103ee28e87e30fce1a1465240738a3a024444e80fb01221474293893d0cea249c48e852507b601cc49882db05c6300a039c0910a3a24f449383db00d639340f388630a4e19d403940fb8122147444e83ed078a01ac726809103ce1474431893d0a4e19d449380738c4e08dc48280910a3a069408980c9119201ac3f187e7194a149c48e8e4d03d6084c312861f0a1601cc4a28577087637f2064c42101f2115466e812880e7044c15a81a50156111c319834108b61c8438e8723045a19e432c8c570d6204a403980c90cc203e407d809283cf147449e89270fc61f9c65283f5113a149c28e867510c6250c1ec81a50c6e116c390875b0c4e09cc49881e704f20d0c482427384e62c3a47dc895078e225a441c62918ea042a42fc1b11605216e42d889f07be24a242dc3e907ba2252048cc9f0121045e3ad81170aca35ca139c1d9024231fc2b082728d8f03c412e46858c4e0d0a0a7c1d902423924139814f1af50d0e0ec8342879700fc0854343847a09b211fc2cf05960eea0a7c1c1059e158424840919c9a1484292852700d6187c285862709fa053c44d891b12061f7c2238359056a044c04884c3160621840cc818b031a06a415d80ab047e231c1e5892f07a60d0a1e5c3c307820dec1e28925126a03e409a86848123226c4818d83127e2654266863501221d7c33d8d0303c621820a7ce4d09fa187c29085250a4e01ac28583631106130c581818b031a0aec11f814f1126223c3ca884d01561b1c44b83cb06851b1e30f8627078615642dc414f8c3e0aec58181a90332130c31c83630882142c1f2845b0e421c7433c87090dda35c46b7885b11f604a415682a3029e245c49086c71215053e15a87210e12110467b80ab029e230a42dc85b10ae33dc42f4d719606062c31383c3059e36846fb85790921220e30f8e4d0a4a149c72b82e31aea0fcc4418893113e225c2668d7091070fcc6ba836309fa178415f81a9185e13344414e578a4a393430f85270c4e0aec15f818b031a)))) (q (q (ReplayFast.packedGroup 6 0x1cfc3a8854d05aa29240048a251386284451180530652266c0168a9900ca26c437f8cb506f207ac03180d50186042c0a68000801315341638443088a135c18384f30dd61b9c37485e70d2e1bfc1b88379072a002400180d50d12132472589cb137a37244d54751896611cc3a88757133e0c1c63587391951267e5118db1142113ce26b830718be13ca3abca21060e31ac39c875693330c1c4f2866e8e7f0bf4179831f134611cc259875108ee124c16a831b0e7d1d464e089c91b62271a39fc52d1332392418887510a9e36bc51d873f147203b44f54999933237b450a47518a5a014c6d78a3b0e7e268451c802d198201944db872f0ea11cfe2f2852d07661cfc4cf4a3b94760ecc52149a3863e14b417984b308f611e42498473088611142a682d514920c6c4d189cb142a00b40298e4900ca0c5437f8b9b004d2cbe0188b2e973703541bc4a0f8032042a4e8ce0f13bd258e1918a00805300a437a46fb888e110c4b146b584ca1ad2337c4430882283a1b8c443088a15341b8402988f611e42498473088610fc222866f05f20bdc1758a45142e392426980531b5e0ecc51e83910a9a0dc437f86d50df602dc1698c85005200bc4dc89a500ee274237dc06300520b4a337c4730886111450582f305fa27fc50380531b5e0ecc502854d0cde01a403181eb005200e401d89ad137e0e541b88db9039519be50582f313fe0bf450384731b5e0ecc502854d1c92014c26984470882030c05b866f13be14d45cd86fb0de60daa5cdc443088a0de406a80d91ace26b2597ce1d039519be2a6847b08f2110c21f8445029a069c0cb8d2b005200e44d6839506e219bc6414a5781a2113a52ac0c713bd292622184450a9a0e345248e2d06e1293e0f581c69493110c22085e5071a109a520c0390a9a110c222802d195e1a3434a86f90cc20de400380d51942024a03bc07701a21a0a50ec47708e62872515c1af00c528761d982e9003232da4ddc443088a0e442a689bb0e35283e2f2842693a3009c0688c749377318c1b84307888e110c26b8306935307e471e496380e20c2237ac6f51736283a37ac963137600f47028a570dea26a45978a4918b611cc24984b314aa2744179852d006228740298daf0766290451586ff00c928ae1b9838f0652293a37ac963137600f47028a57088e110c222802b18b609dc52a84730926274417982fd0a5a287452480531b5e0ecc52080d900ca1bfc1b98379071e11bc5278d9b06361ce47068a2a80cb111c22086930dea07241b581eb018601925d1c15308510dce221844501b20dca4f2cc6b0e21258e52a89631736364c507496392c628ac5cd8a0f088e110c2558a5709ae0c1c63587390ca627924b1cb9b141e0c6c4b1496981c6009a4b1cba312c60c443b1896914922cbe17e8a5492d3111c2208a5714aa14b44b483f50c820bcc29f89171439258e5d58b9b141e0c7c5d18a57008e111c2218a550a5a2e9c4b18d0903ca2cba5d3cba314ae2e6c5078a550a5a2eac18f8443088a2ebc5d38984975f2e6c5078a55008e2ebc17083e100c52ebe1798a1c97572e8c52b844308822954296854313192e9e323854497472e6c18e8a0e9743154c1bc4b9b85f2295211ac55304692e5e31f82ba96ff166c31545b387d216ca2aec05b098a0b9a2abc55f0aba18aa2aac5570aaa18aa5bec5c7083217b22cbc5970b2a12425bcc6450ee52da66f58c7d06150f563238546876304541ea83b0825b06840964b678c7206941b4845a878316641e04b63898218aa597cb2f063211d42708c5b066d2cbe19a8e05066118d66c4802715c6014411141ed83da07d4597453b8c6a14ea5afc41906de3112564cac915b9236e2548dd90a1122c616682c9090e11e4284832e873b0e7446d88b096bb11fc02b4b5988e611f42844b4f883215ac66148eb899a134447541058c82151a07fc105000603fa329c4d70ca52b2655e82ef159125d6165897496872e6417d8bb28fab2e8c3ea8b9f05d62e9a0bcc41302f12c3e0b88ddc92db18fc4b64afb84f22f12572c51519f52b7e2508e3e812b175c04a46f18b421bc2561c4c515bd0df608d837c953717646ab4a99872a378a54ac36718e1043e089810e8b83170416b47e38fc62e0a4fac4ab05ad25d625e84909263004400c806683a300ec0e848959a8222521cec8b1073a0e7c54e4921906220fc1b7882885db0bb45e882f517cd0bb617d82ed1809247e009801b00cd245e0298e30922b0bb417d82f71809243e01c8882915f109c369c7130da51d9e457876716f1074625681d092172a8c55a8391155523ee130879304b5238647083a907262ee2470cba1072a2e6a46dcb7f07522a6a458cb6316be0e8454a48af96f20e541d48b5c8ae715342b948ad86de03e456b48a79c8e23ea42fcb5f05f22df210cc21905c512ee0e084ba81db1584076485380de323225ac58109691e56429879516c20bac5b4485396b62d941778b728fcf0ecc1f647e38c7232023eacba305f20bcc5cb453b899a14ea3e5cae507222b0a3e1cb7d16de0bcc5b347c189362ca23cbcb7d16de0be45af47678ece2a623cac2f305f22d623c9c0e102151da6188834e8dbf376c2b141e1829e04843788e5303c114c6665853119711b2668b86c91a510f662b583d9083e2e5235dc3e91a0514f6212853c8d6318bc1f3876881bf) (ReplayFast.packedGroup 6 0x40d886f5001200a41bd86251bd2103c042c2d7010a282a1bdc001005204a41638441059e0fb41d9837b069a0d0c28d81170f1a0d9c42144d5880e1f9c25dc34d069e18946994407880e10243128d30858f04a400480010dea12ec1634159884a056225dc447088204a4222895f001212ec1d984b303c9056607c8158897710442238441025206c425d896b114a00a41e2843311a203e42648159129d13260a48cf882b306040bd8185053a32440ac44bb8252002400086f508620b1a0d8c129088e11044ac81b1099212ec094802900021104412882713020ed42e8811706f610c420344c98252110c2208976897704a4221844112ee04a4223844112b2000401481290362110425d834d059620941da44bb8a3618943138001005204a40d886130c1e1104412882712fe045c1b3837b10ea19d42038de9081e158c05b82e1082223540c48147029208c425d895312aa027c14e86c50eca0b5c2f884ed06650dc61bd811683631114220892f025306c409483710c863942094c12908bb110c222892c86e304a437a8763085a110c2228987086a25bc2b589888253002400086f506e204a437a800100120fac1b884c908ba10b42a2865b09a91516221893889ab1bd4221856b13260d9c2f0887e899310d409443b5869a31b41d982df03260b5420743878cea0d321b8c76308ba117c221842d0bc2357c18bc87306ce25e216ac5d50bb21242040c4a5071a17a42b9402981020c44014800900021bd43b182c7888e11040948958810300a43b1808107e9079650b82eb1415020601480810012000437a844308820fac4bb812994960e8c1d380df9416364c4dc4081888a110c2208763130500a62238443088a11040148323064202044ae898308ba037c4c2836707c221e206fc443088a111c2a2895c8103111c2228441085a0c444af402983ca00241758a170dea0b540148387010210dc00483b3010a04a418b408587520e4406f89b480530b1c16a8029070e020404283190326064416680010dea0d241a983b705be11042218837087e25dc1b883a9072205844da438785aa0b3400086f5088e110c21f84410316063422f883712c20b1c1a48353076e0b7c4bb83a9072226d40b58371887a18ec1fa43498c4e0d141e142c780120ecc1758a1681030b54014843f058e0ed41a483190102065a1a4c2d5058e0ed41d982cd0dea110c21f8441032e113c0408349017e0dc441b8977075210fc17589af01c633c21b8c43f08ba155c1c2801100c50b1e18b82d500121bd4163812886d70ee41a38196825303c420883c5088606040bd81850c1e11044bb83eb086e10d4454897b11a625f409486770cf6173c3af81590b660a744a58db512a10c5e00486f5147a26e41c883710dfe375216ac0090dea07942018447088210b41888959058f0e4451e41e580120c6c50540238026008c085400f801e0792014c3170dea111c2218441062625841f5843512ae25942b58966801312cc1c3802900120be4163899712c614b42238441060e1b8c379836b00a600dc34e42c7896600a426486f500120be42968497088e110416a89bf058e27bc2d486f709aa1ba439b46f783f6277a16ac2f90dee26b452082d48def1c04029852d088e110436786950dee1a741b5470185f214b42238441007226b436786950dd31bdc52a836a870f12cc01484c90dea002417c852d092e282452485e5140a13cc1c38a0080530be400082f305ae27fa004c4b300120be4506400989661bd42648029065a0c9417c8a0905e627fc01b80530dd2002450283b31b620b9425e8c6d016e018a004c2f313fe002438046e9871a0b5616a8a048d6b01040514029899212cc37a86b505f2265c50086fb0dd61a5c17989ff00521ba238bc2f313fd1c0601489be8d6b0be437a84b309921ad44cb82f313fe0c84504844308820e1c50283710e061bf434b87130852055c0a989fb135a094c374c9d1137d0e1e0298443087e111422083b31b620b9423f8311068e260c1c38d6b002228aa35ac32105f228241d3838d135a281417989ff0d13365c23f8db089b700e468e44c989660bf417c8a0689731c5421444b380020b5a1eac4e109210c3e380875280eb111c221807509b60c3a16ac0531b620ecc23f82e506fe32dc0a1801101ce018c1f681af089d00a624b89df0a6a27bc2d481fb00520b1c26a87330d661be416a8a051b620ecc23f84c5070632dc4e989e701aa1ad216ac443088a15341ca8379135a036c12689e6858f00ec02984b913a607f4033402993de00a450282c38a9a0dc437c874b1b9900a622284411b620ecc25e897107aa25ca004c3710df21d2c38186970a9a125c59789ad149e32d2000c6f508e600a4255800114a20bcc17e8a19148e36c451f84b30956273c5288009149a0ca418d89a714521bec37586971c1e278a004c54d071a0dc437c874b1b9a27e2000c4b3092611cc2218441000227341618a4505e2285c724800906360c4452585e5073225f44bb863d08c10b0e2598001139a11dc2498447088a002418f831b134a292c0168a490bca28f4657868d0d2a1a4436d86610e2e328c33784fb08d20e9c23683671372023c6cb80050586285a004ca27060e1bac63586970e72002452585e518f10196660860d1a7900261948caf1349000625984930886111417982fd0a5a)) (q (ReplayFast.packedGroup 6 0x50a042c001088e110448d40098da610a2000c149070e00240428129000234ec2fe86450b0505260c08148832b06b415c4085810a0606325800882530024325812900021564246848b08ee002430f861d08861114220898302920efc0c8818b032a046c4598c6d062a110c21f844112ee0f7c51c82d719e2281c1c989b68293002400085b707e904a600085590012187c30d8311069a04a46364009829200242208924829306043b180090002110c21f81b101860b7c1f58e29086a052418b42df9c521d8c0d884f90316030c0048001088610fc18b851b086a155418982e10b0506c600484431c52178443941818012110c2228e2912dd052628d85550626160a014c1490bb60a52004c00900521114220892e805338a422e80098002110c21f8009031a02dc0148181036213e41f5846510fa0d9c4c8851b0aaa370c29f41b18002110c21f8441107220dc43d898f0b320d9c4c6851b0aaa18ac29f84a909be124416f81b1063a0d32170c59900020efc1c280111a160dea0c0c443088200a400480b7030221ec0008367131a146c1708313895214fa170c43f0002110c22080b710f60d9c4c6851b0aaa168c67085828303168c004818d000211940c082e1095e0c6c21a8da502b10b860d881818012063427c84650b4602fc05b8001087e0d2c1a383b70aaa18ac6e185f50b0612bc341833281931ce46534029805200240c98b3b1c5210fc000855501920d042c183f5095e0dc450340c980520c441a682df059600240c98b3b087e00042aa80bf016e0654309818102f6183c22085990e7618ac2ec836b01920efc20286830661032616f82cb1c520c442b283b3080e10cc0648348805300240ca80010c4e148c28f834b07860b3c2ac836b036100260148c5100521894004876907660d142078189057d032642387a50f760324407410188f612342c140c9884a0a7469c853c805307940048001088604040148c6d069e147c28d82cb07660b8406483eb06d60c4c49c436b895e316c00984908627110c18982f9099a281445a83b51702243c46b80f913590c4e5058a3d07260e2c4dc8a4b0072117c5c088828193146c28f80010886110441b898d12ea0d9c25784b1095221ec199832f014212d421e4029820207940048001005203241d981b08193000408081e5005203220f2c52305be0d4a064c0c9068a06c60f282f90e2d03260048313087e0d4c06481b106d6282a0d8c00906a60edc21f862b09ce0b84189810100020be450283b508ca17d46da85dc81930d4c1708009062604040d8837d05f2281406483b588be06bc5048063071e00e44d640c980120d4c1db843f05f218ac27383b90202000422184651b8617d429f8a0d0bba14b444288b51322235c4a68993076a03221beca0b00120d4c189843f06d728f41c9838b1372292c01c845f06d631d40b0810a8627002408083f503630b34000844308820fac41b81b106a60b7c18983498afe12420d8c837059a15fc08b4101801200040d88579000210fc0808555088611044c780010ab21234245851b068a0d244c8837d03160d9c232887d062a0c6c62788eb03c90406307818502f6110c30a80010ab20f142b2843f02020fd42aa851b068a0d246bd818b08ca0ed46e288b5099a0c6c0f243b5876a09e44a685e106ce21a2080c4430002156c1e283f502020ed62f0865b109e0d9c45a4101888603e40808279192e1dcc46741018002159430a817b030a183c08041b180122994636851b000206c42a5844308820f544c6883b107a0fac4c882f90996131c1da8d911402135c68f8306876b00040d882f9076a0eea0d8c0010ab2156c2a581b0876b00042ac855b0a960be46c889e700d60ed21eac0010ab2156c2a581b10a5a0be429a83bb1b22279c1dac3b5088611145008a05132e036c1bc8c670df50ed62218445076a0cac5008a0513ae036c1bc8c6700e90eee6c88a0c876b354c4f141b18886111451389ed147a036c1bc86fd0dca0c1c03a86fb14a227746a989a4801300042218445088206c41da86270a3e149c1dd854b0ab6156400483bf068a062c27c88b307be288c51c89eb01b60de437e86e500ea1bec4ed8e1313410eee313851f0002352c1bd84af18b6004c4ba43b5800210fc63683530aaa0b7c1bd8029859a12bc62d801300510b1e16684a907a906c66288387000206c42ac8627047e147c29182c709210e1e00084af06f70dc450382fd14150dc617c82f7148906c631381b100110b1e2208e290fb9050e0a18026800312cc00041b18c4a0d146ad83be8253064c1a3840e80130ef41dd81950c4e0d4a000c0010012291417b8a0a81bf00e46ed40858882110c49a402986261242000c447088611142208029025202144c1896100020ecc1a683430a3621ec1b3898c800306c400480010dea28f41c8839501bd05661a6834f0c4e06541e14085858e04a40148001088a11040ac8085059e0dec1c3898b108e0dc21c3c2c700520e1c21884ba870f04a43f3808486f711142208c6d069a064c1d98b3b131502160ac82c7025200a4000844106f60e1c165808518da0ed40c988470ba2103a042c0290c4a103c6f481b10012000404286f486f7101c22284410862262a0acc12907da00a41bd84c9000204a40d882c709aa0f142208387059615141da880f0f4a056421987ba8a8b) (q (ReplayFast.packedGroup 6 0x6dc2c2858d0bee0f0c3f68137021a12040d18d2708ae0a6c38e8d210cb2201c054819502f106de0ce8433082206dc2ff87f30a2a144440d84c1107d06de220856b0c5e1724159823f05920b2c16682cf0c321cac2d787250eca114c2f785ed053613b4296815919b20ccc32480a1036d17fe0ce82cb059a0b3c39b81590dee17fc3f74737826e06a420885c909821cdc14d8d208e6f19242b5862f047e0f642f781a50ed61c94366845319e60cf42f087848c2b1c043f485c91072110c30a8d23108918562b5862f0c291cce11f8547068613043f8878710522d9c28889f28e2f0b2c1678d7b0e0b08fc1f785f08cfb10dc33e801c8e03172c3f5469f8c6e08fc34f84528d3b172c3f587d9053a1fa42e4823f0ad6052464f869c82eb1fa416582cf02e9172e37a843985920b3421a843906610f8e28a872b0e3a0d5c22941758b1616340ba41798b96110c15987e905960b34167878702f2104c3c4857d0b1a1c04395871d07c60d740ac87848e03143c28887850a8e1dfa37bc50f0a2a1fea2fbc2cb059e162c2c685f68deb08fc1fa85f08dc70cec37146f395c20e4455e45639b02158a374c39105d62b82371c2c905962b3c1c88ab88da70b2c16682cf15a62b5c19d8aca8873008400a843919fe028a35cc1a318991ab61ab8363103d17f616582cf0b1617f234fc69f06c6212a352c2cd059e1cac6c585c70c7512062458479090e120416582cf0b1616343d08d7b0f351a7e1ab84c1104118562c8865b047e185426685ae8d3b122c23c848709021f7a2c8c2cb059e162c2c6859086870b2c16683428cfb3604458467b853a335a33bc2cb059e1ffc6bd88188afb0b2c167857c8c270b2c1678115022617422fec58d0ba117de4168d7b10050f7611f8149172a068c3c843c78be208fe1e383c5091611e4243848107ba08fc309882287bb17f41ee85f7106519d617e8bd88cb70adc325c19d0fe9191e16d8ae48c7720e426488108c2b143c288881d0a8e1fd21e3c3d3078e1e7a2fbc5f70c2a1e7a2fbc3c5047e17dc30ac3df078a08fc1ee87a88c270f7c3d0460f906219543c445ff8a22207a2fec82b07d21e7a2fbc3e9105508d6251854f046a1ae43aa8dd08beb166c13645f1859217c45f285f105922fd41658d4e8be30b2416585dd9a020bac17c8c1086270b2416582cf06260bbc62083911895176e49083670f1117662538da88bab0b241678ac117ee2bb41c98c428ba320246bd883489830b2c16684c0833b078c0ce83bb0f5d16ce0d08d84887f08ac055850f152906764b6877d033a151c2458479090e12043e887eb088e02ac65f84fd0f9a327c3ef835f1a2e1ca42d9843f0f3116ce16682cf026a04cc3ed84c90f9d16464028d7b105d163e15184068afb1e046bd878887c718dc1f184528aef15dc2128423104d15de3db841f0f7908fe2cc823e8ac7342401082c9002a0b340518330885f10bc09f4557853a361a2a3c52705960b340608354803b007400a80628983146c1a6413f827e3512202cd0911610d260608c6e851b128c1a44175900235ec41141398272041c0ba4181851a0982033c067080a06042ae8b2d1b6a34fa202cd2f1a860b921b8c5ff0bee18aa147c4a909f107b611c83708303019c0298d431c62088c05a806880cf01a403580531c9e06b403381ed09821012033c0670986151c03582d903022394473888b06c6068c147454b898216846d741ed835a37fc2a581ed08e610122a5c1ad08fa10166738e4883db07b4683850883db18fc2028bba80cf014c033803b158607b40298e4f0a960f84471454b91c6014c173847f08e6130c48f82d90596155c42d88e511ce23642a588de8aaf191c0a1454b899a0d6433e8ae48a8f014c033803b158607b2147c639099a0f8c147454597ca30cc1d48ad88a832b841c98c2a89cf108c0cf8cf483e313042cc8dae83db07b40f884e68a7f146c48b44df89ba137c315453387ce044c13c8d7689f3329424884e30441118e0d78463065a034a0dbc863036e24f2142c6270c3e16fa102c5770afa12420dac1b50a6a0a120dacbe70a662fea002c21509b206d4002820489ef32740178d2c80ff138c03f44e783da2bdc0f98b0483db07dc0f6420b8416139c57682531799139e12c8255156d082e5938b0904ae2a0a103c2831bbe081a03fce09041601fc11144d580c600ec0ff44cb89c634f225ac36317061c8436e84b4898f190c1f581d4896b0d8c6b444b3880603b2117c69f0d5a08ba1c2c55908060e120adc133053a056a257c7550d2e071a246c3a31c7511962018d8c889b1134692445f816a33a2145c6c5084617240998d29053a362c6c387610516163c2c886a488bb00e44b4443f856a044c343426b84d61c1420044318c8a0aea203c649057510162fc862a87ab0a8c15c43bb855632b21dbc3e508b50ed611485110c722d9c1b48c8086ff10141bf438791c2242a1becc9707e108d606d823486f7126c0e3437781da363412d431386262f521b8c59b04dd0dae25084f715bd02be28a80ae86970d8c48e4349872238ec66d8572862f129470b85728627304c1c88c0a85c303641ca82df8a9a0dda0d8c1b115420e4454f41b187520e4c5c741818c9215020a4c423033e2e520a3c18b057d050e6648546810b067c6714001888600042238919010a10b43b14129828e) (ReplayFast.packedGroup 6 0x52086c6c10d1d0096312860a8043166c13840158dea10e4010810d0f7e04ac3ec811d091611e42c18025059200543d5810b01f21bcc369410d826e008433e884880431f64010813f021a109409e8159027e04343ec84250cfa1ee20acc7e9091611e42c1811d0fb215ac20c8c390fd2122c23c8583023a1f642b5813f004a0b2400a82cf086e2fac615839302162b8209fc13f0fb21fa42b5862f026e04ac223811d091611e42c1802105960b3416788110cb61644264883916fa30243b286a5067e307209fc1370fb2008416682cf021a106431d810d08221f6420c85e3084a1fa42b5862f0256111c24584790b06008411f8563027a17dc41f850f099a294c2d7413d859a0b3c264842f0f6504363ec87e90ad6043409e87d9023a122c23c8583027e00941648015059e30e45f58c2b086e0e4c08586e8827f0b2c604413d8fb21fa42b5862f026e04ac2238021059a0b3c408865b0b22132441c85c70bde1d9435285150c9504363ec87e90ad618bc09b812b088e047424584790b0608fc16582cd078e043409e865b0b2220143d3827903ce1d6460e8c09067e1a9209ec29b177d04de1e3845107e904ae3ec87e9025604f42b58821026e212209ec12b0fb2122c23c8583047e0b241fa831317ed04de2a387e9047e1ff41a184c10f1e212c26683b482570b2c16682cf026e056409541378fb2122c23c85830fd20b2416588210ad61542095c7d9023a00843f48025002a0b34167812b0ad6205441a87ab099219f4420810b115a1efa095c7d9023a122c23c8583004a0b2400a82cf17d630ac1c9838b0de630e421b810a823b1f6424584790b0604740958137027a0bac1c98025002a0b2c0858ace827b04741658137091611e42c181b0826f04ac08e8025002a0b2c167839107520bac0858aca825704ac202812b02e204f409f8175091611e42c187e905920b2c16682cf02f2196c41c8331065e10645a78b5f02de13b4622882f033a056409b4179825605c409e813f02ea122c23c85830fd20b2c167841f182a311419d8199026f04dc1b7881a82e30b241668331014205e209ec12b00421fa42b5813d102904ae08e87e9082210dc0b8856b07220ea442487ab0bfa08fc16582cf0346184c2ce87210cf21c2409583af04f217420d8c2cf036105c608e82cb091611e42c182cf02e206c61758c0c82e310cc21b811d02ea122c23c85830fd20e4c0b8821106de06da0b8c43708220b2416582cd0676286c567817102e60ccc27687db033b0cf400083fb06de06742fe88490c6e27cc34f419d80020b2c167862f16fa1d94395858d0b220d7c1ae857d0caa183c6bd8806823b04740d88433036204740ba87e905920b2c16782450ad6210421b8849033a2f4c19d8821068613043c78369109506762b58411072a0dbc0ce8834848b122c23c858305920b3c5f8811d03620b341658cb304220dbc3f48437036f06dc2608137904219dc40e81370f3906de0db86ad103906de16582cd059e0d0c0ac8789036e20ba108c2cb059a0b3c40d8437068613040ac88390f1606de1b48920836304740ba848b08f2160c16482cb059a0b3c09f81b1027a2fe46598bf107f2206c0ccc4c1116104f609e87e90ad60a9c6888179880a1e3c1b28848823b05d424584790b061fa416482cb059a0b3c0bc8199036206dc2b587bf023a106c5f78bd706de0cec41a8159104106de16482cf17f22fc41fc87b9084a04720d8c48b08f2160c01087e905922054406856b08322fe20ccc48b08f2160c01087e905920b2c16682cf099212ec40a880b0ad632ca0bcc175091611e42c187e905920b2c167817917e22f4c2b5833b10420d0c260878f06ce212a0bcc48b08f2160c01082c905960b3416781791966066421e84c9101620441a184c10f060da440941998592122c23c858302f20b341658cb30fd210b40cc81b706de206c1a184c103621e2a0dbc2c9059a0b2c6598819068613042ed41b186ce24820ccc2cb059a0b3c1d581590cee20843da81990f3905e60ba848b08f2160c01087e9004a005416582cd059e15ac1ca8815099221041b7883502b2208408586e282eb122c23c858300421fa401282c9002a0b34167817917be2f8c2b5838d072a20540ba8abb099221041b788350216067616582cf1af6202411f843710921eac34f81a30c2609e466f41378b1a04da0bcc2cb059a0b3c0bc839105d62ffa0bcc48b08f2160c16582cd05d630020bac2c9059a0b3c5f08c1f0722308a010c5cb004219f4012801502161a743db848b08f2172c2c187e905920b3c3c881750f6209e41c341758d3a122c23c85cb0b061edc11f85d5021b0b2c1678d7b07e10086086869d0fd21c043db819d00420a0424382110ad6122c23c85cb0b0600941648015059e05d45a48b410726042c54841758d3a1fa438087bd0f6e15ac2bb85c9091611e42e58583050208fc01282c9002a0b2c16785f102160fbc1ee8d7b050609140d88b86821b043409f81750c2a209a0bac10d0fb21fa4380848b08f2172c2c18281004a008424382c9059a0b3c2b5841f19861c5c0ce824504222e445a68283179e05bc198413784f209ca086c4110fd21c0431785c9056608fc0868175104e1104399819d102e0f8c3f8410d882210cc38287170fd21c0431785c9056608fc16582cf0ad61854220819d0352))))) (q (q (q (ReplayFast.packedGroup 6 0x121433641658c6631620a5c93d06ae2472034c67509aa052c03483290ec501a61fa8c8b09aa0cac0348d61006e37ec0b283410521059626a8e4f00a60d043e1414b87a213545df8d6500d21d8c0688e4f0a7a05940a543d189aa393c02985dc82970f44151814a825304a4207457982b205bc01140e981ca03a2224c4490af20e9c2cf46ad8952137c2f985088c6b10b46f843818c0a2e5a17bc2f710bd0d3605b85ec83f7100c1c04137869e04dc1a641f583f607d458e42eb85d62b321b8c06b06e10bde17b863516b50bde17b86a585f62dca32ac65516010086322802087830f0445344d580d213542618a7a81af0ea406b462b98ee123c1a4414f8b36053a058c3e10162164623e84750b21135626a803d00d2247c49883be89ab135464f806909860d043cb40b1866e3894058862a8d3f2fd457583a918951a7654b83a716ed19f656c8a7102a22f221dfc0b30bd90a464fb82c111c9077e1df81df0521197e6c7808f0cbe1d3a33bc0530f2919d626180688cdb11dc28442c7858e0cc22ebc433044513560338238882f141c26a4135882e04d2039c51500e5005609e8014851f04f414744579b12115a0f0c5a103c1101609e8404877f175c1df4669833e1dba11dcd61002501de00b8076829f053c11d4591890a164232dc5d917c9052e7278931029614f21f7c26f029e0fba2cfc38f0b3e2fc232ac1f7176503a607481968c9f056405943bf84820a4a08fc11f077d1126661844919aa15e2226c44d09f106e614e81b88bbb0fd411c43df8bba24a21ebc89507ae0f7c44d45dd913e03e446544c9805a13222c1c41912691026094840885e312a42c1423984720bc42ee8bd505e62fd2178c91505e219d2325c2f719251906239847f0b0518ee6038be905de30ea1b6c36d1b4118d617e8b608c53034431440c589c231b2041c083018918ae216876c8c53033c28283e28c432e642d48bea86db15fc1b6409d812e027229bc099023d06c60d88d9f0a6e2c4a30acdb70c27325c6974315862a31b22b5c6450ad5063e0c782e8801b005c006460f883616e22cfc3a50af111262bc83a9198500360068448889b11342cf83dc86bb21ac1ae8874879f03bc08f83ce8c133554700440d85aa04a420645ff80fe087a2fcc5f90c0213e204ac52108660254107408987c602cc04445fd895a380a224c019089117de0c681388beb00e413045f1807a34722f6c1ad01a517ae20d8da08bc737cc2de84a9087117362038d5f191205b2057c88f111a224c05788968b9717342e5410382061a521e1c11f0785176e00c8682820700ac3398661020516be09385ae8bab369c0e245d18bd617a461f45cd8c120d6c48d45cb9bde21822ddc4a51c7916d604c83e2818f031c0168b250b690ef608f83bc8b6b00b46f5422789ae089a2d7c2650eb9165e16a840c898301c426042ed8282009a11cc2ed1a01006e11c82a30035164639884e3066515f60158153190515e62bc857d15ce0e8c55f457d87160e3456345798f962bba2bbcc971b6d15ae2cd85b88ac7172414e814884eb12940188d8f04ea1d5434b8e3c891312840e3418f831e122222ec18f08b904760c7811c89bf063c26f4371831e0dc203bc18f00ed15560c785548abf063c5bf4547831e35aa217c18f085d14f60c78748897f063c25f4505831e31d227cc18f0c55065e0c7819689ab063c0de85f30bf6140425f83dc89931adc39644c1995e00b435b44bb8a9e09947228c731b9912be25484ae81af321436886b301ae153c72284a3190a379436a82791b8112be27186050a110b4e24c803305a5063e310818f057d10560068a0e86c30d844ac43cd92561054491423d883e104c49d41478c660f3200dc01b047a09bc30d814686c30d7c1b0897e883715fc2bc83dc86db04141b6841a89231354034448d8b3216ea245cdad18d61cd2244c0591c5d09ae04384eb041902fe05f8026826b04d40cf826a890f0da40d28668890312940fc84af1b9911e60d0866d0a75117625e8b62802b005427c428f802a0a3a102c0150409115e00a8d4688a7005422e42d5802a0b52094c0150251050e00a81428893005431a409d802a027221cc0150b2d078600a81e0828b00540a24111802a044208bc015022d02ce00a80b28477005411d4433802a3292217c01519e1106e00a8cc8880b005465543fb802a17321f7c01518a9047e00a811e87c700546274027802a009a1eec01509210f4621684488373067c0dc43b783460eda1bfc55f06fd0f1e016864e876b128c24643af893626a2000c00113650e1e00089e086870004501433f800228ca19ec00114610cee00089d4865f00044f44313800227c2167c00113b10b3600089c4859700044ce42c9800228d2141c001143d09ce0008a2c84e3000451b42458002284a11fc001145d04fe00a8213027e2b8a108c19f10e106e63198628821f06e408741e7805a214a0dbc19b0a7906c65858b10819b0d94066419d83361ac20ccc2790d7505e605b8c6c82eb00044fe4171838206f42fa4159832a004a0a3c18b057904fe3e3813d827a2cdc3bc413d8186004a09bc18d1ab1048623d84890a1101e600a80b702421684137844f07a201e4069401b8c46187415185050529004e009801b00c504ae1d98d2e823b16d42db862a8043051c010401d8c8216e200ac01d0986) (ReplayFast.packedGroup 6 0x380c0fe84048123147413440259aba0cb45aa84ad027a0244219857b004a0ac435a81fd017102460208e33044202fc35a818d056204e2039c88700e6327c463896d119a068c261819511960a6c15188bd0b920662039c091193e231c0d18851020a23241b1896d119a18cc1db872318ae063c38e86c50e421b741f2844100e6029405584fd08ba191458188bb0536063415a8c7b0442080415188bd0b920a1c133872b0a1e14ac45f830105b20452052c091193e231c0d18851020a23241b1896d119a18cc1db872318ae063c38e86c507ca316406588bf02fe076463b85ad0402191470f82bb117a0a6c687409190a2327c463896d119a18cc08288c906c60edc391874318ae1c8436e83e5116e024426881710b6614e40668303193a029435141159c3e18aa082c115119601cc0824115993e05946b08851118e25b446686330346110403983e7028e230c08a858b08b61c8438e870907620b640d088b7025a09e445d8d5f09fa006c0c688b9117a362c28a8353117d04b631983e70346116c096872083430f9c13d8bfc828f3584428896d119a327c46381a10b4222ec0898279028d0686039864909f2170c64f88c712da23340d18407053606661ec88c0831f22e436087748157327c46585ad015613f445c417190a207ac64f88c707b6068c46480910c722d9c25a8d13087e134438e872305b222e445f87e30e16315c1a486110b660c14188817f118a104c2004165872a231a096c679022a0f4c09640ab81521444114847880e7142c0358073119602ac0b888c91ac2146c28e8851117e22e444381a10ee2199c33286790e121a9c0cc8ba5042e059445d4171910e237442880ab00d601cc465850b0a761d1c33581a108f21dc4054820482cb074c37888c28157187c05588bf0a3623241b385e110a101ce30f8073072a231c44380ab117e146c29188c906ce21440d781d5098e333405b8cff0c6a05c41e288c31182104446688c5069e04541b782d9031e0eb409887070e1a0ffa055c35b06b218f2039c88702ca148445c851f117e02ac03988c682cb221c05588c702ca149429188b9117e01ce1e7828511860f1408a864705b6230437780730e1221441d6836f0c6a23120b2c7ad0bd502ae2288887118e2304228806b07b6237442882371192146c05588bf02ca233211bc63900d62d9c3918c57046e22e42938c59117d08de1b481a30ee9081645c8527117d02ae46383db034601ac3d68d610a36145c28c885106be22fc0558345119608140658c570e4608dc22a43459ac2214431b8c5882e31d8c28d88c9086a23343188311118a171c18d841108860d1429388b9056e147c291861f0a160ff411c86cd07d61864461859302e222ea1fec8c1063610d411c88cd07d60ff44614395872a0d942b643fd860a0c4446285c707f9117604884fd1176221c15d864508b918f6464856d9ac221421abc4a50ad90d2e1ab834a8c1f0fb41e1c5990785175e4ca889a8773017c05983e300f6389202cc3b900b101566db805503d116b644388c7117611766b688ca852f18f421a8507052d05de1dc83f28213069c0bb8107021211721cac3631191048e33a839480b30164091459b87f2122a22ec1730c9e0582174c45d05d115be2b78421083e2332294c52904c115be4a08425118d14c649e84cd127d11662988e028893188c30d86ac86c335fc1b042e396b60b8c5b741d983b2350a1cfc86508b2250a1b8c76706e211221c7c8f9117223bc0dc88f285c70e7c54b41f585c607d432a42e396e62bfc0fc8b5285ab19046d282d483e703641c7867082e305c41714095837e0252002c1f30009144e2d6851289cb04f42eb42a5854a32c21e7c6430add086e272821a802300441e7428b8c660a2a044c05f01110b8e2cd860e812b025417145cd9ac2173223cc36708f10fee120820886c3250449a841d118d0bde1fd82f686bb21dc1b0835c8de70aec15c861f1af91ba649f81b912251b8e47c8867045225121b0c36906c1175601685d48da72d6414880148d8322e411488c8851b0a345b6453189c614c4686421b843636f232bc61d0cad1a8e01786a28d572fb414a46858d0a1aac2d6c5ab0b5a30f235dc62117cd1ade2668c348ceb19d41d3838d15ad1a7634e8b708d5f045c63646a58d4a00ac0188a5e8d4b2a040168a5a872b19d4612839515b519d65708c2b071e30e232dc55d14ca1aba1decb7716e20e345b6416981c60ef20afc16902be14f2175c2f905d50c565ad85d915fd0bde32d8b18823f003c6ed811e8177009c05d831484870bdc121456d8ada071a121cb6f0d4a2d6a10ecdb7017b31dc05e413f880a090c09f40bd8cea157423980bc827f04fc10e45b18c6e16c2358c16108291abe6978c7f1b6d19d663b855d080a2d7410e40bf827e088205dc0bb017d05ae6ca829480ab01541a940258c3e00920b0c16b02c2065a1fdcc2d18660e8c5f2429787f6182a0efc29701da077a336c02f14bd195e311862708990b5616a840e88172a6c20583dc8b3f11a432b84888aeb135c677456f8b321aba282ca6f0726296a26ac6f107e10db66b0801306da04121afc8c710a20d7c45f446b9136227c443895b1131043613f810d03910f2e68c866885db14141e542958aea11ac2b74293816a36f2104c293052a082417643d197122e141778b8c8523)) (q (ReplayFast.packedGroup 6 0xe1a025c07504e20b24025833d0bca088c1a18185023e00041d3815302061b3a08fc17b04e617940a6404b84e201d4164817b04e6075c11f811f059a08dc1a1804b0002038c118828303f60ecc133c245047b0bbc19f4237863608c4141411f84e201d4164811f009605060248342809705ec13981d7047e12740458443088a0b4464283a9047a1b4436a840309661b6c359872f12de0cbc1d98e451b1e091402588a8823f09c403a82c902f609cc0eb823f093a111c00080e304a605d42f38c61050612cc0fd832f0766047c0a082ce83af075c1a1821b85f60cfa0ebc31b03ae0a0a0bdc17b0686086c1418a4906360cf210dc17b0686075e223821b030b0124166417b805e26ea025c27907d205ec0c2804b0d7e075a118c44704370c2c6cc86ea8097111c222804a841b004c06f8c8902be114a0a6c4430882037c0a6842b041a32ba03ac2370686099c0008447088608c403a807106121bac33182710946086c1c8802f04e636ac0a680de80eb01d4165423184620a0a133c237046201d411e827084831b540a984b8847b0b2c141834309460ea410d4237846201d413884ab05960a0c11b8327067908de22184410df61b9c38a8d9300020e9c5d1423180ea09c41658231063a0d0a118c33f0462110c22083b50746088c36c86d50bd21a5c38a81750852054c0008253059a383c1c3423186420cf2111c44308820ed41d188ae84371bec3708e3a841b1a5c38c407584e208342218441064a0cb419582cf05060d0c19e807507461b9c63587150da2109c6428de10bd20004166825302e908366a9844708860c94532891909960cb430640dd860e317c06e420989d20472103c1e311e108162508cec837f06fc10681dd0835080611885650d8d067e211819f1a2e19fc0ad400598ca1a6400241f791fe218a0f7ca8714fa14bc54241ed816e05c20edcb73096e2d920ecc3af0d261cbc2d483a70bca0a520eac5a9004106be349872f027106662c685b082ff00e40bf4191875212ea0bfcdd3021505161d98dca8283123c13580290c11047e2f3849d09b2375c39c8c650d66153c103411b943a0b5a08cc54d1b9903961d282d281bb127c64d409f9bee247a008cd6100210276220828a8107008c08f4055834e0272008c011013e138c1498462802300446ae8e028023027c0c88473095612b4271811b010616f42718293037e06b40cb806903d6017c0bf85ed03fe17840c7801f0a8e0374072811900220cb430f805502e20bda08dc4e3052633a40c884ad04c2096c01c8792813f046c0d78199016a06fc6a48e2500d20ee432184cb013e05040cb818f07e1046e0cc80b5177a06fc265807b00d203440a283e3032e046c1f641a18bb22d6a0cccd5d1aa6138c6de81871c4a083400b8d0d16b217f404881e903da0fd20c8c4a91c0612a427181bf032215ec1ee4191895211fc2fd85f3097e06442578459049e02420c8c0b509c9052e59e814a831f14dc0c3417f8b6a0efa0b8c17f19ca05c20bfcd61069505c66b0893c818f01cc2b7892b08462492043c087163a126458640878936129c5f34061898a0242010cae1004205fc563402195e62b8401082fd15d90086579802114ba0cac57a8ae10a5a01840b8832915de2b5401e82d708e611ec1798acf1b622b9c20483f9031e24da030c021063e2972010c021151200f4579806103d607bc6fd8a8c80c32b840308ad515e60084544849b018e2a72030c31d15ea018418d8aee80c32bcc0108a8900c22bcc570852d00422a2401e8adf05e60dac3468691159e11bc26c86f91946014c548846905fa06fc0438aed004e035416b84731b5e36c41d58ae706f2106416e418f831e06640c88a5d158e2a7457980211512126c5708543018e0c7456a419983220f24563419182fe2b820c7caf300420184544417f85f22bca030c1f71539008603481fd151a2ad4030817f031e10c4010890504ca0dd20c7ca9d031e2bca0bfc1fd00c22a74579817f031f14d4570417f956a22744a183e904f22bb426a890480c32bcc6b08061092205c60298acf05e62b820b3c96d0bf9026e04d800f1a6d026e0ae810702ce004c04d414783d601a201fc03f0216051c6e9414f829e0df20a3c0d1019e0bb2059c1470142069c16b847b0072041c05980d282cb08f42c18940828f00e403180510092024209fc683027b014404841398a9a3862096ccaf0d2a19843468c6b005a135c038830d19de024c1fb8e0a822b392411c40559a5e355402a40418986065464f8d5d07760a8c02041058736055407f40cd8a9609b204dc09b085d032e0fe8024817f2b7c1b5868f08da371a05cc44d05d102ae2e4829d09cd02962fa8062812b0d0434d409183fe01a2020c04100e5011601c8c5300d101063748946804b01042ff851d095a024409e84330af6189430f80950c1610ec1938525052e01ac3138d43004a0294022824d0dbd02962ef857b04ba15841b8835d16b62ddc1468a60812b12b402085ff055a0242020c03b095a04f409f80410c3e18942198091043615ec12082a90c1637d410481910d620972020cdd308ad0096256813d16aa010405280250996138c03d85d3055202e46ae86b5065a025405540b983b607741fd83dc814b01045aa84ad012238cc0528d610d6a0cb40fe80ab8bfe115c11182a70bed02962568b550522) (q (ReplayFast.packedGroup 6 0x99411a868916d901866858b5b04b2004200cc03900c600e400c810b016619da008caff094e00d416881f500b201a40488df700a21e546a684c50256157426980c3016e2db419c806114c238945948b3900222dd42ec8b6907222dac1fa8b7709d6106a030c0770c5101660fa8061152d012e02c8a970f2a03c45bb8b5300c2070c034804b165605f40298195092103c602c8a9716a601840e1824f00d2012c0788b2a80b3090c3ca84db00b22ddc1288259040e024410986150f290166034805d00722d6c5a98df70b521e5408c8aff0096094c1268b2b16a20334132823516da038c2298ddb00b201dc09d810882332d4c0e181cb01221a4c095872f02322db20becb5b0322091c5a8406180c22bfc5ad8b7305f62dbc0d0839316da36c43ca406180c21e52078c1d303fe2d4401d8b7301e205f412a8b7682fb064413b8b5a81e303c412e81d303fe05545a882651b222d6c1778b65019a23f20aac4b102aa00ec0be8d9116b60e4c5b685590f2a014c6d883b300c612f46df82e506a20fb20bec0f105ae0b8a0aacb5316e607f45958b5102fa2dc412a8b5702aa0eec039417d81e22ddc34e84ba81b718142fd8013057a063406d835282f7155420b41758c0e2e5a0b6c16d1686192c17e8b9e81d30f8c06780e882db32542e08b9c82cb327c06a41058b0e17142b3862f01ba390a07ec3830de2368a058cdbb0b75024e1d081050bd21aaa036c165079a2492033c49d052a15c42f2854d1849001e0e1806d14f200b461e81cb0d22328c61f852f094235e465385a3168e001c5f585510bb20bec02980671866024c6a680b107e9024e5f581c300420e4c0ff812b1855001e0e1806d14f200b461e81cb187e1a446518653183a35e418d800707d230cc2d18a7a800f29e461c81c3005a30f403681cb0d2a19cc330816d0042054c049800701f905b60e18c3f14f230e4036802d187a072c2978691194611a42a1833702da1094059888882db30fc61e852f0a8622aa05fc4ff0bc5025655480bf1546025454940bf85f22ac204ac147012a2ac455482f30be22a9204acab1155214d406180691bee0254559831d065600445538a59151e1f0453f81fd15160854117870e812b01a402e8d61007a2aa429a82fd05e62ab4552811b15560254194831f155e102455383f9126d02561798aa5092a01a402e853514b20b5c024847314fe0b9c05f83e10b4602520b1cc370bce30e20afc38d1c21053626b82c5039208142b4868c809f013402786b0828b01341aa41419a9a013406986b0825f12842dd85e5172500be4328857005e2182092cbcb160e299c0968bc6823f00c42dd86950ce61a3437c831705c21074641411d9a9a057c20a4117802600dc644816302da14f42ed8026820708ac1b481a50c6e0f9c13d87e31ac604bc30b818302fa0492000c0011a6903ae000865881cf000434340dd80021caa06dc57b0b02045a06ac1f706ca0d9c49e40d3809e3532064c3c507820d0204bc1ed01a501ee06581d080eb0f142de8340809707f457f404390ae00be2c6884d04f2068c4b68867198e2172004ca750a5e29da002c06b1a0d00061898075001200dc19f811d000a010c0258245059a014c03d8001075e1a3437c802f04e60ecc0a282e501ce03ac52b806280f700240348d4d0af200fc04b8628800b00140a040298c260872002c33f000a386c19d4005800a00240258325065a095422384410ec61bcc48d400583a6012c0048255070e001403d824f05920324141848f04d613ac0148d430631032629780dc800b0b3c1648499000a14bc0644075847e086c08e4043801201d40218d0b009501d611e8342805f0e4c1b9400980960024000802f04a20cba017c2cb00ea0b24017804b0012000408f80d501b609cc1c282590205047e1658075059200bc02580090002047424f811f059a323c34681030df205342328272829b110c2228ba0823f012c0048259000101d608f807504e5047e017814d067d01d6004804b00020944197811d0886111406d855306f21c0c34b8259039a0b32017c0090002012c03a802f067a047400480010596012c221844102ae10a438a86d51bc20964166402f867a04741c58273072e08fc0048001009615646cb826680130b2c08e802f0886110400482c9023e0cf41d282410e35047e08e833f023e0bec11f411f80120cfc0ba82450096047c139811d0ab20b441d98dbf066505d6177811c80130cfc08f8273023a0b2c22184410932053419e83a502a6002471d414d823a012c25486031b4a0bec177823f048a16dc02983b306fe0ba208fc2cb023a0e4c1b986fd0dfe1b9438986d5193a0b2422184410df60a0c1908ba3067904761a18d910095040e1418231059901f6301811d05e101d612b81748097012c13882cb00fa01d40818273023e0d0c1d48b0f0001047e02582cb065201f2081c391020501d603e804b059601d4081c329068501d602582cb00fa09c403a82c90206000464286d118d60c1c19182828207012c165807d04e22c3c19f827305860c4a03ec27100ea0b2402582cb067a040c08f8343149219bc13987110e2a31ac36a83071bc2321414182cd000201f40dd809b01c60f8c034411f80960b2c19e810300ea0b24138831f13320a0a081c075059209c42f2849d00960b2c1d18343067e0c7c14184f30a5e) (ReplayFast.packedGroup 6 0x165c0c481930572357c36980f501350096644802503fa01440318d4d007a01b401a402583d607fc01283bb0d020d845a58c2116f6303c2a48b34804737dc00a801308ce13b46b081951aba017c02e826916b2142414d84e102f2052c01183270d0a10344a3893f12722bc444f40239ac22d64134850909c205e408a4015802611cc25584a90a06141c00e80150bc2187c08a834d064a05e200ac4670486045402680d50d0a0e7c4a3893f14ca33ac69f8631060a0c9449c82a50b8e04d40394013802612a42de4013960606340c584c300261914218846709da00b423e848509c2137427f84df002a07c41aa814b0136032407a401d82ea00742338321004610c4261864500d2004c15f818b031a02fc0f584ed16b20a14636809b10da39240648be50bb22c6406580f4804705d40118321065a00dc0028242806f119c5ac8037009e04545328243073e0354289816c809f38e40c381ad089e045201bcb59006e0484254824b1b4a12bc134804f1c72061c03480ef0111013e08a8137003200a424840378de60452016c64501d9008e1908175004500760ba801d0642008e23383bb087a10540078023005a0aec2f082bf04a60a8c65e8189031606347048453081e18940498d0704422d64112402d8776008c007841508ce10f430d8453007204a200ec02d0c0e119c190803709fe08ec2f185031a461924002843d057e0e740c4801c806f00b4303846706422d641488121006e130c32282bf0ee6063464c804f00d601cc1eb80d50abe31b427c854515b2166414780f9015d013e1ce809b09521aba01bc60711b60e7402683410a8a14d434f402d864205d420386f316b20452006c06901fa0db407f8dd3006e08e40068d4d002e013a006c0fd0c8a1dcc3ca807300d625b421885a303d61f5406b80370472028c059800d0362021c01681c5021a1a4c07c86c3020209f407882630c7601f432281038b72165429440b38f2a00dc19b84ed0146035c07f801304720f1400680f501660a4468d8528820317645f340d781ae00143ca40d781fe0592051c0d7159100de07f8c89006e028c08b8cac81af0bac080400d8f2a08e43ea803b01fe0f14031806b04aa00342a8824707a2035c2768d0701eb01344b683bb0546327c3718073071e341405580f481af150c02680d7036904065648ab905e62b1207fc4c301fb327c2ee404f809e0cda003cb21000e0042078c52f009b08b449380f10b4610c40268b790536218c44e864d00e503c6493894301e222740d1859d0e4219e407e8533120903f6493894301e222740d1859d0fca1f841dd801b12da01cc4888d19128903c6210841f00e60abc4a240ed887216fa00fc01f02d103a62d48b2081a717ec0bd40d1871a047a03dc4cf0205007608082d4802f047400b807b01a1005e0bf8d4d00a2005c12c8090802f01a40288053002e0abc009803901a60fd41f68de7078600740ef80fd04b6073c5ac829108163302069c10700a201a40278017055e004c4fa81ab085e057468481ff039e37e203dcc890d0201ec10c809081a33534644800d0d01033654081f915b902ce1488b59058d01f63018291089201f204dc86d0021024e311824904dd00d65748c47164623d45f9402d812600d40168a68812719b45864077827a21ba030c1050d1501366b084c31285012e0e080d1013203a2019c049006636441304033807a364402488fb0066028404d403380d2012c0c3803d009600cc21b831b02b204440d38e050092113c0b881248097034c01e8063009a058401e803300c6014402481fe806705640888d10805706bc2dd401980a60512008c01116ee36440304011828e006454b802b15fe00c40088b6f16a6049c25285ab021900ae0598019152e00445b78b53024e16ac1d0804b006600ac5ad8a6116e612ec5a8824716ae024c1948b708097051c0088b6f00322a5c5a981270b5616bc5a8824716ae024c5b883a100ee03fc0a88a610652012c5b9407780222dbc00c8a9716a6049c2d5809316e20e843398753052a179c5ba83270485006600c825916a600445b78b7316ee169c00c85bd049a01a45a8801116de07f417a8b2b16ca0994066890680c30044121401980c2381c0fa801915fe2dcc24d801116de01dc5bb85a701da2d446c787550d2e0dea076c01116de2dcc03b8b770b4e2dd40fa801915fe09245ab85e702d6122203bcd9d00c307d418a80198022090c0088b6f00c22dc41cc801880c301845b681f515fe0c9c18d8d9308ee33041fb832916d62dd45308adf00e2089a030c01116de0e2400ccd9d16ed00460088d9116ee018457f84a500322a5c01881b316a62dcc0fa83af0b521a4c397813916da0b5c08d84ab03b62dd40ec8b7106520c6c5308b6b025a0534216827501da2d42030c04900232d4c00c8a9716b600445b9806116a201dc5bb81910167386c595407780322a5c0308b5b00222dcc0348b5b006607ac0aa804a80c32d6c0088061049e2dda030cb5b00322a5c5b980330752051c025401980ee00e4034801900c22ddc02e8df700222d6c6c98477016615342a78b6d16a232ec22980df01da063c0d387448167006403b801116b6381c5ba803900c22ddc57f8b5316e6030c05980df007e2984260848116d60c6c1de4077807201845bb8b731c3601245958b5316b61e542d4824d16a2)))) (q (q (ReplayFast.packedGroup 6 0x2ec2045c03b185630e40f9815300e2001a044c1d50129021e0748b00805f0adc05480e6801f003c0174077801e01da011c00f0045020e00780f4802f003c00b4081801e341203fc00f013501f600780da80f3003c06a4075801e0292038c00f027d01b604f80b880cb003c6e74063801e1b8a030c00f1ba5017e04f865680bb003c6444055801e1dea029c00f0eed013e00788668097003c4304049801e2132022c00f10c9010e0078858807f003c42a403d8076003c022403b801e00ec03180530092003200fc4ef00c1003e2618c9f1aba01a4007803f0019003e01e8171001e00fc00f824307e606b403c400f9bee017401e8171016e00fc00f8243078a0fcc0bb81e5035a010c0ca85e101162be402a829b0c5a003c1f14043835a327c04b403f835a007c00885e1193e187c0b88043012d00b62a0839107522b5a003c00705a2012c01f8a71009e298c52f8007005a29d2027c00714ea0bbc5358053000e0044048801f02563534282404b9c3600340298011003e1242023c43107e900fe00382fb14e9001e5348d9114d2001c0248a5e800f29e453a8a69000e27d453b4007808e051c0038a5b0b7629a4349872f0d22328c01f8a6d063629cc2f280b1052a11bc266812e808f001c52d8a69074e29cc1938a77028e16ec18d8a6d0d22328c01f403d803e004201cc543005700ac019c9f5001900ae29f8d06804f2b6c61c8b1b184a0096252802a803f007c6b0804d035a130c2f08c9f0c5a025c1a0803d099a0fd4617401f8142027c067806900ba017c2618c9f0682178430e862d032a0a6c0d68d5d1ac20134045804b01320fbc013800f031e0fcc00982c0801f01cc6b08197089604c41b0846b010a066c48185d7127e14c4599400982720c3c16f4007801e00140238d9d1c0a01240198007003e0ca418d8025003e179c5908a79183a00242604007800a051c0078047009238140038065009e00140a3800f1b3a011c02480071c0a0ca4032831b0072364c24984890d22328c27d846f09ae0d5c60c85a9175101960238e050652012418d802594ee2c7c61d8c1b00e21324004c0c30281001e0198d9d008e01247028025066a00240038c3f186e2c7c1e381570d261754365806f053e2d14140848e800f01240238e05004a00cc003804f963a013c00840079b3a011c70280490012001c56f86930d96167c677846f06ae1adc0ab82a08013297c53b859f00120042012c0331b3a011c0248d9308ee124c702831f004a30fc6348c37183601945a281c70d1a1a4c635872f1b5a02041fb8cc1185101960238e05186e01246348d9d187e0c7c0198d9308ee11d424981c70d261cbc04080651851009618f8d9d0092364c23b847509260094590831f162a2c6c63c873d0e5e01b457e8075162e0e342b94075863e0192036c59b09162c5c1fb8376804b12242cf8691194613ec26b8025183100fe3298010807330fc53c8c1d0aea2c8201bc0110a5e13d200fc5d102c5003e00281470072007c6ce800f1866011c7028049186230bc3428b1904922e2c2a7803714e22b7c6bc8010806f2c646188329185a17941ab400f9b2611dc239800f1976092464b80df00a2083422f81e8801f003c0b7803e801f003c028886f0ec600da007c31b049205cc6c98473037a011c0a08051001e053c0f48a65016a1574712860f07e9007e00f8d9d078a16f200fcd9d078a06f4023807505fe01f403680e3003e020c32d861d0636118203ec3c5021601d4036c173110100e61298090804b14bc0084015819a0252005c06f001638da002c069000a07f400a8011000a003401c8051037a01ac2628d2f1c9202ec070857703c6353200ac01500da2fa45f38d5f05722c0c15f8601004a236c3104025802a2c0c55e83bb07bd00565f38b99161a2af41d786930d86004403483bb00e607ac0358d07035a009413f827d01f2098c0118014804b0044035806d17d22f9c68385a30c420e0446d4015802201a40368be9035a327c0358d07031a0eec0398005004a25b40ee822105220a3c35d818100290016598801100d62f9c03e8b3f043e08540028d61009a133426188f6800b0044598807d167e0854035821f00d201b45f481ff039e07ac42a8005009a327c4b683bb1a0a1b8c2848073034a108c68a84e101561c745ee86ed0a92389c393407d802201a40368be903fe01ac03f858f02cd01b6276801117ce013e2a180f080870c7c0bc4041815208a4243403d9aba078c6b080c3128e23dc44f893f076e068c390871d0e3e01041dd83d50dba1b142e780f100e6244c69483030846158c0cf82030cf60ea427b403789860fd201ac01915b900b60fc85d8804b0134682839f00860da4114888d1ada23b2011cc9f124a01a442e804d06d2327c5bc8073004a23c421884fd004500961eb8bc116cd008e14d82ad0546243449585c90266345c273819f0d921c7438f87d30fae23f427784f11c6e1b142e78741013a1a84480850d046611c200ec0bd0019006658e8c3d184e034461a40159aa2244c4a380ab127d004e4b680230026005428d8d06802b008c009801504d21424270801902f200743418063007a0cc2011c48308fe11cc5ac86490285004e0348013063a0452009c01505ae004c00e802311b61734198401d864e0072011c02308ce005400985cb1c9237dc2768341004a) (ReplayFast.packedGroup 5 0x17407c8031003a001a00cc03d00c2006200bc0f9002d007601380490082226a00cc6450ad6040a004c00900d1001e00e8006800b00140f74017800a082a00ac4fd000d004e0028a828023001458c400d815202b40474005807a327c0e18077000a004400e83bb001a10c41a083f50051003602e82a30b22083a002c96d002200142b28007004e00940a38015010200841148013077610c400780730682006c2b1800c802b070c0128058800b051c00181c3004a001412f4013800e009c040802104520eec151804300e61b240f3819e800b001419b83330bb212cc016400b96ce1c940174007993e001c1518431002623ca003c88d000e25b447c4007993e002c47981a91606001a005c07311de327c01388f3053a1f243e2800b007d004e4b688f9000f00fc1dd8073000e23dc009888d0f921f14477829d0015004e00980150032005c1f383ca800f0a8c00d88f708a200ac003888c806b06940d18048800f001c4764033914200cc027400b826618c41b48423001500ce013894711d201ec4a0400b801603cc108402f84521444354802f042d002e5db871f0b9e069400580f70cf500c610c8209037d00be0e980088057009c01f836911e500a603980250cf9008e01c8022804f00e40264025807201e2010c03900c5006601c88a2802f00e44a4401580721fe2009c0390fed002e2118bb70e3e1d042e7871d0d8a1ca41b486330566155c4aa813302b61724364808d0bde153c087802f01d6029c0054011807601c2006c0fb0085000e019800d00562d640018057068e030400983c50de6004401584ed00f2020a001c0130056005403c806b006601a4004812b0aba07ac0068017003231b4254832100050066015850904d2031200ac02b002301e4008400d801a01a400485010a0e00cc028806b0f4618fc036400d93ea0034280850700d20024697805f003200ac03f80150bf2016c01d8074802b002402d8d2f03c2005200cc5070056181420b80d30ab601ac03f852700fa116401440158a4e0a62004c03b03fd001e49987210eb61af41f3863704f2044c57d819904021ae2001c03b000600d404380910111000e091803b0006005458d8b21162e2c7424b813901b21d4c3a6874f001219cc3288ca307f215f458a8007064a2c7c2f28147006d005601d8003002a07d400c4015828e126c01d80030246009c045803103961a4c39786950dae126c0128067185200540038e3b13ea001200ac32b01ca0012001c123012a008456d8add15ae2a0400a849702be1d2c3aa86f90d2e072c70a80030d4a001416f831f07f22b42043c0871639024601d80350936022c2d48bad01a2)) (q (ReplayFast.packedGroup 3 0x16242d2867b0002007c07b865d00190016218829b16f201cc32285a30006012c70f896d0086013c2e483d7029206e424e80270006012c01a85c9084604cc02486390cd202140a4871d0e3e1b142e782891a5219ec0db806f01ee197a001c03b0006011c21880108007009c156800712820da44508003128e00cc1f38d6d001600544844003855a001c45082ab00e60a6c00180050aca008c1eb8016800f00240038011804a0d04008400987ea001e15580730546000c002856504ae008c1eb801301f2226c2b18890800b19142468025114e0042001c027007a0aac03982ad000600642bf80690012001416b8023018e) (q (ReplayFast.packedGroup 1 0x3c00a8511056e0124025804507ce00d431c805300aa0eec4b6801b00e6013c0218065033a108c2e481330372158c38e871f01ba021427885cf0b0a) (ReplayFast.packedGroup 0 0x193e01a40138003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19425 : (runProg 6 (evenMask 217) (s19425,get4 s19425 0) p19425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h76 h86 h88 h90 h92 h96 h100 h102 h104 h106 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19425 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4444 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z6539,Z1023,Z1023⟩,⟨Z2319,Z7775,Z2319,Z2319⟩,Z3218⟩,⟨⟨(R u65 Z233 65),Z4898,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1447,(R Z7046 u104 104),Z1447,Z1447⟩,(R u113 Z2532 113),Z3456⟩,⟨⟨(R Z483 u26 26),(R (R Z5347 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u36 (R Z1843 u4 4) 36),(R (R Z7231 u92 92) u104 104),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,(R u102 Z2787 102),Z3704⟩,⟨⟨(R u15 Z734 15),(R Z5849 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2131 u106 106),(R Z7573 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u90 Z3009 90),Z4000⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4648,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z6607,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2361,Z7808,Z2361,Z2361⟩,(R u127 Z3251 127)⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),Z7106,(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,(R u49 Z2548 49),Z3521⟩,⟨⟨(R u79 Z557 79),(R (R Z5396 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1958 102),(R Z7277 u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z2847 127),Z3760⟩,⟨⟨(R u15 Z763 15),Z6083,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2152,(R Z7651 u92 92),Z2152,Z2152⟩,(R u127 Z3063 127),(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1268 90),Z6671,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7834 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7132,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2634 113),Z3582⟩,⟨⟨(R u79 Z656 79),(R (R Z5414 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2001,Z7452,Z2001,Z2001⟩,(R (R Z2907 u88 88) u116 116),Z3823⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6199,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2240,(R Z7681 u92 92),Z2240,Z2240⟩,(R (R Z3123 u92 92) u116 116),(R (R Z4190 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R (R Z4795 u22 22) u86 86),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R Z6952 u88 88) u104 104),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,(R Z2501 u104 104),Z3378⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5201 u22 22) u86 86) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1809,(R Z7157 u104 104),Z1809,Z1809⟩,(R u113 Z2732 113),Z3661⟩,⟨⟨Z704,Z5828,Z704,Z704⟩,⟨Z2040,(R (R Z7528 u88 88) u116 116),Z2040,Z2040⟩,(R u113 Z2958 113),Z3866⟩,⟨⟨Z952,(R (R Z6375 u88 88) u104 104),Z952,Z952⟩,⟨Z2258,Z7744,Z2258,Z2258⟩,Z3182,(R (R Z4301 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4468,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1063,Z6555,Z1063,Z1063⟩,⟨Z2343,(R Z7781 u104 104),Z2343,Z2343⟩,Z3224⟩,⟨⟨Z244,(R Z4918 u76 76),Z244,Z244⟩,⟨Z1470,Z7052,Z1470,Z1470⟩,(R u113 Z2536 113),Z3465⟩,⟨⟨(R u90 Z502 90),(R (R Z5351 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1893 u38 38),Z7243,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2801 u86 86),Z3719⟩,⟨⟨(R u79 Z742 79),Z5856,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2139,(R Z7598 u104 104),Z2139,Z2139⟩,(R u63 Z3023 63),Z4028⟩⟩,⟨⟨⟨Z35,(R Z4664 u106 106),Z35,Z35⟩,⟨Z1192,Z6623,Z1192,Z1192⟩,⟨(R Z2370 u38 38),(R Z7821 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5037 u76 76) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1533 90),(R (R Z7111 u92 92) u104 104),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u113 Z2572 113),Z3542⟩,⟨⟨(R Z587 u4 4),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u102 Z1968 102),(R Z7290 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2855,Z3764⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6099,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2156,(R (R Z7660 u92 92) u104 104),Z2156,Z2156⟩,Z3086,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4720,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1320 90),Z6687,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7846 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R Z375 u4 4),(R (R Z5085 u22 22) u86 86),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7138 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u36 Z2657 36),Z3596⟩,⟨⟨(R u79 Z660 79),Z5451,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2019,Z7478,Z2019,Z2019⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3832⟩,⟨⟨(R Z887 u22 22),Z6215,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2245,(R Z7713 u104 104),Z2245,Z2245⟩,(R u63 Z3128 63),(R (R Z4255 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z4833,(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1364,(R Z6994 u104 104),Z1364,Z1364⟩,(R u49 Z2510 49),Z3395⟩,⟨⟨(R u65 Z449 65),(R (R Z5207 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1815 u100 100),Z7163,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2744 113),Z3668⟩,⟨⟨Z709,Z5832,Z709,Z709⟩,⟨Z2050,(R (R Z7536 u88 88) u116 116),Z2050,Z2050⟩,Z2971,Z3875⟩,⟨⟨Z969,(R Z6423 u104 104),Z969,Z969⟩,⟨(R u36 Z2262 36),(R Z7752 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3196,(R (R Z4308 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1075,Z6571,Z1075,Z1075⟩,⟨Z2348,(R Z7788 u116 116),Z2348,Z2348⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1494 u95 95),Z7081,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2540 113),Z3491⟩,⟨⟨(R u15 Z517 15),(R (R Z5360 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u102 Z1899 102),(R Z7258 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z2815 63),Z3742⟩,⟨⟨(R u79 Z747 79),Z5866,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2144,Z7629,Z2144,Z2144⟩,(R u63 Z3036 63),(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,(R Z6639 u104 104),Z1235,Z1235⟩,⟨(R u102 Z2382 102),(R Z7825 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z328 79),(R Z5045 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1545 90),(R (R Z7115 u92 92) u116 116),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u113 Z2576 113),Z3550⟩,⟨⟨Z618,(R (R Z5405 u22 22) u86 86),Z618,Z618⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z7355 u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z2874,Z3774⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6139,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2214,(R (R Z7669 u92 92) u104 104),Z2214,Z2214⟩,Z3094,Z4140⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4752 u22 22) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u90 Z1324 90),(R Z6703 u116 116),(R u90 Z1324 90),(R u90 Z1324 90)⟩,Z2454,Z3320⟩,⟨⟨(R u68 Z390 68),Z5168,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1712,(R Z7145 u104 104),Z1712,Z1712⟩,(R u36 Z2666 36),Z3632⟩,⟨⟨Z688,(R Z5688 u106 106),Z688,Z688⟩,⟨(R Z2027 u104 104),(R (R Z7494 u88 88) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u49 Z2930 49),Z3847⟩,⟨⟨(R Z913 u86 86),Z6231,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z2250 36),(R Z7734 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3153 127),(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z7017 u104 104),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u49 Z2524 49),Z3417⟩,⟨⟨Z459,(R (R (R Z5320 u22 22) u86 86) u106 106),Z459,Z459⟩,⟨(R u36 Z1823 36),(R Z7170 u116 116),(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2764,Z3684⟩,⟨⟨Z715,(R Z5839 u106 106),Z715,Z715⟩,⟨Z2104,(R (R Z7548 u88 88) u104 104),Z2104,Z2104⟩,(R Z2989 u26 26),Z3881⟩,⟨⟨Z975,(R (R Z6467 u92 92) u104 104),Z975,Z975⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z7758,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,Z3201,(R Z4344 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4628,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1168,Z6595,Z1168,Z1168⟩,⟨Z2354,(R (R Z7800 u104 104) u116 116),Z2354,Z2354⟩,(R u63 Z3247 63)⟩,⟨⟨(R u102 Z277 102),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1499 u95 95),(R Z7089 u88 88),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2544 49),Z3498⟩,⟨⟨(R u79 Z550 79),(R (R Z5392 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1923,(R Z7273 u104 104),Z1923,Z1923⟩,(R u127 Z2837 127),Z3749⟩,⟨⟨Z758,Z6067,Z758,Z758⟩,⟨Z2148,(R (R Z7645 u92 92) u104 104),Z2148,Z2148⟩,(R u127 Z3050 127),(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4696,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u90 Z1262 90),Z6655,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2390,(R Z7829 u104 104),Z2390,Z2390⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z5073 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),Z7128,(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96)⟩,(R u49 Z2598 49),Z3561⟩,⟨⟨(R u79 Z645 79),(R (R Z5410 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1977,(R (R Z7404 u88 88) u104 104),Z1977,Z1977⟩,Z2882,Z3810⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6159 u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2224,(R Z7677 u92 92),Z2224,Z2224⟩,(R (R Z3119 u92 92) u116 116),Z4172⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4787 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1334 90),(R Z6889 u92 92),(R u90 Z1334 90),(R u90 Z1334 90)⟩,Z2478,Z3325⟩,⟨⟨(R u1 Z415 1),(R (R Z5193 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1765,(R Z7153 u104 104),Z1765,Z1765⟩,(R u49 Z2707 49),Z3641⟩,⟨⟨Z694,(R Z5819 u106 106),Z694,Z694⟩,⟨(R u36 Z2036 36),(R Z7522 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u113 Z2946 113),Z3858⟩,⟨⟨Z948,(R Z6323 u104 104),Z948,Z948⟩,⟨Z2254,(R Z7738 u116 116),Z2254,Z2254⟩,(R u127 Z3164 127),(R (R (R Z4288 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4889,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1404,(R Z7021 u104 104),Z1404,Z1404⟩,(R u113 Z2528 113),Z3434⟩,⟨⟨Z472,(R (R Z5326 u22 22) u86 86),Z472,Z472⟩,⟨(R u36 Z1830 36),Z7183,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R (R Z2777 u22 22) u38 38),Z3697⟩,⟨⟨(R u15 Z727 15),(R Z5844 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2109,(R Z7556 u88 88),Z2109,Z2109⟩,(R u90 Z2995 90),(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z985,(R Z6487 u92 92),Z985,Z985⟩,⟨Z2300,Z7765,Z2300,Z2300⟩,Z3212,Z4359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4452,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1037,(R Z6543 u104 104),Z1037,Z1037⟩,⟨Z2326,(R Z7777 u104 104),Z2326,Z2326⟩,Z3220⟩,⟨⟨(R u65 Z237 65),Z4899,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1452,Z7048,Z1452,Z1452⟩,(R u113 Z2533 113),Z3458⟩,⟨⟨(R Z484 u26 26),(R (R Z5348 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u36 (R Z1844 u4 4) 36),(R Z7233 u92 92),(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,(R u102 Z2791 102),Z3706⟩,⟨⟨(R u15 Z735 15),Z5853,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2133 u106 106),(R (R Z7575 u92 92) u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3012 u106 106),Z4004⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4652 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6611,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2364,Z7814,Z2364,Z2364⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z294 u86 86),(R Z4963 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z7108 u92 92),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,(R u49 Z2549 49),Z3524⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u102 Z1959 102),Z7283,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z2849 127),Z3761⟩,⟨⟨(R u15 Z765 15),Z6087,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2153,(R (R Z7653 u92 92) u104 104),Z2153,Z2153⟩,Z3071,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1280,Z6675,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7836,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨Z353,(R (R Z5082 u22 22) u86 86),Z353,Z353⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7133,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2635 113),Z3585⟩,⟨⟨(R u79 Z657 79),(R (R Z5415 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2002,(R (R Z7471 u104 104) u116 116),Z2002,Z2002⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3829⟩,⟨⟨Z864,Z6203,Z864,Z864⟩,⟨Z2241,(R (R Z7685 u92 92) u116 116),Z2241,Z2241⟩,Z3124,(R (R Z4192 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R (R Z4796 u22 22) u86 86),(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1341,(R (R Z6975 u92 92) u104 104),Z1341,Z1341⟩,(R Z2502 u104 104),Z3380⟩,⟨⟨(R u65 Z441 65),(R (R Z5204 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1812 u100 100),Z7158,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2733 113),Z3663⟩,⟨⟨Z705,Z5829,Z705,Z705⟩,⟨(R u36 Z2047 36),(R Z7530 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2961,Z3868⟩,⟨⟨Z960,(R Z6395 u88 88),Z960,Z960⟩,⟨(R u36 Z2259 36),Z7747,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3185,(R (R Z4302 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4484,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1071 u86 86),(R Z6559 u116 116),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2344,Z7782,Z2344,Z2344⟩,Z3226⟩,⟨⟨Z247,(R (R (R Z4921 u22 22) u76 76) u86 86),Z247,Z247⟩,⟨Z1471,(R Z7056 u92 92),Z1471,Z1471⟩,(R u113 Z2537 113),Z3467⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5355 u22 22) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1894 u38 38),Z7248,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2806,Z3733⟩,⟨⟨(R u79 Z743 79),Z5859,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2141,(R Z7613 u104 104),Z2141,Z2141⟩,(R u63 Z3024 63),Z4032⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4668 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,Z6627,Z1201,Z1201⟩,⟨(R Z2372 u38 38),(R Z7822 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5039 u76 76) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u90 Z1538 90) 96),(R Z7112 u92 92),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,(R u113 Z2573 113),Z3545⟩,⟨⟨Z588,(R (R (R Z5402 u22 22) u86 86) u106 106),Z588,Z588⟩,⟨(R u102 Z1969 102),(R (R Z7313 u88 88) u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2866,Z3765⟩,⟨⟨(R u79 Z788 79),Z6103,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2189,(R Z7662 u92 92),Z2189,Z2189⟩,Z3087,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4728,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1321 90),(R Z6691 u116 116),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7847 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R Z378 u4 4),(R (R Z5086 u22 22) u86 86),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7139,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u36 Z2661 36),Z3602⟩,⟨⟨Z669,(R Z5633 u106 106),Z669,Z669⟩,⟨Z2022,Z7479,Z2022,Z2022⟩,Z2912,Z3842⟩,⟨⟨(R Z888 u26 26),Z6219,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z2247 36),(R Z7716 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u63 Z3140 63),(R (R Z4256 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R Z4876 u106 106),(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1366,(R Z7002 u104 104),Z1366,Z1366⟩,(R u49 Z2511 49),Z3397⟩,⟨⟨(R u65 Z450 65),Z5305,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u36 Z1819 36),(R Z7164 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u113 Z2745 113),Z3670⟩,⟨⟨Z710,Z5834,Z710,Z710⟩,⟨(R Z2054 u38 38),(R (R Z7539 u88 88) u104 104),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z2977,Z3878⟩,⟨⟨Z970,Z6431,Z970,Z970⟩,⟨Z2274,(R Z7753 u104 104),Z2274,Z2274⟩,Z3197,(R (R Z4312 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4504,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z6575 u104 104),Z1129,Z1129⟩,⟨Z2349,Z7790,Z2349,Z2349⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1495 u95 95),(R (R Z7083 u88 88) u92 92),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2541,Z3493⟩,⟨⟨(R u15 Z518 15),(R (R Z5361 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 Z1900 102),(R Z7262 u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z2824 63),Z3745⟩,⟨⟨(R u79 Z748 79),Z5867,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2145,(R Z7630 u116 116),Z2145,Z2145⟩,(R u63 Z3037 63),(R (R (R Z4057 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1248,(R (R Z6643 u104 104) u116 116),Z1248,Z1248⟩,⟨(R u102 Z2383 102),(R Z7826 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z331 79),(R Z5047 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7116 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2577 113),Z3553⟩,⟨⟨(R u15 Z621 15),(R (R Z5406 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z7380 u104 104) u116 116),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z2875,Z3793⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6143 u104 104),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2217,(R (R (R Z7670 u92 92) u104 104) u116 116),Z2217,Z2217⟩,Z3096,Z4144⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4768 u22 22) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u90 Z1331 90),(R Z6705 u116 116),(R u90 Z1331 90),(R u90 Z1331 90)⟩,Z2475,Z3322⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5173 u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1737 u38 38),Z7146,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u36 Z2667 36),Z3635⟩,⟨⟨Z689,(R Z5689 u106 106),Z689,Z689⟩,⟨(R Z2028 u104 104),(R (R (R Z7505 u88 88) u92 92) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u49 Z2932 49),Z3848⟩,⟨⟨Z917,Z6255,Z917,Z917⟩,⟨(R u36 Z2251 36),Z7735,(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u127 Z3154 127),(R (R (R Z4285 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4884 u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1393 u95 95),(R Z7018 u104 104),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2525 113),Z3418⟩,⟨⟨Z460,(R (R Z5323 u22 22) u86 86),Z460,Z460⟩,⟨(R u36 Z1824 36),(R Z7171 u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R Z2774 u38 38),Z3690⟩,⟨⟨Z716,(R Z5840 u106 106),Z716,Z716⟩,⟨Z2105,(R (R (R Z7549 u88 88) u104 104) u116 116),Z2105,Z2105⟩,(R Z2990 u26 26),Z3883⟩,⟨⟨Z977,(R Z6476 u92 92),Z977,Z977⟩,⟨(R (R Z2293 u76 76) u100 100),Z7759,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3208,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1171,Z6597,Z1171,Z1171⟩,⟨Z2355,(R Z7801 u104 104),Z2355,Z2355⟩,(R u127 Z3248 127)⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1500,(R Z7090 u88 88),Z1500,Z1500⟩,(R u49 Z2545 49),Z3500⟩,⟨⟨(R u79 Z551 79),(R (R Z5393 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1955 102),(R Z7274 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z2840 127),Z3756⟩,⟨⟨(R u15 Z759 15),Z6071,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2149,(R Z7646 u92 92),Z2149,Z2149⟩,(R u127 Z3051 127),(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4697,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u90 Z1264 90),Z6659,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u102 Z2394 102),(R (R Z7830 u104 104) u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5075 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),Z7129,(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96)⟩,(R u49 Z2610 49),Z3572⟩,⟨⟨(R u79 Z646 79),(R (R Z5411 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1978,(R Z7429 u92 92),Z1978,Z1978⟩,Z2884,Z3813⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6167,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2236,(R Z7678 u92 92),Z2236,Z2236⟩,(R Z3120 u92 92),Z4174⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4791 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z6894 u104 104),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,Z2479,Z3326⟩,⟨⟨(R u1 Z426 1),(R (R Z5195 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u36 Z1770 36),(R Z7154 u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u49 Z2719 49),Z3642⟩,⟨⟨Z695,(R Z5820 u106 106),Z695,Z695⟩,⟨(R u36 Z2037 36),(R (R Z7524 u88 88) u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u113 Z2947 113),Z3860⟩,⟨⟨Z949,Z6331,Z949,Z949⟩,⟨Z2255,Z7740,Z2255,Z2255⟩,(R u127 Z3166 127),(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4894,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1414,(R Z7034 u116 116),Z1414,Z1414⟩,(R u113 Z2529 113),Z3437⟩,⟨⟨Z474,(R (R Z5344 u22 22) u86 86),Z474,Z474⟩,⟨(R u36 Z1832 36),(R Z7185 u116 116),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R Z2778 u22 22) u38 38),Z3699⟩,⟨⟨(R u15 Z730 15),(R Z5845 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2121,(R Z7557 u88 88),Z2121,Z2121⟩,(R u90 Z2998 90),(R (R Z3987 u22 22) u86 86)⟩,⟨⟨Z988,Z6495,Z988,Z988⟩,⟨Z2312,(R Z7766 u116 116),Z2312,Z2312⟩,Z3214,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4456,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),Z6547,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2327,(R (R Z7779 u104 104) u116 116),Z2327,Z2327⟩,Z3221⟩,⟨⟨(R u65 Z238 65),Z4901,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1464,(R Z7050 u116 116),Z1464,Z1464⟩,(R u113 Z2534 113),Z3460⟩,⟨⟨(R Z485 u26 26),(R (R Z5349 u22 22) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1871,(R (R Z7235 u92 92) u116 116),Z1871,Z1871⟩,(R u102 Z2793 102),Z3716⟩,⟨⟨(R u15 Z737 15),Z5854,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2134 u106 106),(R Z7590 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3018,Z4020⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4658 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1188,Z6615,Z1188,Z1188⟩,⟨Z2367,(R Z7819 u104 104),Z2367,Z2367⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z302 15),(R Z5032 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u96 Z1529 96),(R Z7109 u92 92),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u49 Z2550 49),Z3525⟩,⟨⟨Z569,(R (R (R Z5399 u22 22) u86 86) u106 106),Z569,Z569⟩,⟨(R u102 Z1960 102),(R Z7284 u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z2850 127),Z3762⟩,⟨⟨(R u15 Z767 15),(R Z6091 u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2154,(R Z7655 u92 92),Z2154,Z2154⟩,Z3075,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1287,(R Z6679 u116 116),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7839,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z356,(R (R Z5083 u22 22) u86 86),Z356,Z356⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7134 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2636 113),Z3589⟩,⟨⟨(R u79 Z658 79),(R (R Z5416 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2015,(R Z7472 u104 104),Z2015,Z2015⟩,(R (R Z2909 u88 88) u104 104),Z3830⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z6207 u104 104),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2242,(R (R Z7686 u92 92) u116 116),Z2242,Z2242⟩,(R u63 Z3125 63),(R (R Z4253 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R (R Z4797 u22 22) u86 86),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1343,(R Z6977 u92 92),Z1343,Z1343⟩,(R Z2504 u104 104),Z3392⟩,⟨⟨(R u65 Z446 65),(R (R Z5205 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1813 u100 100),Z7159,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2739 113),Z3665⟩,⟨⟨Z706,Z5830,Z706,Z706⟩,⟨(R u36 Z2048 36),(R (R Z7532 u88 88) u104 104),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z2965,Z3873⟩,⟨⟨Z966,(R Z6399 u88 88),Z966,Z966⟩,⟨(R u36 Z2260 36),(R Z7749 u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3194,(R (R Z4303 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u86 86),Z6563,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2345,Z7786,Z2345,Z2345⟩,(R u63 Z3234 63)⟩,⟨⟨Z249,(R (R (R Z4937 u22 22) u76 76) u86 86),Z249,Z249⟩,⟨Z1478,Z7067,Z1478,Z1478⟩,(R u113 Z2538 113),Z3488⟩,⟨⟨Z512,(R (R (R Z5356 u22 22) u86 86) u106 106),Z512,Z512⟩,⟨(R Z1896 u38 38),(R Z7250 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z2811 63),Z3735⟩,⟨⟨(R u79 Z744 79),Z5863,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2142,(R (R Z7615 u104 104) u116 116),Z2142,Z2142⟩,(R u63 Z3025 63),Z4034⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4676,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z6631 u104 104),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u102 Z2376 102),(R Z7823 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3264⟩,⟨⟨(R u15 Z314 15),(R (R Z5040 u76 76) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z7113 u92 92),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,(R u113 Z2574 113),Z3546⟩,⟨⟨(R Z590 u4 4),(R (R Z5403 u22 22) u86 86),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u102 Z1970 102),(R Z7338 u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2871,Z3769⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6131,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2211,(R (R Z7667 u92 92) u104 104),Z2211,Z2211⟩,Z3091,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u90 Z1322 90),Z6695,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7852 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3317⟩,⟨⟨(R Z379 u4 4),(R (R Z5087 u22 22) u86 86),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7142 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u36 Z2664 36),Z3613⟩,⟨⟨Z671,Z5644,Z671,Z671⟩,⟨(R Z2024 u104 104),Z7485,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u49 Z2920 49),Z3843⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6223 u116 116),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2248,Z7726,Z2248,Z2248⟩,(R u127 Z3151 127),(R (R Z4264 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,Z4879,Z194,Z194⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z7009 u104 104),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u49 Z2514 49),Z3399⟩,⟨⟨(R u65 Z452 65),(R (R Z5314 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u36 Z1820 36),Z7166,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2753,Z3680⟩,⟨⟨Z711,Z5835,Z711,Z711⟩,⟨Z2083,(R (R Z7546 u88 88) u104 104),Z2083,Z2083⟩,(R Z2987 u26 26),Z3879⟩,⟨⟨Z971,(R Z6439 u116 116),Z971,Z971⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z7754,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3198,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1130,Z6587,Z1130,Z1130⟩,⟨Z2351,Z7793,Z2351,Z2351⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1496 u95 95),(R Z7085 u88 88),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2542 49),Z3495⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1901 102),(R Z7265 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u63 Z2826 63),Z3746⟩,⟨⟨(R u79 Z751 79),Z5869,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2146,(R Z7638 u92 92),Z2146,Z2146⟩,(R u127 Z3045 127),(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1259 u26 26),(R Z6647 u104 104),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2388 102),(R (R Z7827 u104 104) u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z334 79),(R Z5048 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7117 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2593 u116 116),Z3559⟩,⟨⟨(R u15 Z622 15),(R (R Z5408 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z7388,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z2878,Z3794⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6147,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2219,(R (R Z7672 u92 92) u104 104),Z2219,Z2219⟩,Z3100,Z4160⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4784 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1332 90),(R Z6707 u116 116),(R u90 Z1332 90),(R u90 Z1332 90)⟩,Z2476,Z3323⟩,⟨⟨Z406,(R Z5174 u106 106),Z406,Z406⟩,⟨(R u102 Z1757 102),Z7151,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2669,Z3637⟩,⟨⟨Z690,Z5699,Z690,Z690⟩,⟨Z2029,(R (R Z7507 u88 88) u92 92),Z2029,Z2029⟩,(R u113 Z2940 113),Z3849⟩,⟨⟨Z937,(R Z6267 u104 104),Z937,Z937⟩,⟨Z2252,Z7736,Z2252,Z2252⟩,(R u127 Z3162 127),(R (R (R Z4286 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4885 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1402,(R (R Z7019 u104 104) u116 116),Z1402,Z1402⟩,(R u113 Z2526 113),Z3420⟩,⟨⟨Z463,(R (R Z5324 u22 22) u86 86),Z463,Z463⟩,⟨(R u36 Z1826 36),Z7172,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R Z2775 u22 22),Z3692⟩,⟨⟨Z720,(R Z5841 u106 106),Z720,Z720⟩,⟨Z2107,(R (R Z7550 u88 88) u104 104),Z2107,Z2107⟩,(R Z2991 u26 26),Z3885⟩,⟨⟨Z981,(R (R Z6481 u92 92) u116 116),Z981,Z981⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z7760 u116 116),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,Z3209,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4636,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6599,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2358,(R Z7802 u104 104),Z2358,Z2358⟩,(R u127 Z3249 127)⟩,⟨⟨Z284,(R (R (R Z4949 u22 22) u76 76) u86 86),Z284,Z284⟩,⟨Z1510,(R Z7094 u88 88),Z1510,Z1510⟩,(R u49 Z2546 49),Z3517⟩,⟨⟨(R u79 Z555 79),(R (R Z5394 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1956 102),(R (R Z7275 u104 104) u116 116),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z2841 127),Z3758⟩,⟨⟨(R u15 Z760 15),(R Z6075 u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2150,(R Z7647 u92 92),Z2150,Z2150⟩,(R u127 Z3056 127),(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4699,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u90 Z1265 90),(R Z6663 u116 116),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2397 u106 106),(R (R Z7831 u104 104) u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5076 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z7130 u104 104),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,(R u113 Z2632 113),Z3575⟩,⟨⟨(R u79 Z647 79),(R (R Z5412 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1980,(R (R Z7431 u92 92) u116 116),Z1980,Z1980⟩,Z2885,Z3814⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6191,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2237,(R (R Z7679 u92 92) u116 116),Z2237,Z2237⟩,(R (R Z3121 u92 92) u116 116),Z4176⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6900,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,Z2492,Z3372⟩,⟨⟨(R u65 Z434 65),(R (R Z5196 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1791,(R (R Z7155 u104 104) u116 116),Z1791,Z1791⟩,(R u113 Z2727 113),Z3654⟩,⟨⟨Z702,Z5823,Z702,Z702⟩,⟨Z2038,(R Z7525 u88 88),Z2038,Z2038⟩,(R u113 Z2952 113),Z3861⟩,⟨⟨Z950,(R Z6339 u116 116),Z950,Z950⟩,⟨(R u36 Z2256 36),(R Z7741 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3175,(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4896,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z7039 u88 88),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,(R u113 Z2530 113),Z3451⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u36 Z1835 36),(R Z7195 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R (R Z2779 u22 22) u38 38),Z3701⟩,⟨⟨(R u15 Z731 15),(R Z5846 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2125,(R (R Z7558 u88 88) u116 116),Z2125,Z2125⟩,Z3002,(R (R Z3988 u22 22) u86 86)⟩,⟨⟨(R u68 Z999 68),(R Z6507 u104 104),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2316,(R Z7767 u116 116),Z2316,Z2316⟩,Z3215,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4460,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),Z6551,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2342,(R Z7780 u104 104),Z2342,Z2342⟩,Z3223⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1469,Z7051,Z1469,Z1469⟩,(R u113 Z2535 113),Z3463⟩,⟨⟨(R u90 Z491 90),(R (R Z5350 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1892 u38 38),(R Z7241 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u102 Z2796 102),Z3718⟩,⟨⟨(R u15 Z741 15),Z5855,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2135,Z7596,Z2135,Z2135⟩,(R u63 Z3019 63),(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4660 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1189,(R Z6619 u116 116),Z1189,Z1189⟩,⟨(R Z2369 u38 38),(R (R Z7820 u104 104) u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z5036 u76 76) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1532 90),(R Z7110 u92 92),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u49 Z2551 49),Z3536⟩,⟨⟨Z581,(R (R (R Z5400 u22 22) u86 86) u106 106),Z581,Z581⟩,⟨(R u102 Z1967 102),Z7286,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z2852 127),Z3763⟩,⟨⟨(R u79 Z786 79),Z6095,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2155,(R (R Z7657 u92 92) u116 116),Z2155,Z2155⟩,Z3085,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1319 90),Z6683,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7845,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨Z369,(R (R Z5084 u22 22) u86 86),Z369,Z369⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7136,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u36 Z2655 36),Z3595⟩,⟨⟨(R u79 Z659 79),(R (R Z5417 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2016,(R Z7473 u104 104),Z2016,Z2016⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3831⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z6211,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z2244 36),(R Z7705 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u63 Z3127 63),(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),(R (R Z4798 u22 22) u86 86),(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1345,(R Z6985 u104 104),Z1345,Z1345⟩,(R Z2505 u104 104),Z3394⟩,⟨⟨(R u65 Z447 65),(R (R Z5206 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1814 u100 100),Z7162,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2743 113),Z3666⟩,⟨⟨Z708,Z5831,Z708,Z708⟩,⟨(R u36 Z2049 36),(R Z7534 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z2966,Z3874⟩,⟨⟨Z967,Z6411,Z967,Z967⟩,⟨Z2261,(R (R Z7751 u104 104) u116 116),Z2261,Z2261⟩,Z3195,(R (R Z4304 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u86 86),Z6567,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2347,Z7787,Z2347,Z2347⟩,(R u63 Z3235 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4939 u22 22) u76 76) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1481,(R Z7070 u92 92),Z1481,Z1481⟩,(R u113 Z2539 113),Z3489⟩,⟨⟨(R u15 Z513 15),(R (R Z5359 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1897,(R Z7254 u116 116),Z1897,Z1897⟩,(R u63 Z2814 63),Z3739⟩,⟨⟨(R u79 Z746 79),Z5864,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2143,Z7622,Z2143,Z2143⟩,(R u63 Z3031 63),Z4048⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u22 22),(R Z6635 u104 104),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2378,(R (R Z7824 u104 104) u116 116),Z2378,Z2378⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z320 15),(R Z5043 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 Z1542 96),(R Z7114 u92 92),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u113 Z2575 113),Z3547⟩,⟨⟨(R Z591 u4 4),(R (R Z5404 u22 22) u86 86),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z7340 u92 92) u116 116),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z2872,Z3773⟩,⟨⟨(R u79 Z793 79),Z6135,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2212,(R (R Z7668 u92 92) u104 104),Z2212,Z2212⟩,Z3092,(R (R Z4128 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4746 u76 76),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u90 Z1323 90),Z6699,(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u127 (R u79 Z2447 79) 127),Z3318⟩,⟨⟨(R u68 Z380 68),Z5122,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7144,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2665,Z3620⟩,⟨⟨Z676,Z5683,Z676,Z676⟩,⟨(R Z2025 u104 104),(R Z7486 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u49 Z2921 49),Z3845⟩,⟨⟨(R u90 Z905 90),Z6227,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2249,Z7729,Z2249,Z2249⟩,(R u127 Z3152 127),(R (R Z4268 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z7016 u104 104),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u49 Z2518 49),Z3412⟩,⟨⟨Z455,(R (R Z5315 u22 22) u86 86),Z455,Z455⟩,⟨(R u36 Z1821 36),Z7169,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2755,Z3683⟩,⟨⟨Z714,(R Z5838 u106 106),Z714,Z714⟩,⟨Z2084,(R (R Z7547 u88 88) u104 104),Z2084,Z2084⟩,(R Z2988 u26 26),Z3880⟩,⟨⟨Z974,(R Z6455 u92 92),Z974,Z974⟩,⟨(R (R Z2291 u76 76) u106 106),Z7755,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3200,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4624 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,(R Z6591 u116 116),Z1154,Z1154⟩,⟨Z2352,(R Z7795 u116 116),Z2352,Z2352⟩,(R u63 Z3245 63)⟩,⟨⟨Z275,(R (R (R Z4946 u22 22) u76 76) u86 86),Z275,Z275⟩,⟨(R Z1497 u95 95),(R (R Z7088 u88 88) u104 104),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2543 49),Z3496⟩,⟨⟨(R u15 Z531 15),(R (R Z5391 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1905 102),(R Z7272 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z2834 127),Z3747⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6063,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2147,(R Z7643 u92 92),Z2147,Z2147⟩,(R u127 Z3049 127),(R (R (R Z4059 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4694,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1260 u26 26),(R Z6651 u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2389 102),(R Z7828 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5057 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7123,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2597 49),Z3560⟩,⟨⟨(R u15 Z634 15),(R (R Z5409 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7389 u116 116),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z2880,Z3799⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6151,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2223,(R Z7673 u92 92),Z2223,Z2223⟩,Z3109,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4786 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1333 90),Z6711,(R u90 Z1333 90),(R u90 Z1333 90)⟩,Z2477,Z3324⟩,⟨⟨(R u1 Z414 1),Z5184,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7152 u104 104),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u49 Z2706 49),Z3639⟩,⟨⟨Z691,(R Z5818 u106 106),Z691,Z691⟩,⟨(R u36 Z2035 36),(R (R Z7515 u88 88) u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u113 Z2943 113),Z3854⟩,⟨⟨Z940,Z6311,Z940,Z940⟩,⟨(R u36 Z2253 36),Z7737,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u127 Z3163 127),(R (R (R Z4287 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4886 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1403,(R Z7020 u104 104),Z1403,Z1403⟩,(R u113 Z2527 113),Z3433⟩,⟨⟨Z470,(R (R Z5325 u22 22) u86 86),Z470,Z470⟩,⟨(R u36 Z1829 36),(R Z7176 u92 92),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R (R Z2776 u22 22) u38 38),Z3694⟩,⟨⟨Z721,(R Z5843 u106 106),Z721,Z721⟩,⟨Z2108,(R (R Z7551 u88 88) u104 104),Z2108,Z2108⟩,Z2992,(R (R Z3985 u22 22) u86 86)⟩,⟨⟨Z983,(R (R Z6483 u92 92) u116 116),Z983,Z983⟩,⟨Z2295,Z7762,Z2295,Z2295⟩,Z3211,Z4357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4640,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z6603 u104 104),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2360,Z7804,Z2360,Z2360⟩,(R u127 Z3250 127)⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1525 u22 22) u26 26),Z7101,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u49 Z2547 49),Z3519⟩,⟨⟨(R u79 Z556 79),(R (R Z5395 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1957 102),(R Z7276 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z2846 127),Z3759⟩,⟨⟨(R u15 Z762 15),Z6079,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2151,(R (R Z7649 u92 92) u116 116),Z2151,Z2151⟩,(R u127 Z3061 127),(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4700,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1267 90),Z6667,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2401,(R Z7832 u104 104),Z2401,Z2401⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5080 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),Z7131,(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,(R u113 Z2633 113),Z3578⟩,⟨⟨(R u79 Z648 79),(R (R Z5413 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1989,(R Z7446 u104 104),Z1989,Z1989⟩,(R (R Z2906 u104 104) u116 116),Z3817⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6195,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2238,(R Z7680 u92 92),Z2238,Z2238⟩,(R (R Z3122 u92 92) u116 116),Z4188⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z4793 u22 22) u86 86),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z6910 u104 104),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,Z2493,Z3375⟩,⟨⟨(R u65 Z437 65),(R (R Z5200 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1808,(R Z7156 u104 104),Z1808,Z1808⟩,(R u113 Z2731 113),Z3656⟩,⟨⟨Z703,Z5824,Z703,Z703⟩,⟨Z2039,(R Z7526 u88 88),Z2039,Z2039⟩,(R u113 Z2955 113),Z3863⟩,⟨⟨Z951,(R Z6363 u88 88),Z951,Z951⟩,⟨(R u36 Z2257 36),Z7742,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3177,(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4897,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z7041 u92 92),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,(R u113 Z2531 113),Z3452⟩,⟨⟨(R Z482 u26 26),(R (R Z5346 u22 22) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u36 (R Z1840 u4 4) 36),(R (R Z7208 u88 88) u104 104),(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,(R u102 Z2782 102),Z3703⟩,⟨⟨(R u15 Z732 15),(R Z5847 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2130 u106 106),(R Z7560 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u90 Z3006 90),Z3992⟩,⟨⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z6535,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2318,Z7770,Z2318,Z2318⟩,Z3217,Z4440⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19425 ok19425)
