import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s22372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265123215508996046876) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 1004411579695415334) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311441649815) (lf 1044938474622779428) (lf 119311441649815) (lf 119311441649815)) (lf 16980598971)) (node (node (lf 5033271307) (lf 1523770) (lf 5033271307) (lf 5033271307)) (node (lf 3154485265) (lf 945863680263340100) (lf 3154485265) (lf 3154485265)) (node (lf 778331) (lf 9002984000946279481426) (lf 778331) (lf 778331)) (lf 3326211)) (node (node (lf 86321931657349) (lf 122604673761288) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570860077) (lf 1044953867785855064) (lf 68723570860077) (lf 68723570860077)) (lf 13282196222757368004648) (lf 3260747)) (node (node (lf 121506840682645) (lf 122605479067668) (lf 121506840682645) (lf 121506840682645)) (node (lf 131405532684431) (lf 134148203675660) (lf 131405532684431) (lf 131405532684431)) (lf 7852679219) (lf 138548129792016))) (node (node (node (lf 1409359877) (lf 138549740404776) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 972882534281707562) (lf 57728185999369) (lf 57728185999369)) (node (lf 8120901657) (lf 1098999263142838308) (lf 8120901657) (lf 8120901657)) (lf 17249050869)) (node (node (lf 9731956875) (lf 131955220676686) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 1004417079401119814) (lf 12550856883) (lf 12550856883)) (lf 8302034753247350751392) (lf 3522841)) (node (node (lf 14429642887) (lf 1044909887320743944) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 1098953083653816328) (lf 1564859) (lf 1564859)) (lf 1925291) (lf 3440993)) (node (node (lf 1269911) (lf 990896931314827284) (lf 1269911) (lf 1269911)) (node (lf 16174948559) (lf 882786895388770324) (lf 16174948559) (lf 16174948559)) (lf 16712114419) (lf 94568200896536))) (node (node (node (lf 4765048839) (lf 123156845821996) (lf 4765048839) (lf 4765048839)) (node (lf 129205167038635) (lf 103360468844600) (lf 129205167038635) (lf 129205167038635)) (node (lf 104576584825608357357895706) (lf 9003001993354556440618) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105535)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (node (lf 134153036513428) (lf 1044946177043005514) (lf 134153036513428) (lf 134153036513428)) (lf 1990891) (lf 3162407)) (node (node (lf 119307280490633) (lf 107764957872140) (lf 119307280490633) (lf 119307280490633)) (node (lf 126458200121478) (lf 1044909887320424456) (lf 126458200121478) (lf 126458200121478)) (lf 2072805) (lf 3408249)) (node (node (lf 6509830161) (lf 107764957872164) (lf 6509830161) (lf 6509830161)) (node (lf 133055538446547) (lf 9002920916466635718676) (lf 133055538446547) (lf 133055538446547)) (lf 16577781975) (lf 136349643374616))) (node (node (node (lf 9740061028098481635332) (lf 131953073193006) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094009381) (lf 936852082962071612) (lf 4094009381) (lf 4094009381)) (node (lf 68725718605853) (lf 7969939303522319876164) (lf 68725718605853) (lf 68725718605853)) (lf 8658034785)) (node (node (lf 14161191059) (lf 9150593984532266614870) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 1099000918584492112) (lf 66524279021593) (lf 66524279021593)) (lf 7047274567) (lf 3506491)) (node (node (lf 12550627475) (lf 118753631862796) (lf 12550627475) (lf 12550627475)) (node (lf 1712331) (lf 120952453365772) (lf 1712331) (lf 1712331)) (lf 16040911023) (lf 83572547584016)) (node (node (lf 100617059377319) (lf 118753631862820) (lf 100617059377319) (lf 100617059377319)) (node (lf 7852499033) (lf 1044926379994693668) (lf 7852499033) (lf 7852499033)) (lf 141303956283609) (lf 102265050841116)))) (node (node (node (node (lf 155655) (lf 6420241649148895789096) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 1004421475300212774) (lf 31338833174537) (lf 31338833174537)) (node (lf 9076798002144061571222) (lf 990899676335603748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846250171)) (node (node (lf 13624500363) (lf 123157785346106) (lf 13624500363) (lf 13624500363)) (node (lf 7583686673) (lf 1004421477313478724) (lf 7583686673) (lf 7583686673)) (node (lf 1827035) (lf 9003002018643323879512) (lf 1827035) (lf 1827035)) (lf 3293449)) (node (node (lf 702645114753925252) (lf 1004410478170505224) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685107357) (lf 1044956072647655516) (lf 12685107357) (lf 12685107357)) (lf 136904835899561) (lf 3211601)) (node (node (lf 990895282853224602) (lf 891817739512496148) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8781650092566125265038) (lf 936852081955274764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443662547) (lf 131951059927056))) (node (node (node (lf 2483134469) (lf 131952670539816) (lf 2483134469) (lf 2483134469)) (node (lf 127554691580040) (lf 882810542271004722) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709622509721) (lf 1044926379994841126) (lf 123709622509721) (lf 123709622509721)) (lf 16980549821)) (node (node (lf 11745222795) (lf 138553095848026) (lf 11745222795) (lf 11745222795)) (node (lf 16308986035) (lf 1004423676470984774) (lf 16308986035) (lf 16308986035)) (lf 843877) (lf 3490077)) (node (node (lf 31337759301641) (lf 81370235961356) (lf 31337759301641) (lf 31337759301641)) (node (lf 178127595151364) (lf 747672307484622856) (lf 178127595151364) (lf 178127595151364)) (lf 16846250155) (lf 3539297)) (node (node (lf 1237135) (lf 1044916484390510612) (lf 1237135) (lf 1237135)) (node (lf 16175079633) (lf 990873288056274964) (lf 16175079633) (lf 16175079633)) (lf 16712114405) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 113261241024556) (lf 13355786375) (lf 13355786375)) (node (lf 837765199746654346) (lf 122608834625592) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 138003407855819) (lf 972886377069330488) (lf 138003407855819) (lf 138003407855819)) (lf 2056383)) (node (node (lf 936836693155233928) (lf 136354072559706) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 945870283775557712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047258181) (lf 3244331)) (node (node (lf 972865490711134356) (lf 108858027065356) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1486237360290619402) (lf 8560262102494514708488) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1135039063198040236) (lf 3187075)) (node (node (lf 10805780625) (lf 108858027065380) (lf 10805780625) (lf 10805780625)) (node (lf 1089990970954113170) (lf 9002947938064399990804) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 66528440295481) (lf 9298140881439586730008))) (node (node (node (lf 92919001325703) (lf 131953073193006) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992683) (lf 1004423675799896124) (lf 12684992683) (lf 12684992683)) (node (lf 8389369885) (lf 8117540277710028996676) (lf 8389369885) (lf 8389369885)) (lf 17249050849)) (node (node (lf 14161240211) (lf 9298167939321234718810) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 990907379560972370) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16577798375) (lf 3178821)) (node (node (lf 14698373275) (lf 122610311200780) (lf 14698373275) (lf 14698373275)) (node (lf 1712325) (lf 1044926379994693644) (lf 1712325) (lf 1712325)) (lf 7584211049) (lf 8855193839290336739344)) (node (node (lf 127005875314855) (lf 122610311200804) (lf 127005875314855) (lf 127005875314855)) (node (lf 7852466197) (lf 972870983906312228) (lf 7852466197) (lf 7852466197)) (lf 1153058410315284712) (lf 119857237147676)))) (node (node (node (node (lf 1138821) (lf 100066832859176) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 1004400584847409194) (lf 2751766537) (lf 2751766537)) (node (lf 6510288983) (lf 972891874627551268) (lf 6510288983) (lf 6510288983)) (lf 14020102025499227619420)) (node (node (lf 9887652997286160605194) (lf 1753174) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583637521) (lf 1044942878508122180) (lf 7583637521) (lf 7583637521)) (lf 53332555800657) (lf 3293453)) (node (node (lf 5838921751) (lf 936853734980976648) (lf 5838921751) (lf 5838921751)) (node (lf 12684992669) (lf 1099005865245966440) (lf 12684992669) (lf 12684992669)) (lf 1117020816129425576) (lf 3539287)) (node (node (lf 221207) (lf 936853735786283028) (lf 221207) (lf 221207)) (node (lf 53331750412305) (lf 1098981670956531724) (lf 53331750412305) (lf 53331750412305)) (lf 16846315731) (lf 8855419019271705673744))) (node (node (node (lf 4630814725) (lf 95669054717996) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 1004413779524010034) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159866687640) (lf 8117369126630537445418) (lf 123159866687640) (lf 123159866687640)) (lf 1056863)) (node (node (lf 13892968591) (lf 138554572243056) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322962) (lf 936859785985917002) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 942183) (lf 3490079)) (node (node (lf 48932092846089) (lf 14965571596) (lf 48932092846089) (lf 48932092846089)) (node (lf 1468229558850871302) (lf 972852292208590856) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16175161517) (lf 3309929)) (node (node (lf 1826959) (lf 105014500835364) (lf 1826959) (lf 1826959)) (node (lf 1080987069898670224) (lf 1098959680723943444) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8121147447) (lf 117657945423896))) (node (node (node (lf 13355901063) (lf 9298140892434703007788) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 127556167467064) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9224371956933029609626) (lf 1044953867785797688) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1958111)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 972891875097378896) (lf 855784546461073558) (lf 855784546461073558)) (lf 6778560549) (lf 3227955)) (node (node (lf 1269787) (lf 122609103093772) (lf 1269787) (lf 1269787)) (node (lf 14698537163) (lf 93461307228172) (lf 14698537163) (lf 14698537163)) (lf 7449731119) (lf 3416479)) (node (node (lf 1315106069726691365) (lf 122609103093796) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 5973368853) (lf 8117540251321749930004) (lf 5973368853) (lf 5973368853)) (lf 70926621024313) (lf 92369446043676))) (node (node (node (lf 92919001391241) (lf 1490998) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218744414351) (lf 1004411581708681284) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353243) (lf 9003056050843736145988) (lf 16980353243) (lf 16980353243)) (lf 1157563659344281824)) (node (node (lf 1677893651) (lf 666607518017028104) (lf 1677893651) (lf 1677893651)) (node (lf 102816351084699) (lf 1044950569250971730) (lf 102816351084699) (lf 102816351084699)) (lf 16040911015) (lf 3342661)) (node (node (lf 51131384569869) (lf 134153237331980) (lf 51131384569869) (lf 51131384569869)) (node (lf 1695823) (lf 972870983906312204) (lf 1695823) (lf 1695823)) (lf 16175194321) (lf 95667175669776)) (node (node (lf 1035927981531660455) (lf 134148203995172) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7852302357) (lf 127550328602660) (lf 7852302357) (lf 7852302357)) (lf 1153058410180968664) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 113260972589096) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 891817740988891178) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287348761) (lf 1098993765584617508) (lf 53332287348761) (lf 53332287348761)) (lf 14020102025498824769596)) (node (node (lf 1140973579) (lf 2031736) (lf 1140973579) (lf 1140973579)) (node (lf 1378133375436873746) (lf 1098986069003329604) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 123709890961569) (lf 3375385)) (node (node (lf 14429659287) (lf 1004421473286946824) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 765686706262343688) (lf 1564735) (lf 1564735)) (lf 7181262891) (lf 3539291)) (node (node (lf 1319063) (lf 1004418175557320724) (lf 1319063) (lf 1319063)) (node (lf 1513262256791076880) (lf 990907372917112844) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2007157) (lf 9297861658262689251352))) (node (node (node (lf 107762072748165) (lf 102266124582956) (lf 107762072748165) (lf 107762072748165)) (node (lf 102816082665643) (lf 1004418177570586674) (lf 102816082665643) (lf 102816082665643)) (node (lf 136354476007576) (lf 7969885246033140170794) (lf 136354476007576) (lf 136354476007576)) (lf 2105595)) (node (node (lf 1140973577) (lf 131955220676686) (lf 1140973577) (lf 1140973577)) (node (lf 16443220117) (lf 972888576562495562) (lf 16443220117) (lf 16443220117)) (lf 1925349) (lf 3227941)) (node (node (lf 84628054252200188107210760) (lf 105014769303564) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 118211393151111) (lf 882780298319167496) (lf 118211393151111) (lf 118211393151111)) (lf 16980517093) (lf 3539313)) (node (node (lf 2214830097) (lf 14965735460) (lf 2214830097) (lf 2214830097)) (node (lf 6107586579) (lf 8117450179329202356244) (lf 6107586579) (lf 6107586579)) (lf 16712130775) (lf 136349643374616))) (node (node (node (lf 13745036271623) (lf 102266258800686) (lf 13745036271623) (lf 13745036271623)) (node (lf 3020251149) (lf 882808887433527356) (lf 3020251149) (lf 3020251149)) (node (lf 68725987057755) (lf 7969930296323065118788) (lf 68725987057755) (lf 68725987057755)) (lf 8658067577)) (node (node (lf 5570453523) (lf 8265123242996786741326) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 1004423677142073424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2007269) (lf 3506487)) (node (node (lf 10537361555) (lf 115461539381260) (lf 10537361555) (lf 10537361555)) (node (lf 129207314800843) (lf 108856349065228) (lf 129207314800843) (lf 129207314800843)) (lf 16175194287) (lf 3359103)) (node (node (lf 1368103) (lf 115461539381284) (lf 1368103) (lf 1368103)) (node (lf 7852417093) (lf 9003001981259928535060) (lf 7852417093) (lf 7852417093)) (lf 136905775554793) (lf 8264916049926136627228))) (node (node (node (lf 756688309946753158) (lf 136351656640566) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1071961176664260774) (lf 936856487451033668) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980353181) (lf 9002956978249003581520) (lf 16980353181) (lf 16980353181)) (lf 3260675)) (node (node (lf 10182728842672787832836) (lf 1004393985495842824) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150619963546) (lf 990910678095855704) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9076870068535266164902) (lf 3342663)) (node (node (lf 85837127663781805736280076) (lf 122605478903828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 131405666967751) (lf 114354578456588) (lf 131405666967751) (lf 131405666967751)) (lf 17248952529) (lf 1179664)) (node (node (lf 1384489) (lf 122606687027238) (lf 1384489) (lf 1384489)) (node (lf 119311441748167) (lf 909830483788398628) (lf 119311441748167) (lf 119311441748167)) (lf 8255135803) (lf 7896134290838605381660))))) (node (node (node (node (node (lf 90117) (lf 9298140883638609985564) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 909832139229970470) (lf 3825541159) (lf 3825541159)) (node (lf 135804116164807) (lf 1098981670956531748) (lf 135804116164807) (lf 135804116164807)) (lf 16846315739)) (node (node (lf 5033517067) (lf 113262180548666) (lf 5033517067) (lf 5033517067)) (node (lf 7583686701) (lf 1004418178778546244) (lf 7583686701) (lf 7583686701)) (node (lf 778327) (lf 9003002015344788996178) (lf 778327) (lf 778327)) (lf 3178761)) (node (node (lf 10537345173) (lf 846751503112175624) (lf 10537345173) (lf 10537345173)) (node (lf 68723570860061) (lf 1044957723592818776) (lf 68723570860061) (lf 68723570860061)) (lf 132506789404841) (lf 3342667)) (node (node (lf 121508719730837) (lf 882810540257738772) (lf 121508719730837) (lf 121508719730837)) (node (lf 8781650092566125297862) (lf 882808885621522444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7718199347) (lf 113259361976336))) (node (node (node (lf 2483101701) (lf 113260972589096) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 990885382885965866) (lf 128104447402121) (lf 128104447402121)) (node (lf 66526963769369) (lf 1099005860212703268) (lf 66526963769369) (lf 66526963769369)) (lf 17249050845)) (node (node (lf 9731956871) (lf 138552290541646) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 1004418178912763974) (lf 12282388627) (lf 12282388627)) (lf 9445746397716005191840) (lf 3375389)) (node (node (lf 14429905047) (lf 1098983321566609416) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 666607514057605128) (lf 1564855) (lf 1564855)) (lf 16040943819) (lf 3473761)) (node (node (lf 1269903) (lf 990873288258060308) (lf 1269903) (lf 1269903)) (node (lf 14027448465) (lf 936830091722522644) (lf 14027448465) (lf 14027448465)) (lf 16980549875) (lf 8264916047727113371672))) (node (node (node (lf 9597689991) (lf 131952938975276) (lf 9597689991) (lf 9597689991)) (node (lf 129204227498123) (lf 107764957872184) (lf 129204227498123) (lf 129204227498123)) (node (lf 121510733439179) (lf 972880879511109688) (lf 121510733439179) (lf 121510733439179)) (lf 2056439)) (node (node (lf 114908697059465) (lf 136353804124246) (lf 114908697059465) (lf 114908697059465)) (node (lf 16376103060) (lf 1044946171204460618) (lf 16376103060) (lf 16376103060)) (lf 133056612319460) (lf 3211559)) (node (node (lf 119307817394313) (lf 107758515421196) (lf 119307817394313) (lf 119307817394313)) (node (lf 1035945575865442438) (lf 1098953083654176776) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16980418733) (lf 3424633)) (node (node (lf 10805813401) (lf 107758515421220) (lf 10805813401) (lf 10805813401)) (node (lf 119861130453138) (lf 7748569341049868779540) (lf 119861130453138) (lf 119861130453138)) (lf 16577781943) (lf 8265105198911463276568))) (node (node (node (lf 9740061028098951421956) (lf 136351119769646) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3020201997) (lf 1004418178241675324) (lf 3020201997) (lf 3020201997)) (node (lf 8389402717) (lf 8117513256112264724548) (lf 8389402717) (lf 8389402717)) (lf 8657969249)) (node (node (lf 12013723795) (lf 9298167937122211463254) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 972892981051457618) (lf 33539064487979) (lf 33539064487979)) (lf 7047274535) (lf 3522875)) (node (node (lf 14698111123) (lf 122610042732556) (lf 14698111123) (lf 14698111123)) (node (lf 14832722117) (lf 127550328438796) (lf 14832722117) (lf 14832722117)) (lf 16040714415) (lf 85771570872336)) (node (node (lf 96218610196615) (lf 122610042732580) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241853461) (lf 93462246801444) (lf 6241853461) (lf 6241853461)) (lf 136905641238745) (lf 1277980)))) (node (node (node (node (lf 155659) (lf 94569274638376) (lf 155659) (lf 155659)) (node (lf 57728185999399) (lf 1004423674323501094) (lf 57728185999399) (lf 57728185999399)) (node (lf 9076798002144061472918) (lf 1098986069003108388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16846119099)) (node (node (lf 909820593553129611) (lf 7896134307331279798330) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3020234769) (lf 990899682979577924) (lf 3020234769) (lf 3020234769)) (lf 1827031) (lf 3326217)) (node (node (lf 1237015) (lf 891817738707189768) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 1044956066809110620) (lf 16980091067) (lf 16980091067)) (lf 136905372803241) (lf 3244369)) (node (node (lf 990895282651873428) (lf 1004411578487455764) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8781650092016033906830) (lf 945859281344233484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515) (lf 7896134284241535614992))) (node (node (node (lf 4630618117) (lf 136350717116456) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580040) (lf 1004410480989077554) (lf 127554691580040) (lf 127554691580040)) (node (lf 136903762043033) (lf 7674728331454972461094) (lf 136903762043033) (lf 136903762043033)) (lf 139104664395965)) (node (node (lf 13892706443) (lf 131956428636256) (lf 13892706443) (lf 13892706443)) (node (lf 16308920467) (lf 1044943978019749958) (lf 16308920467) (lf 16308920467)) (lf 876645) (lf 3522845)) (node (node (lf 31337759285257) (lf 122605478772748) (lf 31337759285257) (lf 31337759285257)) (node (lf 15302434948) (lf 74770549080072) (lf 15302434948) (lf 15302434948)) (lf 15772246187) (lf 3162467)) (node (node (lf 1564823) (lf 1044957719029415956) (lf 1564823) (lf 1564823)) (node (lf 15101206673) (lf 1098959680723779604) (lf 15101206673) (lf 15101206673)) (lf 16980549861) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 123156845821996) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064430763) (lf 122609640030264) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9224371956933029675210) (lf 972888576092618808) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023663)) (node (node (lf 114358941237384) (lf 138553095848026) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407757334) (lf 945870277333106768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047258149) (lf 3244337)) (node (node (lf 972861642219094152) (lf 122608834625548) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1486246156383641610) (lf 81366276538380) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 1957999) (lf 3219847)) (node (node (lf 15100813465) (lf 122608834625572) (lf 15100813465) (lf 15100813465)) (node (lf 6241853523) (lf 7969939277134040809492) (lf 6241853523) (lf 6241853523)) (lf 66528306077785) (lf 9150593950447406153752))) (node (node (node (lf 84122371432581) (lf 136351119769646) (lf 84122371432581) (lf 84122371432581)) (node (lf 12617883818) (lf 1044940129527726140) (lf 12617883818) (lf 12617883818)) (node (lf 15101305051) (lf 8560262135479863541828) (lf 15101305051) (lf 15101305051)) (lf 17249018097)) (node (node (lf 14161436819) (lf 107764958093380) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 990907373118521426) (lf 103916399648939) (lf 103916399648939)) (lf 15638257863) (lf 3195205)) (node (node (lf 1286173) (lf 127556167467020) (lf 1286173) (lf 1286173)) (node (lf 1810641) (lf 93462246801420) (lf 1810641) (lf 1810641)) (lf 7584161873) (lf 94567664025616)) (node (node (lf 100617059360903) (lf 127556167467044) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852499013) (lf 103358120001572) (lf 7852499013) (lf 7852499013)) (lf 1153058410315284696) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 102265856147496) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 105014769418282) (lf 7046766629) (lf 7046766629)) (node (lf 8120901719) (lf 1044949469739221028) (lf 8120901719) (lf 8120901719)) (lf 14020102025499227619388)) (node (node (lf 9887652997285959254020) (lf 1785946) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369119578441187344) (lf 1044942872669577284) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 106390194929471084095537184) (lf 3326221)) (node (node (lf 10268893331) (lf 936823495659749384) (lf 10268893331) (lf 10268893331)) (node (lf 16980091053) (lf 1099005867393450088) (lf 16980091053) (lf 16980091053)) (lf 1117024664621465768) (lf 3277145)) (node (node (lf 778267) (lf 936830092729516052) (lf 778267) (lf 778267)) (node (lf 62127843434513) (lf 936856480001851404) (lf 62127843434513) (lf 62127843434513)) (lf 16846315699) (lf 85772107743256))) (node (node (node (lf 10000343173) (lf 100067101294636) (lf 10000343173) (lf 10000343173)) (node (lf 32438747488267) (lf 936853737799548978) (lf 32438747488267) (lf 32438747488267)) (node (lf 1117015867454570648) (lf 972870983906426922) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1007735)) (node (node (lf 1187857) (lf 117661569302606) (lf 1187857) (lf 1187857)) (node (lf 12685041813) (lf 936859779543466058) (lf 12685041813) (lf 12685041813)) (lf 942187) (lf 3522847)) (node (node (lf 84626873552489231146975240) (lf 105014500835340) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1468229559387742214) (lf 1044909887320260616) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 2072811) (lf 3285391)) (node (node (lf 8191210140627507527822) (lf 122606686879780) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 7674728321559367811092) (lf 1728595) (lf 1728595)) (lf 7986667575) (lf 119856968712216))) (node (node (node (lf 13356032135) (lf 9150593961442522431532) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 134153237332024) (lf 1417261) (lf 1417261)) (node (lf 9224371956382669815962) (lf 1098997064119550008) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958079)) (node (node (lf 3422724115) (lf 8043744299713359953998) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 1004421478118785104) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1908965) (lf 3277107)) (node (node (lf 3959660571) (lf 114362027737100) (lf 3959660571) (lf 3959660571)) (node (lf 15772278987) (lf 3758391308) (lf 15772278987) (lf 15772278987)) (lf 16175194347) (lf 3441021)) (node (node (lf 10773348923201055662084) (lf 114362027737124) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 6241804357) (lf 8560262109091584475156) (lf 6241804357) (lf 6241804357)) (lf 66527500640313) (lf 6862963500321660567580))) (node (node (node (lf 684626317392527492) (lf 119858981978166) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971431) (lf 909834889686761540) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853149) (lf 7969930297422576746566) (lf 14832853149) (lf 14832853149)) (lf 3162371)) (node (node (lf 1946329107) (lf 1004384089891045384) (lf 1946329107) (lf 1946329107)) (node (lf 138001260109995) (lf 1044957723190165586) (lf 138001260109995) (lf 138001260109995)) (lf 16577781959) (lf 3162439)) (node (node (lf 85835946946058649289785356) (lf 134148203995148) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 44535523139655) (lf 846774590507466764) (lf 44535523139655) (lf 44535523139655)) (lf 132507192074449) (lf 95667175669776)) (node (node (lf 1035923583082487942) (lf 134155384815652) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1761367) (lf 134148203675684) (lf 1761367) (lf 1761367)) (lf 2056315) (lf 123155772080156)))) (node (node (node (node (lf 80273610948740) (lf 123156577386536) (lf 80273610948740) (lf 80273610948740)) (node (lf 3825541129) (lf 936853737262678058) (lf 3825541129) (lf 3825541129)) (node (lf 66526426882073) (lf 990910671452045348) (lf 66526426882073) (lf 66526426882073)) (lf 16980599029)) (node (node (lf 1140973575) (lf 2064508) (lf 1140973575) (lf 1140973575)) (node (lf 1378164162030911539) (lf 1099000917779185732) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 141302345441489) (lf 3408153)) (node (node (lf 12282159251) (lf 990866691188293640) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 74770548883464) (lf 516155) (lf 516155)) (lf 1958123) (lf 3318163)) (node (node (lf 1319055) (lf 972882532805312532) (lf 1319055) (lf 1319055)) (node (lf 1513271052884099088) (lf 990910671452045324) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8389599349) (lf 92369177608216))) (node (node (node (lf 1105927) (lf 1409068) (lf 1105927) (lf 1105927)) (node (lf 96218878664843) (lf 972882534818578482) (lf 96218878664843) (lf 96218878664843)) (node (lf 1794139) (lf 7969903260431649685546) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 1140957193) (lf 136353267253326) (lf 1140957193) (lf 1140957193)) (node (lf 12617924756) (lf 1004421477716131914) (lf 12617924756) (lf 12617924756)) (lf 1990885) (lf 3260709)) (node (node (lf 84122774184073) (lf 105015306240012) (lf 84122774184073) (lf 84122774184073)) (node (lf 126458200178887) (lf 936823494652919816) (lf 126458200178887) (lf 126458200178887)) (lf 1974501) (lf 3277173)) (node (node (lf 6509830173) (lf 105015977410596) (lf 6509830173) (lf 6509830173)) (node (lf 133605361377491) (lf 8560172037099036901396) (lf 133605361377491) (lf 133605361377491)) (lf 16712130743) (lf 138548666662936))) (node (node (node (lf 79790579942186610048679940) (lf 1425454) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538124898341) (lf 1004410481660166204) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332555816989) (lf 8117504248913009967172) (lf 53332555816989) (lf 53332555816989)) (lf 8658067569)) (node (node (lf 10134659219) (lf 8265123247394833252438) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 1044949475577888848) (lf 31339772715033) (lf 31339772715033)) (lf 1876165) (lf 3359035)) (node (node (lf 10537361547) (lf 115455096930316) (lf 10537361547) (lf 10537361547)) (node (lf 120410416439435) (lf 111055640756236) (lf 120410416439435) (lf 120410416439435)) (lf 16040943823) (lf 3383707)) (node (node (lf 10847144912193109426215) (lf 115455096930340) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5570600981) (lf 9003056024455457079316) (lf 5570600981) (lf 5570600981)) (lf 136905775554777) (lf 9297933718055750565916))) (node (node (node (lf 756688309946753156) (lf 138550679928886) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1071961176664260750) (lf 936856481008582724) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1135030266232520860) (lf 9002983999846767853648) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3285391)) (node (node (lf 86321931657363) (lf 860280996443275272) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227823600260169882) (lf 990910671653404760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1908841) (lf 3162443)) (node (node (lf 103914386186389) (lf 1004393986301149204) (lf 103914386186389) (lf 103914386186389)) (node (lf 131405532717255) (lf 118753161838604) (lf 131405532717255) (lf 131405532717255)) (lf 141303419314385) (lf 123154966773776)) (node (node (lf 2751782949) (lf 882810541465698342) (lf 2751782949) (lf 2751782949)) (node (lf 135804250415315) (lf 936852081955274788) (lf 135804250415315) (lf 135804250415315)) (lf 16980599027) (lf 8043708243428550230044))))) (node (node (node (node (node (lf 155653) (lf 8855446047466539712540) (lf 155653) (lf 155653)) (node (lf 2751782921) (lf 936853736994242598) (lf 2751782921) (lf 2751782921)) (node (lf 9076798002144061571270) (lf 936856480001851428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846315707)) (node (node (lf 11476787339) (lf 123157785346106) (lf 11476787339) (lf 11476787339)) (node (lf 3154452497) (lf 972885284470063172) (lf 3154452497) (lf 3154452497)) (node (lf 778319) (lf 9003056058540317540434) (lf 778319) (lf 778319)) (lf 3211529)) (node (node (lf 10268876933) (lf 882810539452432392) (lf 10268876933) (lf 10268876933)) (node (lf 68723570745373) (lf 1098997069152944216) (lf 68723570745373) (lf 68723570745373)) (lf 136904835915945) (lf 3457359)) (node (node (lf 846764701413228692) (lf 882786897200971796) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8191291231262545068174) (lf 891816085010481164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577896691) (lf 119856431841296))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (node (lf 11342758024) (lf 1004423674591936554) (lf 11342758024) (lf 11342758024)) (node (lf 12691900407449987498008) (lf 8117333095634495160358) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 17249050813)) (node (node (lf 11745239183) (lf 123159664394326) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 1004421477447696454) (lf 16308953267) (lf 16308953267)) (lf 9445746397716005126304) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 1099000913752653832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564847) (lf 7674512142180183867400) (lf 1564847) (lf 1564847)) (lf 16040943787) (lf 3490145)) (node (node (lf 1564827) (lf 1004423673115541524) (lf 1564827) (lf 1564827)) (node (lf 123709085573265) (lf 945837291111481364) (lf 123709085573265) (lf 123709085573265)) (lf 139104933028069) (lf 9150359763266782461976))) (node (node (node (lf 10134560903) (lf 136350985551916) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 122608700391480) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139091) (lf 936856480001851448) (lf 138003542139091) (lf 138003542139091)) (lf 2056431)) (node (node (lf 114909770817673) (lf 123159932829786) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499191) (lf 1098989367538212938) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 3162411)) (node (node (lf 720660063086346376) (lf 122608700391436) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (lf 1876141) (lf 3449251)) (node (node (lf 10805813393) (lf 122608700391460) (lf 10805813393) (lf 10805813393)) (node (lf 133055269986450) (lf 7969930269934786052116) (lf 133055269986450) (lf 133055269986450)) (lf 16577650871) (lf 9150548914451132366872))) (node (node (node (lf 84122371432583) (lf 138550143057966) (lf 84122371432583) (lf 84122371432583)) (node (lf 4094009357) (lf 972882535489667132) (lf 4094009357) (lf 4094009357)) (node (lf 6510321693) (lf 8560235113882099269700) (lf 6510321693) (lf 6510321693)) (lf 17249050873)) (node (node (lf 14161207443) (lf 8855446081551400173658) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 972892974609006674) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6912794663) (lf 3350935)) (node (node (lf 12550627467) (lf 120959097602060) (lf 12550627467) (lf 12550627467)) (node (lf 1663173) (lf 134148203511820) (lf 1663173) (lf 1663173)) (lf 8855513644349823500462) (lf 92368640737296)) (node (node (lf 127005338443943) (lf 120959097602084) (lf 127005338443943) (lf 127005338443943)) (node (lf 7852466245) (lf 846770192460890148) (lf 7852466245) (lf 7852466245)) (lf 141303956185305) (lf 113260167282716)))) (node (node (node (node (lf 1161938600137375748) (lf 95668786282536) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727112241161) (lf 1099000915765919782) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076798001593970114710) (lf 936857579513495588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298289549712696230074)) (node (node (lf 9887580933094851559428) (lf 8265105217603160948794) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583670313) (lf 990899676537126980) (lf 7583670313) (lf 7583670313)) (lf 1827023) (lf 3178765)) (node (node (lf 3691192343) (lf 1004411577682149384) (lf 3691192343) (lf 3691192343)) (node (lf 103916399599773) (lf 1044957723861254236) (lf 103916399599773) (lf 103916399599773)) (lf 1117024664621465828) (lf 3293521)) (node (node (lf 990895282853224596) (lf 909808494965243924) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1712209) (lf 990895278289027084) (lf 1712209) (lf 1712209)) (lf 16577880275) (lf 8855364976076177129488))) (node (node (node (lf 2483200005) (lf 138549740404776) (lf 2483200005) (lf 2483200005)) (node (lf 15570641032) (lf 891817741525762098) (lf 15570641032) (lf 15570641032)) (node (lf 136904298930329) (lf 7969885243834116915238) (lf 136904298930329) (lf 136904298930329)) (lf 16980353213)) (node (node (lf 11745222791) (lf 138553498501216) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 1044943972181205062) (lf 133603213631667) (lf 133603213631667)) (lf 942181) (lf 3359007)) (node (node (lf 48929945329673) (lf 12818087948) (lf 48929945329673) (lf 48929945329673)) (node (lf 1468229559387799623) (lf 846751500763168776) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16980517099) (lf 3178857)) (node (node (lf 1826967) (lf 1098983322371915796) (lf 1826967) (lf 1826967)) (node (lf 16174948497) (lf 9002758786880050085908) (lf 16174948497) (lf 16174948497)) (lf 1135043461982863588) (lf 102264782405656))) (node (node (node (lf 13355835527) (lf 131952938975276) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981860438154) (lf 118760074313784) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8191345281055680184474) (lf 972891874627551288) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2023647)) (node (node (lf 114359947894926) (lf 131956428636256) (lf 114359947894926) (lf 114359947894926)) (node (lf 100617327796375) (lf 1004418179583852624) (lf 100617327796375) (lf 100617327796375)) (lf 7852564549) (lf 3162419)) (node (node (lf 972865490711134344) (lf 111063492804620) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1486246157188947978) (lf 1098959680723648524) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 7584211023) (lf 3375485)) (node (node (lf 15100813457) (lf 111063492804644) (lf 15100813457) (lf 15100813457)) (node (lf 5973368901) (lf 8117513229723985657876) (lf 5973368901) (lf 5973368901)) (lf 66528306077753) (lf 9298167903037351002136))) (node (node (node (lf 92918464454789) (lf 138550143057966) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 891820491177246788) (lf 1433647) (lf 1433647)) (node (lf 139103322218715) (lf 9002983993249698086980) (lf 139103322218715) (lf 139103322218715)) (lf 17249018081)) (node (node (lf 7748434236364146507923) (lf 105012487356424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 1004423677276291154) (lf 103916399583387) (lf 103916399583387)) (lf 15638257831) (lf 3227973)) (node (node (lf 33537050976269) (lf 127550328922124) (lf 33537050976269) (lf 33537050976269)) (node (lf 1810629) (lf 846770192460890124) (lf 1810629) (lf 1810629)) (lf 13577380161132323209296) (lf 94567664025616)) (node (node (lf 127005875364007) (lf 127550328922148) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241689621) (lf 114354578456612) (lf 6241689621) (lf 6241689621)) (lf 1121531563521933528) (lf 131951865233436)))) (node (node (node (node (lf 1138823) (lf 102265856147496) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 882810541734133802) (lf 31338833158153) (lf 31338833158153)) (node (lf 5973401625) (lf 1098992666072973348) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672658288700)) (node (node (lf 9887652997286160605188) (lf 1835104) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1466419) (lf 1044957722250641476) (lf 1466419) (lf 1466419)) (lf 106390194929471084095471648) (lf 3277077)) (node (node (lf 10268893319) (lf 1004418174752014344) (lf 10268893319) (lf 10268893319)) (node (lf 16980091037) (lf 666607512983797768) (lf 16980091037) (lf 16980091037)) (lf 1117024664621449384) (lf 3359067)) (node (node (lf 86441664369572614215221262) (lf 1004417076045676564) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 990899676335603724) (lf 62128917192721) (lf 62128917192721)) (lf 16309182643) (lf 8043483061248158040088))) (node (node (node (lf 13221568645) (lf 100067101294636) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783114616842) (lf 936846585403932722) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 136354006220952) (lf 990885382684344362) (lf 136354006220952) (lf 136354006220952)) (lf 1007711)) (node (node (lf 9346855575561) (lf 119860592590926) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220147) (lf 1004418179181199434) (lf 16443220147) (lf 16443220147)) (lf 1594336947366314084) (lf 3178789)) (node (node (lf 84628054144109948558278664) (lf 91265840758796) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12027736550504854511622) (lf 747672308692598792) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16980467885) (lf 3457393)) (node (node (lf 1318945) (lf 122606955348004) (lf 1318945) (lf 1318945)) (node (lf 6107619411) (lf 7748515297854340235284) (lf 6107619411) (lf 6107619411)) (lf 16712130803) (lf 123155503644696))) (node (node (node (lf 7305658333200028598407) (lf 9298167914032467279916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020251173) (lf 134155384815672) (lf 3020251173) (lf 3020251173)) (node (lf 1810525) (lf 7674737355146901635140) (lf 1810525) (lf 1810525)) (lf 9445859000902036996286)) (node (node (lf 5570207763) (lf 8265105228598277226574) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161174) (lf 990906280049344592) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16443580645) (lf 3309875)) (node (node (lf 6107144219) (lf 114355585286156) (lf 6107144219) (lf 6107144219)) (node (lf 13893197963) (lf 103358119837708) (lf 13893197963) (lf 13893197963)) (lf 16175194343) (lf 3506557)) (node (node (lf 1315106069458231300) (lf 114355585286180) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7852499027) (lf 9002983966861419020308) (lf 7852499027) (lf 7852499027)) (lf 113643749955258445950812216) (lf 94568469331996))) (node (node (node (lf 756683911430455428) (lf 123157516910646) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971407) (lf 909834883244310596) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980386013) (lf 7969930299621600002122) (lf 16980386013) (lf 16980386013)) (lf 3187075)) (node (node (lf 15944596496389) (lf 105012487553032) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150620029098) (lf 1098993770618060882) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16577781927) (lf 3211591)) (node (node (lf 85837127537679366701088780) (lf 134155384815628) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 100949364644900102929465358) (lf 103358120001548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17248952553) (lf 100065222246416)) (node (node (lf 1035927981128999046) (lf 860280998456541222) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 48934106587207) (lf 882808885621522468) (lf 48934106587207) (lf 48934106587207)) (lf 8389615707) (lf 131951865233436)))) (node (node (node (node (lf 1089541) (lf 131952670539816) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 936842187357421610) (lf 7046897705) (lf 7046897705)) (node (lf 8120967257) (lf 1044953867785797668) (lf 8120967257) (lf 8120967257)) (lf 16980599005)) (node (node (lf 5301739535) (lf 117661569302606) (lf 5301739535) (lf 5301739535)) (node (lf 1378164161762451474) (lf 909835989198389318) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 141302345441441) (lf 3424537)) (node (node (lf 14429642899) (lf 1004423672310235144) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 846751500762972168) (lf 516151) (lf 516151)) (lf 2056427) (lf 3375457)) (node (node (lf 1564833) (lf 972858889748545556) (lf 1564833) (lf 1564833)) (node (lf 12396716473473078771728) (lf 1098999263142838284) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 13724936103172250681444) (lf 92369177608216))) (node (node (node (lf 2617319431) (lf 113261241024556) (lf 2617319431) (lf 2617319431)) (node (lf 129204361732267) (lf 1004423675128807474) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133398278219) (lf 7969930282029413957674) (lf 51133398278219) (lf 51133398278219)) (lf 2105583)) (node (node (lf 44531361882121) (lf 138552290541646) (lf 44531361882121) (lf 44531361882121)) (node (lf 16376103090) (lf 990902975072010314) (lf 16376103090) (lf 16376103090)) (lf 1925351) (lf 3309861)) (node (node (lf 119307280507017) (lf 12818251788) (lf 119307280507017) (lf 119307280507017)) (node (lf 117661570228358) (lf 972852292208754696) (lf 117661570228358) (lf 117661570228358)) (lf 2072817) (lf 3252619)) (node (node (lf 2214797329) (lf 103360468844580) (lf 2214797329) (lf 2214797329)) (node (lf 120410953375891) (lf 9002893894868871446548) (lf 120410953375891) (lf 120410953375891)) (lf 16577880279) (lf 117657945423896))) (node (node (node (lf 9739988966106397196292) (lf 119858445107246) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 909830485197799484) (lf 24741897609229) (lf 24741897609229)) (node (lf 8389369947) (lf 8560226106682844512324) (lf 8389369947) (lf 8389369947)) (lf 8658067553)) (node (node (lf 10403094675) (lf 9150566962934502342742) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 1044949469739343952) (lf 66524279136297) (lf 66524279136297)) (lf 16443547845) (lf 3440955)) (node (node (lf 12550643867) (lf 122609640030220) (lf 12550643867) (lf 12550643867)) (node (lf 1053962173398212746) (lf 114354578292748) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16040943791) (lf 3473791)) (node (node (lf 10847144907794660253702) (lf 122609640030244) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7852417045) (lf 91263223513124) (lf 7852417045) (lf 7852417045)) (lf 136905775456473) (lf 95667980976156))) (node (node (node (lf 1138699) (lf 117659958689846) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 1004417079266902084) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826911) (lf 9003002014245277368400) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 10268876947) (lf 860285394489851912) (lf 10268876947) (lf 10268876947)) (node (lf 1548349) (lf 1004423677678944344) (lf 1548349) (lf 1548349)) (lf 13282196226605860044900) (lf 3195211)) (node (node (lf 121506572230805) (lf 1004400583371014164) (lf 121506572230805) (lf 121506572230805)) (node (lf 113813078204559) (lf 120952453529612) (lf 113813078204559) (lf 113813078204559)) (lf 1153054011731804368) (lf 131951059927056)) (node (node (lf 31338833174565) (lf 882796792805621798) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311441748119) (lf 972880879511109668) (lf 119311441748119) (lf 119311441748119)) (lf 16980599019) (lf 8265069172313467502620))))) (node (node (node (node (node (lf 90119) (lf 9298167905236374257692) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 1004418176765280294) (lf 7046766631) (lf 7046766631)) (node (lf 8191327264458147414166) (lf 945863679390810148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846250203)) (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (node (lf 7583686697) (lf 972885278027612228) (lf 7583686697) (lf 7583686697)) (node (lf 1843423) (lf 8560280160873489334360) (lf 1843423) (lf 1843423)) (lf 3227913)) (node (node (lf 10537312389) (lf 882780300131205128) (lf 10537312389) (lf 10537312389)) (node (lf 12685107373) (lf 1099000919121363032) (lf 12685107373) (lf 12685107373)) (lf 132506789388457) (lf 3178833)) (node (node (lf 990879889489084564) (lf 1004410478975811604) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8781650092566125297806) (lf 909830483788398604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846332147) (lf 123154966773776))) (node (node (node (lf 1409392645) (lf 123156577386536) (lf 1409392645) (lf 1409392645)) (node (lf 15570641062) (lf 1044940128319766570) (lf 15570641062) (lf 15570641062)) (node (lf 136904298930391) (lf 972868784883171366) (lf 136904298930391) (lf 136904298930391)) (lf 16980549853)) (node (node (lf 13892722831) (lf 123159932829786) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 990900776048754758) (lf 12550824083) (lf 12550824083)) (lf 9445746397715736690848) (lf 3440925)) (node (node (lf 1253401) (lf 105013292728332) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 9002677715489687502856) (lf 1613893) (lf 1613893)) (lf 16846250187) (lf 3514795)) (node (node (lf 1826971) (lf 1044940126843371540) (lf 1826971) (lf 1826971)) (node (lf 132505178595473) (lf 972858889278357524) (lf 132505178595473) (lf 132505178595473)) (lf 16980582645) (lf 7600842268271616311320))) (node (node (node (lf 11208302727) (lf 138550008840236) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 108864469516344) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510733439131) (lf 972885277557686328) (lf 121510733439131) (lf 121510733439131)) (lf 2056415)) (node (node (lf 87970662170760) (lf 131956025983066) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772796967) (lf 1099000918181838922) (lf 31339772796967) (lf 31339772796967)) (lf 7852597349) (lf 3195179)) (node (node (lf 7969714099905612644488) (lf 108864469516300) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1486246157188972619) (lf 7969930263337716285448) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 2072749) (lf 3506553)) (node (node (lf 15100813469) (lf 108864469516324) (lf 15100813469) (lf 15100813469)) (node (lf 133055538421906) (lf 8117504222524730900500) (lf 133055538421906) (lf 133055538421906)) (lf 2039929) (lf 8265123213309972791320))) (node (node (node (lf 92918464454791) (lf 123156980039726) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124849165) (lf 990895278490615868) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725987057693) (lf 9002956971651933814852) (lf 68725987057693) (lf 68725987057693)) (lf 17249050865)) (node (node (lf 12013756563) (lf 9150593986731289870426) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1004421478253002834) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040927463) (lf 3547567)) (node (node (lf 14698111115) (lf 120952655151116) (lf 14698111115) (lf 14698111115)) (node (lf 1810635) (lf 846767993437601804) (lf 1810635) (lf 1810635)) (lf 1974385) (lf 92368640737296)) (node (node (lf 100616656707719) (lf 120952655151140) (lf 100616656707719) (lf 100616656707719)) (node (lf 5973254165) (lf 936842186350477348) (lf 5973254165) (lf 5973254165)) (lf 9445854497302812360920) (lf 117658213859356)))) (node (node (node (node (lf 1106053) (lf 95668786282536) (lf 1106053) (lf 1106053)) (node (lf 3825541157) (lf 860285396771553322) (lf 3825541157) (lf 3825541157)) (node (lf 1777753) (lf 945870276460675108) (lf 1777753) (lf 1777753)) (lf 68727329235005)) (node (node (lf 9887652990688889487364) (lf 1687630) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583670289) (lf 1004423676336767044) (lf 7583670289) (lf 7583670289)) (lf 1843297) (lf 3244301)) (node (node (lf 5838675991) (lf 909832137216704520) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 1099000919389798492) (lf 139100906021021) (lf 139100906021021)) (lf 1080992019110461608) (lf 3408215)) (node (node (lf 778273) (lf 1004413777510744084) (lf 778273) (lf 778273)) (node (lf 62128917192783) (lf 1044938474622779404) (lf 62128917192783) (lf 62128917192783)) (lf 16577880243) (lf 8855401004873196158992))) (node (node (node (lf 4630683653) (lf 6862972516317008347180) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1004411580500721714) (lf 1400875) (lf 1400875)) (node (lf 136354476007638) (lf 7969930279830390702118) (lf 136354476007638) (lf 136354476007638)) (lf 9445872513900345000124)) (node (node (lf 13892706439) (lf 136355548954736) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 1099000917913403462) (lf 133603213598867) (lf 133603213598867)) (lf 876647) (lf 3440927)) (node (node (lf 48932092846101) (lf 6375637004) (lf 48932092846101) (lf 48932092846101)) (node (lf 1468220762757849094) (lf 936823494652755976) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1974507) (lf 3211625)) (node (node (lf 1564815) (lf 1099000914557960212) (lf 1564815) (lf 1564815)) (node (lf 132506252353681) (lf 936830091722686484) (lf 132506252353681) (lf 132506252353681)) (lf 8121147479) (lf 1245208))) (node (node (node (lf 11208417415) (lf 8265123224305089069100) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578930204810) (lf 122610042732600) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 9224371956933029675162) (lf 990910671452045368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023615)) (node (node (lf 114359947894920) (lf 136354475212896) (lf 114359947894920) (lf 114359947894920)) (node (lf 135801968418983) (lf 972891881539829840) (lf 135801968418983) (lf 135801968418983)) (lf 7852564517) (lf 3195187)) (node (node (lf 972865490711117960) (lf 111057050353676) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12175328519692063694858) (lf 91262015537164) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 7584210991) (lf 3391869)) (node (node (lf 1315075283132653572) (lf 111057050353700) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 7852466259) (lf 9002956945263654748180) (lf 7852466259) (lf 7852466259)) (lf 66528305946681) (lf 92369446043676))) (node (node (node (lf 92919001325701) (lf 102266795671606) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154468903) (lf 891820484734795844) (lf 3154468903) (lf 3154468903)) (node (lf 123709890977949) (lf 9003002007648207601732) (lf 123709890977949) (lf 123709890977949)) (lf 17248952545)) (node (node (lf 1220629) (lf 860268901815189512) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 1044950575089516626) (lf 138001394393259) (lf 138001394393259)) (lf 16040911047) (lf 3293509)) (node (node (lf 51129237020685) (lf 127558314950668) (lf 51129237020685) (lf 51129237020685)) (node (lf 120960239354052) (lf 936842186350477324) (lf 120960239354052) (lf 120960239354052)) (lf 16175194345) (lf 7600833256674315042832)) (node (node (lf 819750800968704134) (lf 134153237332004) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7852498965) (lf 118753161838628) (lf 7852498965) (lf 7852498965)) (lf 1153058410315186392) (lf 113260167282716)))) (node (node (node (node (lf 1204359) (lf 1376296) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 1004410480452206634) (lf 57728185999397) (lf 57728185999397)) (node (lf 66526963769431) (lf 990907372917112868) (lf 66526963769431) (lf 66526963769431)) (lf 14020102025499227422780)) (node (node (lf 1171471) (lf 1966192) (lf 1171471) (lf 1171471)) (node (lf 32439284424723) (lf 1098986074036666436) (lf 32439284424723) (lf 32439284424723)) (lf 106390194929471083827036192) (lf 3326229)) (node (node (lf 12282175639) (lf 972882532000006152) (lf 12282175639) (lf 12282175639)) (node (lf 1135011022429847708) (lf 74769206706184) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 1925227) (lf 3391835)) (node (node (lf 1319067) (lf 945860935041040404) (lf 1319067) (lf 1319067)) (node (lf 1513271053890756686) (lf 972891874627551244) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9224480056519836713138) (lf 8264843990133075312664))) (node (node (node (lf 13221666949) (lf 9150404810258172526636) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380184383498) (lf 1004417078058942514) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1117015867454570648) (lf 7674728333653995716650) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 115457138689183988937637950)) (node (node (lf 1140973581) (lf 123159127523406) (lf 1140973581) (lf 1140973581)) (node (lf 16443138197) (lf 972888583004946506) (lf 16443138197) (lf 16443138197)) (lf 1892581) (lf 3195173)) (node (node (lf 84628054252200188107210772) (lf 122606686879756) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127008023109831) (lf 846751500763332616) (lf 127008023109831) (lf 127008023109831)) (lf 1925293) (lf 3482023)) (node (node (lf 2214830105) (lf 12818251812) (lf 2214830105) (lf 2214830105)) (node (lf 7718264915) (lf 7969876226739257507860) (lf 7718264915) (lf 7718264915)) (lf 16712130791) (lf 131951596797976))) (node (node (node (lf 1122313) (lf 100067235512366) (lf 1122313) (lf 1122313)) (node (lf 4094009387) (lf 882810542942093372) (lf 4094009387) (lf 4094009387)) (node (lf 6510321755) (lf 7748569367438147846212) (lf 6510321755) (lf 6510321755)) (lf 2105473)) (node (node (lf 3422773267) (lf 9298122896727891165262) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974220062870) (lf 990906273606893648) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15638241477) (lf 3424567)) (node (node (lf 6107389979) (lf 122609505796108) (lf 6107389979) (lf 6107389979)) (node (lf 14698504331) (lf 107756703219724) (lf 14698504331) (lf 14698504331)) (lf 16175194319) (lf 3539325)) (node (node (lf 1315106069726666756) (lf 122609505796132) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 6241804309) (lf 8560280123490093989908) (lf 6241804309) (lf 6241804309)) (lf 113643749955258445145505848) (lf 8043555121041219354652))) (node (node (node (lf 756688309476966532) (lf 131953610063926) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780147877691534) (lf 1004413780731969604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101304989) (lf 8117513262709334491216) (lf 15101304989) (lf 15101304989)) (lf 3219847)) (node (node (lf 1946361877) (lf 122604673597448) (lf 1946361877) (lf 1946361877)) (node (lf 9224227824150620029082) (lf 1099000918718709842) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15503777959) (lf 3227975)) (node (node (lf 85837127663781805736280084) (lf 105013292859412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912858300615) (lf 107756703383564) (lf 114912858300615) (lf 114912858300615)) (lf 16175145169) (lf 102264245534736)) (node (node (lf 1035927981531652230) (lf 105014500982822) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 103367511432038939215151126) (lf 891816085010481188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389615675) (lf 138548935098396)))) (node (node (node (node (lf 872488965) (lf 136350717116456) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 1004418177033715754) (lf 7046766601) (lf 7046766601)) (node (lf 6510288921) (lf 1098997064119549988) (lf 6510288921) (lf 6510288921)) (lf 16980598973)) (node (node (lf 5301985295) (lf 123159127523406) (lf 5301985295) (lf 5301985295)) (node (lf 1378164162030886930) (lf 936857586962661446) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 9445746397716005191888) (lf 3490073)) (node (node (lf 12282159239) (lf 1044940126038065160) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 882780298318807048) (lf 516143) (lf 516143)) (lf 1925323) (lf 3408225)) (node (node (lf 1826977) (lf 1004421474092253204) (lf 1826977) (lf 1826977)) (node (lf 15101206735) (lf 1099005860212703244) (lf 15101206735) (lf 15101206735)) (lf 139104933028083) (lf 94568200896536))) (node (node (node (lf 4764803079) (lf 119858310889516) (lf 4764803079) (lf 4764803079)) (node (lf 102815948431499) (lf 1099000916571226162) (lf 102815948431499) (lf 102815948431499)) (node (lf 104576584825608357357961242) (lf 8117540263416377835562) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105567)) (node (node (lf 5435957261) (lf 119861129461846) (lf 5435957261) (lf 5435957261)) (node (lf 16376021140) (lf 1004423676739420234) (lf 16376021140) (lf 16376021140)) (lf 1990887) (lf 3326245)) (node (node (lf 88520954912905) (lf 6375800844) (lf 88520954912905) (lf 88520954912905)) (node (lf 126457663250566) (lf 990866690986672136) (lf 126457663250566) (lf 126457663250566)) (lf 1974445) (lf 3375481)) (node (node (lf 6509830169) (lf 122608163455012) (lf 6509830169) (lf 6509830169)) (node (lf 133605092909203) (lf 9002902902068126203924) (lf 133605092909203) (lf 133605092909203)) (lf 16577880247) (lf 123155503644696))) (node (node (node (lf 9740061023700435124228) (lf 123156980039726) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538124898317) (lf 936853738470637628) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241869853) (lf 9002947964452679057476) (lf 6241869853) (lf 6241869853)) (lf 8658034801)) (node (node (lf 12013707411) (lf 9298140915524447191126) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 1098992666073096272) (lf 66524279136281) (lf 66524279136281)) (lf 1892455) (lf 3473723)) (node (node (lf 14698127515) (lf 118760074313740) (lf 14698127515) (lf 14698127515)) (node (lf 14027415749) (lf 118753161674764) (lf 14027415749) (lf 14027415749)) (lf 16040911055) (lf 3506559)) (node (node (lf 10847144912192706764806) (lf 118760074313764) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6241853509) (lf 846767993437601828) (lf 6241853509) (lf 6241853509)) (lf 141303956283625) (lf 100066027552796))) (node (node (node (lf 2885787659) (lf 119858981978166) (lf 2885787659) (lf 2885787659)) (node (lf 3154485289) (lf 945863686705791044) (lf 3154485289) (lf 3154485289)) (node (lf 794719) (lf 8117540285406610391122) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 10537312403) (lf 105012487716872) (lf 10537312403) (lf 10537312403)) (node (lf 33539064438813) (lf 1044953873624399960) (lf 33539064438813) (lf 33539064438813)) (lf 13282160193960349040680) (lf 3244363)) (node (node (lf 103914654638229) (lf 105013293023252) (lf 103914654638229) (lf 103914654638229)) (node (lf 131405532717199) (lf 127550328602636) (lf 131405532717199) (lf 131405532717199)) (lf 1990771) (lf 136349106503696)) (node (node (lf 22542605918217) (lf 1004410480183771174) (lf 22542605918217) (lf 22542605918217)) (node (lf 135804250415303) (lf 990895278289027108) (lf 135804250415303) (lf 135804250415303)) (lf 16980599003) (lf 8265105201110486532124))))))
set_option maxRecDepth 524288 in
private def p22372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ac1e047b98ab232a23afc56319511d7630b875b8e661c7a3acc47709491d46021804503651ace0ca86b28e9f119c24947298ab209e2371c6e30e511d2e3e188e68e930c9467c473d976e349239dc66119d51cde2448d388e4f120469845fd8bfa336216ec2dd0f71053e148814e8d9b1464366471b833a32ba373c02d19711b962658cc2892b11fc24a42cb863a0b2a220c48108810dd624283748d5f1b9c35746e38dce1b8a350c6e70d41065639381948d531c9c354469f8e4e1a7a006c6e500191afe37286be8d271b94349468b8dca1a2a33ec71b0cf91c3638d870c8d231c6c34847358e6e1cd2382c7370e091cce3a8874e8e2f1d4438b46b18eb61ac2340c75b0d011c563ad87148e571ccc39d47138e661c4a385c73d0e151bfe39e86fe8d971cf4365468f8e7a1a3a384c74b0e1112d63a484b48ce71d2433946378eba18da359c75f0c6d1ac63ac8636896b1cac25a41958d620652357c6b303291ab635781948d031ab40ca400d8d02003233ec67d001919e633c800c8ce719cc00642e986360ba2172c31b05c90b9e18d82e6887f120421f43f789060fda249c47f092533ce2458cf297530c845d44cf18a3233c21e4c595079101ee192807a9aa3135c1954279864a09e21c5c48d0715112e244844a870b12341c24383891a0e0a1c4c48d07110b4e19182d285af0c8c16b42d986460b6217dc32105f50bd619082f4881b122c206440b8916102a204c48b08110b4619182d085ab0c8c16a440589161012203c48b080d128e24384a288a71224229444f8912113a226c4890899114624484508943121c250449f890e127a252c487094932de2458cb6997f0c8c65f4d4f8ab215f26a6c1370e8b1c8434ec7450d3909ee0f781f509e209ea36bc7450dad352e0ae81849a9313d427685e89a8f14b429c84c29a8b014c27b83429a8702b4054801a9a830c8c2dd811705a92f2e145828d0ef92ede5db83cf07d20f945da4bb797960f741ec8bb697972f2c1f88c609a7f1ebc43882db102d34f619280a500f534ee1ee8c6298cb0fc41ee8c649a73059c05081b29a6f134c2884d358cc210742328d271a6706ec39481770d571b9c3554d3182ae17e41da843e974b07240a24ba1974a301c5d083d71811125e23f84969a5f00d41954d2d8916121c2174c6b89da14423e1c421083a104c3e14bd398d62f4c1f68c869a5715542a984c29a531c843a1c7450e85349e23f81bb08ca124a16ec2dd0f360b7c40842dd85c20b743d44d25977a31b41e88c669a3f2f6463783db190521e62ca8d1e8f7321e43dc4d2382b60612690c9af15ee0f6c54d4d1f81d60f1217bc32105ed34760cb81a1028921e640f82db10f1346e0cf81ad0289239e3e288e7076a238268cc0e1078d345e6868d109a2b122c24384329a270ac400d824502ca0be2688c04703e9343e244848b0781343627a84f10ca9342e0e181449a1303841e24ba98c020bda5d2cd09174a0f4c5d44d0987da0f6c60b4cd98cce3362683c7310d131c6c3444d0583920532681c4eb067d07c627681f0861f071418784791a010be619082f89a0305740c44cff8a5602241274cfd838a033213ec32504f933ee264850099f309e467bc5610aba130a58dc0bf01822c6a67ac6430c7217ba679c1190811051e0cb81a1028d33c604182368ddf1c6c37746978dca1a5a677c4bd097e1832648c4f7192133b626984ed0bf533ae20e849299d302940664ce78bf6199432a46cd810608d2067c7490d99032e067819b0195053e14387708297052c0cc814e879303ac1e442c9863a0b2202ec02506520174672c67f0dd5338e012832899c31c7c352c7510d49337e08c814c8bf717f42fd84c2870f1234058838699bb029406547258e4e1c9266dc3210c1233662a98654831b1224190860b0ca9062e0c581970319335e26581d499ab1394020833299a7074c668c05f0d0b1adc33fc74b0d0917c633f84d318a117b62f8863b0bd9333e10c81d4999b087c59e4cc78432074a661c21304aa074a33fc4c509b6311c66686ef0cfe1af45f78cc719853336194802b16f5332e05980729993084c5f74cc797de00c426d8c46998b09bc6194cc384260752660c21303a532fe2e2812305a91bee37d87490dd132f605d8b3c827f04fc09d81b2997715d42b786549973133c0eb4cb78b8a048c20446958d761ccc34a4cb58df61d243464cb38bb2177c32a4cb18d3e1c9c3a34caf8336066413e864b05ad01ee2ac827c80f301ec0078078894f121c2534cad8a1a32ae2ee85e50ca932760028ca481b7037406d81b28d83327436043878ac60e1a654c32504f5329e2468563071532962c0829c994712341c346f38e921bea33ac6750de5328600084e303b9327e3798c9d8e921cb2362c7490d891cbe37a86fc8da704640d946778cee1cba33dc67b0da51bd633b86f48d871d2c3614277864a09da64dc6c30e961b1a368c7490d811b26368873d0d91326608e81210035325e08f811b0035325608a81130035324e269857c9923014c0fa46db8db61d6c3a64b7d80ce01b400d47c5883e107420887c4967f2df405d8b3e991f06640d08188991b066c0d18188991712fc15681f69647012c02781b291cf239c20e841311b5239e473841111b92c566458b15003e008c5a54b1599162c8c0148b1499170084013802d162d) (ReplayFast.packedGroup 6 0xb7c44c4e818982094273fc25304aa26c450a4b1186420c8c71b82b10b162bd24ecc97713de13541f683e707b627944ef89d90bc638dc2c48b109cfb01fc0408a151caa29ca73dc0bb125939e61358e778a420942721ce4303a539d62bb850c9427094c12a89b1142533ee11080250de21bac345867700c20b7c67d483385be20ca72fc9271cbe251a4c4c05f00c600fc0958988948f291c49e803f1cc926c61908323064a092c4d882489ce739cc26584c9138139ce54884d113d539c619083231cdf037c1584e6d806605040394de3821e378c658ccb1026d39ae4fd89c7064622e40fc8e1d0ba6277c0a087af05be21c2734c4d90c4e16b2730c0311cc20752733c03f00c137ee016812b042a37ea732c0bb00bd398e2c48d08941f074c37282531c4e283a730c6b70cee387272fc03f1cbb04ac0304e5b80fe023a72cc9fb06460c9426f84e103ee011c4854e578de21afc66b4e5586420c94729c52b01120942728c02319ad38ce6c484fe9c6314641a54725804600844bb46d98e4a1b62564c37315aa10f4564499195aa05bc4c84b11857618ac2d64aff83ee12fc1584a518996362c66b4a0584c6074a501c68503a527ee191832513ef13dc02981f693eb27d44fb8b050b9a2bfa4fbc5d30b9e2c424faca4d14a2172c52949b1897a00540fb4933936238c47288a051c6627ec1b28933140602044fa89f70d7a1a4471ec0bf011d27de49989f713eb26c471e825d13e93946719836913f538ce71989b11c8b13440188e449c9f04c40304e4d89c20cb2725c3f91c9301241a04e478102024a722c1d71c871af4720c6ef065138fe35e8691012538ce71989b09c7b094c7134e3b8622061271cc5890b5938de19083231c6b03ac2ca82b09c67094c713825513e938c601489329c5f00dc6a849f79362073c10789f69c5b073c364ce21011d00160018005046e1b2414f4e2b915e0b7c43b4e298efe0a044314e2786420c946bc4e25875a0332711c07f0125388634786b89c3f00dc6bb4e1589ae06ac0ce8e149c3b138467d4e1b87f2342270cc0370655385e26e8d2e9c2b0cac7088e13806e0512708c4d71a5d383e2c48d1891730c8c19281ef808e07ba36ec41b0db91e2618d85f70d610e461c88789116e0e4c3c34789872a0e3c3c143918f1222e41c888cc8b1f164c2c74e0d8bee185a705c2ab01da162415f4daf8036350c6d74e09805a073a703c66f039a0ebc2524e05995209f411e81e50985380e0e58119094618ec2054e01839a0ebc33784a69bff06842294dfd838a06226fdc0610d0a07526fcc1690c16113a3adc65d0eb537de33685ea9beb0284051801a9be701ac032801a9a7319a469c42e582a617dc1724d7d860a08c46be46dd821e16bc1fb46d78dae1b725a0cb41043e08445f84b419682084c5954df1992e006c15182d499b306ec0aa845b19b2124a6edc2df1bb50b2e16f810d0b620b2a6f7c41d0f8137b625e84b70a9137ae0b1801a9bd314841274de7841e087460e4de5824610323a2c1bf0e891e6622c8798827306fc09c4de38b5e17526edc10d1bb503a60ac818481cb03a407281b29bc300d403b4ddf831234040ad824e9bbb004400a80769bb719840df84230e893766190815d0365324e31c86050c12324c2614dd78ac602c41c44d25815634926eac35506dd369e6d383288d5b14841264515849a021406645138a2612dc28a46a7815a07ac13e413382a60c6c0dc86a702e602dc05d86ad0d3a04ca353c6a70d461a7434080b90265374e01e81de9b83158c6e042d983520b626e8c529049d373e2fa86168d531aa40bb4dcd806601ca6e3c463037e371a6e5c1230815372608c840a9b8f107c3adc4930eb618526e2c1e31ad9370e6a1827c9b8302c413e4dbf870e33fc3af435786ae059c2284db986a236e26dec1110b661aca6ddc163036536e631c863d08a236de0d18ca282f31aac0bc46a98d521b826dac69d0d5936ce26483289b631aac30a4daf847632a26d6c1a308a136ae27b805306811d7e058875e9b53023c34986f09b4f14046d2c6770dd5368e02b81d909f608aa6d0c4d5065536361908d8c9b3f00cc3a8801a9b3b1d6c2494d9b89e60d02698c5ff1a61366608b81489b2f057c23781888eaf0934124852b0ead36560ac815b16f919e633d86789af7054c6bd4d9382b2056c00d4d9182c206ca6bdc3031af5363e2de86549b1b181417b858f8b1e19526c5c5011b1319dc35b47258e4a125a6c3c04900e5361633986b503ad360e181875c9b03119c32e84949aff191417c4d7d82a635ee2fb82e69af314841254d7789ba0caa5b7c26316dd1b4e24586d29aeb19bc3ac4d73844605126b8c10101f6006a66fc42919bd1d1624b8745027135be3348475197135b613b827d0aba093a6b5c1d51ad31afc3784d6780da032a6b2cc9705ad358e30584528ebb17dc233865d0eb9358603881c9018d357e08b82d486eb15341ba4d5d8c0a058415782fa9ab7029411c8ca89ab31c54351475782d21142355c6ab0ead355e08b82d69aab011c0f94d5389da07ca69cc47509491d660e387588883055423085f5088134c61a884509a4b0d540454cf986a20e1a675c1690c16114238cc0f702ed1a8609a86a10e3133860528ca899b333840bc4cc3814a1ee21bac09d06e932e60e683ab094932be1da843e91cf)) (q (ReplayFast.packedGroup 6 0x1a243488677114223ac4bb894691d7138401f84ff00be0e4c19848a18d0e008c49989fb153e00fc02f80bb12a51b7605a893306420c8c19288eb11de228451989110dba286a477c8eb016a24cc4fd832106460c94516890b0dba2862475c0b512660c841918325097a13040fb8017008e0ac447e48a18d0e1cbc26581d10f1b1adc33b81f08dbb0944023801915fd146635f81d086331cbc109868683e313844ec40b5816a1cbc0f8893313f6194c0d7864106d20d941c4857d0632251c4a9894d0ad60dcc4504319835e067405a8369019a0d941b688ff12d61a1c39784cb126627ec1918325034a0c6445c8047006a07e40fb81d3097a1ad435e86f30d221b74045801b0f1a01fc72d8e23017e2a7c55889910a3203841a68ac906951e3632981f10c8215f43978a1b017e1c462b5877c8dbb02d41b4836d11fe25ac4998321064a26c4134825100fa023c04980bf0db90c6632981f10c8202d41b4857d035e0674066836511fe25ac343872f099624cc4fd8321064a1e3410c80bb03a61af43488e5b011e0c6403e8e768dbb2b540b88a5e863323fc4b586870e5e132c49989fb1272286447d8a1b007e086405e8cd2816b1a1c49980b504a626c447782630d0d035e4a0825d142902d64b586870e5e132c49989fb063227ac02b821903a61ad435e86b70cea1a243778677138e23ac5368941107213847338e7d0666017c28081bd021e19cc05a80d701b21abc38886dc93d725ac343872f0996075c4b586870e5e132c35e86ef0652279635b86770d7a1a44499872f1cb21a1c2658941120a39f445c8047011e024c0fc8a43016602fc53c836b151605bc4c18e6d150a174c28049d98ad613fa4e9ce57065125ae4b588ff91fe1a1a4b5c68700521cbc265891f0df21afc0e882171279247e343802900622504499872f0d0e008c72c8029000227ec1b48365128e254c4a6837306611cbe397868703e200a44b5472f923e24cc39788b903f207c434381cf12d607c44e98a2700fe1a1c014891f0d6a1af43798691011e024c05f8adb06c20dac5608b090a32117c1a649d3923e24cc19183250e5e011c0fb84bd03e222e40fc8687064226c4134825114d601f44b58029039e1af4348808f012602fc0b88adb06d62c2248fc1f112661a1c129825513b11cbe0f8891f12d6274c255872e93a707c44b589e50d0e247c01189d30a2e27ac513851915820d9454881d71ad2271a4f5c9e50d0e008c190832504a201f410886c981761b240e949e58d0e07c4499825304ba27664d88a268e5f07c449989fb155600fc2548e7306d20d9456d8ac106e60204397833093a707c44b58687123e008c0eb81f1126627ec55586b50d7a1bcc37789c715220da41b28adb15820dcc4e6c0810695271e3438023065126ee10881d28f0302ec04746878d0e24cc4fd89c703e227ac32981af0c820674496802b0f022702476c8ed004a007c4a048ed920a00ac4764989850221824bbc93313f6242c50c80bb1caa023c0408a9c9247138427f490f808e39b247ac68d0de60d2a41cc905007e29b23c6c1af0ca60e244858911121e15ac05f83730f191a1e34381f1126627ec32981af0c8206744f589c7138224b43c0c36906ca0e244e989cd06e61dde2be80cd0ad602fc3c6472f8e5e0d2a343c32703e224cc19183250d0e22e402381f903ee39cc4f584df06521bac33b84ff0ad6274c1b589e50eee0fb44bb47779cd626da392c28910b51a1e19381f1126627ec73989eb138e23d401f821f0eed07c64998323064a13b40fb800f0d0e07c44bb8d5113820fc44ec41f18d0e24cc191832509da07dc00781f103f2088c392878109a2133c47f81cf1072260c6d089ac91ff24cc12989b104c623be12a8938907324cc3438323064a07c43c084cf10721344111872509da07dc00b803b03f21ad435e88ef13762414339836511da020448748ef8d12397241cc323064a07c40fc822311fe284c41c86851c111e061918933064a07c411186870e4a07e43c081d48e4b00b439288ee8f031e04343893306460c9427681f7001e07c411186bd0dde26244778923005a0ca46d0890493df16241e249bb81a6035458888fc931324cc34386bd0d1220e4191832503e21c940fc89fb131202ec72f483986460c940f8872503f227ec52347818d0e0c8c499832503e207e43c0872503aa1a1c3c086bd0dde338c344832312660c940f8872503f227ec52388390f021a1c4998323064a13b40fb803b1bf6260a3c0c68712660c8c19284ed03ee003c0f8822311de0fc46a889048d0f0c8c499832503e207e411186870f02133c41c89bb120a3a1434749bb8f02008c41c8687099e24cc191832509da07dc01d81f103f2075435e86890dde017c67180bb128120e64998323064a13b40fb800f1aa11e06343893306460c9427681f70076003c0f881f904461e046a889c08f0323d42668e850eef0ca4378868b1cf6017a343c32312660c9427681f7001e3544343893306460c9427681f7002a0c844e08a971cfe0adc51482b914ae39e419089b110720b8c50a46878d0e13441918933064a07c41118e8503f21a3e6b583288d0f0c8c499832503e2088c74284ed03ee00ec0fc8321035e067447a89ef018e39ec496805f0d0e1a3c15c89bb04ca1ddc04a876b0606151c3c04e858062009447a4e8390e2) (q (ReplayFast.packedGroup 6 0x138c270897b1a8a262a4c8c9af134a0fac4c347858bce266421e83690362067c24489951322262c4ac878511e52646244848d06e622d22f3c48b0912264220bc01306550ee61a683b91412105c28b893b0c7e19342f389b107960f8457b49b189122b9c21e88c8882f0ee41a689b1141224ec3a58a0f082e172c573843d0362067c244848d116a2864552895912320da45698785819202f43c24a1986e60da45694417890e12245838af7087a23142458489082e22fa507c5c71a592826563893b07aa2ad24d8c3b9069a26c449d8a0907d62bda504c3b9069a0f4c4d849fb9b6a04d24e9c48b091a138c27089c793fe351453849b1953624ec1ea8a82935b24ec54149a1891612345048d4515491e36245848d141a351455743b9869a0ee458745178c7e19344d043b9877225c454744b589b60caa1dcc93b07b22bb21dbca0b1a8a2aa21a6c74b127a26b470f89c701021e345768a8f099200ac1e68afd1426247419486e90de21bac37986bf0cee145c1a683b7077212d433984e113622aa228bc4d9095e145c4f4821903a613fc12982670ace15243148a68936300ec245848d06791e364e38081141e274c1e983cb151227ec50989b11212007c3c64a13890e122c502c14108611e361e989fb01021e3404949fb84c627123c6c3d30d1a1a4437986bd0f1a12ac4e28a05042e29124e9c93d1506274c264802b136227ea507c081127a10f422f8a8313a6132401589fb812627ae34986f106512796290854893a7098c4ee49c7927a2ad455f83d314ed26c6243848908ca11a4427854711d126b64d2893d13320f4c1e58987133e26ae26e8d2f1a361f324d3c04109ca0cc24cbc489091a0dcc21e87fa93230f0c6878977802612ec195495989161234499474b92ee1d2c5868959152a24f41e98af292b31d2c58684d9127a2bcc1eb8e1913551d2e4c8874b12b226aa3a5c6270e96121c244896a92ef2c4c4bb8b0d132e24ec579836d07b22a524d0c5e91a59265e58989ab07e226461b68a9492ef2c4c4bb83ef135525de589897107d62a524b8c4db1c3125be244848d12a70224295835c8c5718ac23d474b8e962c0c3e6c487091610c23a5c7cd12a61934207863f0bde1d2a3e6c40f0c7e19343e685e713561d2c49d8af28e97121c245848908661d2c58147cd96260fa458147c9891612241e447c785aa0b5c15281e909851e563ca87cd0f8e119c3e447cd88b611843e6496b820611ea4b2c3ad0af925661f883db1626254e49e8af280bb00f402e494d808e01da4a3c3cd12ba24ee2458489128d24e649c893b12dd24f62c48d0e927724f449d494781c20f0a49ec213126124ee26483290de21afc0ea8930926f252c6a28936927300c4498493380920cf230cc65d0c311e661d48d748e7711fc231859b0e7634a42ea479786162ea23cac7950f321e5a496c66b0bdd249e6d284fe923f19b465c491180820772485c2131c6523fe13381d691fb17fc22548fb9b12074a41cc081011d16060af8452895b10e42dc8430869f138c6e942998b8a3792005c0d9053e0d3c0eb4005800a12b40e886b50d8a033c00540058536001433d86bb039d002e14d82990966002c11b41db83b6250221dc4cf0b02075414e834f819e1ad2119c8391429076e4968319016a00c4268893b124e034c0ed8939127a0b1c0fe81d50d6a1b44067829d096215fc2c181df12b200ec020894704660f9c4af423386420c941fc8341078a12f400c825083b7034c268803107b60fb41f383f112b225944af89710b1224f405a82c703fa075435a86d1019e1bcc14e8299096612c40ed81df046600ec020894707f20cf41e083710876110c1a7894c91df134401881d691d713440188328907309bc05a472f89721be626085ac86330c6449646878da2077228cc0b5064a095c3434319863213444a043199282146418c8e370e5e269c4cb86f907b226b237cce37132e162c26a83cd07a6266c37c89a08e5f250418c8e3707e20f9c1ed83ed15de2bd45718ae909aa162c37cc6270bc616b236ec4d31ce9146628c89408d0f09bc4184519856e38dc4ac83d912e10c664a08031016a08044e940b58d0e1cbc2658319016a008c37c851919ae1af437789c71281146637c8687016a008c02b83190e5e132c49989fb19ae1af434486ef138e20e473240b586321464343893306460c9405a86dd006223ac73884bf03ee011c1b4890491d71a1c014802d124d1e36040843d06991b7618c851906d21a1c18c872f19ae1af437786dd13ca1a1c39784cb06511b7634383190e5e335c35e86ef12661a1c39784cb065239fa05ac319016a1a1c39784cb0dba1be451483290de21afc50746f986320da428c46dd816a1a1c014893a8a3323fc05a86870e5e132c4998323064a1b7428c8a3303a21ad435e86750d221bbc48f86f91222011c0fb84bf1ce21e341948a788f1b0db44a989911c451be628c86870e5e132c49981d10d6a19d448f86b70cee1af437786890d8a27ec54f84e10dba00fc4e384ff00be29e41b282890d9a2ac228cc6870e5e132c3c6891f0a321be2450c4bf03ed1e3639786dd11421a1c265878d03a52286343872f099624cc0e886b50d7a1adc33a86910cee247c4508e5913b1228649989fb128e02f472d46dd8d0e1cbc265893313f61b7402b802303a61ad435e86b70cea) (ReplayFast.packedGroup 6 0x2c5605385649627341c02f45d783c2355a04ac5b10bad024604a800301212c260128b08962301246814b0d851620723b5c76b0522202a584c05f19ca338a581c0a50b052bfe0ae82f695eb029413b47238e461cd42b64af3980617345f54aef84e61592574c01500e52b6e0cb81a3018d0ee601e87910772017a56ac1c503092b262b5884c9583012419f4abb89c62ac627f872d0e621b443778ca106512aae2b189aa924f249c1944aa586f226aa54fc821060a1f3a2c1c1c5018d002e2c1800a8837106c6f14a9d99ee381254ac645192526fe03f89be951700ac194473b8cb21cea4e3c65d1b8d1f1645c8d168f87139c4e341e78f861f1208fc11f03cd23ce01188f2869f08341a74a6b8852380a172c30305c929a60e38d9694bf06ec6c04a4988e234c2523c1cb19bd23e61cf88f89467065c0d180cc945b13246714a279682083c10e8b32943717146e54a1989ce13a432a4a0f8ce6280635a81ce8e77107439d42c98b620b224ffc15f089d27e60d08199030d274e291835c938f146c26984c2936311cc1e349ab89de0cfa4d0c04d0365079e0f382d6932f0a3c41d497787d60fc45eb48e188fe120c47047cb883e11945e847c58f8a1f2c3e2841511c125462ad84c291f311ac1a8878f9b7212940cb819b08a21e363228ca28e6f162c2d6468f83921cdc6f984891b7519fe0e683af019919ee1e883e907ce2a6c49e8a828a2f04bc0968900882f13ec00080f18a2e24f420b802d099603c41ed8a4b042e1a3a078c517127a105c01684cb01e2121c2458a8307a22a24522821703aa19fc35b86770996077c280451781e203bc24584890a2e2a6c1ee8a8307920afa28bc417005a132c07880ef0a2e121c245848907e20f9c6908a0d160e0f241e18d0f147e034400b84bf0afe19ec14e82c503ea07e4730867f8b8e10ba33dce410da9105e0788417138a0fc44f94417882e24f44ee441781e20f6c4e240f189b634bc28b848b091219ec20b80ef01e224541ee83d1124a26ac48c40f181de2c541b180f113ba0f741e889f31356278a078c03f099608640788e670cfe1adc66740f18432132c0ef8127025a03c40ea86b50d6e19cc33b85010b8e345455d808112c519ee3c6867b01de26ac3c78b0f07ba2bb23c7c3ef07ae2bda3c6c48b0912105e20b83c28cf719ec49e878d161e0fa457e478d87de0f8c583467b8cf60f8c1eb8ae68cf72bb41e88afc8a2f1e3c28b88f90f1a0f7433d48f989f600043c7851701de23e41ed89a11356252a3c7c78f127a1e323c7c48b09121e3c1f883c31a1e25dc4a5478f89f61e3a4a5c48b091a271a47cc3e907a223e233dc4fb0cf524de65481f691f31e3449e851683bf138427184fb03be19ee02e867a8f1f24ec4be41df835a067c0ef80ef0292138427189a10f1e04bc32684fb0c7e17bc2e987c083bf121c24588f903be03bc68d84308a2f122c2468a071a8a2a8a0efc51703be13ec15b897c8a2f13ec28b490d890e122c0778d1b086d23e60ef87c909c225645518a131362138427183db07ba274c70b878c83bf077c3e689b10c9a138431f84fb1a36256469685e9127a385c55183db13a5077e0d6864d05aa138c270878f0952137c27d81df042e1f34093814111f2008c0ea86bd0d1224dc5008061007608b40fa48f9891612344868d4511f124de245848d06751e3e245848d149235144fc46cf8432394233dc48b091a24da1dcc6d10d050d36100821911f1077e245848d0771000602e8931141e0d344eb897d09b21d2c70c84cb1276274c54189ff148a0adc515858301b20b1c14e86cf0cf61b0c35d81df000207521a6c97d127601744ae848d09163514507897d00ba121c0cf81a709121e3c4a5894512d20d941a6895105720dcc21e818911b211944cb4a0f93ae1d2c26589d980621a3a4ebc2130e9526d60238de092fb017449549578996084c4ec493993320f244be478f92720db44a2434d927225141b4895680bb01744b7834d06ca275c3c789b493af00ac4e2478f86c2275c1b2874b138a1e3c6d949bf84be024e0b880928f1f1bc43498259017e396a3bbc6f10d26396a1a6c0290e96132c02e8489091a098c50486bd0d221bbc28f836106ca0d74194807d1c7a29f202ec34d00ba1ddc1b680290e96132c49d8a090d7a1bbc4df83290f1e2a0a504c0290996098c66049eb9b16074a3bbc34d0eee00ac504478f86d606c40cf8a7d019a15ac05f848b09121e3a3bbc34d00ba0db43bb89c512760f644ee49a786e6269a4dfc63f0ca20dac2be4777869a01744df874b141227ac3bb8ac6937f09944f9862b137d27ae4f58a0986da271214dc0cf053527ae040874b09921ddc1b58ae1065202fc6d44777899227ac3bb499187ea29223c8c4e3007a08340ee478f8f220ed43c748f38996331a3c2c4cb03a518ae0c18487091218aa3bbc4870912189c23d816b012602044e843b989c613844d98d45139501761a6898f00ba0dac4ca8373132a1d2c32881b10c7e067c246877680bb0d341dc834d131e262c040874b0056132419486f10d26121c244805d08f605ac1b5808d0f0a265202ec4c900560ca43758677136212342458d4512f6081c28085c70c4e26bc2e5899f06d6256468a899511e6049c05e805c8f0b02f44ac88f287730db44c3434d869a0ee44d2898f0f0a26424d8c48b091a)))) (q (q (ReplayFast.packedGroup 6 0x33406580a11a5e274c1b746998fd62c343f44231832220ec3a18421004219141ab87570d3208c421c8b7104c62fa234cc76d0c8a34ac33088808323203c1d681370aa615542ab883b0e8600843b6819108f607144298515019a032c05089d308722b042108881046230f461c8c3b08370dcc4474191875a154c322864b08e61fac319859b1a560b7c43287df0fc2399433081990a2904de40781911c02103c70381b70aae1d0c18f876d0c96106c4518d2b090a027c07b8e8f10f60b7c08681370d321a040aa846b115119861548cde883720ec3a18021101e064470384550cb21b6c0e68553075e145420d876d1a55106e700864b1afa106c169c2df05a5106e747886e83231db441d80210322154c2aa82fd05fe0c1444382f50985064640783ad036e1db43258191115a1964234859b1a5603dc71188a70cc20b4c20d8875114a0eec65b466185be3a3443a4191884619840db80f71a4e34d439081910d3a216409a47438e860084660886890b3015c06547438a7a0084435885d00421d0c3cc87dc8e87008442c874310d9216601088668e872174010883b0eda191443187dd1a5621943a1885890cb17dc18089c690bb203c010883b1a1e217c703845508d621941828659036e03dc2cd8e2310b935f632282a905f6068c6b44d0f804221b441d830510c62f8a407c021101d1b6e1828d7d0db63832407ce5910751dce407877299cb14941254cc18ace32c66dd8021996237146b78021112932c63b68cc085a719640db842101ee166c65840218f5e22640108559112d00863b6883b19ca008416f88710c960b4a010c83b1a1e0a346e280b304da381401088709c0b1db441d8cf71ce633926e2c55910992bfe15582a91b8a006a3a1c30915fd00860df8e050e421d0c21186630041056618a815895ff0aa457f4d3581ee34d2694c2df1a5104e628585550aa604e42614e9789ce143a74ac56f00e208b2749c0fd02893a4625f84c10ac93a3e732812308690bd62a9864505520bd2658c10d0b6232c20acc4791bfa056c0ac8b7d15b53a367328e2183323882429c15d0612214a745c71f0e66184217ac85305ea05941264e21835203326d1c3ad019534a60df8e051a52108c3308da290a7191417b82a91a551e962348e208f471e8c3d2841f10a53a260e28e87814e3a161d180cc9cff146c2a446a988d20b9418181530d5139ee273850c92a3157c4a84cb7887232da73bc2a905ed39d632c859b0ba939ce32582ca9cd711dc65c4e5f8ca6194406d8108998315642ae8548948f16846fb42d383c239ac169483399822b04523405583c60152165c1e1054a0b4a09cc63d0c96397a04ac8331089008608681390596008404a4e6b854a33da6edc5950985368e1658ddb1b460252732c2a505a9398623584a49cbf16842f44e5d855a0bda664ccc918a12d0664c840a8f47108420e87a2944f289c10d8b4090c7218c4324e5990b60a043bc4e5782be061a728c59b0c29390e23884509b97102c6e584049c8302141264e3d908e219413f88209c67114c0d0840c9c4717d40aa8e218c2a1aae355817690c7166c431473b902e09fc42d4633837e1cec2cd8633138d32c665885d49c130bac125476d8a761db2702c4230cc2125a6cec77304fe1d9a407c28b101d34ce5ed821317552f8e0db865908ce108c30ccd9d0c310fde08883f6804300845e84b9f84c62e7a5b5cd3309291d1e15882be8d3f1a7c5a9825516d51a7e131825917c504e6086865f1bb604e42b5869f0e8e0252701c65d08c6124a6fdc46b093d37be325863d0bd13796130826516bd1db644b876d19ca20ea5d4c1bf1b491db65d4876c94d711ac5354ba9975212e425b83a50aca378e0528d689b9704741e343a5839a029c1d280cc975320ec5e5883b1752343c44a4ba9912a2ea441d84d309b218f432585e900e2015c6e54de183c2089a6e5cd1509a6089c0f087af1132376c4384745821a1d12164c10d05912ea65d48dc79a0e20ea5d4c4d304591d063998740859706fc16546d9836e1f8a165c2cb08461b62421c7691752210a6ddcd151075324e64981b29b7313845284db581b60492687c38f1a1e158c4474da58cc61c8c24b44e581ce06ca19ac4e50669368601188f3007e33426cbc12305ad362e01881d48d0f1a1c35a4d81802e01ca3b6cbcb0ed935d613982249ad700c4721484d97962132488c4e5122121363b6884c9ad307341d580cc9aa300a46a68e5a812300a40488d4d9c42074a3b5c3b90ed6210a698c33f015a09da555ccd700a62aaa58acce916293486147877e9a2f05845be498985d60afa141c989051e0a0c3b84cd3809e07d2594c21b04062ca258acb1501992f2e66988968f2300d403943b987722f2c3c84d15912e343e141885a8ed31da4141828d101d341e44b8ce5851a205a66fc16905f51da63b4881c99af014c0f9406399ca018a3c8c28f0ecd1b0627187910d8213fa669c28f0ef1324e0d18c9304ed0d0602884010681333e20f8dee961b166c2fa89c6931326243be476984fe21821dccb0d17961da2010c02107712eee341805e92ef2eec4bb8bda8ebb119c3ae8492998f16c408686b299372d7405d8b2e932f326c0ee476d932e1db2574c01115d133062148dc899270bb40438d6c97af0bb41274bd19a9a125a5d4c80b050e20c2599c1a9018d) (q (ReplayFast.packedGroup 6 0x1952527c0ff020e350a526ca4f149a06ca6a3c4d30a19280e2db85b5098514d629a8a0298e319ac6a385b50b3e17a2454c5bb0bad0d6e1ad838a8f3316e420547658eca207217ac1c708ee040c0c387991d0e27e46388d6911520bd4037876a9d1f147c1ae42f585ea1daa746ca190a1935c6276822498e3071c23b81a30206061a3b2c80d05121d92277cdab04fa158c277415b8cda10b425140fb820203ec1928d430366056c6b84c658036350c023827c92ef31c46328976985307ec1078c2880ab01a402a4e878622040c0c546958d2a03e2739ce0b00351be626c86f90a9139962c483c09cbf0894276850c990b12fc2864c71990a31c2690c8451a4222ba719c4bf0ba938c616182bb0b160ac256ac04900e91cd60cd81a315aa1cd40838df49b3b36741274e2d8a3a1522703c5030a0e17ea20bc4170e9538160e5842d1b8f19b42534dc58a1619ac2be4d9d810e06226cbc4eb0a1d35f60ff803d141d228e3f288830606228a458c7cf10420c0c40941f384e607ca331c6630cba22c23f4c46508ae1fa2415c82b10352bbe2928aee8e4b06f43924d7b8b7e3992165c5bf05950b2616f82c899af17146cb4aab89ee335a461c02d141d104e20988cf0822230a4e9c4f11555231e2b789d28feb2334463845b0fe935b60e684a48eef00ac3bb83289ab3004c00b8076804314f40104d51809201da209c41d082530fe6858c3e9a6b1cf45db83e7079a2f3a693ccff06dd345e40b8897050e216a687c7e319bf225422d889283e7011c0f949d989a22762642cc8507b62f6a668c0a5018d33366668c508043151c01047238cc61c8c24a4aef89e22bba649c6db1a092f361b5862e804300846e34083810638c23e9c2e30fa52ee634281ce95ff0b0c65b82bc83e713c40f9469983fe1a624e9c4e7114f134c287482b91560a1c42f4413882623023f0c439085e046420647df918210543df44239056209c211879c8f8320ac20e88268d3300f40eac02319a20752031cce3004a018a328c59513a518b603f825d1c5917e626886aa86af0d5c3f5443f8fc620ec17f8880812b02543cf4357910a0bfc42042758fc21a620bbc0e5078505663e08421082a230a010c62d19be05dc062806d00ce02946b0836906d60e342a085470a7a35bc31e86450a96192c67b82cb0b4618bc0ac830b0042324c2f584fb0446103c57a8d6d04ea00641ab812507fa397c44b843f0fc2369221fc7eb0f6a1f7c68f80f707672f341ec8bb88043337c2a380a51ac200820bbccdf014a18b46b0836106d20dac1c685410a8e14f46b7863d0c8a160c56d86db018e06d468786510b4e18bc185863d0ca2192c2f5840f0c8a11440bb8d75011505de3258cf705fa13ec322854b1ada078c57f803901de0acc2cb83b3112e36943f588a7110a1f7c0aa85f902ee356421f462d8a7a345c32885a70196337c1118af50a8e01c40368067014a15040ac8e2114662bfc00c80890c5a38441b74cb1912a32c444b462d8c5a04241614d17819601c4687c5471a1d2bfe322864b19ee006c57f859701c2382a687cc930041342e26586aa99bf14f4667c5471b75064666781910f7d330620581e6996f037c0844cb1871e223a3e5c0f70f95324e31e864b1877169c2f44c3986a20e12616c8590b2d1aae12e8d508c2f17dc0a986ab0c2d1b8e52f86e31af51d1e3a382c284530c0429f8228968f01bc1164b43968602ec5c04b33834206a40458c948ec72de405d8b3a8e3311a438c474f8cb2108c3a74725836e1d8a114c72504512c3608482ba9407150c26149d381d60f1a454c1031a151d1e183874684630a8411882f6914b13446b5433580820cd2443c77f0ec21dd616f8774845308a43bc487d8ade1942434c77b10d222aa436c7790e4b1c9444b486b94060182434c28910bd064621081908ee72d1c3b98c4c90cb0c441354735862203fc0c246df8c8a192c7194229845214fc18045658e6a1b7a114c22900ce194418082270a2a146c2b2864b10d20664732886490d3146c743856490cb15144a8486382ca345a2b2c5f50aca13c4113485d8fd6221418188ac90b303840844229819615c428d8228869f1b441a74853804633440e7480f807e00f461647e1837606fc3c9411f823e37c23e0c7bd08261f023efc45f114d1dce0958bc48eaf073425347439436079a39fc4d51cf513be277833a8db706645994229874608a2358c10f021a21f234cc7b5036e1faa114c5650bea08a2330c2f704a108a627882288ca3134c73d45f58ca61914328863d143239ec25c85648a2b194c32286510c7a145213ac6530ca209cc13a8c928bab013419f45538ee60a046ce43018602371c18085590e7620ea18fc08703650c06180883b063e2f2a28acd0d03ed0ebe64a8e9300350c7e3b68301004201c473d822c860320ec18085591cb10c0674a802085eb01a46c940218f5e0084658423183420b52010c0211131064620f88ce804314f4010413780320422010c89b026e1d0c40780210eda06440e68553075e1454700831f0c7a1d6420786590aae19142a5864b0fca166c2428d2b1d1e1f7c16f85b10baa1cfc35887890bea1f8433087e8832320ec0c8830104ca095c17e8421026e154c40780210eda08c40e283ad0a2a10e45b842318fc20bd46954191832204dc2ab880f0eda0eb41188699038a) (ReplayFast.packedGroup 6 0xd640d48e9b09851aa61cc8351113a0e641148d6b071a1b7c35484530346328c325863d0b3617ac47046a9871a0e64001828f1ad6191446a838309d61aa23c6c1a103521e34229489d873208a41c6839d113a192c322837b1bfe102244ec38d073222740d48700913b0e34114839d07321024321837d0e030d44651437d83460df4229439d880e10140d4864b07110e6626382291ad612041c6839d093e19b41cc439d873a131c1148481090622fc37dc5b91bed0e7626384751ad612041ce43998cd20e72114c229090211fc1cc88c48d532bc41ec83dd0df50e663808229117a0a3c241847f0d52227445d88dd0732238a46ec701117a0e3446e847107092376114889d090611fc1fc88c09177120c23f838d19460e0c0d183f91492238a44ec701117a08a4354838d0f1611fc23888d08dbf0e343c5848308fe11c447146a98452120c23f88c1117a0e34147870111760e3445e8701113a1b7c1ff84991ad6166c114828f031e11fc3228581119e1fcc44489510856165c3df829501ee1aa244ec38d051e22f411487010f1e0fe41dd895107051e3e241847f11810e161c183850c8a36b23c5c44b089a19146db472d89d61032380c48508fe08a445b449982d2358a1ccc3bb12a108a61c68701045222f424284830732065c0cd849908a21914651889c87331c041cc838d0cda3982380c229139d0e661148d6b073211ac240848311ba11d42cd88de873308a44e788bd071a1e3c49082299ad6109c1c6828f000622f41cc82290e5a1c0447884850f1523c6651838303360cdc252866f0a191cb61c68d6b051e000c45e8427073212043964229871a35ac1478003117a109c1cc848104521c04396c46b073908a673d84e70ab208a4288439988fa11d469c870103361cb44788399194523c62428481116922ee1c18ca307f20cdc0d188d508a51e2e3c588ba8dbf1b7c1c148d58c06181c26148bd89061214389835111661c4c1a88485117a235421388ba91ab121423f871306a222da45ec36700060a3c6b587010e260d44752871306a20e3423e828f0b8e1cb46b584850f17166c45e472d9a7219a42ff819d0a7a3a32389c48111251c1e05383888e032c2c1f583ef0df72a4c70c89a8898f120423f88c4873b232c2cd88c88733155c73d4137802204da1a4c4e90b7a130a026c485090227b2001c6fb009a0d246b58003073a35aa1a4c94314ea1b9c1cc8702809b0d2437d804d1ad50e6635f83439412270a026c367098e2a341ea8a8107de26140708943090a120c23f838d017e0e6438386751c9a29bc1fc8e1b078612fc1a88e4b0f1623540e680c9009a0d0a263c4c7090a11fc1f583f112ce268c01583290dd21bac33a87091c9a1cb41cc8aa7028200cc0248cca86931bec6b5834906ce10962128a8707d62bea212c3e507c22a321a4c4c7090a120c23f88f10b960f944a18a750dce1c0437e87130dea1c242128e4d06920e641f4812714de241c05989850066361a478ca8712c21bb455c46fb86da0d941478d6b0df61c1c37989c90dce259c1f788f093932af41f78e1913191bee1478d2f1ad61cb41f788f106921bea478ce1912511cb64b3834912351bee70c88f08693121423f83488a3f147c2614349817a0e62001c4c7090a11fc7578485090211fc00183491d561bf2376c02b0dce1bec194439d898e253c015839d0dda0ca21cec48508fe15ac1ce44c5802e04221a3c48108fe11cc23b88c4851f136c262828f068e0d9c53a43479386134c1a38a92898b0a3c26284d3152513161478d6b151a13141f08a86898b2a34262839787aa2a021a3c485090211fc2b583970e0e1c343798731068e12bc4ab44c589762a344e183ef130a386c53784e11c9a19d43968956851f35ac14784c5090a11fc75689c8939f120424188be939323ac1f589e69243121424188b2898b0a3c6b584bb098a2484556802b07ca0f6419486e90cea1bcc72686e713b627244e789e108860fe41e04aad924224ba4f6c6f70cea1bfc374834900060ca2490c28f0ad63a4a373c48509023aa2147cd6b051e134c49086e7098a0f6457884bb13da34641f889a893db121424084431586338c37486f3069202044b6428f9ad627b47508e9309a627b447586e90cea1bc435f848509060a3c4d48eb1007601241978aac9d630f6457888eb0dd21bcc75886e787d62c2a147c28f0dcd3ac625d8485090200cc0708d190036110c03e8349158527b626989ec9c9b12142418e4c9d5f0ca4756c6eb1d571c247554ea981020d226b5cd6b158a3aa4383848508fe0e6405f89729d5715ac1cb4ea9890a12043798349010225ca753c0e100353a9623f8485116d0e7605f839c9d4700fc1974d6b9ad60d9454c4ea1890a11fc47586ed073135ae4f884d1090a11fc4758e930dd61c241cc828f052235aa749c48508fe3a4a682c0651a09374e03f86ab04de12ac11a4cfb89c600f43748cfb0da2374a14dc42b0f3100160fe82c7039e001435a84b305353a7e2ac8dc49d3b014c74e4b23964607da74ec4f7067d3a6e2e0840a9ba30bbc6e84e958ab201ec74a82788b23005405481f500f516362c8858d0ca93a662de86550b221032603c3d5180d305e1ec8c169d2b02a41274e9391d61bb41cb45d59a0613ac2ea805300f51c2e27681f48ddb1c2c37643a9875215f2743c5870b0a))) (q (ReplayFast.packedGroup 6 0x293416381fd194a002430c46c99c6e2b8c36483d916091b2671b8ae3056e0f6c4cd46c78916363a361c1c51c491abe052867e8d570c1c13546a9899e23fa343cc8f191a070c6ec8d9c8cfb088c43e827c8ce700cc7534653863a043435743e38ca60fbc1f18c1e8ca730841f48c1a863f181473b42498492021418f42998ca20a6230ac5050a12130a303cdb503651606747836e8a3312f425c850c89cb0c8c08d84e5051316ec16a423385460b420b6cd930309035e06b816d1c4e146450a416d86420c940b682330a42094400c894104a6035c17e83231c6202d44e081fb0052073c35e869106420c941198e5314e6020404789c114860c8419282330a42094400a80b503f6076419180b3017602fc144890514f239b4542858114520b1c40888770aee089a2c0c321064638d415b8a7f079e2a5a0b6c0b5138207ec12980d703b20c8432083230c9e0c9418c8a150a4209444a08015005205b45218857101a073c2c082c7044a089c05980bf145229e415b8e711cda12fc2f586dc82db0bf40ce83251306348c0b687dc8b031ae4365829286330bf4117826a81af02d452b8377142a08cc06b8905007a081418c8253128223b42c089c08633295c1bb8a15063209544e04319864a295c1bb8233016a035c48282051012076411240d794ae0ddc1198a15064a0c6406b89c104aa20c206bc3770466285405a82531282270406b802903f629cc36686c514010c6618c80b503b2089a18cc941016a2a441038a5706ee08cc50a831914e6096436686c70d8a1b0c35a89c119421b921bbc2691c4d0c6605a8a91040e0c9472a82331019035e72a89c101ae00a473e80b506ee0104536831914850dde50a80b5046607ec11a43199caa08cc588837714f2181c05a8323064a215c3b882c7017e0c645144607962206bc0ce860706ee0332303c1af1622194c1d18ca28777169c1dd4399817e1e0a1afc35f13d10e16245848d07090d7e4b4835f123a181c1cc8a8e8c0f12341af891d0c2a181c4eb8b1115520d943398969157e06c40cf838d06e602fc0668487091a0e4429f876e8c0f1aa4547860706ca2afa303c35f123a1aa45478607099e385c587460792d202041af891d0d522a3c4ac8aa9005218540e986bd0d0e181c33e804101e238443a54687934a38bc02e467386d22b621ccc4870c9a12341cc8b0f127a2bb41ed83cd00ba2bf458883b78bc61f821ccc3f107b2269449d8aec86bf25a40148615091612241db8399161e133c3438abf12de289403f821103a61ad41af8a8f0ce60f6406883c315d90d7e4b78a2506be1aac05e8ad88d1b36a4671468787322c3c26789690422020401486150d910e664b480290c2a084405d8399155236843a584d50d0e2afc04086a9151e023c1db868d0ce6181c70c89a48d531854452468792de289435584d106ca2a3a1ccc211076e00a430a848b091a35145058399157e25bc512861984de16021ccc2110c2a0e644528a8e87330204246848b1a8a282c05d8211076e00a430a893d15da023c34686c50ce6374c30380d9144a017451e852109d6162c1cc43b78916123401e803f076d185613189688c0f03540698a3d0f922bb22fec65d0c31160603f82358b0212ac2548997046916060e985810d6a12bc36282348b031a1c0e9451f955602c474e44a788ce06ec3ad447d88ba1c9a200c5b908090e7638b870e87131cd467e4003890a000c447438589d60cea1c0c1671bd50d4646a828f08a105e60bc86148007000c23f889482c719ac33385ac800723e4240847f118a000c26c81630cd20e042e383510b5a000a1c0c381098d0e0e0e684a08703058c336848111910df63d982df10e50d4638980030b12058c31e8639071a0d441c1837d19450d6646a84c306b211421bfc5870b1227fa0cbc60b05ed058e0b1878f11f2065a114c4eb1c91065e4e781638e26065c0b181a3149206bc23e80031d0e08a41bdc4d90b5908a60cb838d06a20e0c19b8163035e11f40018e870b72195430384d90985065e0b181a90006192c2af855b070210342c483890c96058c0d48381081a000c2c4838d06fe39a41c241638e260e3438082290e26127c253833908020fe41ce8557087219141bd845302c6059c0cb856308fe006c08281451be621a21cec7130c8a08a424f84a707f20dec24c838d0f161604238847f0c62063c0c986350006166421588d10f7e1fcc1ce8888894f0e3461c449f91f21c4a1cec469060636c438c439989ba130a1c4c5a9098508a6001848108fe0e3411483890c960e642c484090332129c4624399800613644a8438984520e34651838d098e0d9c24f428f89b2147a114c38d0e020a3c001838d045216244a8428f89b2000a114c64b073a10241bd878c80070e341148399071237ec1cc838908d6000c1c6822907320e2431c8d6b0942065c2fe845080070e34114839907121e1c31d86df00060a3c6b5832b08d6003c01b84a10332102c68186a88f0f121424188b30dbf0e2447c83988d532c041f489a88bfb17f41f283e1079e2a342218a808bfb2a1c1ec83eb15ca110c57d43bb8cca17aa1c4c48508fe22dc1cc8229051e35ac23e847f071a1aa43c783bb12a20e24201833711aa130c1ac83871946219c0d780a70caa1e1c2fe8289119917f623e847f0bfa19ac468859b119d0e264a883830712) (q (ReplayFast.packedGroup 6 0xe6a470c44f0b011d760d288e0837706ec3ae48e987c223a24edc20919f5015605680548017156400549d78bfe390a354c0290d5108ce08a8d048237046c11949938006264a4eac00314f5244e001891293a7000c56e49cf80062b5a4e4c003146927060018a1c937f000c4ea4955800625524dbc003156526ae0018aca934b000c56f499b80062b424cbc31d198d185e1818616931306ec5b5475d8cba1d72230c4611c4518b6014862c8e9f06dc3a749838b6a291a4bbc0a7194525a60018a608e4f057c2398dfc8537046414d439d873a1c9a1fbc5b307ed1b5e5aa825917c90b9612a826316d90b2616486d705c9257e18882c292af13b41118d1091a30fe46d545db8bb6178432a45718ae215e474348cd91a21fcc23088c48a03138c26582010a0122fe2db84f88e7b2edc39e88bf1199250601a807491d30f941e78c6287970f841ef83cb18cd1d9622f846908ca23a20a7c14f0ec924861d68dc4923b088c28743b58b660ed248bc3ab01951a8e3328c3a8d030714674447d8b760b5a0b9c6810d4605ca1fbc3b5073a11f21dac3b507ed24165ca8b9907b22e7247fc1bf17a123c61c7854d0e4523b612a826316e123860d3865491bf13446c548dd805202046c248cf8c8618e42f548cd97aa0f6c64048bf881e34d245ecd8314bd101e08c8406913b0a8415e415b8396056a406c3031c191e5e63f8c6907b23222311c7970c020adc317451f8162329a279cde517f90ab64c482c28523205c14884eb09ee1b22148c80d10862b043af8dc1192213cc31180b10522147c290824f197e0ab43c7480d8a7e0a4238cc1c31cad188e6d58dc11265147e02480111bba147c56a42918522134c6cb42918522205a28fc325039201ac3698087101a357a1f1cdc1135609f2148c6c90a3e3a74148807913a61c641f1461d8c46187432a4719874622721f1c8430d92147c27b8dab1922048c2798719081222f41488079009201dc01a80330bda3a741d2819107c522f62c488ba8e331b2474e829100f20e9438c8438917713643bf48af87463a7244ec36719451c666d583f91d3a01e40248077006a00cc4e984f70a3e210c1928959113a031465188af06ce1c62457c5e11d0e0a3a44ece9d0a3e3a1243bc2a105111c665d0821312ed0a4642186c91d3a1d7c6d58c91024613cc28f832512b20a440a18d5f0366039c0438df3083b21dc44b429185221b246d58c91024613cc20488431d3a1d7c27b851f064a2564024889d039607243b58d5f047a376c45788bb0e32107446648bb8b5217b2457cde70be10a4614888af03921de2457c6c91b56324409184f30812210c74e875f0a3e0c944ac8049113b06cc043867302912226600820717bd21de148877890e702d410181fb136d0c361868d4a90cf219c0c2486989e60b5a433c15d1cf113ce27985c51c91210e4218d1690c30e3c411485798b231ec1f88bc49087205c42d853f04fe20ea41bc4f30b723922142c83703f60a1241bcb6904262d3a418c1c9019920be0e68dc6903f146c28e865490132024421480d81ce006a404c76b06020b8a366c5590d991e3e29d84c28f1b151429b84c28f1711ec2c0478784e236446f446ab84721aaa3bfccf709861484654477d8622062a1f1cbd304260f8c5d347718a361484670411d823a1b723b7c64b0c7a17ba2d2c59f0b4a130a3adc1cd01991c6640f88af05221dfa38bc9571b12282236ec5b908111b26364821d0db91b2638b86c917c11c5e10186dc8e2709f403d876d1cfd110e29084428e1f09a4356425b8982096a142c20716c5053e0a78861050a1df2380c02f06511b966628c268dbf132455d46dd8d922f741038bf08d9b199c2be46c9842630a2362cbf10b962fca30cc4d90e6d110e6f4824b010a09f21d3c20f13b10b8e052827c853f029c2ab83a7194509be08c85b90856102212dc23d0e9108de0988e6683fb00f41048e4e83b703140a18ae8811f12fc25d850c8017078413e40098b76355a002c005147638dc571800915f2023c4cd82b70015023e0028a3b1c6e2b8c00483d715f1002e1ea8b04800b00144ef400980160db406b400583fa06740048a6503b62884171808f04a602d40d581af034a00120edc1db03fb00a44af41db864a0c847298ab7011e094c0048a650016035c05a895f03f6073c35e869101260db457c40938102024a047c08f001229940ed80b506420c94171826f105d076e12d808f9c4e2882004c9df016a06740d281ab035e023c52681fd058e0ae458284cf0016035c14f81d1046e1ad4067895f193a329400481da853f0ddc12a8a20846f193c32085eb064620dc04a8e1513e9023e4af89df06ee288412e807f0016035c4cd80d3005a02d46be8917006a023a0edc253016a0ddc30c8a20811f0a5400580d71aee0afa005c3270d9a002c04782b903b5023e4ef800b06ee288412e8e4480171b344ef86c9147600c42688321064a29944af82670dba075c35e869100162884290825100fa023c05f836b159d002e13381d70d6a033c362807f05c608dc0058cf109662b8c55b829f0b12110c06883c6800b001452646dd95f2277c366803109a219240d2826703ae0f4c1f686bd15c6266c3488e0f137e114472a8a208d9b277c364895f057a1b2451d8b050062134405a81ab035e06740d28377144209740eb86b5019e) (ReplayFast.packedGroup 6 0xf0c1e082d501a200642bf84c112ae0d740ef89af1302262c3f4897b131e0b1c020892b194a00ac0ea41df891a122c02e8933041a00bc1f88aaf14aa28fc5068ac7058e01044ba829d03ab020433c41b1841a2bdc1f88998834f067c2e3820d00ba18fc326893d034e1d2c2f7841703be13240a0897d005e0f6c525820b1b4d069e2f18236833f018410683270f9a067c0fc834c833f075449e80610f9a2b9c10683db0f9a18fc32685ef03aa018402e81b1035a067c0d3864d0bc629344cf8033129a0b5c69f41d58c7e121c245864d086217aa030c63f0c9a103c12f806107ea075449e85eb1276103c0d684870916067c1cc41d5841a0c9c243848b076e26641e78411082a104c0ea87be876f0834193867a873305240f3438592b2017212fc25f00ba00041af848d16220dac550406180c21e3a1abc0470446354a12fc20d064e0f3c1e6867b127a097a030c40f00c208de000835f035a121c0cf864d09120eec23d810302910836000835f06da083210cca1300b90836342820d14ee29f44a2805d12b229c41b981b1033e12340668398841b00041b3835e83fb12fc25d850e83ab00041af84870912169c4b5406189161ec4243848b083e230202ec05d00c21f4c484406180ba018448c81ad033e053431f8487091619344f4805d00c2246449e83cd122901866968487091610c402e8d1b127601842f18e2f0fad01862e3805d086618fc326874b0bd208340ef843d14a200c4484405d843210cc10a89d900020d7c3e9805d06d629f202ec433043208544ec87d300ba2a6c2678061017a2512030c1d50d3200fc4a5405d843210cc10a81fd00c2387c02e89d91511017610c80611c3e03bc49e84870c9a08dc1ab805d128908de1c283b680c300041af836d043210cc10a89d903fa10cc10c8a89130e213c095806083fb07f4219821900020d7c49e821513b20db454183d1130d07f621982190262018426a8215004600041af862b13b21b3c4a281fd14b6099c5dc41fd83fa08dc4a546cf835a067c207814d00020d7c24484870c9a122c0f383bb08f6041c195443380020d7c0d684870916067c3268489086605344f186cf12f21f7c3fe81e7077616a423d8107079a0cac4e247fd8866278c0d6819f029a18fc243848b0c9a27a2367c43313c606b40cf814d0d9e0f444ee4433835a067c21980ef028a1f32219c43312f21f7c3fe874b0bc638bc4f983d9138910ce243864d08661d2c1c2890d12f224ec3f04433835a121c245819f0ffa051421947fd89f603bc02e89308ff71bc435f826311dd1fa6245848912711f7e4ee893b12f10f3e33d83cf153626bc1e6893b15ed0f3e33d83e5079e26b44c3468d8fbe145e44884190f5d08660cf81ad043203bc0a28901137206c424581a70f9a29343468517127a01843de8a4b070a2642367c63f090e122c326893d13d108664dc8901036206b4243848b033e069c4c087e9149a086421740618e96105c03086ce8433260449d8a4b0b8e08642f18e2f14aa0f64522421980461d2c0ef821914a11fa649d8a4b0fa60f34522468d836206b431f84870916067c0d3864d0bd61a323ebc925122a0f6448447d380020db41af47658f922842342c00106d60d7a030c68500c1188e26c862280c3008c01e81ff00c11a360f38a4c8c8f0f24551462989da143a311c5210c5209a42a445e7817a1a322afc48b091228c41e48ab488af1afc46f434d9512278c42888a4841b1d2c20b81d9069a083447b443d9c2e13740d684870916067c1958e1308610e3e5188a3706e628ba1abc74b082e276c516425f80ba2572000c38f127a115c0d88487033e123426c853d0002097c5418369159a34bc064839084bf115c1c78629127a000453185470abe115431f81a707da2664311848709121fa41ab400187ae0f4c12f855f0bce0e3c21e8369000201741c28e2f132a263c1b9898a800324ac7178000887b0f5c1e9825f08ae151c1c786290abe122452d8a77087a27144a2826702e21f5a12fc4570a8e0e3c314855f0c8e069c4b7836505f2285c52d8987128a0adc12f81710fa628aa22bc55f090e12243b287fb08ae117440347fb8912121c3b2880308c620021c7c55f090e12241c787fb0ffa1d94232853d11c91ff624487f08ff7115c22e845f100e14f440245e78ffa117c2438489091a1fec23288d8871f121c2448cdf0bce157c24387fd071e1fca3fec487091212343fe84570ff5179e50089ed127627d41f785e693eb26bc57083ed13e928061ea83d315c227d61b48a9a93db2bdc56683eb06d22a0a2f3c9af07aa0fac4cc85e7130d1e3e243848b0825157e22a81a7033e061c2af878f0c7e121c245864d02060ae43e685eb03ce21424f4c5eb03cd21464b1826313c5213e2f18d2c8abf1e3c243855f109e1174188831510a9213e2af878f090e1224188884e8abf1e3c2448311062a157a3c7c455033e069c0c4455f88c6115c428455b8c9618f42af855b134217aa297c52f0f1d27862998541140526862d485a1098504e609c8dc487130c441c4460b844e01e2295c4d30a91014602889a082d305a43058df910f20bda126c0890a5609324efc1c31a3a0612057c0af003523fe08688fe923b13b426a85df19663a1c29484c2876b13b448e439d873a0ed2386c70d04aa2dba386cbe704b22d7236ac6d50e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b45ba863f13422bfa236c26304c22f2c0b180a504260b94139846d0f0f0da44ec8b8288db02cc3ad8b8901960a4423642af855e130a3c0c50d0ecb280c0ef475185520af23a5c62106bd0b9613082e48daf138434241dd80be1a0c34586d10de207742548ce28d0f2fe41b98bf68d0b132449342578dae095c1328b508aab0da45ab4553980209945b1427f807a138c10f8025099209fa27fc3a106750a0658e80c10ecd09fe36084ff05022c4a0b1c5551cb209fc12980cb0aa6058a2aac25304fe3964356852100220054042808704961a140b1441b9d221f0a0b1ce590e76089c343825304fe09340b1855517f239645fd8d15053e3a7420d8bf68d9f0da45fa45558d9e396413f8253019615542a9c5530aee08943b446cf9cb209fc12986ad0a42004400a8085010e092c2aa86858d0a34542b786988d0b1da403b857710611556129827f02c6098c1268b871cb21a145c784cb0e76089c68a8567053e3a745c289230e621bbc2aa836911d62e0a2aac41b1711154e27686ad0a42134c00a80870496130c645860505ed145609e8143033d0a0e5c38b8506e62e2213fc1630dae0b940b1c26104ae09940b18b5083b70a741af82bc82c7094c3568e270a42005404280870496058c68a827f0506076c28582270a2a2482141c66b0c0214e450181a703661554638427f84a609340b18d15053e148412586ad010e09841328b5b06021cec34c82271d3a2d6420d83ad16b9076e1298e3d060a1b0c3ee827f0f9d058e129852104961ab404380851c4e154c1418163002a142c11682270a2a37140ed867b925a17b426c8a028a2b19143b68d2b1cba14520b1c5530506094c290824b0d5a021c0428e2704ca19ec13083011c521a641168b630ba617342798b6509b2058c0edc1db15d204f40cf41638afa18e417b82a902c51a6628184d30aea08642614687875a345233dc67b04c209945a946858cf6083c101821b043a2f7c5968357180119ee5f5826316e90df61be8cd90fc50df61be88c88cf33264206444f8702113a32ac02103bd19360ce81af0199192646a844a8c8f011471080728c57038c09241178c56011408b8072839f38fc0e7463f9c561eda315c47d05ae13a4286461d8c921142303c2530d5a1a7a2f3c365189512ae13184aa8bb7098c2f344ab8bce12ac2ed45e7817e00a46a6858e8bb702fc04088f50b1f00a441c458d8c9e19042f5457b97de07ec6134419904a209c20c879c8923124446645798082237222cc46708b21fc22b9c16502c2006a2b8c01f0f010c8e1918117033d157e05580a1076103ee1928119038603ec369814500de364a251c0fd020a350a236c8290ece209c3838860888f0c7408689fa888b09140b28d7f1951100e334846d094500062018445088e069c0008aa488eb19a423a84a281e311a407845578af23882027c04f0096067a27ec0250bcd0a3626484e11c3a0a3427e44e59b2a06221d9c3b309ca2f3c1f58bb489cb0f4c1ea8bbc87670ecc5ec44b38aae0e8465183871c8112c627689570aea2a5426185bf034d129e043819e891b17dc18184a68917134c6768e2c891316b402885850b0e15cc2bd81a680a332142d6400180020142243c001123910f60008570886700042ed441780021e1a208c001103d0fd6000861c87a3000430343cf800232aa124c00104910f260008686876f00042724177800205da1ccc0011d310e3e0008e8c81f7000407d4385800216321afc0011d0d0d360008b22827f000409f433f8002286214ec0010b1d097e0008dd881cb000407242378002367a10cc0011b190836000875084170004686420780021f120efc00119cd07560008cb28367000465d41b18002336a0d6c0011959036e00080da834f000432a419f800206ca078c6591ca1033e0008051067d017617582a1126d001e290826904960934675400180ba0864000800680c312bc1a5405d80c20006000820d005613443fd832880030004106805d090e122c4958947140a258a030c00112f1001e000820d0fbe0f344f1400180020f6c1064001835a00041af800706ce069a003c1ad041a067c57b87c9147e001c37488eb13e5001e0698061035a123402e80f116222abc1b98675019e1bcc4d38007141a06c414e419f891a01740788b1100c224f4551837303be1ba433a86f3000e067c0ea8a38800f12cc258800683bf24f410688eb13b90756069848d00ba03c45888aa300c219d406789a7053a281c0d8c2c512ad069e0d3893d156906b61f8820c833f1bcc33a848d00ba03c4588806100020d7c2458489052a0f24551836709a6157c0d689a7033e281c290895709da0a9426141ad80c20e3424584890abe020c1c783730c8d001e1a580070661067e3b28a1e81e31d2c0cf820701e21d2a0d3c00106be0d9c563419f841a00bc0cf81a71b661d2a0d3c1a7041a0f9c1f883db035a213c4f941ad960e24f4573419f833e069c10689f3127a0f6c4ee419f835a0e140cf86e9034e19d4030805d00020d7c246836713a20dcc4d389b30446208a0d6c6eb0cee0e140cf820d099a01840f8874a833f069c4e5406180c2121c245819f0d0a10bc56941a793b208320cfc19f041a017431f864d034e17ac0a081ad07b608341ec89ae835b01740cf864d0c7e069c2f581410bd212342458933041a06b424481b10f92) (q (ReplayFast.packedGroup 6 0x77608189de803b158400e41698346066c527818482c71d942a4406383b202d414e82cf005f10442614017802e3192012c6430c7217a200ec64b0c7a1db4180851b1cfe16942f4400b803a00941d6802502c60074052800b04ae1484129806302d200bc1168d06805f002c017802506d62d841b0801d075603145aa82531a0e139421f8ceb1a1d00be129800b04ae14840128163003a02940318169005e154a031c71304fa18f432283010ac216945e6402f801609940b18257003a00944578bf704e60da45fa802b09920294290825306521bac33b828d1a0e079403d8af2804b0074005825702c60c9412980cb004a00bc2ac82131a7900be005802509a600740b180a504ae1484129863e804b00740b180a5019a071451980cb0016094c2a9802f16aa2d742b5843f112e11142ac86cd0afa18e417b82a716fa0092017c02f02c6007469e800b04ca2fec2a980cb0166018c5fa81db89b634ba031c56b09920a2a017c00b0aa609945fd856b003a058c05280cd038a28cc065875b0166095c2908253005e2fd426d854906ca0db44eb87f517fd017e0248e9d07c500be2b58265001613240158a8b1a0e1bac0fc86770e121a140f8839b09be2fdc1b88ac0804b2a7c005821d16a50076129801d050600740058bcb0aea058c2ac805f04ca00945ab84d304ae14841928e2f005e130c2818260805f0d7c14e82c0804b002c02f826516ba007426982570a42058c1928253005e2c5c06080250ab215d416284ed03b6130a017c00b003a095c2908163064a094c4268559042609f41408442804b0094005805f04ca058c136802f169e00f410281dc805f094c005801d09a6095c290854900be09940b1832504e209cc276876500f60ee45b281f903c213340318b530eea348200ec00b00be099400e85550016017c1328b63005e2c5c1298219169e21342b3827e8433002c02f826516c6132400e802f162e087c1298a2d0dd619dc1828b59109a159c491407b864a0b92017c01d0016017c1328b6302c609b4129836916ae13240178b4f050a21342718567156100be129800b003a0c7c426856700be09945b1836916ae2d6410c84e100f61a14279802f121e2d2a18fc01d060b3a741d08bca80f70dac1ef8b60803b002c02f826516ba007458b80c10ef10076005805f04ca2d8c5ae856b04ae14840b18253060a21342ac857d0cde18ec33582190a76007403d8e9509f2068c18f852e803b011c00e8d2f16ad00765ac84e10d0a007401780731696050409d8b5f0816104a182c291044e058c129800b04ae017c13282910a4209c41398e9d03c2328c5a98bcb0d9a3a7c44d8e83060a1ebc3f1836707910b9626c88bb0e961522141c5771099017e141816300be002c12b852104a621342ac82c580f60a0474a42838016017c5ef8c0109c622245aa8253058a0a0c36742c596aa22245fd80bf044e1d9a0b4c4d30a42167a02fc00b04ae058c1398521064a094c16284d309da130c02f8577091615240d687650e962ff46018beb0b9e348202fc00b05ca2cb412b8521058a134c27684c302c60c94129805f1d3a36ac6df83490c0a06cc426405f80162fec5aa801f0176095c0b1825317ee375c01f834b00be1a0c34586750de61bc40b484af09522a2c5fa836517f21a1c4e6416997ee0ccc19883f302d21a1a1a5c00b04362faa172c2c50016095c0b18273064a094c109884c82d302247478cff06ce05a2162c00b16aa058c1628bf506d22fec05f8365070e1e0c74e8686858b002c6008b5504a60b145fd821905ca2fdc270828380560a0a172c02b09920d8474e8bf906e2020419486e90de60d2c2578282858b13242b580bf05172a2c37586770e120e6c1b8828b12463a745fb428b843a2faa141c6850ace2132092c125033d0a060d1869904c3205c10cc28b0ef103660e186d28017058c236855905ca1484131826104a6002c74a807b1b822d9c12281a303f6036426985750aee1a6410c84c309d213ac0c68e8f0506206206cc26104c62e3c265826104c6002c5b381fb02c611b42b3826d0a761b7c5c18b670ace09b43608d2f1639002e0b1846d05ca036400542138aea134c29084ed09860a742bb8957044612c4288824f1a82377206cc26104c615d42ac832509a6148427684c306be2e441c28b8b01b227645c1836d07aa2e3206cc26304c215d4269852109da130c1c28b8b053a2dcc06c835f172215dc5c4856704a607e41458211163a255c2588291058a33fc14186d51949002e2368281075a11b40b182810d5e098413182e504e2353c36680cd0cae18e433581c50392084c0058b7514662e241d38b8306da0d945c6845109220df4466421384c2098c5c784cb1712084c14080cb05222e140f887310dde0b940b18271019a0724475894d006a2e0a140c26104c62e3c109878704c2098c5c7821308da159c140822d04c2098c2368b750a7634bc1d38b8285032e241408047052201d44a08b85003a1b5c5c1459f8b3e1522236c16317960294172852104a611b4269863f8a92167c010827c8b3f0c9413984ed0f0111b60b18bcb014a098c130826d04a62e3c109846d0e2609f45b3863d0c8a1db41808cf70b3e18bc1b5836d17122e0c2b586de88db09841318b8f0426058c5e580a505ca148423681e103ca1e1c6b08b8f17120334065856b038a) (ReplayFast.packedGroup 6 0xc942b7857509a6148405482ef02c6093c2768c6b090e018c15f40a9864a15d426980a9067e34da0d8c04b003a15dc01081b10e521c3411180730ef106c600e85030a16012c192856f0aea15dc269800b04a6148426181b3058a06c421c8435094a06641cc42c5803a012c28184d30a42130c2ba83250ade0e141af873c83670c942b785750aee134c2ea80b11b7e06cc27742a38a7a0c5a0d8c50b0ade15d4151847703621b1c21a42a38a1610e214fc29d06be0afa13fc153131109660438bd6849f093c74a84ed0b21087e0108bca8363141c28186431c0e06c418b404b9cb2008600e800b04a6008402584d30ed20c943b885490c4a187c19f850e8097008400e800b04a6087c19280a51a7a156426985770ee2032c06684b10096071418b421f8e760086010821f04b2358210fc02100e2368a03dc105075d008600e825300f6134c10f822304fe0084171421f803a134c03d800b04a6067413f87710a92189430f833f043e0e3a145c4d31a8e37b4312861f071d087e501821e8503192c31e85ea84ff01ec68a4259814a345208fc5c5023d095630286090c2907c62758e9a83630c840d381b103e106ce12386c680f7368c129801d0a160c0411182e300da15dc710807b0cfe0284303821305a20a8c6fa407b803a15dc710864d04a6142c180822305c6141c0d9869f00f621a410941b3803a002c12983050a4235e417581b305a20d2410981e7086e0a2a03dc69f0426335c03d843704b109363ce88270f961f42124c27f0491007600e8254827331142e68c5e803b0074176405d8822268200ec05d0a7a04e4162807107420e6c199863b00ba094c2ab82810816007412c824d053e3a7411343a18f5e108444c428186660174129800b0c76155c1cd8e0102720b14038801d03ce09642908e0905aa002c17e8213050106ae32781ab198200121cdc139058a01c402e83330cde10e2199c05d04a604e418089648273017400e82c500ce19ac11383330b520eb409c437d875620ba1a5c4110a910cce6a485e90b7607da182c52906090ca6208860c863f32fc6d5430585de092a17dc35519450bb600e8e58833b06740d780c6858b08b412ac01d0e75017600e8d148097199c12a861f040d0076025805d1986007413042558ab20c9429686670a72187c16081a683eb26842f44017802a005a054c559064a19ac50181a680f7103c3a1405d8a420074192800b04a6017418586250a7a187c2a08de90ed6008400a8443034e082c16081f480bb094c02e8713003a095202ec01d00ba02a4130405d84e2007402e883104c1017600e805d00f201ec139805d04e2094c00586c3062e0bac2be866b060a007400582fd129a00cc15f85990f5e226444a889b17c61f8a140c7af11322254319889a80f70174023827304e20074290800b04a637b43b5807b019a071418b82eb057e00cc03b4255814a098202ec05d003a098400e80a9875a341a02ec01d01960982025cd07003b08b400e855900ba1ee4054804b00de319439481e50352068c2518e0b0a5d012e00e853d003a017439481e104a6012c3dc819b0346002c18b8a4f04aa0b1474f425584261a7a060c3ed076502fe1d983f11a3d01ce05f80c1162e095458c404b803a017439481e50f7202a42ac822d009601bc039404b809608b2039cc651aba14ba025c01d00ba1ca40f28cc30f72012c0d1807300660a04154852e85030bec15f84d9048f14740f8c6050985017600e853d00b9005e007801681f71b1c2e084c280bb094c00582810a423784116801d0ab20c941238069044e0794138813f00ba07c407d405d8976136402e40fb864a094c0058281048e08b41138271027e079403784b5063e01a400e8559060a14bc1768019048a0c5c0e180fb030e10bc22a847307862edc00582fd08261de444a889b038217f2176cc951ce5091e290831f045a00742ac83250016094c5748de91ba20bb433581a7044e19ec2db81e31cda091a176c00b04a608b418f8ae91bd20c246f082ec863f094c005801d045a029469e81e500da019c03886c30a760c5c140877f05d609142ac83ad0afa18e431d80a50d860c7c7108e72863f0ae461641bf837e1d82182c66f07510bb63d787e310e22264169889a85cb357417d860909850b3e07283c4858b0dac0c342c18b8616fc261428d91aa0e0422842858a4e069a123c2eb048e0a0e4d082be84c72de41318bec80bb0afc02e82b1003237a20b1c44304f1042e29084c2803b094c4268283044e0794129801d1bc208b419287711342058c2f684bb0a8201c43d7840f00160c940f281e3014a3384129828100ae35a444a8663037e0a141c680c5092e067c390810b0d3a04d407782bf00ba038c158428580e21ebc0528d69112a06fc331889b081e01b40f181e500ae002c17e82531c421a0418b805d057e10c4256885901de118c701840d0e421c7c74e869d0e6633e409a8dcf021a21fa141c253109a094c1168301044e07946f080a50ee201c403d8213050a2264141828b97de098c5bd4285814a01c46b4843885070a0c2e985cf173e308a12cc8ed16be09645f442838d8a098c5bf85cb17010a0617680871bd109fe176819e84cb187c31281a684af066c0d484a3028900860108e7e843f10442a4802102c508665be8df50115084e74187ae83e319ac4d08a030bd1))) (q (ReplayFast.packedGroup 6 0x3a7425b8d308ad7186c310838e8ab3350c13b455784e636ba127c107049d15260e385488aab11dc0c5455384be09422a4c4770a87062468083a0883b107440b43cd879a226a2a0c1e504e61d920bec17d0989060630d86210b4606021e6c895079a1f8a29ec75f1d3a1d2471982768a77076405a453586d6032a28ac89b11020c0c3f140af815602ba0c0c20b0a6905f60c0817d033d0f360dd88808117022c64c43cb8a8617ec31742d38f5e1f8c44c82d310e10f061e583c10a29033e06783cc8a2b301c60543cb9842305c60440cf8796033c1f58514819f0f2c0678c6c8a7318ec29343cd8f2e23a463783cd190514be3d487ad0f660e743d8452982be1132262c00f0989149e321864b01f50f061f583d318310e161e08e91070914960158b5c8a47190c325864f01f514561ea8c608a23209c40a882d0dc61f42253cb3701762dd20eec31103b9021604284a684933904124450b997a2dea176c2f305d90086010850284c306a41304507988a27645f64385870a0f02281c2bd1cde0b0a280c20f04362cba27ccb3901762dda096cb3b025a2eba176c5290c1903261b580c885cb1c2c0fd420585da0b9410d82ec83f708140fd8b2889e72c6c3b143b3867e130a16bc2c105ad01ce6668073042e0eca272c9a10a4a14a40ea448b81820ac21d9c21516910b961078b3085b30e8c3834199814a39020c2c64b05b10586260848a82bb05740c240e783420662071c16105c9030607180e6817f02fc1d983ef0181138e32786410bd112e60f688be8963132c4f5424d849a2bd2246c48d182112be235891e850b148c14244a998be229460a430d838a0c3224bc54705dd125628084cb11f512364528c58850f0a1c3f642f185e23a0415844878b7637c213dc82d102a209c24687d083e7268414041b18c8a165c4a840cf87a6320203cc2ef019e07cc1358521036201e442182e3118e37bc2b089a0836335646ee8079129a00cc15d82c30b4206c20f9c2ef00f20e64134827b09a63a5c0f9427b85de09a403c839904f60bbc13480cf00f20e6412684950b42121c3c644958732033c177807904d237bc0f9cce11a2d06c613581f3036207bc6ad82b0836309ac15081b11cf112460758e35047e006a245c4bb0a9111b664f8e1c88b7186415d44599bce3322221cc591c8a3042204ccf704f9033e03c80cf07370e641cd43c98d4e36ba067c439019d0e6e6f18d16850f1f3c14387dc85b706dc07b84690c2d06c60f68442819f0e642898079019e0da41cd82dd06da0e0c0d889b50d92108c16d439b819e0da403c8e211af60e644da82d70b861e3440442db98a2312427083c884f72bd468b424d9172011c0f780a504f506be6bd878c819f01e412682dd08b20b6c3648d59084607341d28d6907560e0c3ab81a3035206bc235863b02b2102c204839b019d0b6e0f780a51ad20642126c07907320b6c36488090a8a14dc6ee8445058200cc16b81a91c4235a41b5877d04990b6e22d845900f20e640058de705b625342a28537006611b41b5877d07560932243c1ed1a2d11b67108d7b1a2e07b4261445b88b6335c0ac445b80f206441d28e9d1436056222ccbef188e33244ec444585823592221c271117506660cc8184883715bc20d425b8972096a1c9c3110e690a4e005829286eb0e4c1ba4055822a0152105c1d9041510fe2418dbc88270e6458a43f38e6e399407642db85b6202a120c16104810f8e2bd832881830f5c0608c6684232cec1088bec879331346288b7b0e2e2fba1e3c40f19810be62d285ea8483090417c40e781ce067a1dcc26b1cf20bcc15d43af86221cd42c140fd81fa052210fc21f0f750abe43183a08483090415782f6875b0e1432443a9993210221d0c08704a102fe68f80bf1a760eca1cdc4bf078d0e6629f82ee8667197474584948653311c4528bee86470314061819e81f703ec0d341bb860606ea182c7a1106a1d14425420583f62cac1028bdc83f707ec108820f16690c06043807a82bb057c0ae42ef801620ea176cb3d04222fba175c00b0f45069607f8107003505760d2875d02ba0ca2082c10501fa006a170c0e5078d01de190807685b72114170879e841702d410542c5919a11643fb845b119505960238d5503de253425f820b064605941c0801b02c21832151c82d104e119c3e8407780ee15cc28a429f8312062c0198d9284c7069430e42618342022c64b424f9b260f42110c8790e7905960b381650c19087e41082db10f50496106812483670d7c2d641b1806a35420b1c4b7097e16b2054cd03001e0caa03dcc950036036c0a44073983a0884598404b839201ec5d240218b260af200ec2a716f9002e10f802104c202a4025801d0aee0084285800b0f721ca4386822303c21a7c03984a3110d002e0b1801d0096142c054800b094619f2005c163009608940f18253001602a4025810301fa041400d82450545058e00e80210ade012c0548163002e37320b1c01d0096142c11281e1003a15dc010821304c62c6c3bc40a9809600742b7857509a6002c129816301521ee439481a9015a13b4635870b00c60a220b1c163009600740d887b90e52066c0d48d7282c70084130804b004200740b18e110aee142c0d8872903c21c3434f8073110d06c600e804b0a06134c29084c30aea0c942b7829e82c700840d882608153) (q (ReplayFast.packedGroup 6 0x55c17580ec82af08c410941318012103c21b8cd70426002c004830481c7002403c83990a3203ac1b0836b09a60e8c58880c500a2088c033806d0342038c005828b0f460254098843901db313c6218b7b02e202fa075c39906c20dac0048079018619f426983a316220314047851900a201b42a3843906f606ac07680eb04d60e6404785190ce214f41c740eb801203aa076c0c50186002403c806700da0e042268323059e022c075c2690a862bfa071c009087206aa028c3ab001201e4111806d00ae067c02883990cda19344178427074a2bd43ad85050a12177425783850eb235b422a840f1c4211f404b8a33039a0024208841301d603bc65b810901c614bc4388893110212040ab839d088e06dc3f340eb9bea03b414e861480a31d6c05083a516223844004807900ce01b400d81590732023c7108d6f09a6351c27481c9081a03ac02882be83931d6c05083a51ade388451981cd001207240fa836f08d60fcc21a873c83930724473836e839307340048367086a12820acc75b0142002403c806d00ce0e6400d8223033e0e9428c8b111c22388451981cd03f219cc06f82d1039209ac6a384e9081a05640fac367094a18e447041598eb6028400482b9086a084c0ac41c9873235bc295405189aa01420cfc00900f2067c036864d039a33a41d2801909a61ab43878521083639e410184e9039215240fa42038a42006438786ad048e09020fac0090a0a058c57f41ef8e8212e20accb4102b214020e4c3f509dd067e0368df50eb505de6278c530c1e310a0b2c34506e901d603c800900e904fe011886a81cb09a409f816504d20ddc09f80e504ca05dc29086ad1c820054293838a82ef02b428f41658ac60c2c672413f8a4212cc4f2413d8bc60d4209dc337081503f618e887081cf17dc13040e58c4a187c2df40d787ae15ea063c0e704bd030641e87e505fe220a05fc00b0fa901de1fe82ce80e30a7417681a680d7002c004879e80cb1ac43de81110f5500260048103018e01ac0328009039205b418882ee8097044c07e4009809607240048ce8809701dc03888428013012c038800907320c9468b404b833a0026025839900ee01c406180c10a2607f405f822900120bba05fc11905c21b72004c07700e20e64060800909aa035a004c07700e20e6406085130536030c0e4804b046601ac03d801903fa38441408daf06ae002405f874681af07f406183b50812345a060c07700e20a4417780770186012c06081191b92101c2de82e0818303044b881c9009608cc03b806b0186030409f80e50572035a072c30104d5035e03b80c1017f04ec03b80c3009607243478177017d030603b806b009607240a48d990226030419584bb09ba1d1a060c04b039205240898d9900ee030c038806b0466030406b876f1b5e07bc45f85a100f62684121819e81af012c06080d7057613642a3873681af012c03b80c1039236640a48071060e0c4c0b18cd30d920eac03b80710b321f0413d40c184420afa05fc36b019d01de649804b8096072467485ce8097031c0a080e5085a0e3402582ef081e0e6403b832506420da406b80bf0bc6030405a820312fe0fc452940c18a8e22c413d882b050e204c1f583f10cc609fa05fc321081e138c2cc8873040d01de06380e5018604f4035806500960bbc1cc80770d1e02fc0fe8164817f0724072842b018e030c17780bf00d6012c1d18933028203041db843f079218f42ae81f48183030c0e4824d047637cc0608269057502fe07280bf00960e640fe80c7027a030c035806505de01dc34781658a8e231c3c68cef079d02fe06380c3028204f403580e5085a10ac02581c90d1e05dc05f80c7009605940f786c882cb0724072842b018e030c09e868f02ee01ac032804b00ee0504216829905dd02fe00485bb1aaa12dc25e8d2f0d46059423d85e1017d0a661b4836b081e02fc2cc82078a8e09ea072c2ef00960e8c1d5842f108604640e4832519a20294347805f0532093411d8df301ca103431d86430c96081c17145cf9086012e6b080a3014206a4038804a8b9721e415f42e183921a3c1704299853232fa063c1c9018e028c05086db009511962e5846508c61f6a029c0530035172e42a84690fb10ac61d6840c851f08fc158419f851e2cca043c19f0182021a2e2c5c5037a1dea2e2c1bf0f69110641f884708821f522e1c1e11b8116fe29980fa8b2f06d40c38274837f07040df41b389b206ca280cc4d16f62fbc625859718a5084628082108ac3022c3cc42418032090412844b98cb21842244c8a10a050bc60cd81a909460522043c08705e110fe2b084b8843301b410c44178032105a0fac5bb03e90d4626a848884c30c7421f41cf89b20d420d0c26105ad022e0d081a90115062601481ce8263364c0c4412f825e04c459245b783c2335a0f5c6a703d6192c6b245239a46219a1d6c63b0a450b0616087c684c712fc13183ac87af0f5c1f783d51785167e02389408b2f133c2ed4591817618b22becba3181e0f7460a457b87ae31dc1ee8bc687af2f2463c83d718f9155e0f185568aeb078c6d7417f86d60a7a0bdc17f02f608322b9c0131b01156611d85588a7b0c1c30643a9826e21641d442fb803602bc17d45278c76149c6cd44ef8cd235b202dc02300b50cf64fb80b18ebe14f2056c4ef015a02c419e453d8a7a) (ReplayFast.packedGroup 6 0x18e467a81b283f703cc70b84d90a4207d40fd810b09e213dc16c800901e601e40f282af09ea07a4105862303b202d44f2825300ce01b40fc837b086619b4098820103fe1a3410182bb0c560c8c2464203856e04dc330420180121c9c0e283930a46372c12741ff88020ea424882ba83f7076405a81f503f6378c139835f0b4219c20bfc0670d0207140bf41fb8b0a162c25f862301e6002403c84d903ea14844f2806700da090415781f705aa191c1b58dfd161907d626c852103ea168c26141f58c42186c10581b181e6002400280d081e703cc310861b036214842a38e27067e169404a40f38c4606c426c8521122e032c36d8adb033a0e341b58dfd03be13942ef85e31406002413a8599067e141427680ed0be603cc16b88270546313c199821e83bf144c0e4cd711a8d06c600480cd045a205a0d5c009087106a60fc807880a30024028419f912a0e5444b40918122224a0c8c1911826132460241918996134462e418d858605660828dcc823b182c1154061831a2eac005819106d20d945e48061178102a60418cb5023901860cf84d700c22efc0548371176206a45d584ab169901865d881a9033e0564593803f00c106a60cf8159164e135c1cc81f9041206a2030c365169a01845e041a98c522eb20cfcb4d03522c9c5d5803517b606ac004819f03f208044a68bac833f0da40cf41ab86d22f241b28bc117b62eac26585db03522c9c5d58bdb03f208042cf8bac80c3020400f80bd00c22eea0d4cb4d17b602ec1b4805707322f240d0c0cb0e2106360c68b2704362ec20c8c8a5177906360c68191169a2ef41b48159033f2f6c5d584cb1792176c1b28bc0832306344ec8baa831b34cc0accbab1c222ec41d38bbc82af254c1b740618de619d401f837300c20cc20aacc990561052600283230a76034209fc1410066385c57f409589b202542b5412584ce391208ec02904ba396a048c10f036e117c04880f70d41041e29c840481ff066c0d4814881e7103c20c81f10bdd03b606684ed03f503ae019814110b1039605d876681c7002c564403d807a07fc09f40d1844e01e2066c1f900f2289a05fc503057a0a9c1798d12814f0f14067409f820e00e204ac66709aa186c296856f0e960eca048c155195d023e1118dc080bb01bc6a1405180f2032a020c00900f100167088041018a002403c80050a120144033805d04ea36541b583610b2e0a7c6ca8399062a03fc053821880bb01041c6800900f2088c27d808f00ba024404a8da50e46115420780c5001201e400285090a0a0144033806d07320e8c1b08b11051a027c3ca829f014e158428b40a784d2279204fc66513c214cc17c409180120e643db405d8732225c02084fb001201e41118051000a023c1d18b1106c201b4048840f0d1a01742b040958012152c2a7854d05c60e8c3d34091871a2ea42a5854f05c6216a047c051112901760048079000a142428282230732042c29085b50b420eec140858d119e14ac1718269055e090402e82bc80fb091c010405d818a030c0048079000a142428283990b26376c15281ad08020492020c00900f2088c02880050082388423e84fb0732017457a807d115601f4098870d0012210443a885f0f6a227c135830706260e242a8809f090a221445682750fd6054c32d86530e7215b203ec1310e1a00241cc883b04d60c4418982751136225c44787e308ce23c202ec00900f2001402e864d0a1214140368399021616d432a8161071209a457f405d8c9a14142ec85df00b901ae2dc86788083002403c80050a120144326804100d601f414089510c96002421883bf055606c203ec00900f2001432680a7019a0714020806b003203441118dc10a12141402881f90e0e08a441b81df00fa13041df811d0bca0f3c14e86030c0a11ec12882c5016624141e080290c5a30d46128c3118820b1c21d407d92ee0d4c30a406b8bc617642ef855b12ee0d7c14286148083002403c806d00ce006c05380cd038a28cc0048079000a1424033806d06aa349417d855b0bc600240728afe800b002403c806700da0e6404780e3000a006402087c305f5010600280a101c603340e2800900f201b400c807d1c22014411181f901662c440c88439021201ac129813118b230445cb8c2f18e62f142688091008203cc461406b801210e40c880cd038a04c45e2806b01ee02fa002c051001201e4036800502ae10da002c15901d6002403c806d01c6088c51980050732146400484d31a8e21f4145852b088a13a400583f5012a37f40764159801201e4036805103ce055e64c815681d7002403c806d01c6014432380eb02ae079a075c0eb0732002403c806d00ce006c071864704a6034428c80510446351c43e854702ae13a42758707086e3844338818d06ba04c462c8c11172e30bc6398c7509a215e2075c0e30c9a0e6402880eb1a8e21f42a38cef09d219c40d341578732351c004843903e103ae004807900da038c323839900ce006c07583bd0a32134c6a383490e5903ae07183990a320144004807903f202cc21b822901d6094443e87071c2204c462c8c11172e17e461e4131873232c2075c0e30732023c0048079044602942048ce90be21c6c10940e381860e341cc851900a2002403c822300ae134c6a3867d06d613a4075852b01c6092c713830f0c020a2c1c786570262)))) (q (q (ReplayFast.packedGroup 6 0x45e04883ce81ef02441c740ed81220d7a074c091067d037e048823681b7024410640cf81220752066c12f0ee502d600880190169031e00880c68193283c5a940c780321562062c091029601bc03d40bf8626169c16140b58aea370a02ec5d703c2192c112827d02360172030c3e507ce0182055c09109a6177c2ec8505082216941a540a9871a0682053c3710955028e1b980a8814301a40a24015802a1c943c9401b80d201bc00d4091864a0072044c5730211016634b869301f2003402c808c810b170409d407d81560d6a03bc1bf0b89001e1cc800680e3001408b4065864a150200ec01d00ca01ae005804f10750196005883b0622002c41d80650626226a032c7e308d21f8c005883b00ca01ac031840f00e2224421381bb112901c62fb840f003a00243d781bb112a245c2578057012101ae032800b003a0e6441d88970cb600243d787e31a2e226403588951ad2245c050806d086a047c1694065801600741cc883b112e196c00487af0fc606dc17e8065113201ac44a83ab070611ac2cd80f708c2224a035c74f0e3e0c1c399880d1101019600e885b001620ec1be889500ca0bf400487af060e22042fb89c680cb00243d787e3036e0e6444b854f0b3217b427d800501960e343914063860e2202027c399009d017e1cc8311009f001c135402583b202d41a6804f090d00761cc886c802b06dc0dc8760800f005448b8006802b002400a807900da001c13480650a42378c2a48afe802b001c29081991ad1001e17780650012148411782690a8e151400a80cb15b61b6c1c6836b1bfa001c16b82c1113a18a403b400784d20054065836b06d21b6c2a3800700ca002416182bd01be007401282a90f1a03b4410805f0bda07c4053405f85ba108c0bb4025857a38d4067401d802a032c1348065057a0dac1b48545000e1484116822509da376c06740158a8a151c134800700ca0024002807900da00741d180d10bda2bbc338801504d2002403c81e900c60af200ec00900f215142908e2105820024002826900ca034400480791ace005602382c3057a007406f85570911001e0038de30029001e24b805f002a3374177838d002a001c0328009045e09a411c802500e2140c25f806a80e3009402f801519a208e41c68007001208bc38d81ed00d7229c03b405f80fa00540048079000a125c052852100be3784062806700da0c94003806502c202fc12c8323062e09141568c9907a1017e0048005002a017c13980d080bf002403c806700da0054052806504fa078402f82691b5e02fc15582bc80bf0054052827d092e001c03289e502c2136c0388dd700d6017a038c00900f20784033806d00e20d9c05f8317048a0ab407584990f1501c60048d2706de09147478b7d1bf20ef4218405f892e00540048079014a09f40f2806700da00140058325000e103c032805f06820e1c67c82fb068a022420b81b500e217a432b84651082124c38e8715088101c633881a700e2374415e407d8012009403c406b87fe02b2012c015047609a4192806505860af406f8b7d045a08946ba84d303ca078403e81ac802b36ec00a8025000a14d2012c065000e09a400a8025001208b40368afe804b0dac028401584d20194004801500f2067403580250a26229c2f2833f05e60af2012c06b002a002403c86db010a21dc0328ccf04d200540358085004a002469f4025801201e456d802505ee0334028838d081e0b0c15080ef10420e6c40e879b1022206c32d88fe810b002403c8917035501ae0048ccf002a148412880790db6067404281cd045e0194003826900a20e340358077819a1442035c4d30a2618a40fe847d0a05005603b826900ca148415e80150552007411684d30c2a01aa00ac2690a4209441d0801501461b6c116822509a60b0424440a3857a002400280d102920b34244407784d2001c03280cb057a0b0c00e813f1ca60dba00ec23f003901ae72f822c800f001c0358315000e151c0e285211bbd01ae23c8007800e09a41774007800e0714290807702c237b46ef8077014a0714004847701920dac1b3817f070e37746ac843908622b046f489b100d600cc0634077814a0c940e280090b0608ec03c8b7d01b603a2003c1c50a42001c0ae85350a85001e0908521096a01dc2a480070e1e0eac23b8dd502ad001e237800714d101de0e280090a4210c40518155032e028403b824b04d21c9a03bc089064208fc12f849902c201da0cbc1211b2601d40e285210e1e2df4128816d01be065a090c521002200cc356830d04a1028e0e28015014604842a94155801210c40e2806502aa0ff432882bd0a4209a41bb824882ab05540aec269061235e20aac009086212b40e285210a860dac00280091d12388420680f39d3a0342032c0090a42136431180f3000a01e403681f513ca06c40ec81fb016a190c31c86450b0e042c27b81ff00ca39ac39381c502ba18347078431047e0552032c0f30c460014004807900da07d426c89e5036207ec0ec80b50b0e042c0f481e503fe13dc31c8065197210c426c85870b5a080409b80eb00d501960798623000a002403c806d03ea13644f281b103f6076405a8587021607a40f281ff081e13dc2f980570b3211542d6820101de04dc075806b00ca226c44b865b0c221d4c34e87af0db204d2100c3b90576006414741ff8c8a) (q (ReplayFast.packedGroup 6 0x40068003157a0fb44c6400380ea00bc01586e70de61ba4000800d00b2000c4d484c90dd9000e01381610005016603a8027001a000c1f6805902c22c2a02cc00d09921c02017c001001a2bec1f6899c8003000c026800100b200bc2c48d09015e009c040809308fe13641b582b912a233ac03e81a302ce0e2c19c885d0ce6021203ec003005e024c02c804d004e0dac67580af0b1213644a882b90002342404080e108fe073c19b838b00fa066c06f8082810303842c4847302be023426c82b9039e323c6468337010102be0008ea48127000c01785891a120164000848508fe17fc26c86210a6603ec4a888b6811b036408080ae805f03bc026800100b200bc24c800308fe01d447e844b089a14a431c864501ba04fc13782b9021200cc041c85d010901d61b58026805f126400185990c6a064c0c78631090611fc446807502ae11cc0174075893211fc241888d0006166431a8193031e18c447e852911c600be01787fe80b3131c000c003090a120424180750396127c0008e0f11a610a408c840719e61704560814c8003000c03a849f039601642c48d0908520464000840302c605345608a6a80b3013403a849f01de11ac24c82f511fa112c02c8643085233ca000c5b9000101d6013848509020e7c04180030572009c1cf8485090222d4026802707560e7c2428ceb14d204dc262815900ea0216006802b14ba29044de89030dce085422b870280eb03042a388a280b3000c2cc8635090a064c0c7863109061fe446b802f111501361b08026805f0c0c3d240278056000c0138993057225a40068125137d009e001802713561624006802f13a6013473485e307ce266a026c04d001900be006802f009b0fb44e7402f801a132401583670dda26da013c3db001b0034242848308fe009c460839f1165009e017804d130a00ac02c8075004e2a32041c46b116901d61b5800c80b30d1c0018485090211fc02c8075118a22dc1bf815f066e073a03ac00d005e01d202cc00d005e12142408083038e061c0af8058810700bc4fc8003090a120423f88c5116e0dfc0af8719030e066c26c808186b2254425e808507160ac421c8449023501d60e3818702be12142408059873e22d2026c369001900ee08384010e5d0036017802b13aa264c006836d139e009e0b78485090211fc3f787f311f21fc2006c34702d600ac4c980270006062c15a89c901a603ac1b28703136e1a5c349808101f200340468059024e00ec0598791122500be001802f1c3e2752017c36b0056000c70f89c300ea000c26c8e1f005200bc2b38577023e14c454984c30996137c4858a08805f01d4001802f1c3e2a34026825300061b9c38186930126296431180b1003901d6242847f0016212c1cf8848805f000c0178e1f14dd00be01789d50106274c03a8e4c81073844489815500eb1bdc37f80ea805f00bc0748083090a120c0908155065e27f4483803b044600cc03a40e9805e2a4c0418e4c809b0d8453a402f9c3e000a015c00302b624a40158e1f128500ae01583df02e6259a015c96102b624a44aa800309b200ac313861b0c42259c1e9895b1cc6162470d83fb129200bc074820b12da24d42648121009a0d844a7402b800613640ad892912aa04f44b6836b12ce0f4c4ad85891c72386c2e38949125e24fc10b802a82c304f42f1809482b705cc4b3815b07da250a0adc36912a9033e28e80ce82af1204241847f11c611c446d4121890a120c19a40eb86ca1b9c4db40838dee1bfc1b086e714e9000e075817d13aa055c001808302ee05ec4a1815b130a0dac54686e70e061bf435f86f5072e05844ea812114de12142418e4d065e0cb466a8a93007e137c4fe85770a1e088c483416189a60d0c549412181c2386c1fc8161097e130425d833b07860de41318121093610ba0bec17702ae1334376815712aa0fac1b5896682f703ac0ab842502ae03ac1b589d507ca266a0bbc0eb0106055c4db8a7507d60dac55e41619c360fe425f84ff02c1056e0ab80eb02b60fc41f7836b1519056e1f889d481d7055c1b484db01d60db44e740eb9c320fbc4c9408382ae0d84041836513a9020e1f58367139d000e001836904a625541b289b703b6244c04086e7196a15c2015c46d1c99000e0ab800313aa0dac0ab800312862a341f083ef07aa2a1c4c28a8113aa094c1b08a7501021b9c38186930ae2241c075814100f205ac0fc81891385000e12983e507d60f64001815b15f6273c4b38aeb00560d8455e80830dce288c38182690d7e279c3548a668107121403f80830e061a4c723857102d603ac48d4003800605ce1b589548007000c0bb817306d626fc35486b50de61b9c1b389b682ef09a41b589c080070f641f883e500060c640b9836b137e264c4cd89ab030603ac1088591122505ce1b5896882bb109c37d415b87d60fc44d1415793e226941b48a9906c225cc56284d10dd9055624284831d45051e00589ba800310a46798dc9039619b40ad80011c0900b6016869503ad04ae0818147038638ea094c5ab0b462a72048c129025605ca017c091005d0526048848a812b024404a4145812205ea083c091020d04f6048813c827f02440d940878122021a09dc09102f904be04884e481f7024407d407b812201ea06cc09101b100060488000824302443b2411f812210f208dc0910865) (ReplayFast.packedGroup 6 0x9c62f800100a6008c0708c5707aa0d9c62d402380520074177802d0ebe005400f84eb0ac608f40138c5f17660f7462b88d10089000600a801f003a008c0008038805b005474e8029802a007c00e82250047023c588401f98ba005402082ef0016007c1368b93188a02c410e8c050322074435c86cb052602ec5a282910092089c2a3827104d208ec0ac818d0022116a00fc015003e089c4fb82ef1b56048c0f481ae803f317400a800b05222aac5a28c2b188a30140c88022802b007400f8c05188a083c5c98041002a03945a24015802a007e0278c05188a083c0148b9318aa0104177800b007631740c8804d1bc208b4113878500ae174409c85d30b921adc62c8677124615a400f84d917663a0c35581811102226c71c80830bee315c3a6802d0c2605c4308403b841e09b4020800b0076074c35a86bd0da21a244888c2b044607845a2803f0176016c0938886809f3014622820f0052315400585c7009a301462280291726010402783990839013e107826d001600ec0e986b50da224446158223009e2d1201dc4cf0075013e107800b007e02ec429404d98aa01cc62e4041819600140288c0503f23174177804f172602cc1348d0b186d00ee0018c5e805701ec000814a801b0024061800500820034003802b05de01b420785ed1ad20d8429b854503ce0eb4045809f078d00ae17783ab0a8e017c02783070799003624b8007009a0104002822700c2017c02782b5001a001c26c804100ce01b40fc8005001202cc1bd816306d638e42c283ab06c20a343f0803b03ce0b14015406187321be2026c0410186007400882ee808b215c0228c5f07d22eca023c42d13060bc454e404580c2215a015cc87183630fc5cd40258206070c01289df00de05b2013c02b0bbe009a001c0450732000c2828162800703742d08002808b0e6404a85470155010e09581030622070c03480ff1a46031201ec3070ea100de4f785ca8047085c01188f3007a125435a82df069d00ce13b818504f100be17a8894801f003c0f54025822a028200fc141003e0134012401f85de0504736804701a2007c010c5e3004e02540b1401f806639b40238015028203441cc84d300e213ec022804915d200bc00f8521045e076c15e8295006e179430a85050042164c2ca82a90796152c15882511b82131403f84310b02071c1c680db02a2225c44d88810cb617dc2b6856505d100de26980150732010c29081410cfa094404382f301ee127421c402181aa008408b401f803e009601981410111007e43282ee802b0bbc03c853f00121072008c5a10b522a72000c00f00220694177803301de00041cc804f0db60acc00f81f9144e00541448512803f013c189830705fa032c1c686db0732007c01282871026054c48b82a31056198c06c4025844a08b427681f70512351a00fc0cb102e08941168025015d0006019839900021074048822480030bbc00780330732028c35580010ef213cc00f836b167d007e01b803305de003c1cc80a901461aac000877909f2005400881a507d60f7c5a1801f0b4e0ae42f184a7045a22c200ac1f9014d00063bc887101de00cc177800f002204140d28399015200dc0518881017a107411280cf0002103c3d7841f082a2254448898301d20572000c509002a1ebc3f181530182000404b8093016e2c7a000c0b901760002060c4970a29025e08681350d361a940a98093012e02dc54e81750b420fac59040bd845a1072054c399006610740ef822c814f0b9451340a3829e08b411284ed03ed00c627680dc8053028c01880291725028e2928c0480ff27fc262844e80e71384258402789aa009a02bc5cd1b7100d63b980cd0259007e01a801f188d00d602b845917de094c452401f803e2cf401a85f10655015e00f8b3d00ae38446234057803e2cf42f8805704460e64314405780160c9c1f1401f97de2dec02b850b040a02a4619801f189a0da42fc8c46803f015c0398c51003e0e644538225015230cc1028bef16f60304623807f18920d9474e80a7189501fe0548c3317de2dec0608c4700ae142c05185e6803f2dec0548c3300fe015c102800b17de007c0398c5109d613b44078c270dca08d2054c07318a20e6402b81df000e01cc62883990152141420e40a98a422fbc05484cf1342314a054c05700e6314417782690a16002c5f78b7b003e051c35e86bb0d221cac2f8810b0afe171c6218bef025e314c2ce860f0b1e313c1b38c4a80e702a40398c4d0732038a054cb7b00e6313405e80570a7e02a2039c36905de13ec02b807304a60ca2074c4ed0005037e1cc850e81bb0e646a340d9850e262441540d584aa045a069c15300fa1b8417340cf863a0c6c43740c180fe134412e84fc815f001c67040458282010c022813a813f00241d180f2804b0eac31e8009004a09d40578399071a152c32584fb10fa17ac20788971b4a2252012c00507320da41d584e7038a2c0c1d185830bea068c2af809f004902be28d83990e7e139c4d0409183c20072016c0d500590006000809081270004223408d80021aca042c001132d020e000878881030004099407d8002065203ac0010c6d01660a0822c809b05146e6402f808a3732015c4d501da130a013c3990a19003618f833c80071f0c26a8d47019e130a000c04d0002003403a800307ce0f7c4d1400380ea))) (q (ReplayFast.packedGroup 5 0x444c8779083a1ebc0048895033e34a2004c84d001e000410987af10e222642d8801d001a226c35588810bee00241888a691126166c2108e7508ba07ba004c41d109a003c000800d04261ebc44c887101fa1de444b87e3113604340de81f9003a002c35588810a2a0b240048081052e026405b809b01ea0322004c3030bee054c086865f01a60214117854d0ebe223a000c84d003200243f180010f5e005444088970cb60b6a004c41d003a004c0f1884d062205a44328011047606944af400180021074004884c80030054440800f10e21de4426801d112e1f8c0dc8153000202c43af829b111e224404e854d0a8e226c32d80e6800310744268001168e005400e801303c60794007823d047609c42ab822d134205642f6828302860aac0a440018ef21f8c00a88810026213420e801d0446142412b8047153a22540cf8001098222f43af80651135005600e86ab1099004e20e8227112e00746e0888f0a9a1de404e884d04b6003c43880fd083a141430a8509000226840238983007a05743d78497081e220444881bd11360fdc2d9865b0bee224c03a826108d6180c382815102ca1142007c84d083a00740f0825b001e22a4009811c801f213400e841d03c2031c00a848f002e00bc1128311001e37342aa4017802e107402e801c802f1f8c00b888102a60c6c3bc81b9112e226432f841d003a170c447854d013a21343d785b71122043c2d7808d0bee00662a3889a802f213400e841d03c208e41508032802b107400e85c300023782009c2cb0c2900362a3884c80130c44012400386260af415d84a302510006003822300060e641c883b1003a21340f180090a1202fc009814b04ae07742158d1d00422a7415f85930002003401b400183f2035c2be847b08a627641b180008027000c1cc884d001202fc003822307220ec43d7803500420b0c4af830711361f8c44a88bd1101003600c801304ae34740898e73153900261cc800704460722001c39907620e4400f8327001607e400180070952088c266839907620e440fc89d9165e001c74e8c0d007e326c5844007803a0e641d88391044a07e4708801513b2141c00584fb109a096c0638007174605640348017001e152c2738895112e01dc10981f3081e3692003c01507ce0fc422180211829001600680cb001a00140ed8014800b008c00481a90046094c002800d064e064405988a516ba1ddc0038be68047032c006c2ef0a8e01ac44d8027001a008c1c688bd0fc5009e03182ee80470eac44a400d85de00341d7401f92e200560008015003e13ac26980de80030074177802d0ebe08ec11e83870ac6005400f802909d6) (q (ReplayFast.packedGroup 3 0x2c17880430fc606e40a9800d112a067c00388bd11360c4c00181290062140c5a382ab0aae09aa006c01d05e21aac44081cb009600340f281e3002202d400d802a8023072c325854b0ac6223c23a8833013a226c0738890801b031c00d82248017007420e884d00121aac44b80011132197c007887101fa1de400682f508521f8c056889100aa044400883130016031c112822700420632008c88102a606e444d85150bee166c23480f102f21d5405b807c801b007420e884d00121aac440800111321de444a819f000e0704005889b0bee166c231833280170c4c0c0803100b20b0a003cdc1000e089a004c00f10e2) (ReplayFast.packedGroup 1 0x806b05de09a4000801d05de02943af8d6902620012000c399112e007420e884d0ef2003c43880011132197c00486ab1102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22372 : (runProg 6 (evenMask 217) (s22372,get4 s22372 0) p22372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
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
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h70 h82 h88 h90 h92 h96 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4513 u32 32) u36 36) u96 96) u100 100)
  have u81 := (R (R (R (R Z4514 u32 32) u36 36) u96 96) u100 100)
  have u33 := (R (R (R (R Z4515 u32 32) u36 36) u96 96) u100 100)
  have u97 := (R (R (R (R Z4516 u32 32) u36 36) u96 96) u100 100)
  have u42 := (R (R (R (R (R Z5710 u32 32) u36 36) u96 96) u100 100) u106 106)
  have good : Claims4 f s22372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5183,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,Z6260,Z974,Z974⟩,⟨Z2224,(R Z7245 u82 82),Z2224,Z2224⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z201 1),(R (R (R (R Z5653 u32 32) u36 36) u96 96) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1185 24),Z6547,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7836,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3327⟩,⟨⟨Z496,(R Z5984 u92 92),Z496,Z496⟩,⟨Z1509,Z6679,Z1509,Z1509⟩,(R Z2671 u36 36),Z3666⟩,⟨⟨Z710,(R Z6124 u92 92),Z710,Z710⟩,⟨Z2022,(R (R Z6981 u70 70) u92 92),Z2022,Z2022⟩,(R u49 Z2921 49),(R (R Z4858 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5267 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,Z6330,Z990,Z990⟩,⟨(R u42 Z2258 42),(R Z7289 u82 82),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u118 Z3214 118)⟩,⟨⟨(R u79 Z328 79),(R (R Z5729 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),Z6576,(R u90 Z1262 90),(R u90 Z1262 90)⟩,Z2502,Z3439⟩,⟨⟨(R u79 Z556 79),Z6019,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6730 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u118 (R u113 Z2733 113) 118),Z3760⟩,⟨⟨(R u79 Z747 79),Z6154,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z2059 102),(R Z7043 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u90 Z2995 90),(R (R Z4942 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5369 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1058,(R Z6451 u92 92),Z1058,Z1058⟩,⟨Z2319,Z7485,Z2319,Z2319⟩,(R u127 Z3252 127)⟩,⟨⟨(R u24 Z372 24),(R (R Z5775 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6618,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,(R u113 Z2534 113),Z3498⟩,⟨⟨Z606,(R Z6062 u70 70),Z606,Z606⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6826 u92 92),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u118 (R u102 Z2796 102) 118),Z3859⟩,⟨⟨(R u15 Z767 15),(R Z6194 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2130 u97 97) u106 106),Z7151,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3061 127),(R (R Z5019 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5461 u32 32) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1087 24),Z6507,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2358,Z7754,Z2358,Z2358⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z441 65),Z5858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,Z6652,Z1414,Z1414⟩,(R u49 Z2597 49),Z3595⟩,⟨⟨(R u79 Z656 79),(R Z6083 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R (R Z6913 u70 70) u82 82),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,(R u127 Z2850 127),(R (R Z4740 u32 32) u96 96)⟩,⟨⟨Z948,(R Z6215 u82 82),Z948,Z948⟩,⟨(R u42 Z2148 42),(R Z7185 u82 82),(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3109,(R (R Z5127 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5193,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z978,Z6276,Z978,Z978⟩,⟨Z2238,(R Z7253 u82 82),Z2238,Z2238⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5668 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1192 24),Z6552,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7845,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3357⟩,⟨⟨(R Z507 u106 106),Z5992,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1532 90),Z6690,(R u90 Z1532 90),(R u90 Z1532 90)⟩,Z2688,Z3690⟩,⟨⟨(R Z721 u70 70),Z6134,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z2028,(R Z6985 u70 70),Z2028,Z2028⟩,(R u113 Z2946 113),(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5274 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z6410,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2275,(R Z7340 u92 92),Z2275,Z2275⟩,(R u118 Z3221 118)⟩,⟨⟨(R u79 Z340 79),(R (R Z5746 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),Z6588,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u49 Z2509 49),Z3456⟩,⟨⟨Z573,(R Z6031 u70 70),Z573,Z573⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6748 u82 82),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u113 Z2744 113),Z3764⟩,⟨⟨(R u79 Z751 79),Z6159,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z2070 102),(R Z7049 u82 82),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u90 Z3006 90),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5374 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u81 81),(R Z6460 u92 92),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2338,(R Z7655 u92 92),Z2338,Z2338⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z401 u70 70),(R (R Z5781 u36 36) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1364,Z6630,Z1364,Z1364⟩,(R u49 Z2544 49),Z3521⟩,⟨⟨(R Z614 u92 92),(R Z6067 u70 70),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6875,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u118 Z2801 118),Z3866⟩,⟨⟨(R u79 Z789 79),(R Z6199 u82 82),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2135 u97 97),Z7157,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3080,Z5050⟩⟩,⟨⟨⟨Z175,(R (R Z5470 u36 36) u100 100),Z175,Z175⟩,⟨(R u118 Z1111 118),Z6520,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u42 Z2367 42),Z7759,(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z450 65),Z5865,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1473,Z6658,Z1473,Z1473⟩,(R u113 Z2622 113),Z3632⟩,⟨⟨(R u79 Z660 79),(R Z6088 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u118 (R u102 Z1962 102) 118),(R Z6929 u70 70),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,(R u24 Z2866 24),Z4781⟩,⟨⟨Z952,(R Z6220 u82 82),Z952,Z952⟩,⟨(R u42 Z2152 42),(R Z7197 u82 82),(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R Z3119 u92 92),(R (R Z5143 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5236 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z982 24),Z6300,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u42 Z2243 42),(R Z7273 u82 82),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R Z3198 u54 54)⟩,⟨⟨(R Z271 u38 38),(R (R (R (R Z5711 u32 32) u36 36) u96 96) u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1201 24),Z6558,(R u24 Z1201 24),(R u24 Z1201 24)⟩,Z2465,Z3378⟩,⟨⟨(R u15 Z531 15),Z6002,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1543 90),Z6706,(R u90 Z1543 90),(R u90 Z1543 90)⟩,(R Z2697 u100 100),Z3724⟩,⟨⟨(R u15 Z731 15),Z6142,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2039,(R Z6991 u70 70),Z2039,Z2039⟩,(R u113 Z2955 113),Z4895⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5316 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,Z6420,Z1025,Z1025⟩,⟨(R (R Z2290 u100 100) u106 106),Z7419,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5751 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),Z6602,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2515 49),Z3465⟩,⟨⟨Z585,(R (R Z6036 u70 70) u82 82),Z585,Z585⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6759 u82 82),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u118 Z2783 118),Z3799⟩,⟨⟨(R u79 Z755 79),(R Z6170 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2081 u100 100),(R Z7117 u92 92),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u63 Z3025 63),(R (R Z5006 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5411,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),(R Z6482 u92 92),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2345,(R Z7679 u92 92),Z2345,Z2345⟩,(R u127 Z3260 127)⟩,⟨⟨Z406,(R (R Z5785 u36 36) u100 100),Z406,Z406⟩,⟨(R Z1388 u92 92),Z6635,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2551 49),Z3557⟩,⟨⟨Z618,(R Z6072 u70 70),Z618,Z618⟩,⟨(R u102 Z1899 102),(R (R Z6902 u70 70) u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z2826 63),Z3875⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R Z6204 u82 82),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R u42 Z2140 42),Z7163,(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3089,(R (R Z5063 u36 36) u100 100)⟩⟩,⟨⟨⟨Z184,(R (R (R (R Z5598 u32 32) u36 36) u96 96) u100 100),Z184,Z184⟩,⟨Z1167,Z6536,Z1167,Z1167⟩,⟨(R u102 Z2382 102),Z7767,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u42 Z463 42),Z5959,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1490,Z6663,Z1490,Z1490⟩,(R u113 Z2633 113),Z3641⟩,⟨⟨Z691,(R Z6098 u70 70),Z691,Z691⟩,⟨Z1977,(R Z6941 u70 70),Z1977,Z1977⟩,(R u118 Z2888 118),(R (R Z4802 u32 32) u96 96)⟩,⟨⟨(R Z965 u81 81),(R Z6231 u82 82),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u42 Z2156 42),(R (R Z7235 u82 82) u92 92),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R Z3123 u92 92),(R (R Z5152 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5260 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,Z6314,Z986,Z986⟩,⟨Z2249,(R Z7282 u82 82),Z2249,Z2249⟩,(R Z3203 u54 54)⟩,⟨⟨(R u15 Z302 15),(R (R (R (R Z5715 u32 32) u36 36) u96 96) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1256 u17 17) u26 26),Z6567,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,Z2493,Z3432⟩,⟨⟨(R u79 Z545 79),Z6012,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1553,(R Z6716 u70 70),Z1553,Z1553⟩,(R u49 Z2719 49),Z3741⟩,⟨⟨(R u79 Z743 79),Z6148,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7023 u70 70),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z2965,Z4920⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z5352 u32 32) u96 96),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1051,Z6428,Z1051,Z1051⟩,⟨(R (R Z2294 u100 100) u106 106),Z7456,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u24 Z359 24),(R (R Z5765 u36 36) u100 100),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1333 90),Z6611,(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u113 Z2526 113),Z3491⟩,⟨⟨Z590,(R Z6042 u70 70),Z590,Z590⟩,⟨Z1809,(R Z6819 u92 92),Z1809,Z1809⟩,(R u118 Z2790 118),Z3832⟩,⟨⟨(R u15 Z760 15),(R (R Z6188 u82 82) u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2090 42),Z7133,(R u42 Z2090 42),(R u42 Z2090 42)⟩,(R u127 Z3050 127),(R (R Z5010 u32 32) u96 96)⟩⟩,⟨⟨⟨Z146,(R (R Z5443 u32 32) u96 96),Z146,Z146⟩,⟨(R u24 Z1079 24),Z6495,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2351,Z7749,Z2351,Z2351⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z426 1),Z5828,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z6640,Z1393,Z1393⟩,(R u118 (R u113 Z2572 113) 118),Z3578⟩,⟨⟨(R u79 Z645 79),(R Z6078 u70 70),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1911,(R (R Z6908 u70 70) u82 82),Z1911,Z1911⟩,(R u127 Z2841 127),Z3880⟩,⟨⟨Z917,(R Z6210 u82 82),Z917,Z917⟩,⟨(R u42 Z2144 42),Z7169,(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3099,Z5084⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z5606 u32 32) u96 96),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1177 u88 88),Z6542,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2394 102),Z7822,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3323⟩,⟨⟨(R Z480 u26 26),Z5968,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1497,Z6674,Z1497,Z1497⟩,Z2645,Z3651⟩,⟨⟨Z695,(R Z6104 u82 82),Z695,Z695⟩,⟨Z2009,(R (R Z6975 u70 70) u92 92),Z2009,Z2009⟩,(R u118 Z2899 118),(R (R (R (R Z4849 u32 32) u36 36) u96 96) u100 100)⟩,⟨⟨Z970,(R Z6248 u92 92),Z970,Z970⟩,⟨Z2217,(R Z7240 u82 82),Z2217,Z2217⟩,(R u63 Z3140 63),Z5166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5186,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z975 24),Z6262,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2229,(R Z7247 u82 82),Z2229,Z2229⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z5655 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1186 24),Z6548,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7839,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3351⟩,⟨⟨(R u90 Z497 90),Z5987,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1510,Z6680,Z1510,Z1510⟩,Z2680,Z3670⟩,⟨⟨Z716,Z6130,Z716,Z716⟩,⟨Z2024,(R Z6982 u70 70),Z2024,Z2024⟩,(R u49 Z2932 49),(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5269 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,Z6335,Z1006,Z1006⟩,⟨Z2261,(R Z7291 u82 82),Z2261,Z2261⟩,(R u118 Z3217 118)⟩,⟨⟨(R u79 Z331 79),(R (R Z5731 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),Z6580,(R u90 Z1264 90),(R u90 Z1264 90)⟩,Z2503,Z3451⟩,⟨⟨(R u79 Z557 79),Z6026,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6731 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2738 113),Z3761⟩,⟨⟨(R u79 Z748 79),Z6155,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z2060 102),(R Z7046 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u90 Z2998 90),Z4948⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5370 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1059,(R Z6454 u92 92),Z1059,Z1059⟩,⟨Z2326,(R Z7638 u92 92),Z2326,Z2326⟩,(R u127 Z3253 127)⟩,⟨⟨Z386,(R (R Z5777 u36 36) u100 100),Z386,Z386⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z6619,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3500⟩,⟨⟨Z609,(R Z6063 u70 70),Z609,Z609⟩,⟨(R Z1817 u97 97),(R Z6828 u92 92),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u118 Z2797 118),Z3860⟩,⟨⟨(R u79 Z785 79),(R Z6195 u82 82),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7152,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3062 127),Z5043⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5462 u32 32) u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1088 24),Z6512,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u42 Z2360 42),Z7755,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z446 65),Z5859,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z6654,Z1452,Z1452⟩,(R u49 Z2598 49),Z3596⟩,⟨⟨(R u79 Z657 79),(R Z6084 u70 70),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1955 102),(R (R Z6914 u70 70) u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z2852 127),(R (R Z4757 u32 32) u96 96)⟩,⟨⟨Z949,(R Z6216 u82 82),Z949,Z949⟩,⟨(R u42 Z2149 42),(R (R Z7190 u82 82) u92 92),(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3111,(R (R (R (R Z5138 u32 32) u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5197 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,Z6280,Z979,Z979⟩,⟨Z2240,(R Z7256 u82 82),Z2240,Z2240⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z244 u70 70),Z5681,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u24 Z1194 24),Z6554,(R u24 Z1194 24),(R u24 Z1194 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3359⟩,⟨⟨Z512,Z5994,Z512,Z512⟩,⟨(R u90 Z1533 90),Z6691,(R u90 Z1533 90),(R u90 Z1533 90)⟩,Z2691,Z3691⟩,⟨⟨(R Z722 u70 70),Z6136,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z2029,(R Z6986 u70 70),Z2029,Z2029⟩,(R u113 Z2947 113),Z4877⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5275 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z6412,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2278,Z7355,Z2278,Z2278⟩,Z3222⟩,⟨⟨(R u79 Z341 79),(R (R Z5747 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1271 90),Z6590,(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u49 Z2510 49),Z3458⟩,⟨⟨Z579,(R Z6032 u70 70),Z579,Z579⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R Z6752 u82 82) u92 92),(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,(R u113 Z2745 113),Z3765⟩,⟨⟨(R u79 Z752 79),Z6160,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z2071 102),(R Z7052 u82 82),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u90 Z3009 90),(R (R Z4981 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5378 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u81 81),(R Z6472 u92 92),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2342,(R Z7662 u92 92),Z2342,Z2342⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5782 u36 36) u100 100),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1366,Z6631,Z1366,Z1366⟩,(R u49 Z2545 49),Z3547⟩,⟨⟨(R Z615 u92 92),(R Z6068 u70 70),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z6884 u70 70) u82 82),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2806,Z3868⟩,⟨⟨(R u79 Z791 79),(R Z6200 u82 82),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u42 Z2137 42),Z7158,(R u42 Z2137 42),(R u42 Z2137 42)⟩,Z3085,Z5052⟩⟩,⟨⟨⟨Z178,(R (R Z5471 u36 36) u100 100),Z178,Z178⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z6522,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u102 Z2376 102),Z7760,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z452 65),Z5915,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,Z6659,Z1478,Z1478⟩,(R u113 Z2623 113),Z3633⟩,⟨⟨Z671,(R Z6090 u70 70),Z671,Z671⟩,⟨(R u118 (R u102 Z1964 102) 118),(R (R Z6934 u70 70) u92 92),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,(R u24 Z2878 24),(R (R Z4788 u32 32) u96 96)⟩,⟨⟨Z960,(R Z6222 u82 82),Z960,Z960⟩,⟨(R u42 Z2153 42),(R (R Z7227 u82 82) u92 92),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R Z3120 u92 92),(R (R Z5144 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5247 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z983 24),(R Z6302 u92 92),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u42 Z2245 42),(R Z7275 u82 82),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R Z3199 u54 54)⟩,⟨⟨(R Z272 u38 38),(R (R (R (R Z5712 u32 32) u36 36) u96 96) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u24 Z1203 24) u32 32),Z6559,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,Z2477,Z3380⟩,⟨⟨(R u79 Z539 79),Z6003,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1544 90),Z6708,(R u90 Z1544 90),(R u90 Z1544 90)⟩,(R Z2698 u100 100),Z3729⟩,⟨⟨(R u15 Z734 15),Z6143,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2040,(R Z6994 u70 70),Z2040,Z2040⟩,(R u113 Z2956 113),(R (R Z4910 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5341 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1037,Z6422,Z1037,Z1037⟩,⟨(R Z2291 u106 106),(R Z7429 u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u63 Z3237 63)⟩,⟨⟨Z353,(R (R Z5762 u36 36) u100 100),Z353,Z353⟩,⟨(R u90 Z1320 90),Z6603,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u49 Z2518 49),Z3467⟩,⟨⟨Z586,(R Z6038 u70 70),Z586,Z586⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6761 u82 82),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u118 (R u102 Z2787 102) 118),Z3823⟩,⟨⟨(R u79 Z757 79),(R Z6172 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,Z7130,Z2083,Z2083⟩,(R u63 Z3037 63),(R (R Z5007 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5413,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1076,(R Z6490 u92 92),Z1076,Z1076⟩,⟨Z2347,(R Z7681 u92 92),Z2347,Z2347⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z414 1),Z5823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1389 u92 92),Z6636,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u118 (R u113 Z2568 113) 118),Z3559⟩,⟨⟨(R u15 Z621 15),(R Z6074 u70 70),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1900 102),(R (R (R Z6905 u70 70) u82 82) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z2834 127),Z3876⟩,⟨⟨(R Z887 u17 17),(R Z6206 u82 82),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u42 Z2141 42),Z7164,(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3091,Z5076⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5603 u32 32) u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1168,Z6538,Z1168,Z1168⟩,⟨(R u102 Z2383 102),Z7777,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3317⟩,⟨⟨(R u42 Z466 42),Z5960,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1491,Z6664,Z1491,Z1491⟩,(R u113 Z2634 113),Z3642⟩,⟨⟨Z692,(R Z6099 u70 70),Z692,Z692⟩,⟨Z1978,(R Z6960 u70 70),Z1978,Z1978⟩,Z2891,(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R Z966 u81 81),(R Z6232 u82 82),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2189,(R (R Z7237 u82 82) u92 92),Z2189,Z2189⟩,Z3124,(R (R Z5153 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5264 u32 32) u96 96),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z987 24),Z6322,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2252,(R Z7283 u82 82),Z2252,Z2252⟩,(R u118 Z3208 118)⟩,⟨⟨(R u15 Z305 15),(R (R (R (R Z5716 u32 32) u36 36) u96 96) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1257 u17 17) u26 26),Z6568,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,Z2497,Z3433⟩,⟨⟨(R u79 Z550 79),Z6015,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6719 u70 70) u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u118 (R u113 Z2727 113) 118),Z3756⟩,⟨⟨(R u79 Z744 79),Z6150,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7027 u70 70),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u42 Z2977 42),(R (R Z4926 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5363 u32 32) u36 36) u96 96) u100 100),Z88,Z88⟩,⟨Z1052,Z6430,Z1052,Z1052⟩,⟨Z2295,Z7463,Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨(R u24 Z365 24),(R (R Z5766 u36 36) u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z6612,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,(R u113 Z2527 113),Z3493⟩,⟨⟨Z593,(R Z6050 u70 70),Z593,Z593⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6822 u92 92),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u118 (R u102 Z2791 102) 118),Z3847⟩,⟨⟨(R u15 Z762 15),(R Z6190 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2121,Z7134,Z2121,Z2121⟩,(R u127 Z3051 127),(R (R Z5011 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z5454 u32 32) u36 36) u96 96) u100 100),Z162,Z162⟩,⟨Z1081,Z6496,Z1081,Z1081⟩,⟨Z2352,Z7750,Z2352,Z2352⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z434 65),Z5853,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z6642,Z1402,Z1402⟩,(R u118 (R u113 Z2573 113) 118),Z3589⟩,⟨⟨(R u79 Z646 79),(R Z6079 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1912,(R (R Z6909 u70 70) u82 82),Z1912,Z1912⟩,(R u127 Z2846 127),Z3881⟩,⟨⟨(R Z939 u17 17),(R Z6211 u82 82),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u42 Z2145 42),Z7171,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3100,Z5087⟩⟩,⟨⟨⟨(R Z193 u100 100),(R (R Z5607 u32 32) u96 96),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1179 u88 88),Z6543,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2397 u106 106),Z7826,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3324⟩,⟨⟨Z486,Z5970,Z486,Z486⟩,⟨Z1499,Z6675,Z1499,Z1499⟩,Z2647,Z3661⟩,⟨⟨Z703,Z6108,Z703,Z703⟩,⟨Z2015,(R (R Z6977 u70 70) u92 92),Z2015,Z2015⟩,Z2902,(R (R Z4855 u32 32) u96 96)⟩,⟨⟨(R u24 Z971 24),Z6254,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2218,(R Z7241 u82 82),Z2218,Z2218⟩,(R u127 Z3151 127),Z5167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5187,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z976 24),Z6266,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2236,(R Z7250 u82 82),Z2236,Z2236⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5659 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1188 24),Z6550,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7841,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3352⟩,⟨⟨(R u90 Z499 90),Z5990,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1520,Z6686,Z1520,Z1520⟩,Z2682,Z3684⟩,⟨⟨(R Z718 u70 70),Z6131,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z2025,(R Z6983 u70 70),Z2025,Z2025⟩,(R u113 Z2940 113),(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5271 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z6336,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R Z2267 u36 36),Z7303,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u118 Z3218 118)⟩,⟨⟨(R u79 Z334 79),(R (R Z5739 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),Z6584,(R u90 Z1265 90),(R u90 Z1265 90)⟩,Z2504,Z3452⟩,⟨⟨Z562,Z6028,Z562,Z562⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6741,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2739 113),Z3762⟩,⟨⟨(R u79 Z749 79),Z6156,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2065,(R Z7047 u82 82),Z2065,Z2065⟩,Z3002,Z4950⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5371 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R Z6456 u92 92),Z1063,Z1063⟩,⟨Z2327,(R Z7645 u92 92),Z2327,Z2327⟩,(R u127 Z3254 127)⟩,⟨⟨Z397,(R (R Z5779 u36 36) u100 100),Z397,Z397⟩,⟨Z1341,Z6627,Z1341,Z1341⟩,Z2541,Z3517⟩,⟨⟨(R Z612 u92 92),(R Z6064 u70 70),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1871,Z6841,Z1871,Z1871⟩,(R u118 (R u102 Z2798 102) 118),Z3861⟩,⟨⟨(R u79 Z786 79),(R Z6196 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7153,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3063 127),Z5045⟩⟩,⟨⟨⟨Z172,(R (R Z5463 u32 32) u96 96),Z172,Z172⟩,⟨(R u24 Z1090 24),Z6514,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u42 Z2361 42),Z7756,(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z447 65),Z5863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,Z6655,Z1470,Z1470⟩,(R u49 Z2610 49),Z3613⟩,⟨⟨(R u79 Z658 79),(R Z6086 u70 70),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R (R Z6916 u70 70) u82 82),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,Z2855,(R (R Z4773 u32 32) u96 96)⟩,⟨⟨Z950,(R Z6218 u82 82),Z950,Z950⟩,⟨(R u42 Z2150 42),(R Z7191 u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3114,(R (R Z5140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5211 u32 32) u96 96),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z980,Z6292,Z980,Z980⟩,⟨Z2241,(R Z7258 u82 82),Z2241,Z2241⟩,Z3175⟩,⟨⟨(R Z269 u38 38),Z5694,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1195 24),Z6555,(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R u127 (R u79 Z2447 79) 127),Z3372⟩,⟨⟨(R u15 Z518 15),Z5996,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1534,Z6692,Z1534,Z1534⟩,(R Z2694 u100 100),Z3694⟩,⟨⟨(R Z723 u70 70),Z6139,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z2030,(R Z6988 u70 70),Z2030,Z2030⟩,(R u113 Z2952 113),Z4880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5276 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z6414,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2287,Z7365,Z2287,Z2287⟩,(R u118 Z3223 118)⟩,⟨⟨(R u79 Z343 79),(R (R Z5749 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,Z6591,Z1274,Z1274⟩,(R u49 Z2511 49),Z3460⟩,⟨⟨Z580,(R (R Z6034 u70 70) u82 82),Z580,Z580⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6753 u82 82),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u118 Z2781 118),Z3793⟩,⟨⟨(R u79 Z753 79),Z6166,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z2072 102),Z7067,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R Z3012 u106 106),(R (R Z4991 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5379 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u81 81),(R Z6474 u92 92),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2343,(R Z7668 u92 92),Z2343,Z2343⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5783 u36 36) u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1381,Z6632,Z1381,Z1381⟩,(R u49 Z2549 49),Z3553⟩,⟨⟨(R Z616 u92 92),(R Z6070 u70 70),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6900 u70 70),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u63 Z2814 63),Z3873⟩,⟨⟨(R u79 Z793 79),(R Z6202 u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u42 Z2138 42),Z7159,(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3086,Z5053⟩⟩,⟨⟨⟨Z179,(R (R Z5472 u36 36) u100 100),Z179,Z179⟩,⟨Z1129,Z6534,Z1129,Z1129⟩,⟨Z2377,Z7762,Z2377,Z2377⟩,(R u127 Z3296 127)⟩,⟨⟨Z455,(R Z5954 u70 70),Z455,Z455⟩,⟨Z1481,Z6660,Z1481,Z1481⟩,(R u113 Z2624 113),Z3635⟩,⟨⟨Z688,(R Z6091 u70 70),Z688,Z688⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z6935 u70 70),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,(R Z2880 u54 54),(R (R Z4789 u36 36) u100 100)⟩,⟨⟨Z961,(R Z6223 u82 82),Z961,Z961⟩,⟨(R u42 Z2154 42),(R (R Z7231 u82 82) u92 92),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R Z3121 u92 92),(R (R Z5145 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5248 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z6310,Z984,Z984⟩,⟨(R u42 Z2246 42),(R Z7277 u82 82),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3200⟩,⟨⟨(R Z273 u38 38),(R (R (R (R Z5713 u32 32) u36 36) u96 96) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1235,Z6560,Z1235,Z1235⟩,Z2478,Z3417⟩,⟨⟨(R u79 Z543 79),Z6008,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1545 90),(R Z6713 u70 70),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R Z2699 u100 100),Z3733⟩,⟨⟨(R u15 Z741 15),Z6144,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2050,(R Z6997 u70 70),Z2050,Z2050⟩,(R u113 Z2958 113),Z4916⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5342 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1046 u17 17),Z6423,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z7430 u92 92),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R u63 Z3239 63)⟩,⟨⟨Z354,(R (R Z5763 u36 36) u100 100),Z354,Z354⟩,⟨(R u90 Z1321 90),Z6608,(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3488⟩,⟨⟨Z587,(R Z6039 u70 70),Z587,Z587⟩,⟨(R Z1791 u33 33),(R Z6767 u92 92),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u118 Z2788 118),Z3829⟩,⟨⟨Z758,(R Z6176 u82 82),Z758,Z758⟩,⟨(R u42 Z2084 42),Z7131,(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3045 127),(R (R Z5008 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,Z5414,Z139,Z139⟩,⟨(R u24 Z1077 24),(R Z6492 u92 92),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2348,Z7734,Z2348,Z2348⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z415 1),Z5824,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u92 92),Z6638,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2569 113),Z3560⟩,⟨⟨(R u15 Z622 15),(R Z6075 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1901 102),(R (R Z6906 u70 70) u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z2837 127),Z3878⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z6207 u82 82),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u42 Z2142 42),Z7166,(R u42 Z2142 42),(R u42 Z2142 42)⟩,Z3094,(R (R Z5077 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5604 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1171,Z6539,Z1171,Z1171⟩,⟨(R u102 Z2388 102),Z7798,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3318⟩,⟨⟨Z470,(R Z5962 u82 82),Z470,Z470⟩,⟨Z1495,Z6670,Z1495,Z1495⟩,(R u113 Z2635 113),Z3644⟩,⟨⟨Z693,(R Z6100 u70 70),Z693,Z693⟩,⟨Z2001,(R (R Z6971 u70 70) u92 92),Z2001,Z2001⟩,(R u118 Z2896 118),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R Z967 u81 81),Z6234,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2191,(R Z7238 u82 82),Z2191,Z2191⟩,(R u63 Z3127 63),(R (R Z5154 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5265 u32 32) u96 96),Z35,Z35⟩,⟨(R u24 Z988 24),Z6323,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u42 Z2254 42),(R Z7284 u82 82),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u118 Z3211 118)⟩,⟨⟨(R u15 Z309 15),(R (R Z5726 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6570,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,Z2499,Z3434⟩,⟨⟨(R u79 Z551 79),Z6016,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6720 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u118 (R u113 Z2731 113) 118),Z3758⟩,⟨⟨(R u79 Z745 79),Z6151,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2054 u38 38),(R Z7033 u70 70),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R Z2987 u26 26),(R (R Z4927 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5365 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1053,Z6436,Z1053,Z1053⟩,⟨Z2300,Z7469,Z2300,Z2300⟩,(R u127 Z3250 127)⟩,⟨⟨Z366,(R (R Z5767 u36 36) u100 100),Z366,Z366⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z6615,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,(R u113 Z2530 113),Z3495⟩,⟨⟨Z600,(R (R Z6054 u70 70) u92 92),Z600,Z600⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6824 u92 92),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u118 (R u102 Z2793 102) 118),Z3854⟩,⟨⟨(R u15 Z763 15),(R Z6191 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2122,Z7136,Z2122,Z2122⟩,(R u127 Z3056 127),(R (R Z5015 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5459 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1082,Z6503,Z1082,Z1082⟩,⟨(R u42 Z2354 42),Z7751,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z437 65),Z5855,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z6643,Z1403,Z1403⟩,(R u113 Z2575 113),Z3593⟩,⟨⟨(R u79 Z647 79),(R Z6080 u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1923 u97 97),(R (R Z6910 u70 70) u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z2847 127),Z3884⟩,⟨⟨(R Z940 u17 17),(R Z6212 u82 82),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u42 Z2146 42),(R (R Z7176 u82 82) u92 92),(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3105,(R (R Z5091 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z5611 u36 36) u100 100),Z194,Z194⟩,⟨(R Z1180 u88 88),Z6544,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2401,Z7829,Z2401,Z2401⟩,Z3325⟩,⟨⟨(R u90 Z488 90),Z5978,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1500,Z6676,Z1500,Z1500⟩,(R Z2668 u36 36),Z3663⟩,⟨⟨Z704,Z6120,Z704,Z704⟩,⟨Z2016,(R (R Z6978 u70 70) u92 92),Z2016,Z2016⟩,(R Z2910 u88 88),(R (R Z4856 u32 32) u96 96)⟩,⟨⟨Z972,Z6255,Z972,Z972⟩,⟨Z2219,(R Z7243 u82 82),Z2219,Z2219⟩,(R u127 Z3152 127),Z5168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5189,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z977 24),Z6272,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2237,(R Z7251 u82 82),Z2237,Z2237⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5662 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1189 24),Z6551,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7843,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3353⟩,⟨⟨(R u90 Z502 90),Z5991,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1531 90),Z6688,(R u90 Z1531 90),(R u90 Z1531 90)⟩,Z2686,Z3689⟩,⟨⟨(R Z719 u70 70),Z6132,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2027,(R Z6984 u70 70),Z2027,Z2027⟩,(R u113 Z2943 113),(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5273 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z6338,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2274,(R Z7338 u92 92),Z2274,Z2274⟩,(R u118 Z3220 118)⟩,⟨⟨(R u79 Z335 79),(R (R Z5743 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),Z6587,(R u90 Z1267 90),(R u90 Z1267 90)⟩,Z2505,Z3454⟩,⟨⟨Z565,(R Z6030 u70 70),Z565,Z565⟩,⟨Z1712,Z6747,Z1712,Z1712⟩,(R u113 Z2743 113),Z3763⟩,⟨⟨(R u79 Z750 79),Z6158,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2066,(R Z7048 u82 82),Z2066,Z2066⟩,(R u90 Z3004 90),Z4958⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5372 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R Z6458 u92 92),Z1064,Z1064⟩,⟨Z2328,(R Z7647 u92 92),Z2328,Z2328⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5780 u36 36) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1343,Z6628,Z1343,Z1343⟩,(R u49 Z2543 49),Z3519⟩,⟨⟨Z613,(R Z6066 u70 70),Z613,Z613⟩,⟨(R (R Z1892 u33 33) u38 38),Z6864,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u118 (R u102 Z2799 102) 118),Z3863⟩,⟨⟨(R u79 Z788 79),(R Z6198 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2134 u97 97) u106 106),Z7154,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3071,Z5047⟩⟩,⟨⟨⟨Z173,(R (R Z5469 u36 36) u100 100),Z173,Z173⟩,⟨Z1093,Z6519,Z1093,Z1093⟩,⟨Z2364,Z7758,Z2364,Z2364⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z449 65),Z5864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,Z6656,Z1471,Z1471⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨(R u79 Z659 79),(R Z6087 u70 70),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6921 u70 70),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,Z2859,(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z951,(R Z6219 u82 82),Z951,Z951⟩,⟨(R u42 Z2151 42),(R Z7195 u82 82),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3118,(R (R Z5142 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5212 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z981 24),Z6298,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2242,(R Z7272 u82 82),Z2242,Z2242⟩,Z3196⟩,⟨⟨(R Z270 u38 38),(R (R (R (R Z5709 u32 32) u36 36) u96 96) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1198 24),Z6556,(R u24 Z1198 24),(R u24 Z1198 24)⟩,Z2454,Z3375⟩,⟨⟨(R u15 Z519 15),Z5998,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,Z6700,Z1536,Z1536⟩,(R Z2696 u100 100),Z3718⟩,⟨⟨(R u15 Z730 15),Z6140,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2038,(R Z6989 u70 70),Z2038,Z2038⟩,(R u113 Z2953 113),Z4891⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5315,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z6416,Z1023,Z1023⟩,⟨(R (R Z2289 u100 100) u106 106),Z7378,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3226⟩,⟨⟨(R u79 Z344 79),(R (R Z5750 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,Z6600,Z1280,Z1280⟩,(R u49 Z2514 49),Z3463⟩,⟨⟨Z581,(R (R Z6035 u70 70) u82 82),Z581,Z581⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6757 u82 82),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u118 (R u102 Z2782 102) 118),Z3794⟩,⟨⟨(R u79 Z754 79),Z6168,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2076,(R Z7111 u92 92),Z2076,Z2076⟩,(R u63 Z3024 63),(R (R (R (R Z5002 u32 32) u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5408,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u81 81),(R Z6476 u92 92),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2344,(R Z7678 u92 92),Z2344,Z2344⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z5784 u36 36) u100 100),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1382,Z6634,Z1382,Z1382⟩,(R u49 Z2550 49),Z3555⟩,⟨⟨(R Z617 u92 92),(R Z6071 u70 70),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1897 u33 33),(R (R Z6901 u70 70) u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u63 Z2815 63),Z3874⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R Z6203 u82 82),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R u42 Z2139 42),Z7162,(R u42 Z2139 42),(R u42 Z2139 42)⟩,Z3087,(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨Z181,(R (R Z5587 u32 32) u96 96),Z181,Z181⟩,⟨(R u24 Z1130 24),Z6535,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2378,Z7765,Z2378,Z2378⟩,(R u127 Z3298 127)⟩,⟨⟨Z459,Z5958,Z459,Z459⟩,⟨Z1482,Z6662,Z1482,Z1482⟩,(R u113 Z2632 113),Z3639⟩,⟨⟨Z689,(R Z6092 u70 70),Z689,Z689⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z6939 u70 70),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,(R u118 Z2886 118),Z4791⟩,⟨⟨(R Z964 u81 81),(R Z6230 u82 82),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u42 Z2155 42),(R (R Z7233 u82 82) u92 92),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R Z3122 u92 92),(R (R Z5149 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5258 u32 32) u36 36) u96 96) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z6312,Z985,Z985⟩,⟨Z2248,(R Z7279 u82 82),Z2248,Z2248⟩,(R Z3201 u54 54)⟩,⟨⟨Z300,(R (R (R (R Z5714 u32 32) u36 36) u96 96) u100 100),Z300,Z300⟩,⟨Z1247,Z6566,Z1247,Z1247⟩,Z2479,Z3420⟩,⟨⟨(R u79 Z544 79),Z6010,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1550 u96 96),(R (R Z6714 u70 70) u82 82),(R Z1550 u96 96),(R Z1550 u96 96)⟩,Z2700,Z3735⟩,⟨⟨(R u79 Z742 79),Z6146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7017 u70 70),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z2961,Z4917⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1048 u17 17),Z6424,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2293 u100 100),Z7446,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u24 Z356 24),(R (R Z5764 u36 36) u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1324 90),Z6610,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2525 113),Z3489⟩,⟨⟨Z588,(R Z6040 u70 70),Z588,Z588⟩,⟨Z1808,(R Z6818 u92 92),Z1808,Z1808⟩,(R u118 (R u102 Z2789 102) 118),Z3830⟩,⟨⟨(R u15 Z759 15),(R (R Z6186 u82 82) u92 92),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u42 Z2089 42),Z7132,(R u42 Z2089 42),(R u42 Z2089 42)⟩,(R u127 Z3049 127),(R (R Z5009 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5432 u32 32) u96 96),Z141,Z141⟩,⟨(R u24 Z1078 24),Z6494,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u42 Z2349 42),Z7748,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3264⟩,⟨⟨(R u1 Z423 1),Z5827,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1392 u92 92),Z6639,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2570 113),Z3575⟩,⟨⟨(R u15 Z634 15),(R Z6076 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1906 102),(R (R Z6907 u70 70) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z2840 127),Z3879⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R Z6208 u82 82),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R u42 Z2143 42),Z7167,(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3096,Z5083⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z5605 u32 32) u96 96),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1176 u88 88),Z6540,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2389 102),Z7819,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3320⟩,⟨⟨(R u42 Z472 42),(R Z5964 u82 82),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1496,Z6672,Z1496,Z1496⟩,(R u113 Z2636 113),Z3645⟩,⟨⟨Z694,(R Z6102 u82 82),Z694,Z694⟩,⟨Z2004,(R (R Z6972 u70 70) u92 92),Z2004,Z2004⟩,(R u118 Z2897 118),(R (R Z4838 u32 32) u96 96)⟩,⟨⟨(R Z969 u81 81),(R Z6246 u92 92),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2212,(R Z7239 u82 82),Z2212,Z2212⟩,(R u63 Z3128 63),(R (R Z5156 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5266 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z989 24),Z6328,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u42 Z2255 42),(R Z7286 u82 82),(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R u118 Z3212 118)⟩,⟨⟨(R u15 Z320 15),(R (R Z5728 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6574,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,Z2501,Z3437⟩,⟨⟨(R u79 Z555 79),Z6018,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6721 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u118 (R u113 Z2732 113) 118),Z3759⟩,⟨⟨(R u79 Z746 79),Z6152,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z2058 102),(R Z7035 u70 70),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z2992,(R (R Z4941 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5368 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1057,Z6448,Z1057,Z1057⟩,⟨Z2318,Z7479,Z2318,Z2318⟩,(R u127 Z3251 127)⟩,⟨⟨(R u24 Z369 24),(R (R Z5774 u36 36) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6616,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,(R u113 Z2531 113),Z3496⟩,⟨⟨Z602,(R (R Z6055 u70 70) u92 92),Z602,Z602⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6825 u92 92),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u118 (R u102 Z2795 102) 118),Z3858⟩,⟨⟨(R u15 Z765 15),(R Z6192 u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2125,Z7144,Z2125,Z2125⟩,(R u127 Z3057 127),(R (R Z5017 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5460 u32 32) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1084,Z6506,Z1084,Z1084⟩,⟨(R u42 Z2355 42),Z7753,(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z440 65),Z5856,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z6651,Z1404,Z1404⟩,Z2594,Z3594⟩,⟨⟨(R u79 Z648 79),(R Z6082 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1951 102),(R (R Z6912 u70 70) u82 82),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z2849 127),Z3885⟩,⟨⟨(R Z941 u17 17),(R Z6214 u82 82),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u42 Z2147 42),(R Z7177 u82 82),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3108,(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5612 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1183 24),Z6546,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7833,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3326⟩,⟨⟨(R u90 Z491 90),(R Z5982 u92 92),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1508,Z6678,Z1508,Z1508⟩,(R Z2670 u36 36),Z3665⟩,⟨⟨Z709,(R Z6122 u92 92),Z709,Z709⟩,⟨Z2019,(R (R Z6979 u70 70) u92 92),Z2019,Z2019⟩,Z2912,(R (R Z4857 u32 32) u96 96)⟩,⟨⟨Z973,Z6256,Z973,Z973⟩,⟨Z2223,(R Z7244 u82 82),Z2223,Z2223⟩,(R u127 Z3153 127),Z5179⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22372 ok22372)
