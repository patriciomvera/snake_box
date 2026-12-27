import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29306 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 810742494416699416) (lf 1466531) (lf 1466531)) (node (lf 118211393151111) (lf 8264961099116549947444) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135037413930598572) (lf 129751768203276) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624270987) (lf 3342709) (lf 13624270987) (lf 13624270987)) (node (lf 11745452175) (lf 136349911810076) (lf 11745452175) (lf 11745452175)) (node (lf 761939) (lf 9298167925027583557696) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 1062958370958917668) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422773267) (lf 13825761358) (lf 3422773267) (lf 3422773267)) (node (lf 101716973740181) (lf 102266258800686) (lf 101716973740181) (lf 101716973740181)) (node (lf 6241869853) (lf 129757338239012) (lf 6241869853) (lf 6241869853)) (node (lf 68726792364093) (lf 9003074058645175894072) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 9663873040) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 131956428636256) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 6272559592575707807752) (lf 16443580645) (lf 16443580645)) (lf 3326211))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 1080962874132037656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 927840484519903284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 765693304540315668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95117487743115) (lf 1335363) (lf 95117487743115) (lf 95117487743115)) (node (lf 105564794618000) (lf 9297969746852769595420) (lf 105564794618000) (lf 105564794618000)) (node (lf 1108007568553951430) (lf 981902372551442504) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130791) (lf 801734196187250730) (lf 16712130791) (lf 16712130791))) (node (node (lf 3557007381) (lf 963864889196724268) (lf 3557007381) (lf 3557007381)) (node (lf 65424633258007) (lf 123157382692916) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709890977949) (lf 1062972119552196658) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204256988) (lf 120959567364166) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8117288054694580748428) (lf 119856431841296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064438813) (lf 8043591158634331406380) (lf 33539064438813) (lf 33539064438813)) (node (lf 15503777959) (lf 828737102253850632) (lf 15503777959) (lf 15503777959)) (lf 3490065))) (node (node (node (lf 9597689991) (lf 3342681) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 1116998268757737496) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249124504285601153036) (lf 9150449851752004452406) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177961) (lf 129752305074196) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301985295) (lf 107213926793240) (lf 5301985295) (lf 5301985295)) (node (lf 133602945179827) (lf 927827290380369948) (lf 133602945179827) (lf 133602945179827)) (node (lf 991305) (lf 1135030259721961548) (lf 991305) (lf 991305)) (node (lf 136905775554745) (lf 8707854088174666743850) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 1008906383028650038) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 123157785346106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 14966931530) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 129757942218856) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 927820693310603280) (lf 1826977) (lf 1826977)) (node (lf 1564735) (lf 9298023798844391161900) (lf 1564735) (lf 1564735)) (node (lf 7315742795) (lf 828739301008506892) (lf 7315742795) (lf 7315742795)) (lf 3195173))) (node (node (node (lf 79174032212100) (lf 3342691) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538124849165) (lf 1080987063388209176) (lf 33538124849165) (lf 33538124849165)) (node (lf 16107962574) (lf 8265105217603160948794) (lf 16107962574) (lf 16107962574)) (node (lf 16577896691) (lf 101159096746020) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971768328) (lf 89620667236380) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33538661834773) (lf 9298275991627431346204) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 9396019212) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 8707854092572713254962) (lf 8255135803) (lf 8255135803))) (node (node (lf 85232590957988797898440714) (lf 1080969474624847936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136902151184567) (lf 16107044936) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 1062972120894373958) (lf 1990887) (lf 1990887)) (lf 17249050865)) (node (node (lf 6509830161) (lf 1134992876326060056) (lf 6509830161) (lf 6509830161)) (node (lf 12953526433) (lf 8265123224305089069100) (lf 12953526433) (lf 12953526433)) (node (lf 68727060930637) (lf 801717703512834060) (lf 68727060930637) (lf 68727060930637)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 94563100622872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 963883583311200390) (lf 837768491838160948) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211023) (lf 8707908114877520871436) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 7084324429206577840156) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241804309) (lf 113254932774984) (lf 6241804309) (lf 6241804309)) (node (lf 139104664461493) (lf 765703200144965670) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (node (lf 101167217918100) (lf 113261375242286) (lf 101167217918100) (lf 101167217918100)) (node (lf 6510321741) (lf 1004413778718703654) (lf 6510321741) (lf 6510321741)) (node (lf 139105067245805) (lf 14764703804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 1116971880478343184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855786745484361882) (lf 138555109113976) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274567) (lf 8117233999950018412552) (lf 7047274567) (lf 7047274567)) (lf 3178761))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 963870381587218456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 1135006070465953844) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 97866467393556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95118293082253) (lf 774708755769425936) (lf 95118293082253) (lf 95118293082253)) (node (lf 131954281660560) (lf 837755297430192156) (lf 131954281660560) (lf 131954281660560)) (node (lf 794711) (lf 1008926169741606984) (lf 794711) (lf 794711)) (node (lf 16577880247) (lf 8560118005998136262698) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733704834072708) (lf 1116987276527599660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 102266795671606) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160135155868) (lf 909832140437930040) (lf 123160135155868) (lf 123160135155868)) (node (lf 1007711) (lf 115462277578826) (lf 1007711) (lf 1007711))) (node (node (lf 990879889489035404) (lf 138548129792016) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738221977629) (lf 7084369473998944649260) (lf 35738221977629) (lf 35738221977629)) (node (lf 108807751488355205487820872) (lf 990866690986704904) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277083))) (node (node (node (lf 11208351879) (lf 3178845) (lf 11208351879) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 117653516124184) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920488879339913230) (lf 8043645209526441345082) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952553) (lf 828755793682972708) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892722831) (lf 117658683621400) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 1116978477548503068) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510157849) (lf 9298167939321234718810) (lf 6510157849) (lf 6510157849)) (node (lf 136905641238713) (lf 11945869362) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31337759301641) (lf 864793393975787578) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 12885491776) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101304993) (lf 14765514844) (lf 15101304993) (lf 15101304993)) (lf 1958079)) (node (node (lf 1826971) (lf 1134986279256653840) (lf 1826971) (lf 1826971)) (node (lf 516143) (lf 981879282807144492) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 990868890009763852) (lf 7181262891) (lf 7181262891)) (lf 3326245))) (node (node (node (lf 9664798852) (lf 3342697) (lf 9664798852) (lf 9664798852)) (node (lf 11068532865973856059404) (lf 1135043453861691416) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16107962512) (lf 105558217130048) (lf 16107962512) (lf 16107962512)) (node (lf 16577880275) (lf 491556) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 1080953531236483100) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412501) (lf 102266124582956) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 9932890132) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 1062950674377441336) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 136352529055816) (lf 14698127515) (lf 14698127515)) (node (lf 1116998273120780468) (lf 14362001484) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925315) (lf 1062972121699680338) (lf 1925315) (lf 1925315)) (lf 17249018081)) (node (node (lf 15100813469) (lf 12214255640) (lf 15100813469) (lf 15100813469)) (node (lf 614467) (lf 9150593961442522431532) (lf 614467) (lf 614467)) (node (lf 110016824881924623630630956) (lf 8560117989505461846028) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3522863)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 1135001672419213336) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 864790089333997620) (lf 7047028807) (lf 7047028807)) (node (lf 16175194343) (lf 81367887282196) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174669997) (lf 9297933718055750565916) (lf 16174669997) (lf 16174669997)) (node (lf 958485) (lf 131948912148552) (lf 958485) (lf 958485)) (node (lf 1117027414004498612) (lf 101166210285606) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 53332555702301) (lf 11409285162) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224719069) (lf 990900775847247932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86322065875085) (lf 702640711539064848) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 7084333445201925619756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 1062924286098178056) (lf 16040927463) (lf 16040927463)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3359055) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 102259413696536) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053955576127045770) (lf 1135006070465986612) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200706664) (lf 9002839851673342902292) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 774698310208405636) (lf 89619861962768) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 32439284424723) (lf 9150422815860589019164) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510272585) (lf 1117024657037197384) (lf 6510272585) (lf 6510272585)) (node (lf 9150697582724241866934) (lf 1044928579018129450) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 810733704834072708) (lf 864790095440904244) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 1826876) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 134153975529546) (lf 2105595) (lf 2105595))) (node (node (lf 221199) (lf 783705504831881232) (lf 221199) (lf 221199)) (node (lf 68723839311901) (lf 8043618180232095678508) (lf 68723839311901) (lf 68723839311901)) (node (lf 136905372803301) (lf 115457848393736) (lf 136905372803301) (lf 136905372803301)) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 136347495497752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 9298023806540972556346) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 990885382684229668) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 136350381572120) (lf 13892706439) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 1008892084881031196) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1794139) (lf 1004384089891045384) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 108863597101106) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214797321) (lf 1008908582051905594) (lf 2214797321) (lf 2214797321)) (node (lf 66524279136281) (lf 131954281152576) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 15570108511) (lf 942187) (lf 942187)) (lf 8658067521)) (node (node (lf 2214830105) (lf 810733698323546136) (lf 2214830105) (lf 2214830105)) (node (lf 1564847) (lf 1135001672419442732) (lf 1564847) (lf 1564847)) (node (lf 15906726059) (lf 91268860657676) (lf 15906726059) (lf 15906726059)) (lf 3162411))) (node (node (node (lf 5033271307) (lf 3285391) (lf 5033271307) (lf 5033271307)) (node (lf 15906218125) (lf 100066027552796) (lf 15906218125) (lf 15906218125)) (node (lf 102158438020456222074355730) (lf 1135012667535720512) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 134148203708452) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187981) (lf 11678277678) (lf 1187981) (lf 1187981)) (node (lf 31339638464533) (lf 113261241024556) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 1004423673115541524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 115461069619256) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 1135020366734786638) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 16643981388) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 5460866824533992112136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17248821441)) (node (node (lf 1008911880453062800) (lf 622616) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1728707) (lf 810743595539005486) (lf 1728707) (lf 1728707)) (node (lf 139104127639725) (lf 990868890009960460) (lf 139104127639725) (lf 139104127639725)) (lf 3326259)))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 98960878764056) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 8855301945472603127860) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1044916484390027284) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017453136398098442) (lf 3441023) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12953428113) (lf 810733699665920028) (lf 12953428113) (lf 12953428113)) (node (lf 135804116164807) (lf 981897974504865864) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 111061815083046) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 837764093187670060) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 12080218164) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369885) (lf 11945893938) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975724) (lf 1062977062656868412) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506840682645) (lf 102264245534736) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 810742495758942252) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 8707628889501600137224) (lf 16040911047) (lf 16040911047)) (lf 3326221))) (node (node (node (lf 2617319431) (lf 3539279) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 105558217064472) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458688525) (lf 8855446060660679245876) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194345) (lf 111060607123476) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171471) (lf 1134996725959720976) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 8265006121918684200988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120885273) (lf 1008926169741606988) (lf 8120885273) (lf 8120885273)) (node (lf 8121131113) (lf 127554758180906) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838675991) (lf 837769597188259894) (lf 5838675991) (lf 5838675991)) (node (lf 135801968320663) (lf 12482838586) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 13288333382) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 134154512400466) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 837748700360425488) (lf 1319067) (lf 1319067)) (node (lf 68723570745373) (lf 7896071249239915102252) (lf 68723570745373) (lf 68723570745373)) (node (lf 136355080093924) (lf 134149546344456) (lf 136355080093924) (lf 136355080093924)) (lf 3473695))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403964965) (lf 136347495530520) (lf 59926403964965) (lf 59926403964965)) (node (lf 16175079631) (lf 1135009369000837178) (lf 16175079631) (lf 16175079631)) (node (lf 7986896947) (lf 97860561813540) (lf 7986896947) (lf 7986896947))) (node (node (lf 18143082815497) (lf 810737553593761820) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638579237) (lf 8265123215508996046876) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 1004393985764278284) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 127555295051826) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 105564055633984) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023577) (lf 13825065032) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 15839518828) (lf 1990885) (lf 1990885)) (lf 8657969249)) (node (node (lf 2214797329) (lf 85766739034136) (lf 2214797329) (lf 2214797329)) (node (lf 11806492703664705601592) (lf 7896134299634698403884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250155) (lf 7305676342096147333132) (lf 16846250155) (lf 16846250155)) (lf 3326251))) (node (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 10469605404) (lf 61026049810471) (lf 61026049810471)) (node (lf 981902380672499858) (lf 1135012667535753280) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566517) (lf 14764703780) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 12886237248) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 131952938975276) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057755) (lf 14965768228) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019261) (lf 134152767569976) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 18143888187405) (lf 1117015863829921888) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 138552290541646) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 630578718649188360) (lf 7852630117) (lf 7852630117)) (lf 3219847)) (node (node (lf 352291) (lf 15033171992) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 7084369478396991160372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416036) (lf 111060070252556) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506487))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 819749693805658136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486173319) (lf 9150404814656219037748) (lf 127007486173319) (lf 127007486173319)) (node (lf 1135039063399366828) (lf 134149814779916) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 16040452267) (lf 138548935098396) (lf 16040452267) (lf 16040452267)) (node (lf 958547) (lf 9150666030031676768320) (lf 958547) (lf 958547)) (node (lf 139104933028069) (lf 990907372917112868) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570256915) (lf 14362632278) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025331) (lf 105564793733166) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605901) (lf 12819152934) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419804) (lf 13288128572) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 810727101253746704) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 138553498501216) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 6567707497755597504520) (lf 16443613413) (lf 16443613413)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 1116991671687872536) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233316286277107722) (lf 981883680853655604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 93468420816916) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049483) (lf 10939367491) (lf 95118293049483) (lf 95118293049483)) (node (lf 131954281660588) (lf 6863008536317934354460) (lf 131954281660588) (lf 131954281660588)) (node (lf 999917328870719638) (lf 1008923970718318664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130775) (lf 97867943788586) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 981879287706239020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 131953475846196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 105015708975160) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 127556637229126) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489084564) (lf 123154966773776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570860077) (lf 8264952087519248678956) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266164902) (lf 101164197019656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 129205167038635) (lf 1135012667535654936) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495254456089550860) (lf 1008906378532192310) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 17248952557) (lf 134150351650836) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956875) (lf 100066497314840) (lf 9731956875) (lf 9731956875)) (node (lf 102816485367955) (lf 963856087936204828) (lf 102816485367955) (lf 102816485367955)) (node (lf 598041) (lf 9150593984532266614870) (lf 598041) (lf 598041)) (node (lf 136905775456441) (lf 8707908131370195288106) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 1080963977066709046) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 131953878499386) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 14094426194) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 134155988795496) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 963849490866438160) (lf 1269911) (lf 1269911)) (node (lf 532543) (lf 94563100852268) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 76969840771084) (lf 7315742763) (lf 7315742763)) (lf 3227941))) (node (node (node (lf 79174032212100) (lf 3178857) (lf 79174032212100) (lf 79174032212100)) (node (lf 59927477723173) (lf 1117015860944044056) (lf 59927477723173) (lf 59927477723173)) (node (lf 15034073232) (lf 9150593969139103825978) (lf 15034073232) (lf 15034073232)) (node (lf 16846332147) (lf 12348489764) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956877) (lf 89620667269148) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299827) (lf 95669054717996) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139035) (lf 14966423564) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 9003056040948131495986) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 1135012670153392192) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184565) (lf 16643981384) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892547) (lf 1004418179181199434) (lf 1892547) (lf 1892547)) (lf 17249050849)) (node (node (lf 6510092321) (lf 11543085080) (lf 6510092321) (lf 6510092321)) (node (lf 17248559289) (lf 8855419034664868462636) (lf 17248559289) (lf 17248559289)) (node (lf 68727060930605) (lf 97865930522636) (lf 68727060930605) (lf 68727060930605)) (lf 3408175)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 963864884028997656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035941177349128326) (lf 7896044232040197341236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584210991) (lf 9003074034455920082956) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 774704902646890524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852417045) (lf 117653516157000) (lf 7852417045) (lf 7852417045)) (node (lf 1135043461982863588) (lf 93469628776486) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013707411) (lf 16107462768) (lf 12013707411) (lf 12013707411)) (node (lf 134152768102578) (lf 123156980039726) (lf 134152768102578) (lf 134152768102578)) (node (lf 8389402717) (lf 1004418176765280294) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245789) (lf 15570108476) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 85771570872336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126004372998078634) (lf 6641611587432091074604) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274535) (lf 765686706262540296) (lf 7047274535) (lf 7047274535)) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3375437) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1008906378532012056) (lf 1400875) (lf 1400875)) (node (lf 129206509461643) (lf 981883680853688372) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657386792662171752) (lf 8560090972305744085012) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 95118293049477) (lf 819744752043212816) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281644176) (lf 837755297698627612) (lf 131954281644176) (lf 131954281644176)) (node (lf 712777) (lf 1080987063388209224) (lf 712777) (lf 712777)) (node (lf 16577781975) (lf 8707691958588081111082) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 1135001675037114412) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669491) (lf 105565330604086) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 1062954527768805432) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 120959835799626) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 7084324422609508073488) (lf 270363) (lf 270363)) (node (lf 68723839311925) (lf 7084387488397454164012) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282160193960349040712) (lf 1062924286098374664) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3293533) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 119852807815192) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893198023) (lf 8265006138411358617658) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 93462515236900) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 117660831105048) (lf 11745222795) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 1134992876326420508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120967193) (lf 9298240000213807661152) (lf 8120967193) (lf 8120967193)) (node (lf 141303956185273) (lf 1044932977064640562) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31337759285257) (lf 102265520750650) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136309) (lf 12885524544) (lf 66524279136309) (lf 66524279136309)) (node (lf 1153045214564941984) (lf 14764728412) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445859000902036996286)) (node (node (lf 1237135) (lf 8265123208911926280208) (lf 1237135) (lf 1237135)) (node (lf 1581247) (lf 1008900880974020652) (lf 1581247) (lf 1581247)) (node (lf 16040960235) (lf 1044912086343516172) (lf 16040960235) (lf 16040960235)) (lf 3162407))) (node (node (node (lf 1138699) (lf 3178861) (lf 1138699) (lf 1138699)) (node (lf 11611234445) (lf 94568469331996) (lf 11611234445) (lf 11611234445)) (node (lf 6107619411) (lf 927847081589669952) (lf 6107619411) (lf 6107619411)) (node (lf 16577880243) (lf 120952453562404) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 1116982328255512604) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286629) (lf 105564659515436) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191345281055680184474) (lf 14966489108) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 1098979471933276216) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 981897979403911246) (lf 12550627475) (lf 12550627475)) (node (lf 136351858475188) (lf 14630469708) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 1099000918718709842) (lf 1925283) (lf 1925283)) (lf 17249018049)) (node (node (lf 12953329809) (lf 12482723864) (lf 12953329809) (lf 12953329809)) (node (lf 680003) (lf 9298167914032467279916) (lf 680003) (lf 680003)) (node (lf 110016382146554406048989228) (lf 8707691942095406694412) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162419)))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 95662343831576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528713) (lf 864790089602433076) (lf 4899528713) (lf 4899528713)) (node (lf 16175194319) (lf 9932406804) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953444497) (lf 6715425576528734748700) (lf 12953444497) (lf 12953444497)) (node (lf 7852498965) (lf 136347495530568) (lf 7852498965) (lf 7852498965)) (node (lf 1135041812513980596) (lf 11140562982) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013756563) (lf 810742495423397932) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 102266661453876) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 14966669354) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 1062960569982206012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572230805) (lf 94567664025616) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026805) (lf 6715425585324827770924) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577798375) (lf 747672308961034248) (lf 16577798375) (lf 16577798375)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3408207) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1008908577555300376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173196812426) (lf 8265105214304626065460) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192107241) (lf 9932603412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 774704907479523466) (lf 927831143100301328) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 63225878470707) (lf 864776895194464284) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120967255) (lf 1135039055815114824) (lf 8120967255) (lf 8120967255)) (node (lf 2039929) (lf 1062942977796046890) (lf 2039929) (lf 2039929))) (node (node (lf 98966516703364) (lf 1008905283517022260) (lf 98966516703364) (lf 98966516703364)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 129749620613180) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 120960372670546) (lf 2105591) (lf 2105591))) (node (node (lf 778267) (lf 7084360451406527102992) (lf 778267) (lf 778267)) (node (lf 33538661785629) (lf 8264979109117012951084) (lf 33538661785629) (lf 33538661785629)) (node (lf 1117024664621465828) (lf 120955406614536) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359007))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 138546787188760) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 102259682246714) (lf 13893165199) (lf 13893165199)) (node (lf 7852679251) (lf 1044928579017981988) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 136352529055768) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1116978477548535836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 12818907144) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 111062620389426) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825410057) (lf 1080966176089964602) (lf 3825410057) (lf 3825410057)) (node (lf 35737953542169) (lf 136352327729216) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 15571083368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658034801)) (node (node (lf 2214830097) (lf 819740897712504856) (lf 2214830097) (lf 2214830097)) (node (lf 1581121) (lf 981879282807177260) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 6789167508031340363788) (lf 16040943819) (lf 16040943819)) (lf 3244331))) (node (node (node (lf 2885902347) (lf 3375473) (lf 2885902347) (lf 2885902347)) (node (lf 129753983303820) (lf 102265050841116) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605361377491) (lf 1008911876090331200) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 13288128548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 12080930868) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864357) (lf 117659287601196) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 1062972117538930708) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 120958627840056) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 1008923975214694486) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 16912449612) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 630578717038575624) (lf 1876069) (lf 1876069)) (lf 3162371)) (node (node (lf 1335331) (lf 13825064984) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 1044912086343712780) (lf 139104396091621) (lf 139104396091621)) (lf 3424565)))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 98961147199512) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 9150449850652492824628) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 1098959680723779604) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136196747268) (lf 3473791) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174817453) (lf 810733699934355484) (lf 16174817453) (lf 16174817453)) (node (lf 118211661586583) (lf 1008919572671742024) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 115459861659686) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 864785697394393132) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 113261777895476) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725718491165) (lf 12819251250) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975708) (lf 1099005860212703292) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682637) (lf 105562780467216) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504365) (lf 810742496027377708) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040911015) (lf 801715504489578504) (lf 16040911015) (lf 16040911015)) (lf 3375377))) (node (node (node (lf 4764803079) (lf 3195219) (lf 4764803079) (lf 4764803079)) (node (lf 102816082665643) (lf 963875879145439256) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710733) (lf 9298167918430513791028) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194345) (lf 115458653700116) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 89620666875928) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 9150449837458353291292) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 794697) (lf 1135026961187029068) (lf 794697) (lf 794697)) (node (lf 8121131065) (lf 129753781469226) (lf 8121131065) (lf 8121131065))) (node (node (lf 5838921751) (lf 864791194952532022) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 12482871354) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 14966898758) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 127558113624156) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 8265006115321614434320) (lf 1319063) (lf 1319063)) (node (lf 95507501207548606221221916) (lf 8043645201829859950636) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136355549880550) (lf 8707773004689676255240) (lf 136355549880550) (lf 136355549880550)) (lf 3490079))) (node (node (node (lf 9740205138888510980100) (lf 3539297) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898317) (lf 1008923970718318616) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101190289) (lf 1008908577555447866) (lf 15101190289) (lf 15101190289)) (node (lf 8255332435) (lf 11945787428) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224988445433233416) (lf 819744752848519196) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 9298140883638609985564) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 860288693293219852) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 129754318340146) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 927847087293972544) (lf 6107144219) (lf 6107144219)) (node (lf 11511308765289750364184) (lf 14362001480) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1876163) (lf 16376127604) (lf 1876163) (lf 1876163)) (lf 8657969217)) (node (node (lf 4362346521) (lf 85767007469592) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 8043708252224643252268) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772246187) (lf 8117333081340843999244) (lf 15772246187) (lf 15772246187)) (lf 3375405))) (node (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 113260167282716) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 8265105220901695832128) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389300) (lf 15570108452) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (node (lf 64325524299797) (lf 136350985551916) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555816989) (lf 1564708) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558077) (lf 8560199078488010473528) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33537319477269) (lf 1117024659922944112) (lf 33537319477269) (lf 33537319477269)) (node (lf 67623924949035) (lf 123159664394326) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 76974940848136) (lf 7315693605) (lf 7315693605)) (lf 3227907)) (node (node (lf 417827) (lf 16107044888) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 819754093060210740) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298240007368016167084) (lf 115458116829196) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178809))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 90119) (lf 90119)) (node (lf 10773348927599370608674) (lf 864785690750451736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023044231) (lf 7084387492795500675124) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 11745419407) (lf 6641602571436743295004) (lf 11745419407) (lf 11745419407)) (node (lf 679957) (lf 9298239982621621616704) (lf 679957) (lf 679957)) (node (lf 139104933028021) (lf 1062970465587003428) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570453523) (lf 14631067738) (lf 5570453523) (lf 5570453523)) (node (lf 134702322573461) (lf 11677532206) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398229021) (lf 11140849702) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658288700) (lf 13556596796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 864770297587499024) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260109979) (lf 136355548954736) (lf 138001260109979) (lf 138001260109979)) (node (lf 134156258181349) (lf 666607515668217864) (lf 134156258181349) (lf 134156258181349)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1135006070465789976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1008905279020531764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 6789203541226405904404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321394720901) (lf 734172510832263184) (lf 86321394720901) (lf 86321394720901)) (node (lf 131953073684624) (lf 7084369465202851627036) (lf 131953073684624) (lf 131953073684624)) (node (lf 1108007568553951382) (lf 1117010363385823304) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 828755793951522858) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 1008900885470511148) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 136351522422836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 12819300408) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 129755660517446) (lf 1056863) (lf 1056863))) (node (node (lf 990879889489084556) (lf 131951059927056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860061) (lf 9297969755648862617644) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 8560117987306438590472) (lf 1908841) (lf 1908841)) (lf 3293461))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 5100863512) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 864793387868880954) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 8707908119275567382548) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956871) (lf 105564055535640) (lf 9731956871) (lf 9731956871)) (node (lf 133603213615283) (lf 981870486714122268) (lf 133603213615283) (lf 133603213615283)) (node (lf 991257) (lf 9298167937122211463254) (lf 991257) (lf 991257)) (node (lf 141303956283625) (lf 828760191998033970) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 1116992774085738550) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 14093639762) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 134156257230956) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 981863889644355600) (lf 1269903) (lf 1269903)) (node (lf 516155) (lf 927836086473392172) (lf 516155) (lf 516155)) (node (lf 7449960491) (lf 9395535884) (lf 7449960491) (lf 7449960491)) (lf 3260709))) (node (node (node (lf 9195012228) (lf 3211625) (lf 9195012228) (lf 9195012228)) (node (lf 59926403915789) (lf 1135030259721961496) (lf 59926403915789) (lf 59926403915789)) (node (lf 16107815056) (lf 9298167921729048674362) (lf 16107815056) (lf 16107815056)) (node (lf 16443662547) (lf 1062950674377408548) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956873) (lf 927831143905607708) (lf 9731956873) (lf 9731956873)) (node (lf 29140480991253) (lf 98967589650476) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855819) (lf 1004393986301149204) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 12348522552) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 117660831105096) (lf 10537361547) (lf 10537361547)) (node (lf 105565532897460) (lf 16912449608) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892515) (lf 1004423677276291154) (lf 1892515) (lf 1892515)) (lf 17249050817)) (node (node (lf 10805813393) (lf 11677319192) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231119008) (lf 9298140892434703007788) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129722466349) (lf 828739301277106188) (lf 62129722466349) (lf 62129722466349)) (lf 3457327)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1008900880973791256) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 8264979113515059462196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 801722100888141844) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953444525) (lf 8264916049926136627228) (lf 12953444525) (lf 12953444525)) (node (lf 958557) (lf 119852807848008) (lf 958557) (lf 958557)) (node (lf 9298276040563618513076) (lf 801731997163995174) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161191059) (lf 16644333688) (lf 14161191059) (lf 14161191059)) (node (lf 134152566751380) (lf 136351119769646) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510321693) (lf 1062972118746890278) (lf 6510321693) (lf 6510321693)) (node (lf 139105067180253) (lf 15838576700) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663780156267462668) (lf 6641530507245635469328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1126004372998078618) (lf 6715398563727063498796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986798631) (lf 74770817515528) (lf 7986798631) (lf 7986798631)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 1116992771199516696) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173398212802) (lf 1008905279020564532) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723052) (lf 828743699323617300) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 6346382602072256233604) (lf 837759150552727568) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 7896044218846057807900) (lf 1466419) (lf 1466419)) (node (lf 991319) (lf 1117015860944044104) (lf 991319) (lf 991319)) (node (lf 16577781943) (lf 11408998442) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966516703378) (lf 819754099167117364) (lf 98966516703378) (lf 98966516703378)) (node (lf 101717107859607) (lf 12214403126) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944732) (lf 1564732) (lf 138553297944732) (lf 138553297944732)) (node (lf 909407) (lf 127556905664586) (lf 909407) (lf 909407))) (node (node (lf 270351) (lf 774698305577123856) (lf 270351) (lf 270351)) (node (lf 35738221912093) (lf 837764093523214380) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282196222757368004680) (lf 108860778528776) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3342685) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 123151745351704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 8855301948771138011194) (lf 16040714443) (lf 16040714443)) (node (lf 1974505) (lf 11408850980) (lf 1974505) (lf 1974505))) (node (node (lf 13892706443) (lf 123156241842200) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 963856087936237596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120770585) (lf 122605479125012) (lf 8120770585) (lf 8120770585)) (node (lf 1153058410315284712) (lf 1062947375842558002) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677893641) (lf 927843788759089210) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558553) (lf 113262583201856) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 14967079004) (lf 876645) (lf 876645)) (lf 8658067569)) (node (node (lf 1564823) (lf 10469212184) (lf 1564823) (lf 1564823)) (node (lf 1564859) (lf 1080958476085690412) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 1062926485121433612) (lf 16846266603) (lf 16846266603)) (lf 3309863))) (node (node (node (lf 1812045835) (lf 3244397) (lf 1812045835) (lf 1812045835)) (node (lf 15906218155) (lf 95667980976156) (lf 15906218155) (lf 15906218155)) (node (lf 63228026216531) (lf 1008911876090298432) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 127550328635428) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 11544059948) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 11543314476) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 1004411578487455764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 108863999754296) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 1080977171206242382) (lf 14698111123) (lf 14698111123)) (node (lf 136352328261814) (lf 15033172044) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990851) (lf 1099000919389798492) (lf 1990851) (lf 1990851)) (lf 17248952545)) (node (node (lf 15100813457) (lf 12885426200) (lf 15100813457) (lf 15100813457)) (node (lf 1630403) (lf 9298276000423524368428) (lf 1630403) (lf 1630403)) (node (lf 110016824868412175078228012) (lf 9002839847275296391180) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3227955)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 819754091852234776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 7896071253637961613364) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 945837291111481364) (lf 16175194287) (lf 16175194287))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174817455) (lf 6862999529118679597084) (lf 16174817455) (lf 16174817455)) (node (lf 1761367) (lf 138546787221576) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748852) (lf 1062940778772791334) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161240211) (lf 819749701120606252) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 105565196386356) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369933) (lf 1062972119015325738) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527069) (lf 1044956066809086012) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 98965710602256) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 6862999537914772619308) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638257863) (lf 765686707470549000) (lf 15638257863) (lf 15638257863)) (lf 3244301))) (node (node (node (lf 81373256810629) (lf 3457359) (lf 81373256810629) (lf 81373256810629)) (node (lf 90068884532267570048622626) (lf 1135009369000722456) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634058124478159274122) (lf 8855401024664405458996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 1044916484390223892) (lf 16175194349) (lf 16175194349))) (node (node (lf 774704907278172292) (lf 981874338628845584) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 92484965266054652776169490) (lf 864776895462899740) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510272537) (lf 1008923970718318668) (lf 6510272537) (lf 6510272537)) (node (lf 8121147497) (lf 108863060230186) (lf 8121147497) (lf 8121147497))) (node (node (lf 1237015) (lf 1080962877555081268) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 138550679928886) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 129757338239036) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 127557442535506) (lf 2105583) (lf 2105583))) (node (node (lf 778255) (lf 810727102596153360) (lf 778255) (lf 778255)) (node (lf 68723570810925) (lf 9297996777246626889772) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117024664621465828) (lf 127552476479496) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408159))) (node (node (node (lf 40133852274697) (lf 3473761) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124898341) (lf 119852807847960) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714383) (lf 963872580610621498) (lf 16040714383) (lf 16040714383)) (node (lf 7852679219) (lf 1062942977795899428) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 10940022812) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 1134992876326453276) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 9127583752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186360) (lf 115460666966066) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84626873552489231146975240) (lf 1116994973108994106) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023605) (lf 138551351017536) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 15839256684) (lf 1892581) (lf 1892581)) (lf 8658034785)) (node (node (lf 4362346525) (lf 837755296490422296) (lf 4362346525) (lf 4362346525)) (node (lf 70922862567481) (lf 1008900880974053420) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040943787) (lf 765688906493804556) (lf 16040943787) (lf 16040943787)) (lf 3260715))) (node (node (node (lf 5033517067) (lf 3408241) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 1080969471202000960) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 13556596772) (lf 2007157) (lf 2007157))) (node (node (lf 1187977) (lf 12215148598) (lf 1187977) (lf 1187977)) (node (lf 64325255864341) (lf 119858310889516) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321755) (lf 1099000914557960212) (lf 6510321755) (lf 6510321755)) (node (lf 9298289549712696230074) (lf 127555697705016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 1117010366271782998) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064422427) (lf 123159127523406) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315726437) (lf 6272523563778688778248) (lf 7315726437) (lf 7315726437)) (lf 3187075)) (node (node (lf 303139) (lf 14362001432) (lf 303139) (lf 303139)) (node (lf 98531217821735768226848834) (lf 95662612480046) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091565) (lf 1062926485121630220) (lf 139104396091565) (lf 139104396091565)) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 127005338427527) (lf 963869282075574296) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233317385855918146) (lf 9298023803242437673012) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911023) (lf 747678906030800916) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017453136398098436) (lf 3506559) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16174653585) (lf 7896017197248293535772) (lf 16174653585) (lf 16174653585)) (node (lf 135804116164759) (lf 1117005965339246664) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 127554489745446) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946361877) (lf 94568939356204) (lf 1946361877) (lf 1946361877)) (node (lf 30239992635415) (lf 117659824472116) (lf 30239992635415) (lf 30239992635415)) (node (lf 105181121531399715726917660) (lf 11946156082) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153060609606910172) (lf 111063962566726) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506572181645) (lf 9664266256) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504349) (lf 7600869300864496861228) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 97865662087176) (lf 16577781959) (lf 16577781959)) (lf 3408145))) (node (node (node (lf 4764852231) (lf 3342675) (lf 4764852231) (lf 4764852231)) (node (lf 96218878664843) (lf 1008911876090232856) (lf 96218878664843) (lf 96218878664843)) (node (lf 59929625468941) (lf 7084387493895012302902) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974511) (lf 120956211920916) (lf 1974511) (lf 1974511))) (node (node (lf 5301739535) (lf 1335320) (lf 5301739535) (lf 5301739535)) (node (lf 102816619602099) (lf 9298023790048298139676) (lf 102816619602099) (lf 102816619602099)) (node (lf 991329) (lf 1080987063388209228) (lf 991329) (lf 991329)) (node (lf 8121032761) (lf 134151828045866) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159251) (lf 100066497495094) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 113262180548666) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 13557555274) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 129757136912476) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 9150449830861283524624) (lf 1319055) (lf 1319055)) (node (lf 95509714830349899919687724) (lf 8265006130714777223212) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 136355549880548) (lf 81373255860236) (lf 136355549880548) (lf 136355549880548)) (lf 3522847))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59927477723179) (lf 1117010363385823256) (lf 59927477723179) (lf 59927477723179)) (node (lf 16174932113) (lf 1116994970222952506) (lf 16174932113) (lf 16174932113)) (node (lf 8255332403) (lf 1044932977064558628) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224996691971784716) (lf 837759151358033948) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325255864371) (lf 9150593952646429409308) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439131) (lf 76972189777932) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 134152364916786) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 981890282822516800) (lf 3959644179) (lf 3959644179)) (node (lf 106115288719541) (lf 14630469704) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876131) (lf 16375513183) (lf 1876131) (lf 1876131)) (lf 8657838145)) (node (node (lf 6509830169) (lf 1008892084880637976) (lf 6509830169) (lf 6509830169)) (node (lf 11806492703664705601568) (lf 8265105209906579554348) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9224444023324234301610) (lf 8560054939110678544396) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391789))) (node (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 119857237147676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 8855419045659984740416) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028083) (lf 15838576676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 589891) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 138550008840236) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241869901) (lf 778276) (lf 6241869901) (lf 6241869901)) (node (lf 70926889492541) (lf 8560280143281303289912) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537319477261) (lf 1135039058432458864) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665754) (lf 123159932829786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 8117197971152999383048) (lf 7852564517) (lf 7852564517)) (lf 3285391)) (node (node (lf 1368227) (lf 16643981336) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 819754093328646196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080994218402152620) (lf 120955675049996) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3359035))))) (node (node (node (node (node (lf 155659) (lf 3326269) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 94562832187416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575865442498) (lf 837768491569725492) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211051) (lf 8707854071681992327180) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 16040452263) (lf 6862963500321660567580) (lf 16040452263) (lf 16040452263)) (node (lf 7852499027) (lf 9298276011418640646208) (lf 7852499027) (lf 7852499027)) (node (lf 136905641205941) (lf 1062977062656868388) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 11677564974) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 14966636582) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 14093533244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127537679366701088780) (lf 79169669234704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260044443) (lf 138554572243056) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 864791188308672536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 1080962874132201524) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 801722101559345172) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 95117487743109) (lf 10939924496) (lf 95117487743109) (lf 95117487743109)) (node (lf 1080969475363537040) (lf 7084387479601361141788) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1108007568553853078) (lf 1135024762163740744) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 101166478721066) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 1080958479508570156) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 138550545711156) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553499295962) (lf 12348809272) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007727) (lf 134153707094086) (lf 1007727) (lf 1007727))) (node (node (lf 990878240020267148) (lf 136349106503696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738221977645) (lf 6863008545114027376684) (lf 35738221977645) (lf 35738221977645)) (node (lf 66528037642313) (lf 9127297032) (lf 66528037642313) (lf 66528037642313)) (lf 3473689))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 129204361715851) (lf 113254932742168) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920488879339945998) (lf 7896071256936496496698) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974509) (lf 91263491948580) (lf 1974509) (lf 1974509))) (node (node (lf 11745239183) (lf 13086818328) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 1008892084880998428) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967241) (lf 8855446081551400173658) (lf 8120967241) (lf 8120967241)) (node (lf 141303956283577) (lf 9002839868166017318962) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 963870385950048390) (lf 1135007172595253302) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 138550948364346) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248821469) (lf 14966997074) (lf 17248821469) (lf 17248821469)) (node (lf 1958111) (lf 9003074085033454960744) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 1116971880478736400) (lf 1564827) (lf 1564827)) (node (lf 516151) (lf 963864884029227052) (lf 516151) (lf 516151)) (node (lf 8255266859) (lf 891789696731217932) (lf 8255266859) (lf 8255266859)) (lf 3309861))) (node (node (node (lf 9664798854) (lf 3309929) (lf 9664798854) (lf 9664798854)) (node (lf 59927477723149) (lf 1117024657037197336) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429406352) (lf 9298276008120105762874) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662515) (lf 1098979471933243428) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187983) (lf 1008895937198424092) (lf 1187983) (lf 1187983)) (node (lf 64324987412517) (lf 100067101294636) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855771) (lf 12819005460) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 1044936275599523896) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 123156241842248) (lf 12550643867) (lf 12550643867)) (node (lf 1116998273120780468) (lf 13825065036) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 1062964968028889170) (lf 1990891) (lf 1990891)) (lf 17249018097)) (node (node (lf 12953329821) (lf 12080021528) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 8855446056262632734764) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 101164465455116) (lf 68726792233005) (lf 68726792233005)) (lf 3506479)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 30239724199943) (lf 1116987273641295896) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 9297996781644673400884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 828743699055018004) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745468561) (lf 9150359765465805717532) (lf 11745468561) (lf 11745468561)) (node (lf 761877) (lf 123151745384520) (lf 761877) (lf 761877)) (node (lf 1135043461982863540) (lf 97867675353126) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (node (lf 134152768102548) (lf 138550143057966) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725987057741) (lf 12819185706) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719085) (lf 16375513148) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736230924) (lf 7084252365015470014480) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126004372998013082) (lf 6862972516317008347180) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6912794663) (lf 9127100424) (lf 6912794663) (lf 6912794663)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 32438747488267) (lf 864793387331960856) (lf 32438747488267) (lf 32438747488267)) (node (lf 981897982089117834) (lf 1080962874132234292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723048) (lf 101165002326036) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 702640716170477700) (lf 864780748316999696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284441139) (lf 8264979100320919928860) (lf 32439284441139) (lf 32439284441139)) (node (lf 712729) (lf 1135030259721961544) (lf 712729) (lf 712729)) (node (lf 16577650871) (lf 990885382684377130) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966046916740) (lf 837768497676632116) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802102669479) (lf 12214435894) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553499295900) (lf 778300) (lf 138553499295900) (lf 138553499295900)) (node (lf 115457138689183988937637950) (lf 129755928952906) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778273) (lf 8043555114444149587984) (lf 778273) (lf 778273)) (node (lf 68723839311917) (lf 837764093791649836) (lf 68723839311917) (lf 68723839311917)) (node (lf 136905372803303) (lf 111059801817096) (lf 136905372803303) (lf 136905372803303)) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 8633913990596238000266) (lf 131948912115736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197967) (lf 9150449853951027707962) (lf 13893197967) (lf 13893197967)) (node (lf 2105585) (lf 891806189405683748) (lf 2105585) (lf 2105585))) (node (node (lf 11745222791) (lf 131952334995480) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 981870486714155036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691900407449786056728) (lf 1564767) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 9445854497302812360888) (lf 1098976173398392882) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3825410069) (lf 981886984287633466) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023607) (lf 123158187999296) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 15570821224) (lf 942181) (lf 942181)) (lf 8658067553)) (node (node (lf 8191210140627507527822) (lf 774704900767711256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 1116987273641525292) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 747674507984289804) (lf 15906726091) (lf 15906726091)) (lf 3326247))) (node (node (node (lf 2885787659) (lf 3309933) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125901) (lf 98966515908636) (lf 130303739125901) (lf 130303739125901)) (node (lf 63227757748243) (lf 1116998268757803072) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315699) (lf 129749620326436) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715085) (lf 13087637548) (lf 10805715085) (lf 10805715085)) (node (lf 64325524332597) (lf 11543347244) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029609626) (lf 1004418175557320724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 111063023042616) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 1117005968225271886) (lf 12550627467) (lf 12550627467)) (node (lf 136352328261812) (lf 16107044940) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990819) (lf 1099008066416705644) (lf 1990819) (lf 1990819)) (lf 17248952513)) (node (node (lf 15101075617) (lf 589848) (lf 15101075617) (lf 15101075617)) (node (lf 1663171) (lf 810743595270570030) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 9395732492) (lf 139104396091627) (lf 139104396091627)) (lf 3277107)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 864790088797028376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028745) (lf 8265006135112823734324) (lf 7047028745) (lf 7047028745)) (node (lf 16040943823) (lf 990873288056274964) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174669969) (lf 7084360458003596869660) (lf 16174669969) (lf 16174669969)) (node (lf 5839151175) (lf 963883575726948424) (lf 5839151175) (lf 5839151175)) (node (lf 2023543) (lf 108862791794726) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 837764099630121004) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 12080185396) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241755165) (lf 860288695843356722) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131228) (lf 1062970465587003452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 100065222246416) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 7084360466799689891884) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 93467615510536) (lf 15638257831) (lf 15638257831)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3490127) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 105557948629016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625469003) (lf 8265123228703135580212) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194349) (lf 1098959680723976212) (lf 16175194349) (lf 16175194349))) (node (node (lf 774704907479523460) (lf 1080953530431176720) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 92487031319406406334308386) (lf 7896071240443822080028) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5839069209) (lf 1117010363385823308) (lf 5839069209) (lf 5839069209)) (node (lf 66528440295481) (lf 111062083518506) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691192343) (lf 1135006073083625524) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418967) (lf 105565599039546) (lf 135801968418967) (lf 135801968418967)) (node (lf 778327) (lf 13289119814) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 129756465823826) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 8264952072126085890064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570810909) (lf 864785691287486508) (lf 68723570810909) (lf 68723570810909)) (node (lf 131957033582820) (lf 129751499767816) (lf 131957033582820) (lf 131957033582820)) (lf 3440927))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 123151745384472) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 1116994970222919738) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 828760191729549348) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187857) (lf 774708756574732316) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 8265105201110486532124) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 14966390792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410180968632) (lf 120958225186866) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 622664) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 15838576735) (lf 1925349) (lf 1925349)) (lf 8658034753)) (node (node (lf 6509830173) (lf 864776894657298456) (lf 6509830173) (lf 6509830173)) (node (lf 11806208975238779568160) (lf 1116987273641558060) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250187) (lf 93467883945996) (lf 16846250187) (lf 16846250187)) (lf 3309867))) (node (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 10469572636) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970954113218) (lf 1116998268757835840) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389599349) (lf 14093533220) (lf 8389599349) (lf 8389599349))) (node (node (lf 1319057) (lf 12483584058) (lf 1319057) (lf 1319057)) (node (lf 33538661720085) (lf 123156845821996) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555817037) (lf 105015708942372) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 129754720993336) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1117010368419266646) (lf 1286173) (lf 1286173)) (node (lf 67624059232299) (lf 136353267253326) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047258149) (lf 6789032397843495747592) (lf 7047258149) (lf 7047258149)) (lf 3195139)) (node (node (lf 319523) (lf 14630469656) (lf 319523) (lf 319523)) (node (lf 98530627489893313900199942) (lf 927837185985019950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127590573) (lf 108861046964236) (lf 139104127590573) (lf 139104127590573)) (lf 3424567)))) (node (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 1008905279020367896) (lf 127005875298439) (lf 127005875298439)) (node (lf 99739700883462732043010058) (lf 98961147363380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 7748380189865518874644) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 3539327) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174817425) (lf 8264952078723155656732) (lf 16174817425) (lf 16174817425)) (node (lf 135804116066455) (lf 1135020364117164104) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130803) (lf 129753513033766) (lf 16712130803) (lf 16712130803))) (node (node (lf 3556974613) (lf 927836092177694764) (lf 3556974613) (lf 3556974613)) (node (lf 65424633258023) (lf 119858847760436) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 14966734898) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 115462009143366) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 720662262378037388) (lf 9664299024) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570860085) (lf 7896017206044386557996) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 9002812823478508863496) (lf 16577781927) (lf 16577781927)) (lf 3457297))) (node (node (node (lf 4765048839) (lf 3293529) (lf 4765048839) (lf 4765048839)) (node (lf 129204361732267) (lf 1080969471201902616) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495245658989871116) (lf 9297996782744185028662) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16175177961) (lf 127553281785876) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154239495) (lf 94568939094040) (lf 3154239495) (lf 3154239495)) (node (lf 100617462112403) (lf 85767007830044) (lf 100617462112403) (lf 100617462112403)) (node (lf 794649) (lf 1117015860944044108) (lf 794649) (lf 794649)) (node (lf 136905775554793) (lf 8707755008982864412714) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 927841589735833654) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 119859250413626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 13556768842) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 134155183489116) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 79169938063376) (lf 1564833) (lf 1564833)) (node (lf 95509714816837451367415836) (lf 9150449846254446313516) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925227) (lf 765688905285795852) (lf 1925227) (lf 1925227)) (lf 3178789))) (node (node (node (lf 79174032212100) (lf 3195235) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964941) (lf 1135024762163740696) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079569) (lf 1135009369000869946) (lf 16175079569) (lf 16175079569)) (node (lf 7718199347) (lf 1098976173398310948) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784712) (lf 864780749122306076) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33538661834789) (lf 9298167905236374257692) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139083) (lf 12818939916) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332411) (lf 9002902918560800620594) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107389979) (lf 1008911880586788928) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297269) (lf 15033172040) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 16376389748) (lf 1925351) (lf 1925351)) (lf 17249050873)) (node (node (lf 4362346513) (lf 1116978477548142616) (lf 4362346513) (lf 4362346513)) (node (lf 11806492703664705568800) (lf 9150548925446248644652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941613) (lf 8707628891700623392780) (lf 1941613) (lf 1941613)) (lf 3457325))) (node (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 11745452199) (lf 123155772080156) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 8855446067257749012544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320629) (lf 16375513124) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570207763) (lf 1335372) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369947) (lf 1826852) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 8707908139066776682552) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 702640708586242064) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 136354072559706) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 8707493781512778776584) (lf 15906709733) (lf 15906709733)) (lf 3293443)) (node (node (lf 1400995) (lf 16912449560) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 7896026217641687826484) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399415980) (lf 127552744914956) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p29306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129e29f84a6894b14fc252433b879e0cea19fc3cf067d0b4e10082d2859b080416642d184020b42128c1ff04a1102e1f6840a880f0fb4203440987da1022218c3ef086110ce1f7843288fb0fc423e44a18a7e1282251c53f0945152e29d854a89e314f427844ed8a7a13b2275c53d09d513be29e84ee9eb70fbc7ad440f87da103a807c3f1201d306e0ff8c1a9eff14fc7bf4fa184023e827c6c3cf1f193dee0fe8f7a844b168411247b58f6a06da3fbc8850fed40f611d8388a077059c0cf5039850201fc12650378bde17cc2b8417182e204b2207c0510b42103a81ac2010dd21b8c1695033819e032c00f50318906124471d502f969227bc1a68b2ca05b1b9c291871a88f70fc423d502b83aa0e5c814c1590311409e2458f32a04b15fc2dc47b1902e1ec2811c6e90715296e26284bd095a296a810c6110c1e15c26c4cd8913da0d3c4f44d8986b20d445954d7d8152069a6b8d0211afa060c0c28d709afb36240bf8d7ca04336146bc81811b51407e018805ea03b390c2428f3888f719c423d4b33966627f280dc1650146067a65fc7610bea1c6223dc11708f52b4e65f8add0a122b4a65fc50d0a2e32fa80cc3ef0bb615c21c6c3cd0719405e2e1806f0aa608dc43087d990121f62599cb53069a2cca80ac10d08f9404e018812b2023005402f500f8a7a14fc23b500d8b3e166c3a542b983f60ae2805c3f1021a11ea804c6e907193e963b08fa487cb1d941f2500787e211ea802c589007616b402e88670f1f213c3c7500380620192800c1fd0b2e088a7ffc0bb04f916362c68659063e154c10b878310c10e3e1e6838e9bfb0f34374838e9bf3059c0d24c1b8bb6021c1274c038c3a18642b84bf983f201bc11c4a23937e2afc0468bc2942b37f470084371bf10d2e1a58a1514462fe41ac8c0294470d341a88c1a942b0d2c5118a15069e285a7fec73b0e621b5279ec4391e793fee1e686630cce0e2a7fcc1f900ea08e23d2c84f0f493fde325863b0e953fd62af85610de91e1e2d087869fe715fc2cb8fc49fe31cfc39e873b04360d0c0e5828a9fdf0f2c3b881ef07c93fb63b2871c9fd7182c1e480bb04f53fa6446888f10e93f9e30585e30c593f9629987590a891c8605480a30e42012400f4fe383f219541b982b70fa608d27f0c5790dfe17b27efcfc50ebe1d2a7eec3ed0a8214fc2074fdb8d861b2c3a54fd98516020406984309faf01d411b47eb910e1faa660cfd70bc617946604fd797aa17845f54fd59faa15f42bd8f449fab39f42bc8e7e9fa715c433e85f89fa3045c23f4323878e0c8a7d6c3c31f5908960fe8051050e08927e7c07d085d3f360b48165085d3f2e29f8603003e058c0e74fc990161f8644b87e0830f14cc2a281871f8f214c3d5c88f0f553dc63178f7110613f1637286e30ae102de2e98620816702cc00680b69f8707f41124fc180fa10c23c3c1fd0f0d3efe1e583e49f7b160436485b49f7706c406e4fb98dce148c38e4fb782b6135a7dac07d08653ece291871e9f631d7c3a586e30bae15c27d7c53303c63eb42a2881310af216442b4fad83c60f7a7d5c0331eea007a7d4c6e102be0df27d3c3cd0de23e96307874a9f4714f41e686f30e953e863388117059d06a633085710d421a420d3c1a7037206a27cfc57704113e762c7803f07f53e6e103888980b61e2e3e088890f151b5e374874a8da71b5c39986d29f3321b43e14f9783ea00ac132820a9f2700bc7c94f9583ea0be412a820a9f2703ac058486d910621b27c8c0f508c93e3e0178f869f1b1abc0a2833e9f17004c00680629047208c44387be9f13004c0068f8781d601827c2c19d02553e0e33786f305a13e062be82fd04153dfe357814509493df641188870f2504ce35f86c50e9504b637384ec80d304cc007812c80cf01a400580669eef0fbc7bb4f7b8b2e0cb402682269ef33dd40944f778bb6021c2184f758212041c0e74f4d8a82187c22b47218322065c05181cf020e3d3238fc71f0e621c827a6c1fd015e007c0c881971e993d86027801e8f9f08041828f608f071e0c3e74f738f9a207e427881e9ee3225c4394819910e208a3bac77510313dbe085812e8fa3221c3e84f6d84ba39a2432c81b10491de63bc88649ed7043409547ef803204aa3bec77d0fdd206e3bc881a9ed3009c7b3c0231b893d962f68823110e21aa3fdc64d0b6d1f2e44387ca8fdb1f2c44387fa8fa71fb444187d29ec7038442ac8550f3f21e43cf4603827e050c00f45ff8c06155c2ff4c49828204f400f4c418dce05a42764a2d8176037a3c3c051044d0f761e183dc8f0b182c3ac8535017607842a2885110aa1e1c3c288430f3e21dc26b80dd087618b2513c07f0502094234ac30102160b3a347c6950ab21a3a1a5ca2d18820d5c1a58a26988328b46208349148128b61aa834706a628b25d9c4bf097a12a452e4bb198920e9c1c98bb109ea2eca624cc4907362eec27a8bbc9893312c27a8c489ec3042c33382ce9ebf06ec0e181a49ebb3bcc21c8eee9eb705940b484329eb33bbc21d8ef69eaf1ce439b81930332073a7aac1bd038a0692103c1f5040d3d4e7a98f511eaa39c416c8ece9ea73d4c17782d705d6397a7aac2dd05e639627a8cf511ea73d4c17182f91cad3d4e73382df1d8d3d467308ec505ce3baa7a7c0491e9b01340e74f4b806604c27a4c1e307b5) (ReplayFast.packedGroup 6 0x57c81e837f0ffe2032873cfc904f51f7e0f1903c8fb708b41ca82690fb61f7c3f0881104f61c8c1ee50e582ce4022871c6670d2142960e9874d011e42ca2dec7bb214916ee2dd85550b793e7e0e987a10f5e3e7a83cd07910ab215406e47f984760e3a34ec13b0d3a06dc3fc8322a15742ac06e50e1805e02b286fc5830d19437601c8216a1b7046c0e88188a1b3075c83c50d78db61c1a863d0c7031143561578fa8a1a7042c16550d1828a129a7e9c74f1fa5433e0b381a2a19b1a7419150cb8f5220e2864c2d1067d431e3d7880089ab056c26a50c58ef61f5a861c2611b2143062ce840ca17f05a429081a4a17b155c2b38690a16309048584fe39fc6111a85dc5810d2142e61ee818b216f1ebc40950b5817a0372859c5e120f942c6163801ea0ef056483b50af82c6059400f5077874a41da856c169034942ae3cf87b2a1531d8c2a550a7908a20ca852c8730c59428e0b38dfc8f0b057c3708784a1431ccc39d871ca13f1b941288272a13b1d441d7906aa1371d8c84cc6e90e39425e3a8839920b94256086812ea12720c422350918d4e1d2a847c41b211b1834223508b8cd61d2a844c60d04f5421e2d690858ef21f02841c5d904a14206373851f0e3941fe1dc8df4a0fb02ec30587a2a0a30ec48284fe39fc6037283dc0bb01b941e6289874f0a8941de36e837ea0eb174412550738ea241c61ee906f8e0e41b6438880ca0d7077c048905ca0d3015406f4fb783c63eda823c75b208d419e0d8905ca0cb1b8420d84d6a0c731241a0444981821122192c6f309e1029e10683248143029c050801ea0c302ec82e505f806602ba82ec3dd2082037282dc60b208f411c82cc87d0c591ec63d88892a0af057c370837e8f5b1eb406e5055808a3f0a7e9cfd30a89414e2cb8fc2a0a31d441ee504f82d213ba826c609088d412e2d0840ca093056c28386db09ad40161328f971f333e642f648978dba225c305822d10e61f843fe900504f518c608e81888c5718c4391862aa08f0754822c75b07b9410e38387270c5941063d08812a07b1d741ee4fb78eba3eda818c5810b71407643b862ea02f05640c54fc783163f1c2a2487d902a21f2802c1b106fd3ffe7d780629fe715147f3c85710f53f8e418879a9fb303d40334fd78c1a09f23d6c79f0f593f4e383887110a53eee81f885501bd3ede1ee8fb19026215c2a24faf8082010c0e74fa58afe16d27cfcfbb03153d8e7b1903e9f3706dc42e47a381ba18b43d1887c90b31b6c42c4f95817a037a401c80310b53e0608b867105a104c6005801502611c8601987209e930fbc7d84f3d83f2405a6c4c5831fa51e1627b87848b1b07dc2c64b33882a40120c3c1d7030d227e1718fe2913b0fbc7ec489b804e3e6a44cd0312039225e3a68fe6912b0f0c7d7488f879a40f2446c43b1e79221e3728fa4910b0f247ff48839b122cca43fc1fd1fe521e62e48fd690b314d47db484f805a3e02423c57d1f290ad60fa8f9e83f707ec15a420383ea080a1efc3c307bd09ee1e4827a846b07e411a423983f208e211bc1f9046d10961f484248a8b14cc2a243f587ce0fd21fdc3e707f50c961e38324842f07dc10b421583ee0852109c1f7042509f61e4827c88430fa4210420983ea0822102c1f5040908ce0fc8232841707d410542bb83f60aea15bc1fb056d205e1e18f4887b70f0c1ed43d987860f621ebc3c307ad0fde1f383f687f30f9c1fc43fd87ce0ff2238c3eb08e1135e29a84d6888f14e422347a9902e1ea240ac8171029200e40b88028fd3205c3f447a3902e1e8a0dbc859036d1ebe42c87ae905f2164417483790b220da404c859108d1e8642c87a08013202400448079012201a3e4c8090f911e6640487988f2320243c847f190121fc23bdc84f0ef5212e427884a907f213c41f4797909e1e5a43bc87910ed20d643c88348fcb21e43f247df90f21f7a3f9c8850fe521c6447888c908b223c422482d911e20b23ffc88f0ffd1f7644787dc8f77225c3dd477f912e1dfa421c897108520c644b88308ffb225c3fe47f5912e1fd20b0c87102c12186438887e900b21c440248279106209a3cac8830f291ee644387b8878b221c1e2472f91361cba42fc89f0e5d217644e872e8f7b226439747bb912a1cba2a9c85f0aa51ee642e85528f6f21842a941b78f7606da3d9c7b9036d1ea63de81b68f031edc0db477f8f6606da0b0c7a902c100263c080088ef71dfc00447778ef600223b9c77700110f163b9800886fb0f141be437f878a0dfa26ac53509a9112629c8448883f0fa420f442387d2108a20ec3e9083940e60ff903882e314f40b85023879a408a096c53d02590f961e583e4a03307fc80c5009879a402280ac3f1202940fe0f08fe49f5b1d747d64ff98b923fe27e6c3ef1f993f3e1f78fce9fa319c47e84fb587de3ed27cbc57b1f2d3e0e1008f829f530f147d44fc187de3f027cec3e71f3931062918c4085170f4414544578a82115a124c1ff049109360ff824c849707fc125443587de10d2217c3ef085d10b61f7842c8d2b080434a433d879e0cf21a0c3cf06810d0e1e7834288ef0fc423b4391879a0e421c5c3cd07150e261e68388844f07f4113422383fa088a114c1fd0451093e0ff824e944f07fc51342cb84020b2a167c201059d11fe1f8847e88f30fc423c422183fa0882206c3ed0819)) (q (ReplayFast.packedGroup 6 0x476629e85411f9d471629f8541238945c62aa917088ff14fc29e8541085e10b400c856708fd10d629e8541010e176c21a51d78cce0b428eac53b0a7a149a7e8c53f0a7a3f42844c0c121111dde3bb8544a1cf030430690e6a03b40741ef47779fce18ba04bc0970f2a1dda80ed01d102141b68368704a3a7011480151d1864e0d928e7c7150a4d473629f853d2395403e332900ea397043423c4fd187e23f428e4c53d0a82471e2e7842ca38b011c20450b98ec6149478050678a36023c0e9874d0762419c85c51c38de605cc1c751c187620e9451750718ea21b6c838504b80a2412a8dfc7670da91b5e3b086d6a37b00fc10a517b80e210e48bd4d9984ae36628ddc595081546e62e885fca36f1efc10351b58aee081a8d9c6470bf946c62e78430a35f176c21951ada10a081a081c27f1f8501b61f5810300da0f128d5c52702d214ba8d4c16909e1108603885c10841469e2c4841500760fe28d2c5c304be2fe28d0c327044d463e3748718a1bb162c86e51878b1210542d6512588b6102a210c43b0841431619382ce9ecb1cec3998d498d121c6269bc5570aaa112c2058ba7802610c248cc0710b8210ec7b284208efb00ac0138d7a8df3041416f82bb0df2082a2a7c77d0a9e08143df87d10fd624623bec2b7224a1df43e28202971f00b41b980fd04721f543e8877d0f7e0aec2a7820a95bb136480a4919856e07ec2a8800704711ede2668adc8dfb006405846f98fd61efa32cc1d5217108d607880b28203040469641838e2a05ee2c186928203040466f416187f607dc1e683d10422083c3db83c50b7e01ac128410199f63e140808f851a360b7c1e691872342343a080cce7005a346c16f8ccf06120c340c181611aaa15ec13182090f7e1f1c3e287c30fa21fac3d2886d234a20141a280fd07f60f041b985c302f60aec0fd823504721bf437c8659063a09e413b807310ba463c0db81d10201058607e802d07f607dc1e683cf07a234dc687825506e609c40b08919174e2e3c69e820f00ea43147fc418399ce0f340df81c70dee469c6aa8d370e2a343c6a481a304aa0dcc0c18271150d469e01682df199e15ec13182090f7e1f143e187d10fd62014436817b234b461c687465d829a01720bdc0fd07f60f041b985c3046a08e415d83bd077e07ec2f4827904ee01cc32c865d0eb605ec18e8f9a82c309c42c185cf0c0104061b988050776076c3a883df1026202c0db87bb020201cc36d8160a31f0b541e683cb231e048a8d1c399172d46861b98b12987f1d5c1ef4c3d8aae159c3454aa3879a0f3c1e58c3d187e0ec4551519f8176425e0ef9096a33b03ac8c9519b84e202c28ccc48519cd465e00980b0a32b15842ac85b8a32700bc8a45191801e0064057518f87622cda8c6c63f0b7544c61e683cf0cce0c0c1664f859f0a339c89884851a853e1689883cf0f9e042c66f8d430066356c2438f851a91462e10882310f71462614e85b6a26b00bc89a4061808e01828c3c26b223146160078019230703c40574d37879a0f442e88d36a303122c673517f87a20f2c154517d84ca081a8bdc4d3084545e62c485aaa23f1f5c3cb911ea29b19948034d0386e6343a1fdcd03229a0fea8bbc56704a145d603780711a1e457469e517386a20d645d451718abe18021fdc3fb1a9f353c2bb8cfa8f031fdc3c0516f8abe17e21fdc3fb1a0545b62c1868b0ace17e28b5c3cd079e042c16951698b061c54345516789b211da888d1111621459601d805ca2c7159c346514f8016005409743fb879a0f3c1e883fb1a36453c00a82d30ac2088a8a7c3cf07a20882886c3cd079e356c8908d1a87f70fec6a74d3780f609421fdc3fb221a334a1fdd14f07f634da8b0c0f105510fee67d8589082a00ec01383fb056a457e16f8d2ca2bb0f341e8915b8bb6021c12843fb8f7e1f1c3e087750f1e1de41fd805d097216b28acc5c30f71455e2e48420a2ab157c21850878aee421c15a51538a7203040db51518ef61f1a8a7c3cf07a216840288228a29b0f3c1e89000a297173c7da514980c2451e00980aea28b1934230514380e21f1c8a0c797013544fe2258f7687eb16241fa513d89b23ed289dc047081944e6038809aa26f1b241b65135808e3e1a899c6650d1544c61e683cf225f045c33882d2a25b173c2fc512b8c820a8a894c86d0bd1449e88e8096a24b000400182390fa60aea88cc3cd07a24462891c3cd07a241d2890c6670599447e037809aa23b1e543e1511b833a3d2a88cc07b0491445e20a858900760fea88acbfb14320d3460851138cca4052888c9e7069a2c52887c3cf07960d92886c3cf07a20114110510b8c1618b23fac7f5101544263ad905d83be4172883ca9918520e94603508b8cde422a383c6dd0e0d4416060908ca20707940d2510180ba1e2e3c582089ec3073c8788f60a1ff1da436840c38186031400f50fd8ed23c0287dd04107bd3eae0ac86dd06f93d1e35683429e0307a42a54ccb9892007c15f833e998301ec0ff8faa97cf332c6608be69997330466585e719793bfe7808eff0d763d1a780c6b90d7a3c0287cc4bd0976294287bc4c9098e277a87ac6db1fa543ce0b1819e9e5728544468f2aa1e3045408881cea1df06946fc8165049d43b63a886db0a0641c2875c3cd02ce073a874c167071d433609d90cca07b078c11683950dc2) (ReplayFast.packedGroup 6 0x11f2900c2bd201147fe15e900923fb070c1a1469b826e1a6a80bc1d70742405a8fdc5170885205e28888169f631d7440bcfb1102d47e628f84ee8f17105473940578f16015a8fbcf75028d47d63a487470e820d0c1c081cea3e70d4c1a68b92a3e33d646f351ef8b1e0ff28f6c17302d611f28f5c145068144a689487c2a37b163c8de4bdd97ba46da8f4c8451019479e878847ca3cb36dc792c4131e49063e4118422831b06340d5818e9a931cf439a8d48990728fc1ab8c82a3c7013411351e19f020d0a8efcb1713de046c53b51d98bc631e28eac5e30bca32528e7c1730721026604c8e7ca39b01447e151b5809a46d28e4c5e30bca2dca87cc4bf21f10196006801300c9471650684b314152f7626584b917b946de5078be9096a2f7a3e6c7cd103e3e728dac32d044d46866c784131ce539e60128d8e9ceb042c1674af3882a3c9204ecaf713c612d457940999cf210dc73a4001813a000404c517d8602067a8acc1670719454e20d8af4976b454c1d583931769454e5d5839f1781443e5758afd07322ba2880ce750876371287ac07b01612ebe1cf8baea1a307940cf4b8795f22dbc2f38b86a17f2d541d18b36a11f011c205508d96aa0ee453a506595fa29ac1d88aeaa0c315642aa832723420054169472183fa1c8237cc65f0df12e3e1708b8e8d3b14dc34e4f3d84be3cf20e0c06f038113e627c90f4a0b71d6c82d48978746225a828c1df20c122761e8889c9a77164469d4cc394b6330a676c1e119d9403e015917c8daf0f3436b4fdd860e443a7e8c3c922a53eae060908e9edf057c8324f6383be41ea6b5c25f1ad535be01391b49adb0e947d54c4183aa414243cc1e9217d213e0fc887883eb07d442748178eba205a29ec53d188135ae03785c3046d35a626c84329ac71abc8684d618b22164c3a54d5f8cce0c0c34841038b2e040a34dc69b0645356611d91c281df006400780ef033602ba276c16909d9351e02784089a83070c0dd81a09a77172c2bf85709a6b16642054d318e921d0429f8143094e348602581ce9a2b12ec25f8a529a270d7c1114d0b9e4e0b9c7684d09a1160b42683c5410192073a465c1fd07da16847e248c99192232c2b8497983aa077c0ed897e92eb25d425a897899ff3c2421b8f0499eb047c4ef4cf399e6048408e8a1699e7275c08f8a9699e30e4c1cb8a9e953b0e4c1cb8a9c99872ecc5318bb3095e330a677c5db010e148c21946178c2e15c2676c0bb10aa40fa44ac75d112933ae2f1874d0c5933960f787710a95338e04284e10865336603d824e99a31cd439e8716999b1d7c3664bd983ce3efa41ac26f016100f65ec88350b4a00f46758ce319fe47346a384970aee20d42088ccd0a7614fc39b8cd7004e328c25f84bd16651a36333868c999b20d42d2841117b214fc29e8541007a33ac66c91cd23b2342c6848497192e328420d8c8a97b32f642488d5e97b312148078d4690df207c3e348358a7e150468347c193f212a44fa4779805a0bdc1054737808a3e3a32dc19d00d1195e1808f6e8bdb042c019812e8a6301ec126447f8f222082236c039220110d60f08f62883307e42ba91588383096c0c2809a807b33fc0e08d530bda21bc01e8cf3086a10648e68d68886b14fc2a0858b0b1233d220cc46d086a1cdc2bb81f50a7a150420c85bf085911b621a8737005615dc8db441987d61f443dc8bf90cbe194c1b88d2123b635ba01ec86f038210d42f687371aa633c423f8d1319a2150429f8419199a35ac677846d19ca103c676806f005614c41f585c30aee07d410387bf0f821f443ba87b90ef208dc32d86570b561894313872f0fca20d413e9105007a0fe2236c3eb0b8601bc015857703ea14fc298853d0a82081c3df87c10fa21ee43bc82370cb6195c2d5827704f2189c3978835211a2f6c2368bd89a2710d4680c08b04e5226e01c889a88ff11fc0e04cf190de07046a9853d0a8211fc217842d0026157c7ee802b0aee07d469d8d6d1a8e0f9c67887bf22f933c62e187d10f72469432f865306e2347c8ed8d5e90df070421a8d128e6f099412b8d148bdb47240e044d38fd60ada0e0c4d30a7a14ec0e08cf11ab2350421d873700e217046a985751a021bdc2f6886f0f2e026c686c1770a5134068ea84d299f300c4808812e842b162c01c821499eb35842078d0c99e307046788d3504c23402678c26704ca33e20e0cd3103811cde0158cfe8383134c0e0873719fd1d0e2e8824e8e6f473429d853d239e357c6a9857703ea33c439b87431a82351c6b68d1f07d2197c17391df0f7e1ee42e48d1304da33d2678cd531fa2060c678826d19fe07d42bb8d630f7e35046af8d471ada344c1f486530b921ee26b1c02b2369353607a84628307199c182818299eb1b3429f8af30a762bdc2598afa99e33f4429f853d15ea2bcc678846b1ac533c629e8af50a822bc420d8aee8383134c0e081c90116067c29d853d0a51134e2698d4d19ea33c26b5c53f0a82162c2c48ce5081e33b267ac48d19e9334620b841119a247146764d4d89a635348e68481091a35aa865d0cb088d35b629f85410b161624683cd07081e34ea6b2c10b05a1353626991cd1aca120c6b644d39a9a350421c900f011614ec0e081c90a7a351c2698cb90a1a06945674d3199fe098469851df8aee4776015820aa3b7199c085830505a1))) (q (q (ReplayFast.packedGroup 6 0x2bc42d3841b1e594b5e6ba84171d72096473d4bad969222545af4747a5fe4b2439e87350e822eb414981eb06c6362c38c86810606408c07392592492147c22d92dd0e8e4c025d6d2ff0e7a1cd45d691538d0a1c625d6d2ff01e24b5c1518c6701ee039c30f8bac9b7709846ef4bada59211849248fc70a3e2eb46cc8dbb15de454c57851ffa5f24b9a5d6c6050e820db48ff8bad1e4a1d1e69a80130e8d2eb65d692e6a60b27c45a5834d165d2d465a893050bca4bb2982caeb13c60d6457d4c6785060a8a477c8ef11da319a755ce651bd6095c7554d8b8e7a1cd46c552cf84be099c7254d8b8baa494c967816e9aeb362c6ba5303969622545b64d8b84be09946c55301a406297297fc74125fa1cd493c92390ab2147c22d81ed0aaa34c490192e525b2294297ec74125ca4b6492c52fb8b32114431052f996922bb41d68a76970b4bdc8224b51970a2d441ac89faa5ef21f4959515780ea455a97ac4911b0d3716726825b1b894bce1b986f882e305c48d852f183d60f92977c25b1b154b5e2cd92d7050e07ac1514b6989522da2976c9f116e20d645a552b1861e4ac418552eb861e0c9c18652a58aee15ec7a050878b360a1c7e147498b16421a3a3c7490e8e005402792a4a5d300cc7b552e7a5be2d245b0904714ed4b962c892e38afe16da970cca3095e29326a4c73d0e6a1c646a4868120414b161cb92c48eef1d643bb4a5b94b62d8a96fcb5716c2179457652dd96c64b6e26289eea5b31a146664d31880e34d495d92d109ba34c296bc2870546088c1ae83e49aeb35d412c8d729d87095c7614d999afe36646c848898e6a1d049534209804e222410452d59cfa3aec12a8f0ca5a73d142418f36a5a334d495d801508f94b3e1818718936709947cc46718ce226ca966c02d1b0d3a9e75382591cc54b2e52284c519254a8e3448584975b2eb45598bb707423112528ca5d14a149ce9519272a58f1cf439a87191a924b1a964c73d0e6a1c72963c6810c2d2eb696383ad072e2eb2963ca8b072a2aa2962c1590cb12f5e5eb84cb14114a0e0ed8359256949ce9419272a58737cc1328e6ca58337d475982571cdd4afe3a48747257b43c423c40b58022006c05a4ca58b4e18ba528ca51098a12bc65252bb8e821664917927aa573076c46652b78e921d1c8f35259a1f2496452684c114c54ad63ad83dea5671d6c3164fe79fce18aa958c10b02554abe92c90f914794ab60a68e2ca5571cd43a092a98d0a1b3a953c6850da14a960ba81ce82df408c0b7900893b32b1c26589d8a5474a0c0ed81d513b94a86950839907622aba950cc65072e2b7a93fc23b21d141de169830c98cf1cf439a87191a921a046014803a1b2200c83b4ab198ce0e641d88ab098cf2b841cb8c668d1b160c3464fc78e6a152c28f8f2f8ba611342164f2b8e921d1c2ea825124fe01fc0e74a1583c23f1a446ca151e56223421e8f2e9f8f023c2888fc6842f00fc10b46318a3218c294fc5e10e0d4a762798f6ea53700bc057498f83b607444c752998b9617e2762ce2d1d8a0b9473052978bee15c24dec8710e05205e3ae88169367045c23e4989936626244de8357130926261a98355131126ce59289b306b2260a92ec2bd24ba0e328f7c03f23dd4a562008052a4b3131492c52938022006c05751478016451a948c39f15514a3e092819ea51b4214102528b873a31128bec16722fa0e32924c73d0e6a492293fc08324fd4a2655c8c4b074a3202943c39915514a1633382ce99eb048467a528383c6075c0ee89d6a5033c2c20b8da694a329242568a5094bb130c26084ab14b949fe2ea8250a4fb358c6614c8380320b4260ccc83183149ee2cc8406a4f307b42a540c5818a0504029526f8aaa49ba763c2e11d8d49de7758e2d05d23b1293ac681197d48961f89224a4e728f40e88ab8a4e3004c128523b8afe48ea937c5570c4149b62e98430a4d701e403b81cea4d3002c00680d4a4cf012c20552658baa0932931c083039d49864ee8121143d497e15e900924bb070c19f525b8ba63f0292cc4bf098632b292bc145245a0d0a92ac0130815494e2ea824aa4a30b148ac524f8b2216da926c0170815446e085911aa49711cc33952498a4a1c72923c5610ace1882922c3531649490e0ac8fd0950f2a1c542839717292a1e1d48393150d488e19f833d02823f0a0b7c16f04991ec628c87b097d3488c50784bf17d149062e585faa47f07f4100833ca47b175429850c78e7a1cd438c4d6d8a3235b41d28159218d48ee2c885b2a473172c2fe46178c36185a505c4ab141548de1db8a88a46748cc5e784c3141d48ce2629232a46b169c71f52338982281a918c033025548be25284a10286102a1f8c3f107da1282916c20107e219c42b848c1917e23042b8522b85820cfa914c04f06852f7e25584c117bd489e2d38af8a417482c5008121139d489630184a6a447131425e8a0ca44305a423e521f81aa073a40bc1e30752205a901c4a724061282853c07f04993dbe7b790a71f551ec638287b10311487690e835906aa280290eca0506ae2e5a90dc3b11519486628a8442a09f148c8275217811e2a2a90ac0192427005406a5211857a3e32907c1450685483639a87410d99482e08e811f150911fe01d911708fe016a8dec7cd2379482615e830ca40f13142618cb0a40b07946835203827e) (ReplayFast.packedGroup 6 0xdcc69641618ca2346c16a8d2d272e0acc1588cfb079a0f441e583731a1e306c8919119049634f46aa8cdf0b7e0fa49c8857b1f2e00ac80287bf0f920e640b08b908ca30b549cb8cfb07f607dc1e683cf07a20f2c8978f851a8600ac1f5939919ce0c048b583051a4a34b432885671ab6092c2be82031a1e1efc3e28861140645cc8c58b90a2e70e641a7867a94070b541e783cb17520e6433d917314054e661e782d515ce2b8e1e783cd225e350c1f58cfb07f63e14015917501fe07dc1e882030f7e0f141078ae2a72f0f3457493959a5a33ec13182551aaa448c6874d039a0634b29c9c02902fe026a9c8c3cd1836446469e843b19bd4e3e1e683cf225e0b2c1828d430906356a9c6c3cd079e0c04165538b8caa356a9c4c3131a354e1e72084851e6d4e1694b8718a70703d415251bd9da23b5420991bca70315dc6b79085230d4dfe0b481e90a42068a2f6d0e502ce37e42f681a289ab140426a537d8d4612829bdc3d10c3a1d2a9bcc1e5015206929bbc595080d4d2e017934aa6eb020421853739f1a19c47bf53718b0617e29b7c36117b113be3778571084e13ba9b6c35d1fdd13b6331866509d94da60b9832508f64da29b5c17326d31bcc1c64893912620541ee536780ce33529b2c55d0ade1a2a9abc5810d1541be1f7858326ad0f6e83783daa6c742dc1ed5319a63215c29b0c37f0e950c960b983248ddf1bac3778570a6bf1f24807535d8022007409547ef801a1fba9adc5930d4e15c29acc28f219521063e48840a6af173c2b846378c6e1d2a2e4c5390a6a01d42e48424a6ab157c2fe53538ece4d4635186cca69f0054095534d90de0fd28cdc07d0066466a20fc5390a6a107a9a5c07d003d107629c85350b8210721fac5390a6e0fd220fc071083d4d26086801ea68f00ec1fb40738fa201cc11c815d0789108e2e0842280b7008c02d51798f7e45e29a2c8210eea1f248bcc8631ade17948bc53438dfe15e42f4510581824412269c3130406153c3df855109a53ec60f18fb0a67f19f43418616a6770f3c352874aa35f021c8d745b180a24cfa2d7c5b10b5e15c237ec00f0df93d3e008801b016108a67a782289d6b4cec17e82e71c51365e75a8eb9082a365a90bc091242d1e2e6c7878b1cf54d064ca805513cd4cfe2d0840aa67b1aac253533b9c260ba472d53398abe4cde2ab85b8a66b422c16651bd892e46f2999c66d0cd21d2a998c597044d4cbe33186610e954cb60e983b9011a062a995c6e907214ca636d84ff0e054c9e092812720654c960ef839507b93f5e0608fd6a6471a8434f8570a52f17c494b53218ed60d8c5ec50378ece40dc34f867d0d9d43ee0ef90faa63f1a940a29153094a0d0c1af8f80a1f743ec06f531d8eca0d8c954531b8852115a38bc75f0e2d4c6600d8432a62f19f466653158936013c20653138d46129a987c55f0ace4c3a988c5550ab248bc901930f88fa0054205530d880e49ec985c59d0e954c266b085b2a60f169c591530183fa0a2a97fcc1b05154bf60258408a513077c1ee4ca58ea63292882c60d220a4a2413e52f7a1f60372974c66508ed49362b2924ca5cf4b945cc8bb707562f42972d2e518220ebc61452e5874e0ed463852df8c12416296bcce505554b462aa855f0bf54b3e7f782aaa58f07140d151a3972a468c5d252c1837a071405490d1251e049c06152ab8bae10b2950c5cd0bf547860a28d631efe432c8f047ff86de3e323f1c6850e3d0dfe2d885af1f8906ae3f187e10ffe202c1bf81ab20894a2641b87e6a1cf439c3ef403d807a354a82cc75b20b20f6293ac57f0abe17347ed85b4a2a34544101525784da46e2928c0ff01fa3b52924c39914e548ee8d590d10a5d23462268f7687db0fb4468522b94ea2d541d28b36a3ff4a8494451f9833a4ba24c7c1d9131d47ae37391f8a39b1b8c93a51c58c6648ea34dc6a924550d461a8869a8893183422442b5804e0ad2807c57b201d46de3769250a09f1b9c82751538d5e47aa865c5a123993d861f68f609fe714e48654d358c3e184c1514bdd88a234d24bac63325c925ce8db8bdd238923462cc8570919b099472444b3896625d446844b38966233425c89728967132c25988c89d8709749604ea7894213649014dc394f22cec1cb8b4a84bb09746e14df38ba610b26dfce871d86382212ec26704ba098c6df4dc39be6370c12c8dd49be709949674dc5a4ae3dfa6c5d27908c118862c8862098cf39b46f982571d611d1e07a874691df371412a82611bad1d1e31e874711de0a3c22d924724de1cd43a09279249e147c96c92d1240629425bdc39718b5166e2cd822296a31d647f9862c95eb2d245b1834f165923be477873d0e6a1c64578c68524b124265a48b6306b227ba477c8ef25ca4aac92c48fba5ee4ad2477c747053203c439e8735068a4bf438e827309e607fc47792c708c123be47d8895121122262578b7a8e8f1d1c44485bb0e8e4bc415192ff11de1d1c95592f118ce2bc45a88ea695e31d1c9788af101e2181497f924923fe319c6cc84171e812bc63a392f125ad1d1e97f873d0e6a454c3a34a0b8986282a3a3c74725fe4b240788af50526362c2dd92590a3e4b7c22d8f2f15e14b5e151861f08c13f1e5db889517952bd62dd874725fe4b2407882a318ce03dc30f92590a3e3f1c96f8af1a5ae2bbc57c8afb15ea)) (q (ReplayFast.packedGroup 6 0x10f476b843b1da6112c8dd8013009e10bc27081cf0a9245121f7ced908763b4c3348e8f07de154c62a87b91da2112c8dd8013085d3156040844f085d1ee621e8ed707de10ec7698e8f0aa61ee40428ce3085e157c2ab84590b6d1ee621e8ed70a92000c68f843b1da6151c2a98f2f1e923b5424b91af1d4601bc12f8c5525561ee40bb8fe71b3a008c2098f9d10421e6404a80d71fb9315601f858f088a0ff441087c9201e396a2a9c43d1dae15242a3843b1da6136426f84e10a3e148476a8553088a112c768858f007e125c1fe806910420b543e48f971cb5154e68f80031daa046421d8ed31eee0e442a98ed1007e125c3dc81cb09463f9c6ce802308263e7462a8ac3194e20840478d6d0f22074402c47b99a3e000c2a98d611eea1ee409587ef14a2002c936933b0a9d1ee625086a30fde4cdc21845539ac24c348dd92670286073a1f7ce8f0006347c21e8ed708763b4c1f784d909be3b542a990050266120c76e45538c72113423043ef83ee10f476b843b1da646bc2938ea30b860fbc3dc86490e22118476e8445089615e4768858f007e154c76a8add0ca715842ac85b28aa73b441f386530aa51ee61f7843b1da646bc75185c3087a3b5c2938f2f03ee000c68f8f491daa0fac3dc874b0e164aac76e8445089615e43298ed10b1e00fc2a9c553092e206c1fe47b98bbe1cec2c990310e310fbe21e8ed70a4e177c3af83ef0e761afc38c43ef88763b4c21e8ed71a3e000c79785270ebe3d2476a83eb235e3a8c2e1806f04be14a40bb81f707de1d2c2eb870b255610cc76e844b0026006c2bc86531da234f42c784690f72035c80187931b3a008c04a4f49a6662b72334ced90006347c21e8ed708763b4c0fe859720823b5426c8add1e5e156499986690c92151c2d98f490a4d41068208ed8a21b137c955509189c2064c29450418b2e1fec2418d5aa00b19342dd4fe781ea3f7632684649f0b199426c847c9ab7160476e446b88d61c9c26a4d558a1a22523c0d04101b50d4609b878106a1353e0e9808f20f9350e1a688fa9a7b1d7c31c93609a5b155c2b38692813701c40c284390135349606b82a89a3715fc31f85f89a1f14fc8484d03a1160b4a67dc5590bf119660498658835b0a147e140e180624d2206dc0db035a0382673c3c7026e1ea266fc1c30719334e3a8815b0a0e1962667c74d253d2fe63b581eb1f7d2ebe2aa85610d252e4e3b58bd8971b3f9c81f4b6f8ed64dba5a1c6470bfd2b8e0b4904f0a463ee40d1919b03492a8e069933323cd280e124807f24c5244e1b188618d0a1b4a3e2c3610df71a9436a465189b611da2e3c3b5175d17162e2924514b117161aa8359143515462e784328a9f47dc0e744d38ad61574300442383fe09ca1f4d36506150f561338dc087833ad41ddcedd05ca390a16ccb710b4e2dba15bc02b0416447404a42b38afe080c2fc42338aca15742da42058ad615742fc42038abe155c2d941fb83fe4c020d5cd632196454a0bec6a5067d0406857819e80db097475d8e7d04ae3802001cd2d03560b540b0825319f60fec1e683d10006343c8ad826d04d634f46aa8cdf0b8210ec2bd8f9722ea00ac80287c70dee1bfc3cb8d5b2726026c6738177074a0c1c1828aa327123492001c3cd079e000c1b98d1b225e350c0368d5b23b64662036c00306e6346c1e783cd225e350c2458ce702164e3a001c1ab079a0f3c0018d1b225e350c03683012262339c2458d5a80db0f3c1e680031a3644bc6a183eb19f63e14015917503560b540b0825307f607dc66783c11a4a080c3df87c70f8a1f443cb8805046608e413c82770b8e04041078319062e1dec03680f905a6199c6ad81fb02fa06dc42e83d50df60ef20fdc3bf012a0eec37d81df1f3504061e683cf1651000e0d582d502c2094c67d83fb03f6000c6928313040a15342a7400383f606ac0b0825319f60f441e5800310d60acc015802719be0404669827101d20c1c6aa82a91ab6170c3119342856706ac16a816104a633ec1e783cb0416211c6a791371ab5000e0d582d502c2094c67d87eb056e15342a8820b00060aea0fdc1ab05aa05841298cfb07f61efc3f581fb056634920fdc31309a6000c0fd42b38f7e0acc15bc7eb0fa206ac16a816104a62fe411c8101000e0c1c9c582ba85671efc3f581ab05aa0fec2a885c50b8e170c15b831f07960f3459b8d55199e0f04159864716850ace3ad85bc835733ec1e681ab056634b416f8b12856706ac67d82d919be00ac8af82b285b305841358d02856706ac0b0825319f60f341e88d2d06e6343c8ad826d04d634f46aa8cdf0b8210ec2bd8f9722ea40143e383a5228106ae1e683cf1a36443489790d32302350a0b0ccfb079e4e5c9ca8161035645d401582d919ce0acc68d910d05fa2b8c5c942b387f60f3c17282b307d22e4a16cccfb035600ac8ba939502c24e5c1fd83cd079e434c68d82b307d22e4c17382d91ab63f7469243e983ee0ac4157820f12264542159c3cf07a22e2c1578b8c83574e5c66f8f852232340c68d4161a72e194468d816119be4464681416185aa33ec1e883cb005605847cb820b1aaa44ac6a74161a2ea0f2c1e7816117520f445c682d5272e33ec1e687bf0f86206443682b31a1e306c891824b1a7a35542df93910af6108480284230bd642241cc86db03550ace3288d1b272e) (ReplayFast.packedGroup 6 0x43ea3fac22b04e518be3ad862e8adb12bc3fa456987e215a426284c312d115a61f888d30ac71304463455b8ada156c2b485631192130c4b247f58956231a191c7f50645216620d8858831307540ad81888e0b1b6c3a88704839307243a54f4d8c8e0aaa7a4c6a506791f4e082837305761f4c7fc4f3d82ce0e22238c5370a6a11c266fc2bd067a0cec39d8cde9daf1cec39886d08b1f1d7c95342178b1e085a76ac73b0e313b4e0e1812f21a120ce27b8f6e88833eac20d8833105a110242ac1e110aa1512768c64704e53a8e751819e9d6b0cbc1134ea7852a119a383c5e30e0d3a8e0b382d29cbf079c1f24e5d86c63fba1f8c6a307e1386633b93289b8b048433c87b0886b023c21a4d6d838606ec0d14d6b8eda3c026adc0d31e9934de15e817c9a3f058c09281a29a3319b423b4d0d8bc22d425ebd1011cf92cce1af92109657160c2fe48fd8dce11f21ddc8fd05f20eea47ec8fd1c360b8c70648fd85c20bec72f4869940213245cc48678e96139407d48638e261c343a544c7899a131c50f481f889646c23ebc45324d11f162ce86af22751ef628981d71fa51ee62ce86a32275018e75a80628f2b0d4c1a48b2a8f27172c2e6874a8f1b142c5b94789a4d6487a3c1c35716291dee3578dc4897b12f45904773860e0dba381c6a50dbf1d7c36a45858d0e161235acbd717a91a762ab91628cd301cc08bc1171efd18a6332847c8c4f1d0439a86d48c4b4a9473e85751cf516ae33e86830ae1154e3b587c489f738cc2488f0e892f2db44f884cb16e111fe09f84a488df1a8c357836a88331d948c743f99de2120c77c43ef9c86123471e43eb849a09241f3c5d907190f1635184a4878338641708e5c84df1994837421581461fba0fcc71526e107de3af87190e7633320fac1d709f615120aec51116a105462e8826f19b104d63818fe90c510366576899300aa278a039c6af241d018e1e08e7e80b3447c8d2404582a64592014c2730549002621e8ed708763b4c0148045010e3a8c12f80090a92016476880f708c611140398d9d234e018c4104073801203dc7c5804480b7485c4d640598a92112c07b8462801310ec76980450102021400980031a3e10f476b81cf00123b442258bdd00b2102c24f855f085a137c3a585470c9e1182004c0d91d1e016c6ce843b1da6011404280810006347c0e78135010e3a8c00c80291a3210f476b83f300e61ae476e8f851daa125c004407387ce00e401185c304be07e42ba8b33230e054443187d10eea01cc6b591a704ee09e47f940d98052016c6ce841708763b4c10680951da2396c2ba934522f2469c3e881f480b710ec7698045010a000c68f800d01ea3ffa02cc44b1a8d011601480451d1e3f646ce8039004610ec769843d1dae0164751858b0aea346468e841700b603642d585ad0c4e189435e86b5097201743c487d10f96469486e90cd0fee1ef447e86df0831036602d8fd91b3a00a420b80451d1e00e4011843b1da610f476b80591d46170c12f81f71a32218c43387d10f961e3c6b590dd00ba09dc0a981510d3a23f4039405b9fb236740148417008a3a3c21d8ed3087a3b5c02c8ea304be162c2ba805b1dba1ae42d6886900c71f241f7405b9fb236740148417008a3a3c21d8ed3087a3b5c02c8ea304be016c03180090896118c230829d15d9018e26c8665085e11dc2258ea70d46496202dc0031a3e10f476b843b1da6152402d84d918aa43c47c2405b887a3b5c2a38fd91b3a10ec7698029008a3a3c02c8ea302f2000c68f80091a6e112c98692bb085e343c3a5851f0d461a2a004ced507d6105c01c802300de07dc2ba8d191a3a3b448de911708fe09dc410877501b21f643c187910012218c8d290dd22ca05741a8918680b305e42ed8f77227e338c2228ed100b209d402d8fd91b39016e8d38f730429011621d8ed3012a3b4421e8ed702f200a40018d1f008a157c80684310a8e193c222846901ae03d46ce84150076469c410879100b50116014843b1da60254768820d078a1f5c3e887bf07f2367402280f500c6396c0188f971c520bdc76443f9903e16241f38575087a3b5c21d8ed3004600ec8d39117088a44147bb842f1d4613640fc806f1e7a3b54237877a878b083421d8ed3087a3b5c0bc83c520aa36740fa83f91d46176c671805887f310ec76980951da200a48d388210f92097c1f7cd6f1cb507d621d8ed3088a44147bb81f4878b09d413f81f59ad63a8a014c43d1dae10ec7698ed907de38a40148e8f0b2e19342db85571ab6396c13281f50f7e1f441e28d6909163b521e2c43b1da6004c0438fc31d4609d46b541798bae137c2194095889616c2014c43b1da600a4227866901ce1192014c3ef1c5210f476b843b1da600a475185db010e35a42428ed480b30e348ad40299db2193421e8ed707de38a401485531da20164222806f08763b4c0bc825f012905e601f858f07ce07dc3b9881b07f23f642098d9c812b113492884d91fb2494407c80031a3e0254234854701f74ccc23e40959b3a111401f858f0052035c22d8d0d012a1e4c3ba841307f101662a98ed1007e163c1f381f707de38a40148d1908763b4c7bb8ea304be01bc2e1866908ca035c07a8d9d029a104c02c87890f1a1f443ba8073078a1e546b583f901f6025413b827902f23fca334c64d1db1154e76c80031a3e)))) (q (q (q (ReplayFast.packedGroup 6 0x7fc1d783b908463cf446f488b90260f5a2dac81110ee204c3d080b903fe4acc2da8f62862b0c5405c81ff1142222c323890f11da23dc14e8273114e022c8cf488b802e02e413a888b0545228600b88f89117005c05c82750aba15ac0ff82a90bf21eee078827287d3422422e891e87bb0f743ef92b8872302e413a82a2862b0c54487431f803600448c14315840207fc1c48167002e0c5447c83b111a90c5600b88ed040207fc1c4816707161b641c888f9120a23540ea850719a616d48394017802e0a6447689630aba15ac00b829f053217ec18a890f0bc623c44b54315862a258c2ae856b002e0a7c14c85fb121e08040ff838b0db23cf41c880b90c161d342f188f101720f2410081fd1a663a54766831f120a23543dd85071116435a18ac315114223d218ac9630aba15ac00b829f053217ec1f48947122a0c542f1896a87d3005c14c820103fa01cc1f488bf12420eec488c4b912510eee10081fd07750fa6487855d0ad6005c14f82990bf6258c10085e312d62444495835d07d125ae05c81ff1d6608b447b4963802e0a7c48548a1840207f40ff838b07121cec8fe423183ce42b200bc2310536005c48380b903fe229c485890f03c2182c4508ced0b6a2d42450c50f11fd16d62ef8d00846302e413a823105490eee1b08f48862b251c1d18938846323b47a7890f03fe23c44ab4017921e005c008831500be08c218ac96305360eec7f7801d0aba159400885b51f7a24ac09784fa8463258c14d83bb04620c522c6c837089108c6485874d0172182c45083c9040207f40ff918711ee1b744b5827122c634cc7668e951e3236ac7598e6f0b7a00e42bb82310b1925ae0ff820504e5258e1dd81ff11da3d3c2698ec292af191c76148f1840207fc47683b9074623c21ddc3bb126f22f4262890c91e323dc79e88d4877724ac4798201003a00441dd43158aba15ac0ff85f903f74a4c13940b98172241c4788963018e07ec3028293051e0a5c48588ed11f20c540f188f7072a2e142f288fe92574c84100836326ba0c22488c92b122224bc1d18936925724ac1cf83b5122d24ae495839b12ad12ce2b782010aba15ac0fe856500e625ac1af84b292d708040fe80730ade15742b585651e9212ca4b1c8f1017246f4231494d868a08041858685110524fe1bd831d063e3e6a472c0bd21f5235e473839712a122be45788ad072e2292459c8b311ae0e5c48b48b3872a0eb446e4859817a45ca383c1df2569108e48d89630746252218ac20103fe0e241c581c50e7a07ea05cc8f1237a07f40ff88ff23ee108c14a82910c2a0a2c05c81c5114e15ac00d8431062a23e42b5801b086208040ff81df11da024484e80dd121e1e6c3cf91eb265620c4408890511ee106c9928723088d0c5610081fd03fe22cc48f895b03be024488e83c3213a1e6c3cf89710ffa20448f5932b12d6253429a815f0dc24c941ca90ab06fa1d5c1eb831512de0d147a4893e88471c1c14691f7237a08042ae856b03fe108c2ef85f9204642e442c88e511aa023c45b88af115a18241cb904691cb22cc04788e490b3177c10081ff0aba15ac2fc90231216229c47c88d511ee0e5c42c44238e0e0a348fb91bd0846022c9499187217233ac45b896d12c2254c4be80bd212d33ae04591bd121e33ac304890099d717843a68901114e23e405e81df0f4522e60e5828a8777462c09783ba8e0f47dc2b591bd003610c42ae8f4f0bfa1c1c6758ddf217244247f188d7012222e27f1d1bd011e074c45c891f1246182405e841b1fc5442645488a5012622e62f288b890b3077c42c91089bbf147c44648b99b9a07fc45c8dde99d715ac2ae85fd1e9e249c0ff806c8e0f07fc38388b7124e25f404885e7242d22e612a8ec28e0f483c38388ec90b302e45c2860503f51c1e8de820103fe487c45988b90c121d34675887b10ea20244388859114a3cf4456851507461c1a42cc74d0a3621641dc8707116a0e44456521f83fe024490bcddf1b9a09546fa5211817a42728fbc297051e03c48fb520f8bca178449551f78ad615742fe81ff00da23b28f3c5df04e546f6069861f03f5469e2ae856b2365469630481e31709466e2fa8273053a4a4a8ccc6e70e35462e2b7855d0d25461e10081ff1e7946062888fb6a2f3397c9ae439182e60e428bacef1090a38ba8b9c75721f545ae1ae8bd89a7b0fc469e45318bb214c28b2c58b0aee16b28b1c8ff12161784487515f8d42168a8a8c1bd258d41b6612889518210f663a8906d07b145061d58ad4a26f0fc437686f10b5d3cce2418f32a26312342408f389993140428c850d199126ee0eb81d503a626ea1c8c20103fe1bcc1c8501d8eb64072895c57f0bf1448e6d384151e15447e2848894a23b024406e51178e2a1802882c75f255136660dd8fbe9aeb35d46cc51018e7a1c6a866c6a5068132fe3748cbea0531d843749028a0831cec38d50319e7637fc21c8f2c8cb3056c28283ad0cb140a632387189fe73d14798843b1c053fa667f8f0c9fcf0e847614fdd83b64ad27d6c44508cd0d3e1a78fac9fa7072c22b4f739ebe0d0a4dec76f17b125de1d2902892d326f442949658ed2152a469c4851e6523262408e3a8fa70ec4669456d87623eda2b4c65f0fa5158e23084690ab7032422b43f18ada158c1f8855a8ac7158c2b489768ac713142b148c78ea2) (ReplayFast.packedGroup 6 0x2a400b81ff04e6177c14e82990402408c05c890b11ee23e4305839311e604e447d81db117904e604b8017040207f41a2830b0e2a25347af833a817f005c05c83c903fe02d44a388a7017602fc0ef839502ba14d40af88ed0bea09cc04590ab117a08040fe8137027223d4039890282bb251c05f8395002e02d43b08097120a3ee42fa88ec817f23e405a829b128e23b41cd80bf11e502d64a3890b114e09dc04b80170eca079c57180b9002e025c48288ff0f0a42e448340ad840207fc75088a11c95025e46a8097114e02b414e829903fe02e405a88f9121603c48f3905a816b02b414c8017040207fc81188f7072e23e2056c0ad040207fc00b9023017223e447b88ed116608b447840ad840207fc00b90230aba15ac056829f0bfa02d447b8fe711d902b604b820103fe005c81180b90036004445488ad015a07ca04bc01b0022035c4a38097015a23b40f980b8812f035c0ae809703f60c7c14d894702b2074c48588ff011e08bc66e8753063a24341dd88f4812f057406b820103fe005c811801b00220ac44b180ad012e255c48b409781ae0ac44b1809703c605741a7815b0a6a02e40e980bb040207fc00b902307920d443bf81b70642202c3f38801122a4a241eb8fa90e460c4c4424351840207f41a8891500e6248409c88be86a304dc45f434f81ae006c0088253015a0de204bc2b103c6035c04b801b0022258c056801706a20de41a7892286f3074c05c80bb03fe023412e87da86a3005c10081ff2046253c1a7c64706290c8605c80bb079208040fe877f036e202c3f3928907ae1c8c3ab834504f63d244aa822d12510c7e00d801104e202b218ac7632101078e06b81e3040207fc00b9023129202e400d8011015a246c0f9c22d0629057606b815d03e60e5c1d0896b123509de05c8275055108be06b80b903fe353c94991e683eb06ec1a141f3840207fc00b902302ba252445981e381ae25aa0aec0bf128e0e7447940bf925624da04bc90703e60f740f18533017e0a6413b815d012e07d410081ff002e408c05c83c912a623a445b837506e60e7405d8935125625ec1a888ce83e707cc3ac80b90c160f740f180bf07a6025c2ef8b51063e08bc471818520f90c7e1ee81e30172182c2ef8b510a22235205fc31f07ba257c13b896103fe078c05f80b90c16177c6dd8b50863f09dc0ae809707ba08040ff8017204602e446b81e3063e09cc2ef832111d2182c6a188ba864302e41cb895312da252a18fc097063e0e5c4a3431f81e2025c10081ff002e408c46e839311b202e413b88e90c160f7446b808b02ba22bc13885b519da0d3c27987e311d509e640987a11ec509de1f483dc82bb025c1ee820103fe005c811815d04f209dc14d893b11be25241ce84b3126109e60ae8097040207fc00b902312a2239c4a0895f073a24cc1ae88c084ef0f740ae8097040207fc00b90230036004413b82b1115e334c13c42b1817209d46924277812e08040ff8017204609dc49c892d1256251426588c284ef08040fe8073122105760ff8017012e0804811815d11ba236c1c984b311b105760ff8017012e08048118397075224e4259892e812f0f746758907012e236c0ae893b230224f20aec20103fe005c811893911b6056414c829b1156250c3ac8a151279025e10081ff002e408c47b83dd0172025c30583e91215025e10081fd04ee3a3415781f506f60de405c83dd120e078c29983c9012e057413e87e7056206dc3aa813705362312158c7e70fca06dc190872e82bb0f7448381e3002e02e405d81f30bbe17d41178279114a057445b427985323402117c959053222c20f9c3dd03fe02fe18f8272812f08040fe82771d1a0ac40fa80b9045e241c1ee801b03fe004413c80bb017e25f40fe8e4704a6005c0f985df0bea09c46998dcf00564604451809684f31f7c7e4827c84ef07d405c83dd120e078c13c8277127e25bc05c81e3002e0f243b282990536235448588a702b20df409b88bc927f02e413b82790a660f241bc82af127e1d743aa829b11f1078e0f181e103ae237c14c88a48eab1d743aa875912c225ec49589349a67078c69980b89b77237c28889589a6723a43058b849a0302e446f896112b2075c4b6496f92de23e2675c20103fa01cc4838911920612d445e48c1802e08048bc830887bb0f74492856f0aba15ac2b284bf1181243e48888be86fb1d64299877f036e21444398801207e18b41be84f30bbe1b6438e431d817202ec1e4820103fa373c6f0831d21550f760fa80b9045a251a0fac3dd121e07d414d88ec83eb0f744878017017223b446a890712160a643058759114e3fac3f387e110ae21cc81f81f50c5a13cc48285df12e31b9c7f6492d91b60e7449641fb83fe07ea1eec0b9003607fc00883dd12e2237c4af81d707d225844ac860b0a22334c5a84971928e25c41cb88d499a7177c4bed18304e525c6483896f91aa460447f43e983fe466c00b43dd921e08040ff8017204602e413a891b124a0a8415188b30eba0f7440587e107d125b6305815c92d702e413a82a912c707fc00b85f503f5243e4878947840207fc00b902311ed243e46a83a104a607fc478c0b511fe024c6ea48a185ca3882269c1ff1b76395218ac1ff0742375404680931161005e18a801704a607fc26984239d8603c47a74017921e0c5412980170402)) (q (ReplayFast.packedGroup 6 0x214219494fa38619c24a6c6312449252e3b1851f0a95252624c84db09ba251e3a5853b17b902b6056828a881f112c2074945809a01240e7494389ba18a24a0d15308f524fe00c812e927b06440e7493b9c7a38ec2438e429273020c0e7493783ce40ea49ac933179a2f0c2f08bd09267475464885e71965198e1a8912a8cc3160c0bd8d2d0cc2198c31b85fa906b1a8c36a453b8a7620d2458c53b1161166629d85988c6f14ec31b49318a7634f2497c53b26691e2629d87888f2714ec3c948678a76219a07dc53b01f5218e29d88628a9f14ec2a7492d8a76280a495c53b1a0524a629d937a924f14ec95e49258a763422491c53b2611248629d926a923f14ec999491d8a764cba48dc53b261908a629d8228922f14ec7ff49158a7649d2488c53b2675243e29d8d60921b14ec7fb46d78a761b5a485c53b2115241e29d8f60920b14ec87543918a760e42481c53b21e1240629d8fae910f14ec44343798a760de247fc53b1fb50d3e29d834e826714ec09948f98a763e9a47bc53b1ef123d629d8f748e9714ec3a541cf8a76073a479c1d5072e4d8c8154889947a12a451d47c18f8212fc44448f18b6a1b42476c53b106a102a2a0c76926a114fe25f8c328a7714fc29d85411a9923ae0bf88e984c20ada473cf970056449a46fc5610ab216da29fccd711be14ec29f88e3a5c212a425f8a4891bf14ec2a08417228a354a236c02708d923762b0869091b7009c01c805c91b3006412748d793de0d4c5a44129806204a246ac5970b6d233e65788c314a523162d38a80916f22dc56548c3896a132465348c180164d3a2e2c5c518ee28e41ab8c12917f142c27a8cba917b143427a8ace9087159c2ac85fc9057002c8cb44d784d643d2223c47d0cca1b8c38d443f82b6106c21f882b1062210c223872709ad22ee30f854107a22a8a45bd287156522d68e089d50732275a459c76b1b3205f2322c4bb0986295a31bc6450c6d22c60178ffe8cff1a1c33f8232915f432c6b1475d8eba04fc251432582e61bcc8e1838d10023e8419248ad811a41e2455c60b0e4122a62878fb6914f1d342f0910a914b1a8c368478581761e12451c5e111f522863d5932c90ff16043494835809e3482419c08f1f3d200604385db04991c8e05e81df012241ac20d80dd0e46424c3cd47e38c1217945c2403d841a40342cb803c8fb70eb47db47cd8156028c13b478583c23eea3bfc07b10691d762508d630d4e0b3a3aac5650b2e1654029801e8e5f1b9c38c47218a1e343232ec7cd042d16ae012865c8b33166498543f187e216aa377c3f1252d03861f880e08dc30fc49a5469987e24e12277c3f109dd19461f886ee8c630fc49ad410187e20402317c3f1215d185e1f892c086ff0fc41bf460387e240da2dac3f1264516be1f893268ae30fc4831456b87e24cfa269c3f10b5d12ce1f88d4888470fc485843e987e2185a1eec3f11a75030e1f880c287770fc4665439187e233021bec3f1180502861f880a086f70fc4810437987e21c821a8c3f110fd0d3e1f88fde86430fc46c4431f87e23f2a0d4c3f103510c761f88fc485630fc4624427787e2180a00fc3f1003d08ce1f88570845f1484672420f88763a62104c07306d907260e381c883f71d3485941f383be0f7a0f1c48d1e65057e305862e82bb0d7c69b41398cda194205fc69f262d02d6085938c815b0fc413a80b92065025e2cc8d30803b0744318401b84aa2e3a00bc163251d00460ff8017017e094c00886470845005e4768011002e006c22c8906802f005c0088761012e17d47dc81ff04e6022c14d801b08ba02fc00e88ff09ee004414d80bf1f6e23e200ec0b912ba22d43ae90508037007400880170bea025c2b5801b0862413c47f8901120a251c05c841b253a02fc67f8f12803b005c04b856b003610c48278011128e02e448e891f124620cc49281e90a4a117c3238f4f03c5004605680b5128e025c00b80b9079208040fe81ff027207cc054815f04e6413c2ef88f9121623d4482860b0eb601cc00885350dc2240c0ae890c8023025c100801d03fa00443528f4906860d7c76941f3815a0e4209cc0ad017209d41518097016a02a40ff82730bbe02b405f80b911f2242c3059059068e04e447940ad816a035c4a380bf017208040fe81ff121602b40f9822d1d123a84725820f055e23cc4958233121a3ac42bb85a7041203d46ca41f3816a0a6447640ad812e02d414c8947017208040fe88f500e62dbc056822d121e2482056c097002e1d9447a916b017e007400888f3025e02b20aec6990b7902fe05f80f107e2057410081ff002e408c0fd8917045e0dcc48e856b0aba07cc31185fd012e02fc0f2856f0aca078c29193191bae3aec21d8eb6845f05740fd891d0ad615740f986230bfa080411780099db600246f1422f81e202fa0fdc1f30c46057405f80b90aba15ac0fd822d0bfa03c40ff825d09a507ee0f9862302ba02fc10081ff002e408c2ae856b0bfa252c2f280f109a6095412d8dcc83e707cc48580bf012e08040ff80172046006c2b5845f08ba0a7c218904f11ee02e41ca895912be256c419895c83e7057405f8097040207fc00b90230172006c2b58917124e117c22e8925123e10c448e904f106624120f1c1a51eb622320afc3f1002e025c2b7855d0ad615947ad93190a464de20aec097017e) (ReplayFast.packedGroup 6 0x40f68278be0950b2e945428b9697832ed48d14a91952248dc5e050378ec21c725f5cbeb177940ce2da8e4b0e121d2a4e7c085085d21a6332830c814b027c052801e88bf273c502429d90d22e8a14bc297053a117a5f6c91d21752a3e54783b117d92a161d88a84a0571b9c3a546038c0633fa5f5d21b17d540860928127003d273e50883b1139d2a2e5e883b115152a461d583a91521117e22f900d95ee12fc4f14ae795d6278c1a68ae68c07180c3509104807b0fec01e4f479a8e3d1a7ffd0cb0b2a48a42064f47a1963d1c2034ff794123f9e25f8bd49fc71d9c31d86c312b122be45780729ca32d945af851314ed365612b8d949b93372412d8e509fbf098412a8dda9fb737bc73482571d592a867588a97075e2a827e5c3a1152d3d3e2878f4e9f932d941d78b489f8b0c3423d8898952b0e541d68a949d4b379473082571d493abe1c7816b12d60e2a6f8ceaf1be2095c7354fbd879e0ac400f81cf02260d0a7b0c5831ec13a8e751830c9f7727bc25f8b5e9f5f27e45a7834d16613ea647a812a9f4f22f465c850115a122f628488bc9f2f14342848a789ef31d5c9624f61923a1a2a7a7c51b14fd0a5e32382969e671aac2d14f1b879a073a761c01107e21c6202bc02700ad2b6e27a8ada9b7f23d49184d758aaa15843454c458662051a4abc5d90495254e22d840688bb17643a5438784c237aa14fc26304ca379214bc0f1070e0a5c3268f4f12ae117c07a829f0c7a1d9c48882531e36097476192e50dd21b9c4a9839b074e311212ecd7504ba105c6df438781e21174115864d1e9e255c3b3845f04a60a7c14b80f501ce18f407b89110bb2092c12683870026102478d8ed31e653c6e352835f0da9255e07889569e273d846f749579e9e11747898f1b01ea0a7c4ab8f7506ca23327bacb1716923d8e1a38b2c92af19343b383651aea1b5420986a10d46101c4ab4f1b9e26117c22e822b052e0a7c78d8f33962e2d245af8b59160a0e9c8734f1b9e2603d4326829f1e9e1d9c22e83651ec53c4e789829f0c9a3ccc7a7876708be3dd478d83070d0a3b0c91d81a7171d3c6e9a988e29e270a5c22e8f331e9e117c1298f13079a073475b931311c53c4e22f8f4f0ece3ccc22e8f77052e193407b8f75053e3c6c18386852476069c4468b8f1e253c6e12987671eea0d1436693530e763de48be8f1a9ef30924699892c9eeb1b5435188e29e6701b47a7845d052e03d4326829f01ee1d9c7b1825325023b4c75b83cd1e660c1c342903b18ed3cce3b386cd26a63cca7b1c6d51ffa1d14351891b1da53d8621d8f049e9f117c92c4f338e76246a1c3c3cf028a1abc0e783870e953c862d884071a8e3d1a78fc0730b62358a755c9e713da0d544fe48cd9d563c7c12f88cc9e3f370412c8dd29e372d245ab8b5f14ee144444a4f13991e325455f85131dd7323c7db8c689da71e2c57982651b993b360a286af057a0d0a75fc8b513c1014e029862e9d6f092c124855f24a93ad63b087189d672474485830c9d630e9c1d983b515793a862f785f3063a378274cc6a3028d342e2098d0a9d2b353419f4e8d9316015453b4e8989321d2a740c5dd046539ce041824e9ce315fc2fe4e6f80fa115a72ac7410e6a1b4208bc1171f19371e2ca933c91f30f343a588f91b8d393e3a281cd094d391e39d8e469c9716d43664e478bba3532721c6f3239d38ee2c1869d0bf534ce0098d329c5b247c8034e218b3223b270ec53b081938164a282209bc700f41144de19a9a1d2a6efc561200d37663af8910932f26041a689969baf0d3459a4dd5807a089a6e7c74b007a35341134dcd9bee37fc20a8d7a8ebb3e843ae443f8a0a10fa6e3c6ed046536ee68786ab046536862b3824e98f739cc2088e7a9113222425f84af18f5366620a8f1f1e4e121c7904d938ca2492a6c4c91f1b0b240c8034d618d7237a26a9c491091e3cfa6a7c5990815353635686a904653526127856705a534f62eb874a9a771b04363874a9a6f17441194d338032051a698c90b0d2934961dc8a429a03004418e8cba9997054c665449f809e127a35dcd010d7a1aec78d4d2184ee351a579cf4115e636da686c5b50d9d342604980911321340e8918f029a033bac35c8ee68c031e4c431860099ff32ec39d910499d71ba465d4cdd810a46c266bcd93029a3872669c59f1d69332e0a78d84998b4ab46d04cc1841a0fec48583350f2608ca65dc68519671d7c38c4caf844e18bc15881ce994f1cec39886ce971f329c5c78ab2994f0ebc1d68aca9923066c0ca81ce98ef42341d683af150531262c1911685fb3bac17e8e2c85930b241194c038b6a0d3a5ffc70f12392e3e1dc8c7095c70bd47384acf924202c2551c07d016126368df86d30b0616d24c1c0ed01c6073a4bfc98d130604844bf498d823a047c4c64a15a3ae0b3409e8a14897b12f45924a498112007a51dc2430bb928e60878146942b43341a085930b65280e7be915692fb305450e834d17fd25ee13b84a292df1a8c917418f8b82063a4b6c38104e525ae48582ce92af255c4b58e0504ae3afa4b5c25904ca37624b1c4b71989258631d924e89cf139c0e4495f870e093a4aec38704a1256e373817492b30f3489b874a91cf01c447349579b8e3a0412f8e4e92ab39446e4825f1d09254e5cc8c1118462fbc603903d1849127e24f90c092a3))) (q (q (ReplayFast.packedGroup 6 0x2cc8e48fef054201b414f827f110624248a98a5ca5c347247f78f4c9b5b105c6d652c7893e115a915c1ff070e19fc91552c384320a82960c5951c394af672a8581249d091e123828aa573187c6ad80d325fd4ace2f08aeea55b38bc2488ef89a8f243c119459da2a6101c6a3859d06814aae049809113154aa630f929ea54f1a8c20652a5852e02ca94fc0d305154a764c089a706b2266a94bc4a519851ac63a585990d614a4e00981751289488e6a6833c9fb7488c8004ee991de3f6a732d1370bfd0e1e2ea85d902650a7e14f8ee9070e39928ecd1d918e94a3e0e2828a9c93096c72440ed821e0b4a071c0e301da23d2943c38102e90f5615583d5054149d68e190e90a510f56073828a853f3ba414f83d4a4d7478c253526381e201b2655c4c3195537b625f84bb13dd35866b08deca4ab397c15552518b06210c34849e9848a0a823cac79513d1492e00883f0a4930a0c93252458f0e478c98952378bb60a2a915c6c50d7e48aa516c79f1459128e7bf87870942128c2cf91e2a45f398436f522b869e247443f4a1d8962132450e52298bc618aa90dc1ab0442432c1118143267947267dd84c3097627e2730c6a30f810bf617e8e60a15f043c1684b9397f22e4c0594ee99bca39841328ee8970f47245c34c718da6496245bc8b716912b6e664850b15b5303660683991875313e8578c4f074a321a151d21b18e20edc55942a185420a5c151521f911a3fda6fdc4851e5210ec6fd48d38d0a439c65d48c991a6123c46448d391a638f28fec6c7123a47f278cd2c31e3148765b28b4907322ce290dc3ab07522b2a625cc4b073e320290bc7932255483e090811f13b52ad655a8c1315360ec461851fd8dea34ea72dce5b1cff0be416f8edc9cb739fc1718e5aa23b17c488e5141a28239fa63ccc791e1d47de2418dfaa283120c73b4c7989063c1a55ad14118f20edc55a514187524502736c2e51cd942be5588aba9f631c3c3848de084d3024c1344d218386348278ac5cf19c522ae0ee88aa8e731d1439c86cc9d9743a41694e478e82391a6dec567204d043e0878fb093eb3b2c2ff493b91ea04ba249cf151276124c85746fb8ed21bea255c4c3095627d261cc36f06ca1da45efc6a50d9927a64f4834713d92f1e5ef8bc6986b36f4720843b1c7117ee2c187930e1217ea25acc39144212d461a51e78436457a8f0c5d30859139e2738968a3ab4a143338f1b8226043c78d82cca39f2c949838b1685b30b645ab51c18ba610ca8d6c1f90e2a1a728d1c56b2419467e3af86cea0571d948154d3da48e24722e9c5d31a79466e23a83c4a32f136423c518b83ca40ea8b2d1650aee46b2755cd2d26e11e0e755878316a70d6492247838f062d4a8c3cdd906c9460e38590e69bab24446ea5179817e0df4819517780220d3a504cbd5099228228b9c3b9075a30725b4cb69191d14fe257853ea2df2da45b6516b8bb2175469d516392220d928abc3cf0d4a1e4a7aec55522dd3bb62ff875f1d961b325e3cbc7140e12e45e74e9f9eba379a6e8cdd11de934362fb8d0c9ba31044776420f9d3e083c6e85155a1e244aa839c72720e539c68788e7095172a2c5db508f8896455484751458ed21b3289bc75f0e3537861e78de0949318bc5245127a406330a891d36b235d44762fb9032a22f1d1c94c51158e8e218a884d0071131245648a8e7099e333c45aa5105870245dc16943bb8d4a0eea87acb3b16960e645b950f18abe155c2db50eb82ce409a873c73b0e621b3286dd1af26d6456a86bc399168143064f5839913fd40ce3af9032a02306fc0cf4ecb8b061c3c3c985fc9c6b15549aa4cfb8ace33ea715c00f20210b9617282f705be38aa172cecb05ca38d2842d08504153ac63a888e49a87396c70982e11cd134860dd819e92b31d9c4ac48eb85ee23aa022c413008923f637188fc952b076c6a1410180220402543ca95150d2a467588a90952b0e9c54a46eda49a3482331c5cd0cc50b1637682c491670d8445945f38be617bc859c011046500f6106803c826b1d3409a4dc5876e37126a1c60b1a85016612f8058a1631abc8f049158b962452211c20108450eee91f83ba896700442594d5385ee0be47184bbf951e2efa164c16b05910fbe6a983ee9d030044740509782b2436a849d093212e0eac1d88a9e9d2b320428a8c7286773a540fe833aa15f122479c50ad86b229d2855c0131f85235e46b8b16a12f305c1db8ab8a1272b7c64083a9187515c691f8570a11b104c7764c01923e1292515cc01143e0d1c5154c01869a0d4c6004f639ec64452164c01105920e3a7d8c113039d39467288b5f1f622d22162c2c50715422e00880c2a10329dc5b283b11691375e845908099e3375c4ff4aaf955e33c460b839d189533c667883a918192abe55c8cf1155d422e91583b1072e2d1a840ca83249229d2735c2c307110f6e0ed83ab0ea20f6a1c6c71f0e5e14a2164c24305920e326d4ce6b1b5141f613b84a4916f22dc1d8839718b13a061bd8e8091cf10ec47350798a1631e2835c37f1d69409e04182509e2b3cfc813893a8e9f14243a74f11953230441d88c289cd73c5473593811e2125a648180fa8e9f142c2868ad48a8b1d3c4b48544a0c748ec6be505b8d461b7a82cc3ab15f9414690e8a0f248a2efa823c5b10b2a454c203503f814a3d7a6ddcdbb0e95) (ReplayFast.packedGroup 6 0x358c02885a1003e18bc37780891b26112c21644ad895a44dc37388bd917a2b62256c7ef04da408c1b68ad323da12b4284850d159a12e44ed44ad95a2145c2568ad6a64f1ccc993533586da3dfc6614c0d981a305a7d3cfa704da078c8e88f091dc64cd425f90c0a66b3e9c13681e323a23c2477190d79706435c5a7528f99f6402a7d3c1e31f4e09c40d3810d251e4cce3af9258a51f40b42234fa784da078c8e88f091dc63e9c94784bf11694a3e0f18ee3002209b42fb928f06ca0dbc76f9137063a1b9c68c8ff1115d4cbe1ff84609f4f09b40f191d11e123b8c7d391fea3a3470c33891d09f4f3b8c947836f00d244dc7d384faa51f09b4947830d264a0d7c92c528f9dc60c0494791370dc61b9c79fd01503c7078c79f528f8fde0db466191ed84da408c457828f265d2a6e8f685090a1a2a6a8f6ca9f0a2e30b28e8c38b071219b48f64fa78dd22aba56ccfa709fa145c56c50798a1241e2664c16909d52b7e18091d089ff47fc8e18cc915be13fc56c42c580220b141c4837d251d4cbe0398145002217dc2f88d4d079e0aa40f8821b050a1bbc47a81cf1b2605d2996c6e90dce22f4557532b8dd224ba994d2a908cd4c9e39d87411b754c96180894f092530de28484fd186d3b7e76f86709dc70a642344edfa3863e026cfcd030f160b7c17c8edf1dc64e046cf4c31811e036a604cc3115360e946045323a48e3aca98cc73b0e821d146dd49518b9e254278dcf1b059d30ce95487871ab5253e4a7912e90d319c4434847c96f730cc2578a1e810f021c1c1825095a331cc5bd8ad0a103066c0ca878892b7088c01e86e9041a0fec11182211c0a00f4009801512b53c9e5898a6f072e2c5220acdb91e4e10547a1495f8106257a46cc5d90706236449544f18ca213c23c6c78d16d91d0e00987429ca3146453f4c81a10239425f5cc8117d53b3e5b9851914f132067678c8107722ae2767c3af075a2b7a456c1e11159389e150863d05150bd62138d4c85bb3b3c17a82dd1c4d3b3e71b82db1d9d4c5e89786f30ce1349618e8718944714ec0e788ed019a007a49cc07f12712496085892480b7016c51149e19a4a27844eb4d25875a3492684c6671e912e9e20384090abe2e9a5c7cd7b082e37fa545cb8f1515016e684805aa61b0ebc1ec4a598986130452c52a78d424a9a985c44f039d41665a783ab170528a65148ae520b22baa4f0c3af13c14c264d4899b07322662980c38326014aae9b58526811b4aac53c808d133d25663b3801112b224924cbc99713354b3e2e98fb49e23050c7884e6f80ee39ba94ac19d20bd3c46068929485470a8c78851199336262c1d889a888bb446422e8cd884f309e40f94f638102073a2f9cbff0e1216642f94a2994522d541d38b269ddf37bc786843d1e1138962d188f885c70b8c17d8e2494573bbc77b4a29876a0ebc58a4a1d9ec628ac50e84c909620d1c51452bd8522432a959d1911e9511fe169912f08fd29769598a5d0ece193436a86a30c4e3ff44888117053612ac81752b394ba193495987670daa1a8c5adcb5b095e27ba52ec64d257a045c14d8291110624240d58a5ca57b4b74959cef52527105c6d14eef9de610dc777526b924202ba894cef71de610f46f350c1a18227b2600cf490f2918c66e382330c623002888c91f08ed430e48e9356a11b42346d14379824a0de2823cd6324d53c965a48b1706aa2d8a3cac7952221313e8948206946b47fc45a84cb156122d645a8ebf14860e5c51a4ab19562313a08bd1c9022e411c3b48c7b1e493b4e26689e295cf0054949411782c2430c769811723924c2415590470ed21bec7fe86d508b62b9c351891b1ba22bb2861d1c91da60a5c08b80d92612411c37d8ae71b45411e08b92329da747248028769022e4c2432690f105564af422d927901e23b4c8618ae7208e358c5058aeca18747c45774ed38ed205847bb8431085a0f5400984df1ba904d657c92b315f9045e09a91c9022e1da47698f258da63fbc32382ab24f21c542ff4ed3826a31ee2bf864121e217f24a9c0f11dd104d68618c7b022e47243b481350daa1a8c35086fb1fde3c9415589531da5430e63d811723921da409a86d50d461a8437d8459080e3b4c792cfef205e0a7a63dd1c918f603c49674c7b822e47243b481350daa1a8c35086fb052e11640598fef080e42e487e819d1e4a4a04579826318f53c9681789ef16922d941d78cc4826b4c240b091c9022e1da432682ab257a03c422d9279053e04d487f8ed70d461a9438c891b205e2e1c8d08f251b5609846bf413589e6169433a81330db21c2c5c3813502a636ac8618d7e826b27ec4ff89f30c1204d2984cfef23914c1e85c85fea603176437a52ffa5ca4b724d3c9a7098a2602972c4c3098227f2970c49d1b093ba60ce80b2822f045c8e48fef08b63ba444189090b3a358c52e459d8b621672774c11723923fbc15080c703da4b8414b8161053e17fc42187631296152c8b48ee9050625a41fc52e181e2045a7e4c10f059d045e8e492e11fde058415582a10eda185478086470a423f2414f888314a23dfc08b80fa9f9347249708fef05561db47808521054218540b086fd01f63f2444189091efe29727e4d2e123923fbc155876d02c20a8430a8f010a421bf407d81e908b206540ce864d217222646ba88ed1ba23f2477252e1a5c2)) (q (ReplayFast.packedGroup 6 0x3fec51a441580062b342c180110be21c24340870f082a03dc07387471b763614464493f837e2b3449f8ad115af33941b74ad1927e296e771836e927f06fc566893f19ca296a566c71522d9296e8b6897b802209b438a87090d021c3c3779279007a2b3249fc1bf060e3b8c8b685bb0b0600442f8841501ee1d1c7d88a5b0b06004413887150d021c3c20a911708c2069c377828f12b61a5e1ff8f328b7b182c3048b08882b004413687090d021c3c6158209807a1bba0dfc93f04122ecc7ec8ad7037e25ec68c915500064a0490690e7127e082413685df1b2e0aa4234846507c20f8c8a28eaf0d2e1a8c56885bd082a018c229849f181a01a22decaff16462c4c58e8b270792182c3a686dd0a6e16f26cbc93f04120a641b24d19802217dc2f887131c9616d44b08d078006218a20ac41505f21e2a56bcd07051a0f8c14c83e1079624fc10481bf04da11a44bd8b171b2e33ec8aa90e7241a451475786a315a2346456b4d9787c60f2c00885f70be21c34725896111fd364e671930a9a333b7c80580629a0f082449f836497670a341b24ad7a28239fc63c497b927e08241b544bb8976424a49fc93f051e0a3410481bf002225ec68c84690ed230e48ab912a92f725ec49fc20904da2b5c1b0893f14a12b5e0df8ad7079e364a56bcad7041230e256bc3cf037e364c6838fd925020f3c10481bf04da09c412982a9127e035c07380f7176605dc1b786b30d4a439c66690e923563d7467d8e1d215e2b5a5d9c01104da14bc29485f70be21c4c8e18d4d0d9a2ecc5574d938afe16ec4b090f10d4a218c2fc4d07841209b449f88e2981b06640c981ce92f70a34104836e927f42c48e88f7e920f003449f420984121dee1b192fe8e93164c4314673a02a136c744867288530db410fcf7f14a108260df801104da08241af8bfb1a0e0494093821f05520f4468c874922aa3d7490691b50159087e0df826d04120d7c5fd8d07033200446068127032605dc18086b305aa3f64138825301ae0a3c3bd91551eba439c39c920d044610a43b4852108b6471c4b488ed15ae087a214c1770022149c2308907089613642148ad712f6238a483d1a90112241c22b4d0784da08241af8bfb118206fc0088d07055234647ae852f044e2b3656684649a330f442fb85f10e1a1d7c8bc85b5125216da683c20904da0d7c5fd87ef11820c0416a81bf1fb200441388253051e08843bd91550a5e14b48738739241a1da40f6845b23861d2c07388f523621a8c716821f18cb4a0426188b48ef717dc2f8870d0ebe1d1c72586b9800623fa2b4c39907b108260df86b906da0f3c3bd8209061a2264194832b0ce24dfc2b44209841229423bdc1bf0d720db43bd83cf04da14bc29685490a8e2b34625830d11323f14194832b1292129a625c301186f3c7c528477b879e00442fb85f10e1a1c4c6a69115055224a43bd8a508d731ae40df4bfb861a253c44c474983322fea35cc20d07f600441b692eb065e0cb42b485490a8e1ae47ae874917f7064c60681ce8e9308341fd88c10a5a3f0c14382850e96138c0e746b9841a0fec29288631182421a2b4c46908c203dc68391152355087e8a0877d043e31e45fd86b91e723cc476e85691d791ae62418f350d721d22104c301041108963c382251bc111b62368e9c98574ca41544c0d8c2e16bc1544bfb9d1e3a4c74d92f31d152d0650c8bef184e304454a8bfa95b739a476482e71e1d2b6633790e88afb073c1c290ae85630ac41a144738dce346210fc57d0aee3d0a0dfc21f08e6339485c81bf1872087c2398f010e6643f4672827103d206947af81a700220c04093862f06da0d0c10c8ad295af367c6e6878b082a365c037857d056d0ace59689ef16c22d2454a8b04837f0acc3b486c30a9606fc90b4ad3915e2942568c2cb125e0b340878455248d2b3622d8ab1a5520aa2339c91f201511ce10f8ce508e5198e33185190a2e2dca331ca830a2a29e2239c26d0ce611cc3318edf03c744c40f14663a64a0af43314473843e11cc1b787690a9649e403481b90552018c27d888f1e4d198e5588dd70cc52ac66eb8f0888e70c34339821f002209b4558913108e6198a558c01103c63c24239d1d115361da42a581bb037e4a3c35184730d9a237c80a44738d4611cc366879307ba15fc3184a9b916a131455844879e6a121c7a14673843e1d8c38d86e70ce619c4249830100d119ce10f87630e3617dc008831d04da19cc1b28ff124f20aa2339c21f0ec61c6c37386e3061a4054898867293b736c42438db88ce7087c3b1871b0dc61b9c79f830c89ff10e47824351986e30ac27a8c2c843f3e9c10f8ee304da0d941b783511dbe44c2256c28b05510d46331826d06a212b479e8673181a312c1d5839318c912b6034806315350d463528271226e333499683511ee5087e10f830107dd087e10f826d1dc63e9c2568f3d0cc613fc339c50b1a2913fe2468ebd1dba0dcc5a044ad8cc613fc56d850d238612fc75f421f861a3e9c3318ee3043e12b2331c48d1e1d087e2f885f7061a3b8c7ec801104da09c47af8f55024a049c10f875f226e16d4366873d063a198c1458755055205949bc421f9dc60db400885f70be235341388f5f0686087c377831d0ce63d5413689db1599087e008821f043618bc9bc82a8959b11e40b4937908d1276e2fb85f11a9a) (q (ReplayFast.packedGroup 6 0x4a0273fd0cb1cfd2d0614b8b409dbb093412485d922b1321e2ec824c990b07940d28125024e3b7223ac4750a592e7e3af90c7265632ca544cbe915120272547ca8f190e0ee455d4b978bca3212559cd21125a34844824aa786522acc0e744b79732280425b8b9e95131a8c66644b58bc212d2543ca87154e2a245cb4c0992164c043a547538ea63022723cb9d029a30d217ac2f51c8d3c3e2dd90f11d7615fc4ba91550b6a218a782ceeb117e323a778d015248e03ea771d0e525553b768458c0c95af4c8c56b4ebd851e3af2004cff3001230d21f3d0a707ce24b24d9c57b1366403a764cd0305d647c2761c6e91d7f1d8c38c4dbd8da61b7c349487f90fe1c2c0994a85950a2c5a685c76324f131662cc840c954322dc5504aa98e3e375a550cd0316ad13a662c8aa107522aa2173c4831b6105ce8e5900b02e636f20e4d1a11a160b9a042c08509d20722686c7151a19257604181c90bb2257275ed02704e53aee2b2855d0b6d1f8e53b8b5916c22d2497c8aed0fc62d5a46ec8dd1f851ac6384870f0d613ab60fe8051003d39b6937924e9b1b099c6c64da1810a10c2274c4e9086523762aa88dc9a93020c08783811a912eae087838112552ace04183811b4242ba1e0c10f07812a869458ab2952309541318eba939f2a444e74a8595da0ecc53b42e785ce46824e7caa115090f067e4924712d50b9617283c11cd9138627089ce95132eac1ce8a889d4b12645684ea39b1e105c73d42f99a063fcc17c8bd69747305c5d183ad153d3a86825828b255249ea681cf131e192b866ff8f41087a3cea2fdc73b0e6217ea553caa7172d1e2e3c58dcd04c2340a547ca8f075e0eb45704e9b81064a1a74bc8ff0b753a561338dca9d1f2bec9138aec9b5f2d842f08b6484d3179c1344d7b8e7e1c625dac1cf021e2ed23f1c1d50fc52e065c08b6d0bc22e0a4d2c99f134a17844d44b4787360ed45a342e99f460cac9b5400985d20022216c395075e2d1a065c3cf23c210bc216832f01952e8612c8eac973b36dc6d7843b1af51d766b1875c8fff0f2c3ff4aa1a2e62a825cad0791d2925ae747896a97172e745cd8b8b17423dbc5ca4e5180ee0352721ce4306563e8a4bcc97913ad12262448ef08d37072c34d474f8e9e39445c1492987e216d44944e939ebe1292590d0591641318663084af1465168e3a585a30ca12fc65f88b24842b085494a4487890e3cea623c5f118052636320898c956f2adc1ce8c469ccf22d425f91fe825b1fbc7b5812d0aa1162e2c585891d2d16b62bb928d0b5929260d38f55024a2922686c5f10e2634326e4c3cf1b911b868a386e08b5f00442d7420983fa08225dac08322092ae630e91e687770d7c1dd48e784ca239a34bcab91769186e30d8696810f176c04348358ed220d2724c3cb2055091e13882348197032c1234e378152462a09fc13f23350a262ea82889c3713cc4464d3783fe34da50ac667142932be0fe8cae9be302a48314dc98ec23a82660c20119811a66008869887b70d4c1ed48d98ebe3b0a301c0110c0522e692488d885830b046a6834106fa22e217ec2fd1b9237c2708c94f0ba248b2707d2ef1b19314631781a4954f0ecc543839b154d2ae61d3839b076a3142546ca8d07660ea45de4a8d951a0e9c55c4ad9821639d456c82ca9bfb3a941308e4885e746bc1794db38ba205bc83a4d53811e2bba46cc8d90e951ffe1e882a686d31ffc1b44c2f8ce211dc23e8073050a240a60ac5d120ea429c7e4816e859b0b3c16681131bf92e5e5438c051f962e5a609c7630a3e4662144c289214d25464a88f630aa12b8e01986fd025d0bf67ef8df080a73d547af805303490bce8e385510c3e0bcc94f42fb9fde4962179c013044d0bbe17d82f305de2b8c70842ef85de0bb470d42fb85fa354c73382fb1c1d2b5656a8b47073a2a0a21ac51108692ff611d8d6485e70bc417582f31c6d276e4ed8db285bb0b7493b42c9859e0b241664bf1952e0d644e84a95821e0b2a479ca1b17fa304c5f88a95185d140628088f2811305940444c0b9066204a2cdc7871ab6166a54ecc0b153a3052747c3cd05953a2e0238bdc9d1307a40cf46e1802246443704ae795ce3f0a73fc0731e8d39a61c1892485cf36e41738d9c9c5b371c9898fa49bc3012c06a4d9f8e121c3c4914277824e09dc60645af8b5e2eca584ca81098a2732555c72716a11d4e5848aaa8c5b1d4c3164d979b2e2afc2808c8c9b2f13f428b8ac48ce7247c3394d8b8a8e1e4c2fc4d85a22a1c4c98c4d1999f63d742c1906f2532115a62fc0a30156007a104c7090e1e1a041044379841a0fec1bc40e39e96038c9594c59980e30441cb8a9898570e4c5394bb3838a06f40cf4b1d86520cac2be81c9039d2b2e8838b1d25222b2a58ec3b7073a316256ac3b715a9166e86582210b36012422b4ad5873e29ca555cad5073e2aaa42ec60b10b92c261db839d18bd2b5e00b8ea295a31e4c97d874a95530e4c5544a358e6a440249fc29906dd1b1e087892a882b1ccc82041bf837e105449f8eab0d8e1b240088715146a296e6c58464946b15ac4bdc003223924fe20a81bf0d0a1b0436393710d17000c3c9417182e2471a20ac1bf159a105456b8a5b082b06fc5668583060e1054672897b2266232220ac1bf060e24fc7ec8ee30b764a045668271034e160c13684150d16) (ReplayFast.packedGroup 6 0xa3499086c9120e32cc20c86e504a11d5632690b90eaa352607a84688eab40143af81a70c9a00443aa85f1170e07e44784755806a40143af8d491a422ecc00882731b2a07948688e37203643cc75e8755070e34926cac64d093d35260e39010989f1c44385891d1a8d30560e281630ea922c614b88b09553019c52e4a9184e633bc8f884969163066c0ca88b114b9260e4c18fe8951301544cf4a498af6313a51acea11ab527667208e3d086e38e24c1ca910131218e05682a4854f0df415340538022014a083c10713050f4612782490abe17541e8834e8e8700ac8a18d948e73148c37387650e351b1e26990e6824b072c96340c38e721b1c092874305e6030c32385830bfe11a4232876503de252c45d806911311d0e0928e208e7304947a646c78c8e0a94092c0f5022e191c2ff84b701e203d409280c30afe155436392d90d461f0422d87e3080e1e2c50546c78c8e17fc0b080f701ce04943a384b70aae0db4363832f10c642a492c46c782c21d1c1ea86c719863b340a28e73039d1b1e4a58763155112de07a8125022e0d8c25b855d88b6496225bc647024a0a4c937857f01ea045c1b181eb0796160c2ff84610eca304c07880e712d212dc91989db25b912de6d983011131049607a8647024a17fc389870d0afe160c0e6855d07960a4c25b836b14a2358c7528f7e896f030c0e6857f0b06049432385ff0e26157407380f70d8e0a4c07883cb0ab248342a98eed163a30543518063162e276c25b46c787961dec47b455d86de0cde5ef8364824b04942bf858321ce191c7324125824a339492c41258006191c2bf81cd06de0d943528eec8187191c2ff81250186069c09280c31e62352432385830afe15742ab833702ce39cc07a8f5b082a28d4666811705420dbc1b683d5024e08645244337824a030c8818d48839b03d408b412581e23522061cd4901e2352407386470bfe148c6a48f3321a2030c483857f0b0642e42ac9015039a1c3479881e5039e04944318ccd249249d46b28336824b15fc2c190b90a46156480a81cd11ea453c38687130e823a640928337a55e12f454483a715b5049619b8e748187191c2ff8d491e664344092855d024e030c2bf85832172148c2ac9015039a3cc407a86c6839b1d140e68739252d1b1e2ff874721a20494386871303ca445464286c722fa045a363c6c706160cc44ec836d07aa1d0c74c46c7866e1b1a799c6470bfe148c2c185591e713cc66a486470b0615640788f310bfe148c7998f398326058c23e88989e67397c09790d09e63352407a8117025e069a3e2c7410f8a115a6a4c6471a913c6e0938034963b2c7478d4f1d8e2a3d8273bce77090a384a319c7610b021c242f7863317fe351a74cc9111d31393e2508e4f1e261d2a6fbd1e5173a104c78e843b1bed3c4e26d89688c631a8c3a586312305118e14b806688c3118c2304e9b8c460aaa451c60911452cae2e78b2a825f3a6c097836325b90e864e689eb0742278a097c3cb0ef607ac0974ef1833a038a097c12f01ce23d2769c77b03d60f2c49d49db971e4a04130825b13b6105c7294e9b8ef607ac1e580e711ea04bc1b192e499b742e4034477ba5fe47240738ce507c6116c695877b053200cc149800f001a002c1e5829706c201a443c90b9181a3bc466d937d028d34ae14c8aed1a53130c4f14cdb9a9e102c64392d100d93006643874a8b8701b45f442398b8608e243ec13321851f7e600878282bf057c43e87de94af31cc52b83531859239e66d8cf71a5645744738d289cbb16ec2fb85b70b261d7c3a587090da1388603381169c1f240c7c24e038a423c026ccc74b065624ba6cac02b040d118e14b8462928303c423447ff9282253a179c2f31542191c3ff42f39b2a31ec1794d9585e618fc0df4b878bea06fa179c067170e2a84179864705560d8c5668ce497570ffc2534b878c8e11a224fd0b908d10bce32381bf0c8e0bca111c32f04450bce2348b870bfe38d423287631e9a0d740f78ce5054a304c386861f01a60bcc3a584571866127c0e78bab06192e1e5c38271170e191c0598d49a60e11a25c3c64708d22a846a48e5d0c8e17fc4218c13202a48cc5c392dc9a932a847a64b97a3ee380a5c3d281171e09848a04ad798660a924edce0f04c23652243c9db1b32121a550c647037d179e8ec85e7172d27664a28cd290d31e1c70281c3262504d65c381348a4b276456440838106079455080f121a243cc0b48ad70a4a0d74434452586ba0a848688169034e14942a39233061a01b4195828318112b5e04180f121a205a46908bb303ca0db41f18ad71a921d1c38c89690e764a5a6a4d0d12356069a56bc08301e207941b6829307c60a5c22d8ad69543020c0f280a9051e069c71b801721a234840b4829906da0c3419582731e5625742a3886990d24cd2041d25903da2a841ae877101ce020c3a384190d8e0c32041caa106ba020c07380f10ee20a4c22d81ed052e0c34991810f05a63a6c919806d0f1635241c18e209d372d5c49a8b6515da29dc049907e95f73b4c57d4aa183da0db40738aa10e8e1d8c6098aa992d2087a550c08306da116c14b830d057a1f8c54d928081070a641b680f1051e004414b830d25d648241398035057e0ca419580e701ee456c79581cf12ba020c74d8fbd154211847888cc295430c542a38aa11552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe679680f9004239ec2bd8437001e00cc71f810904161efc3e883711ff23ae418887cb005e36d400190c506523a7401c821704263c8c13a87d7192204ae13580b281f3000c21b8e7b01f20b547788e3f02130bdc78540f99cf60424001843701f204ac0ca819b12023e1a095c0eb2291042612c84e71d7103e600180f90256042471f412b81f239ec2bd8db5004e082c3e1886d0f7e20643ba87d11e5a36d40958f43086e39ec2bd84851e6a03c468c80030b8202bc8c8806b00f201ec8a686290bd23ae424a84db0a9208dc9358275028a126c6f18f231d3a104c7ce40f99cf615ec7968db5004e082c3e387a502563d0c21b85c102ee06740cd8e3f1e1603c426b8eb900ea006c76c8003029a12140918f3501f211ec76f894f060605146b187ff12423ab2095c12b092238fa2f4c5c10a5e14a437b84d10bd210943118fac8257000c09584369a63041c91844379e5a10dc79d4d198a8e1c442974a358c7a11a2095c19d021304ac083c109020e4642273c0f109ad071e0e384e6816b02d4698418f8af6063a4f0c5d51c611cfe0698a3484d30ee4134457d8e7e15f23bfc1bb13c10e46001839086571d0419541ad81d61dfa024c049035904963a081248e070d143814bab8d562eaa066c0cd263505ae0b58e6a985f0a5c739493d832e000c49e42c184020b0250ac58114290f3e1e78c2e844b07f41124205840a34621e6c3cd1d5d139e0dc84e698a300446284d538c8238b22bec66f0af9038e00180e28be71d842f949e183964b8222fc9e108bd0e6e1cd90568347059c1e681a3072238da046c08d14d6354c4c9498583a2074c0ea89849ce709b472ec0c324ad1f563ea8b55164e0ea45414e5387e2409248ac26d0b0646e246bc8d7190105860b089149b9706fc2ff425b9b96394c12d8c669c7b0d8c1544e3984d640e24d9d13d09b2159c62a847d01de240a3a1c2711c71141e2ff84692172016a0c7c43b00e2403c0c785c1087609943a185071365018601780609c774d7c4144aa3805e2a8a71cc6470bfe03c424f82469c4f173c26c8d691e5e006423e80fb0ab21c4c321912c9b3f0ffc9be47498afe47142d987491eb90fee10683fb228e01240268c9099833e3466091529b37412c95492fd1d41321e7f78468983b067438f4c0fa15a2a02602d0a125920d3a157c2af1b35287650e888890c72f045ec89bd0e6a218a5e0ce2705552e9685c903c8c67160c3198d9e8d2f07b47899278872b1a5c5e08c1d174a0e546074bc18dee2f041d183af180913de27b8b830a062db227bc4f7117d01fe03f8289190e23fa71bc16715b20e222d4ce9b0b510e1e326838724561144718c2830c41385e197822305260db258ec90b163937a63139032878f07440ea8a0487870f1c1e18ba89bab047408f8a6e9b6707449214ccf8a2a333a216c42d221d365674184851c2d35f614b899501220a6c5724d338e821cec399800b001e3a624b5cd331271088e39d8733007a088a195c733065625aa6bdc0110d0a41aa631c6850ebe0e323fac08b0fe931867fe86271ba911062828440980712147834b7b905642040594b15a64e1282548c28f022d28ce2c192a1248234ec71d477f805e1dfa458c6a5233d201632092e28ff716543fd47d58faa0edc1d88b148fab29bc1d58a748e8b36ec62c43a58dba0e943de43bf8faa20141df42e3a382006407d42c98ab642e4164905b24b10b2651990b9080642843a282c901520b8c458846685c728cc3a082e32172100c66186830592004439d85b50e06156c548826b0bb92a462258dd111c528ce2ad90b90dbe330a3c0c7810e0d0b2638184030ab642e416490a10dbe44a424b42c985c61c0c6018e5f0ab642e4279870b14661b7c341867d0c4e376435186a1059222248728ee5112a2dec444839318c128ce381840321722a42171c7031806397c201855b21721c7c7d9894109e6467c66184bd255e125c6a382e323e23b9467783932146225463184c514650b8e00880ab0146067483e8fa105bb0b741718ec71c61351e9b98cc29a4b241c80d47038e06300c72f87948e07156c3818c031a47397c3c14c038806156c67f8a03a172496230bc4a500221f3469044039fb242e42fa84690bea156c0df80112172348c85c801103ca02a46928a03024e11843a386170be217dc9bc8c51038e3d6c22b84010806300c6614a03815242e413685f50ab606fc72f85f10bee00441298d4726f23d6c2308445140616d436f4a038f063a7c16c8efd1df637a47738da51d523da4501809a9a8f17d42ad81bf002242e46914d258bea156c0df8011217235f4691cd0d24b1345e38f8c0d1eae35ea67bcec917ad12b613584ac92831ccc76a455b8ab6193485c894091cf0dbc900836c8ab719342dd855b0afe155c2aa88d90dd2239c6ca8ebd21a1239e32690b908d2156c2bf82730aae155446c86e90b0215647d990150ae6094c0bb80d7051e0944035890705aa1d568a082b7172d156e32685bb0c9a156c5c38755249e45fc72e47558022156c2f885b5170e1d7c32681e50da21d7c00887150e120c840d281c7121d156e3af8755002242e41398fb91b66365406b828f235e156c342867d229e241c08188e7079a090c3748d4691cf1b248ed82510fbe0e1c68b8cf71a460b7c473455b8ebe00448638d250b2a156c2304db39cbe) (ReplayFast.packedGroup 6 0x70c0dd814107221934739810b20124b041728d5b03fe28a468141ff94b613cc0ff85ab23ca46840e48263173507fe5228c95183e31a449a83da8217241c127407f84060e040858203050601fa085c00304060e040858301065607fc4f086cb0eea0f8c0dc81bb07c20aa4902806887c7000c101838102160c0419581ff13c21754365877525f611543ae83e3176a0c048a78a388703000c365830111fe2494374838087c70ca419391f51e550e06001830102160cac05a892505d23022101c0030602042c195878b0d2a0ca424a83e30eea18ec32982031aca0e0c1c0874b039e1154310463b800618ec734890c87c70c04085832b0f161a5424a893f0c960f8c3298bfd05511a56180869507c60d9a24ac00306522a9c49c90390502125432582028f170f841b741ff800618ec4ac407f80060c040ff82a100fe0d841f08ed3152a3f8c1524775800608ec14189248d2b1a5405a863b0ca51a4e00181e701560c7a346c6810d1208ca2b2c177023a483c50d447588ea129200fc40d0aca007a315c44b174d07f62c181fd0cce1a3411987090e1e00f22f4c2671fc116f616f91dc8b573c0c2098da68abb000c5f645259e5e113428f846089ff000c31f8f0e85db030c13e42eb854201d415242d785d60b5c1768e0c852723bc1498dee89cf0f2442e44d1851e119225bd16104e512560018289180111ee0f3836488db273409089e6888b009c20b91648883149487b87b713b910de4c2898f12f10f2e14b8aa88783165c7ed43a3921e1b52095c12b25a90dc620b85aa864b0a6c06c42e5a246306a171c44b1f81020e14b85bb010504e609c88988577079c0cf429389fe3c2213ec5cf2365093626c8f2f05c508de07a8f8b211d07ae03a806682af0cb4702412f97662aca095c12b04c62e82095cf6d1c9904968f88b9d029630d2091c22b2385042628488be80eb048c084807517f103f66b98d8d1b2101d60928293079607ac084876b052e03f40738361078204bc03a8063162d01d6097812505260f2c0f581090ed60a5c07e80e706c20f0407880f50532018c57289e716362c4403a812b00da31ec3c5412b962204dc57f822b1566422453787e703a236cc7e88b1302b60c9458f407595fe2c6c060853913ce0fcc03a844914de20e40e887e919ce42240ab815904560e24589412587960a6414b812514660424360876b01fa0a4c69e81eb06c203c43498d2d175e49bc095806d1a5504ae125824d12ba0c944b588ed2405049614c81090d820f2c0f5876b052e03f407380f101ea3b4c09589ef1f76252c4fa812516ad04ae14983cb03d604243b5829701fa039c1b083c11a563b4c36480f101ea130c4f382e5082e350c6d38261171d04968f08e468247048c084d2dd05322bec14980fd024a16f411b92dd02121dc4078827d194a21ec4398875106e1f8443882bb06e210dc84483a3045a29e40958b3a886f1dc453d90b902562de444b8b3c874742247d5822b045a0e8c539822f167d0e8e3b880f10256470c53e43718ee20a4c5368b07217204ac5878b010746333a15dd2dd024a042411b827d057613344f842bba5ba049414980fd0b7a042411b827d194a21ec41785e5012647ea13ec0f105262c345b882bb0bca2a04315809304fa21ea11bd2dd024a042407880fd05260a6414b8e8f05b2169c2f28b77161a0aec11b88c485771dc485c812b1712225c5a2423785b23a3c049844116fe08dc84487e704fb20bc8fd4237845608b48e18b44845303d410bc345022d084e70482611d0d049614b8125240e293a092c2970982481c533410988c203f614c8297021217fc09280fd0ab9049614c845b201904262ae845b05320a5c1e581091c6a4b8c7308eec821307ac1f287650212004422d80e707960494360856b0d0639241a789691b3e238a092c1eb07ca0d841b18765021203c41498299079610645cf812500da2e640978062824b2004496895724a604943a5412b97b204bc49b412386c62fe2084c45b0532403422d9259021203f6078806d05320a4c40080f5022e0d8c07e80f1025e340c7238bd7186a0bdc4f3410988b603c407a8299052e0f2c6178e3525c6210c2ff91a70eca12dc119879313b603fe5f486a3013903f622d80f996da12fc4f84075834e13cc868816917662acc81d90f3052e118485c85ff00da2e2c03186291a5a4aec8fe40458c1609f201cc233063a1e4c38e401b9e5a10ec6ff800781f200cc71f800709223d0a003ce7b007203e40198e3f000e121479a40079e5a39ec21b80f9006600bc00780210016006c0788e3f1b6a04242bd820b0f8e1e942e08007029a048c0bb80450a5e1bdc524862308d1011671f8db504161f1c3d2814d024605dc68c80b3229a18a426e878f0f7e1fac00185490a3e011477a830304263c2c45a836326da4b941468d75045211b2022c003008a252479140078f8e1e3c3df88190006001c07f80fd1e6a3b64314830309a2136c77a8425088a11842a380451a9e3c8a00dc0f11cf6006c01cc2631e15006e7968e7b01f200840198e3f021200bc6da857b0b82082c3e387a500723b6407e814d024605dc0958eb900ea006c78542139db20dc415d865f1e6a4dac314403981f2008473d857b1e5a003c0198e3f0212082c3df87d1005e36d433391d7250a0dc47fc8eb900723bd40a5826b1401)) (q (ReplayFast.packedGroup 6 0x207c8968cdd1936003485c812c84df094c04dc439083e20a43cc809b1a5d07e629c853319fa05c45e58bc508b61164283417184c234ba0a9c0430a6e14cc16a83071a4e33f435e8153056a21042674031806234e2038c5350a660614380851c8063010c0188581030620843e480e51aae01c431f8d3f0b9e44b40fc87090e1e00443c9826f20de05c422688ec830714e429b810d07ee335401b900281e73f6466a40e5a01e33f2018cd5107ea20843e480311aae17341768cd4806335441fa88210f92010c2c180711a7e00c466a827d04a635bc67e40718086207441388210f9214e429a8071083e109421c854d0b7e352c0c18c4919fa34bc68e82530b7900c632385cf0062010c2c185370bfa44b40fc81bf0e121c3c6a58d27002234bc0c285e901ca03cc3818ae68bd311a423290b9089a240c56145cd9aa215d467e802b04ca00fc8e98d0488e3197c0828470891b173c3198d1a87cf18fc1f3912b07fb1734099410d8a7214dc9a340439aba04341fe40418086010449e410d9aba0434355427180fa01ec138410d891a47e4086448d914a3572241c26b046906d60ce8202821b33842468d4b090606d46ae88a50d5604342f48d3f09b22b748cb8f2f0ace19b43ff8d690a8e241c92c8cbb0a4d17a629c85c10876108440c886b0bd234ba355c49119d119ce29c853723dd162621d8d3e891b12346ae4483836a355a176ccfd04ca35ba138cd110b9234fa0dacd5d07fa09c46ae81b510ca030c42382ed10de19cc31a86011a72338467487a3090635143e5900b0efe1aac6a98d371aa2162468847a38822354431f8e5d0f4633f2339c27110de030c31a88471aba33a433988a589063512437c6430e2617fa31ac635247121961768d3e908f12446ae42ed84e20bb239cc5390a6a14cc5ed845917c109c60da8ce11aba1ce467e802b04da120c1388afb1a891e8e01582708e7335741fec48d1a9509c66888d3f1a5e0ff442341b584e206d2396c769114906d607881b4848f14d42998ba4836b191c39c808b0bbe091c2ff872d0a6a06bc0da87250a6642e48278cc70f46272a39cc647229617fc05987390555208e3238e728b130fd443285c887fb208c2e4403f8b1214e429b803f040e21bc1fe4ba18a7238ec21044dd86da045a24ec64f0c7a1f2c14b854917421e2414884dd0396126c24e8e4e8f131bf40598e0301f513763e884dd01f6484c48544dd8a4213748a38788974311dc8038521232105f63ca817d0f052e7e482892688ab1fac49c845508ca185495f921508f12e6e13590eb033d2e2659f84070f6e059c7fa4b7f9fe610ec2418f2896f7077c97b4b798d724ce23d2c02f032a1e925bbcc8918d232544df8bc3017a1d441d7905c96e335ac96b4b45968a104c2088db4968b36b47914b3f8a76102259ec6a125c52c7629d91ba962b1884373891696230e7484b4b0f8bc62d42319c0110c652c3632686c90b752c062bd8f99040d2ac66ca8481091e385254cc79325c5074e53581d503a626aa280cf25164a2a646118c07182228643ab811d0a010936323846504da2ac414d8c868007000c12641578006055a041c00301050e8e00183a28073000c01c49b3800626ca083c003020d03b600180ec8d2f000c34b438780060e1a57dc0031c4d2b9e0018fa895a3000c6f44acf80063012319c0030c651d2600187489567000c5bd4aa980063c4a553c003189d18c600186308e8b000c3a24a9580063c72540c003162929ce0018c6090fb000c43e412f800604ba524c003190928e60018d989467000c62c4a2980062a9a511c003163921a600188689437000c70749f5800636fa4edc0031e1d1ac600186b090ff000c43f498f80062a524c2c0031d2d25e60018f608b47000c2d148b9800622e24b5c003188d2546001895092d3000c935495980062b9a13bc00304ed253e0018d8a9293000c6c24673800619ca4a3c003181925160018ad09277000c6c949258006249249cc003222124c600192ce8be7000c2f9492f80063242496c003159d24ae0018a228eff000c3bf4927800642ba491c0032381043e001810e8bf7000c2fd4921800645aa48fc0031dd9174e00185d2923b000c8bb491b8006445248bc00323c1243e0018d3c921b000c4fa490b800625a2481c0031b7524060018eb291ff000c70e48f78006353a47ac0031bc523be0018d3a91db000c5ff48c58006252245fc003128918060018600912f000c4a34887800632ba330c0030cc121ce00188ec8a77000c29d45998006166231bc0030c6d21b6001893090cf000c497478980061e2242ec00310cd03ee00180fa8a9f000c2a74839800624aa3ffc0031a1d1fae00189268faf000c49147d1800624823e5c003123d1f0e001891c8f6f000c48d47a58006245a3c9c003121d1dd6001890c8e97000c48546cb8006240a34ac003110d0d3e001834e863f000c18f4133800604ca325c00311ed18ee00188f48c43000c3a541cf8006073a2eac0031b1113de0018dce844b232c11244958006064481081970a750f9e8ca935687c7000c49c825087b707648344391859a408a1c0c21b0541042608484f716f90cae001914f01aa24ea140cbad16ca2d5c2878b5e8407000c69841ff8006071414083e68217000c03f8fd905420a0413f836f06ca1b2436186cb11fe01cc1a186d90bb2) (ReplayFast.packedGroup 6 0x3ac0158033020a197c238883d0fe20ae418981071d5a341208cc0e300550436075802b006606740088495212a35142408d4a81d700ec69c40e180861994805803b00561f4424d8d388083013c00a80330322065c495403f9f124a6c020901e8077043408c802b1a8a354420883f5104220743e4882704e200fc8fc89b319d234fc2e48d11007633547c981ad04a634bc67e86250ef100ee015810d1aa210441fa81191a8a00fc8fc8ce910421e4401d8370807f04346a88411023235140158d4b007e33542478ce90066054c84a403f821a354420883f5103a209c0158271023235140758011253600fc674804101c100fe0868d5108220fd4015881d104e09c40968d051f26094c67e8577005a00fa096c73700550436021812d0cca0434320807180220f740a7855f0b263d7403887090c41053e1ee85811f4a0ff4119410d821a355a096c10d023204b2086c1191a8a043407a802b232603d4021814f1c5645320a7c0f51f160044015802f008616041f98f93244a25342ad86a318790436015814f19aa19340788011021a20843e48043023235143328581005611a423283e919fa15ec0b8825312661d8c3c44171804e081a0a7c41319a904b601587431acd0466015804309021214674812d08e2352c08c8d1c825b20ec40d86731a0a060c01584130e6e335208cc305223503ce26c8c5514350396327862080e3160c38786430bf1011e008890280631184270910d0a92151c29d88f68057338402180f31a9600c46a885810c9a235468280711a7e10e408c8829104a1e6440d86731a7216542d98cfd070e00ac023407180e2352a04dc64d008616042db40718c9a010c0088d2f0136355c21e8071109a1f24072409b8b02173c246912d0d8a0c843848792808f34440e08d2e806303cc6a5803119c2105c2088cd51a72011c67e802b025a355c0b8814f013634fa0a7c44b103e11847c582971a16372a096ccfd087a403c3e3884b0309011e01884111a72105c66a85a501e633840a78849109a20643e4804701ca355a023ce8b008e352c0218583025a1c3c38485f30022296c51986210e8a112c24c85bf1a7e45ec6a2412d9d16010c0bf86430259053e018841719aa104469c8e8b0b4a010c0d0814f0be6190c0bf41a181e6352c6708d57087a06160388d2e829f00c420b8cd5082234e42d280f3029e33820bfc9790f721b520a7cd4b008614d4299812d0dee1c3c6978a5b030a112c0fc851c825b010c2c1912d1eba45b469f913b106a10e432240f38062010c0798d570b061c5409692991eba372c0a78d51082e104466a8d3922762b3441a8d48829f1c541f3412d81e6191c6ab40f3806233840798297025a05fc66a8f8b029e1134936414f852e3e2c0bc82371a72010c0a785810c9204cc0c0c7930b7105fe20b864d1aa104b631185391a7e162421085c1103221ac3268d510aea34bc13385ea81e700c467080f3025a3e4466a412d99fa105c6a8812d174234fa096c4e1221a11842a4854708261e4c4398d3881e700c467080f3025a112c69c841301ea3352079c46900623384079817f025b04b4697417f8a3e151c021844b089a137c69c887d029f10446a8412d8a7234fc21088290f9216241338cfd005615ec105812d076e2462079cce1006214d40a78589089634e420980f2829f130c52a40318062338429c85350a6e14cc0a78ca11946325c22d8c8b1386023c561852102d207a40d0414f806233a467080430a7214d429b8533029e05fc6a5818115822b1c56288e1157e116c22c8439087a34fc6ab84270b0644b438786e70bd105fe0a7803119d2338429c81b30a92151c137820519d205fc55f426f88b62b0408e8a46840b14e429a801104de023c5608205158909be00885390a6a27144e08205890a09bc4628d448367053c299803119d23384563817f82fe34ba0a7c03119d2338429c85350a6606cc0a782051952326c4b38c8f04df010c2428d450cca13642c48d570b0645a41f48fd32625081629c85350a423264525845b029a4d9a0a7c5390a6a053c2a485470a4232642288453090a242c6a2414f808614e429a85331952326c4b38c8f089611441ff85891aae293492c8583029e19444778d268367338429c85331a9606cc1028c9b089634fc21c8c8e840b352c0188ce10a7214d40f481a102d232642258c8d03f310e469f41b39a9600c467080430a7214d40d990b903d206840e28169193211646468205087a355a0d9cd390062350467080430a7214d42998ca91936259c27681690366160c2c08d571aa233f49a6900e83672eac277412d883e3df489c41198872107a018cce1023204b40fc81b3006233f20d9c0430cea1ca429c8535036606bc39285331932326c290851f19122b0464f808f0f6227041d8829918d500c60fc8253008600c429a85370a66112c2298d3f04de355c2c1871504fa32a44b38ca30a5e46ac1ff8947093613c213ec0430e2a11441f38d510b06151c22c894f152a3aac3dc815319a909be01587290a7206cc0d787250af6162420e891910521e643e491391b8a082a0fcc5390a6a14cc0fc8cfd1aae09945e48bcb178a147c22c8934825b04b467e418f8b021fea096cce10062352c0968d5704de063c69f426f8a72112c5ac412d99fa00ac32381f90086160c0188d4b0a7214cc1378d3f0896))) (q (q (ReplayFast.packedGroup 6 0x48620fcc075132a279c43d87a101b62b941468aff01760f6c58b40db80ea26544f3809101b6015458b41c18ebe00bc81641b79e4e06dc53a839d166d06de1d48c2a835f0c0c51491d4818b01d4181836f0606031433386830d8206bc14b81bf0f7506ce64584af1489031618186670d061b040d78365064e0a3c01780690ebe3f64100892104d608cc01a81b323ae1ba42118599018906ce00c82c704a106be3af8201035e0c9c15080e9018e244414586e919060f420d7c2cf059a006445c41a3a706045a0cdc9df13ae0d544e8418581361a9443641638b021e4c2db405f805e42e4333805f0aae1a240c28f8105a214f400c816303360b2412784330dfa01b482891f11fed066e02f8689030a058c017836e82c7199c168816323b642e415d81a30df90616851805f0d1200bc333818503361f3c851805f0d12155c01790b90f160ca448290390ee6068e14d84688337059c37490a300be1a242ab802f0cce0614473836b1fda24dc1948e39125d061672f90b90592330c15582a104fe29748a98e2b059d017e01790b90cce06143b0819b0346357c3488e5f00be428c15e8cef0592220c14f91f10d69017e0178667030a357c02f82d30ec23ee401790b91a8d017e007801500be29720d1d09923b6069a0cdc1850ec2066c81b90990346448481a8303059238ac08b41a3833606143b0909923b635b43338201214200e40d1802f0d220c0c0d6c34105920e020cdc185005e357c0cd87a514b9068e01781e70eca357c7df4185805e199c0c28690834326dc13c8bf2830b0c0c72f82c9055505fe2008460821b100c38a85830c8e495c01790b91656125c5f48743052500be341802f0e12004408685ef0b6a18da086c02f00221c2438a867d0d061a143af90b902fe043447786211cbe416c350897b1a6e41bc851904f25d206840c2809d01e20bf20d0c75f0d0a00bc384817f021a0044477897b24a906161a88bb109023c1a0bfc02f0d06100c91c417d80220dea074c27501720df203dc28324a500be01790a30dd203a4135807b1f264924477811681d300bc87286e9002242e407487cf1bb215ac23040e9805e19f40b386e900221a0c85c90d101d223bc2b5837b08cd03a6017816721a20aec3af86850cfa426485186e900221a0c16480e90dbe27a42da402f82fe0b24017811681d31afc3ba82a710fd00be0c2817f0ebe1a1472f802f01d234847dc8e2b0c52475c0be9174830b05fc07a807681d30614074802f0ebe3ee400886830d0a42e448383d100da068434289070ebe248c90f41a1805e1a0c008818501d21a1448383d100da05fc3af8fb90cfa42e4279870b124618842b5837d1fee33dc5c5418581d2476c3af8fb900221a0c342873b0e821a8c2da90a10d4a064c0cc914f0a9e072c0ff8c550bb903a60bf82c8805f00bc39b817f00ed00be0bf802f00ef0b2408b402f830a05fc16480e9005e3e4c37e807710c506160bf826b00f63e4c08b418386ca086c1ea417fa1721f04360875f1f72004433e86830d0a05fc1b281830ad60df41bd82eb21720a6423341838cfa1d7c7dc86c124061a14341801102fe11ec1b286c9217218841a7870b07fe101403a8ea70306349406a890b0d263a4a0c1d00d1d6e0a9404d806c82ff480c0a290b11efe0df4338862111960d0a002c00509cd05c60028f9a82a700143da4151800a1eca0a7c005036d053600287a8825b001442f41198d021a241f4410d82661572083cfb512461b0485e409988c2114c3238767052e20ac5ee80b300c2026c14a8b9307c22dbc2988a230346041c58b81050132171c64a4107a50202640958a088133260c04c80d9053a0b7c6ce41059fd22d5a070c3951fd24a04782409b852e1a140838ae3052e1a0c008867d06f6038408388ef2306026c8a880b281371a0c008867d06f6038436081070d0a23bc14b801106f61d9c1a781050dae11743739183013616845e083e11216232204dc6e7069e460c04d8b452406339447141078d06004433e829b0522094c1bd80e10d8223bc37386d723061a143598fd906ca42c40838b45021a42e4471410d89d2365c6d441078d060a5c008867d06f6038434286c10dae0a4414d83652162041c0868459228e1022086c6850d06004433e80e10d820dec14d83650dae0a4485887c0820f42e43e040e19ffa0382082c73700c2457a075c0330161038632387670d060a5c008867d06f618842da80e101d61774135807b21c22972075c2970dc22972070c76700220dec31086a10c8e038474082c9052e2a8c08b40e184d601ec7c98a5c81370a8455c836480f31cec14b86fd016615548b886010dae0544056828b0066454202ecb59133a2bb45ae8b570e462d22021c6cf194e1a94765403b828e2aca015ca2300c500964979146800b00ec69c802b000a44d466a4005800a35442ca809a800b33f403c841701c2010c03c84851a8a19940a680250a7214d429b85330f7e1f1c40c878f107e236c02e84cf1a0a001424786b3012a352c69f9169084a17046ab40e1856a0bdc697407999d200ac03c81970fde00ac0cb80ea80f300ac0458535035e041403e807900f61fbc0ce809f01c2028c2758cfd04e234fc6888d2f105209543ec873917a6091c4d78be517c607ec4274105821a03ae021802b00663dac08c8d4505aa0c141838d1d1a4e) (ReplayFast.packedGroup 6 0xb4a137c78d0a1214545c14267a30e0dba11fca8f177d08de63b9064846710b485f910e844327fc4fd85e113e1050e25284a1028646ea108c4db09c62c74250420f9ac63dfc4628671115e22ec78f4127855608fc15440a58e1e1882028c5a100a2221a03cc3451cbe01e40528011024e083c43686a50f29083e1a28079005e02940938e5f035b22c43ca412b802206b48cf812b128106b6008864120d5049e30186411af5029605283450e060732052c3451cbe1c0c155407980f242e41a285231a8e083a03cc127014a004410783451cbe1c0c10882a105561d8430a86210dc601e438f805f0d120cf410d803880f308443b086150c42397c6e481ad043601e47af4211a142043420a4127868a348a052c3451cbe1e0c1078703068a08840868233014a246c19a830a814b00440f28e5f1a3e105410880a5034e049c6284233852e1c0c11083451cbe1d1c61783d48443083c1a28703217208842918d46845b1c2c3888620844300440f28e5f1a3e1c7c850925f04420d0419f91db034e4b0c05242218022050481f42118016004c9618570841f0d1472f8882830b0a54400412b8bde2632068c23b055502666c384851b6101864f5834d165100fe01f845b00c100fe01f8099052e2784078859125c601b4806409980ea34d401fc0f100ea00fc802844d08a21d0439a82970e7a058c36883450b224b8c86391890ae60a3c12980f501ae026404dc645050102661a28bd71c362e746fb82f9113641b4689820e80c300fc0788591052e2784971806d08c2018414b873d0e6a058c92788df0b224b8c07380f721721cd43a082971c064c4495b92d3141624d2030c2970e7a1cd40b1900500ea18142d28061013229ac1e38e55068a40745754099852e164497189e124c5018614b859125c62784078806d052e34a45e6403f852e0a3c736403ba6fa199490140218ece008401d864d05360f2c19b864d013600845d783cb0c9a026c1a2803b053618f41488021007e1d9c0958459013201847c78b450501018673788ef0d820044005801501a2115c4918f8300c102663609055208e0262095c64d007e0f2c14b8067168a18f447784610db21d9c04d8675068a00ec14d802102563c04279818503232c5c5b283ab169106165b283d9169104ae95982a301c3477c719405d9baa11b201dc64d00ba00ec14b86fd105600fc3b38f8f08c2045c73780b100662d1407087c30d8223bc471937d2626480c2728fd281c31d9c36693530d3e442202ec03b052e28d201dc2970dfa02cc41580210ece116485c8e031e023e3c710805d0c724834314803a80bb008414b80b31c4220ac7c787671e0242e422c87890c9a00ee01f937d052e2b8c37e882b168a017414a836100750176973826e80430f2c326876700420c1c101819d26a63c043e0402180421934148825306c63f641af82d5007e1d9c14b80110c7a240402e809b0d0e1b045a280e10442002c00983fb228e489478088e281c300fc5a286470ece1acc00885a31c4a24c490184771cee4e1c0708b65165a27bc5828b49167216b4108839919ad038600d8b5681332d14471405d804209ac1af8bfa804319343b38647052e1bf4059882b06c63f641af82d5007e1acc045809908b242e40f480e116ee3c047018ee9093a0a847e7937d270e001c0a3892d125e0084142858b00b903867ec803f168902663b38647052e20ac1b1803f08c228d41508d5b01a6161400880990d9a392c669923681330c0c172812b2019012e32691be80830d74858403f8c9a1d9c14b804b008208dc01f80330c8e004436691bf01360c1c32d92b3032e064487e88970a7628d4230845309ae18ec5118c5f1e7a026484a8cc901c1010600886a1045a01048a3410590720c32030c2b106c9012e02580150ece1934030822d0d9901860258019226a0a5c37e8a5d068a01848c8800f09ae05ac323864d11a60a4400a829b0ece1b041818237020a0a0494084c32181041632691350c8e1d9c14b8459020a0354376892e80c30a5c00a91350dfa0a6c3b380110c9a4af452e836517be06143348baf0819012e32680110096018462f82670ece08b4366809b175e102c22c91350c8e08cc7dd40618096099c3b38297016608b436691bf0536018404d8baf068a102c22c8c8109764a02133c64d0ece012c116823705aa191c35982970022022c36691bf25b20c0c89a835f06c61e1c1338459081610242c38105093a0f140e182710a421f340e58bc100ba008426b405d8c4a08cc5bb805d1cee4e1c00d8263210a16a2119d28104663a8c1318d2884e3120c1c48c65116e09be6018e32820b3c044b280b3037209ac1c48c65116e0412133c04b0ece08b48df835f0f0e0d8c14b91350d9a1a1c5ee92d90c42004423084530f820ffc33f88f90ca2248407d8bc10c2e3eec733928080970a5c3b3804f0096451c4978f0102fe1f02123c63d0c4108de2e982e284673d0420b8db6845b1cec3518a32840f35fc6b982631af1081652c92ca804b102c9338143004908060ba81ce83ff02f421f41fb804e4b320fcc6830cfa0df46ec40db80ea26544f381d901b62c8c14a8d7d05362bfc57280bb03f22c6c306907b0f361f84418827b1f5608ac1168b1f23862c4a0fcc0db08b22c8a06dd0b9164e01d44ca85e103f2229c57f828d15ca024406d879d105a)) (q (ReplayFast.packedGroup 6 0xabc15286d30e120e02157c5f10bee2b4211cc1e7093d07de017855b03ed079e326802f0ebe191c366802f12810746034897f1c5d034606892a8822707140dc863b02260c320cec5e1077e08e20c6c459242901c6320807081cb11a451a80e4811b122405a864d052e019c22c8ce5053602340ce8a85031906760108b8e831b13cc4ce89ef14ee477c5ac8b5703a2023c05e818c816b12240108489053606745b789bd03ce1d9c14a833f016a403409782ae816b02d4124900d055f191c036419d891233947f78361052e019c85c82950536079c3b383bb091e1234165819d053a2cec1578b2e833b1d9c0f38fef06c20b2c290842f21720a6c0ce849485970b2c433442f885e01f419f44958042018c6968c491a05067629090b9120e0674869842f1a06198456d442f88b210ba247c0db16310eee3b383bb120e02d671b9265016a3b72246cb4715fa0e7c57443bb804240ea055c3611fdd028e05580a307750fe628983f889132d8426189fa84f71f843fa827a890b1a7c2b785590ac2467c1a789751a010c9e0058013043215c2165c2cb064e263a240c5d912bd11c6809811688db3bfc36983fc88bf332c662409d84aa027222ec6dd0ad1110628d8832887f37e404f90ce887b1c640c0871a85c70b8c21e90b909e6142427e8b7d0dce49640179136887b14541bcc9ff09862d92171c6630563145c7cb84f314fe13f453e8b09056201a44e68dd51fb2361c6858e8c85631a14609423f988247a482441978d2a1ba436b861111b103ae0cb845b052e03ac3f182970b764a020cbc1ed0ec6342c07a8a51041e1372075ca8b08be133411f40b185c61e0a04fc0f1033a10fc0588d6b013e0a6c1b7836d087a330a04fc09f01d502c621f809f002206740cb8033016211a4672854b06de0db4399865706f20ac221fc021033a43f4234409f8146027c0ce843f16e2496221fc09f21fa0084234407f80fe2b6221ec011032e358c0a287d109290966550827284af255412b825904ca376a21cc671061910b61d483a714d50e063af8380882b1bc451d41578386055a1d1c6a10745104639884148807070c20840858ba602120e3c1c5038d04460888402884f043402f4425852e2452193c297064d108e3af8630884312b4155441f9d32188220ec8ed0d61032e6f980ca882b1cf455444138b022a9a208c1651829102e1a287de88132924868440590fe42ea076c0ed0619100e24d8ddf262910063e1906e87ff260404789cc87fb2d8c26189fc87f741cc5c243f9915a43640d888a110a5093e141824f0dca18821fbc9fb13fa169c4f743f5a6822c5a00ecc41076242dc00e41d78772075c28985e3161e1c9c3de43f382ce0af4447435186a229e2103ca7900d2081a1a8c06906a10f9e30581db1fba407440984110b19081e2b28e2e81fb081c07e826504c236aa018c44b00610b9e1738db887bb30645a98a2106aa299a0c6c7ad03190f6e4a891af04e50f462298b44878f023c5cb43b793be0d4c55d42579c0e095c760417b8f8605ea030c061166d0e1e3bd836e87031a0c494437d9c8212447a2437b8efa3d9c6c743718c2a184430990ab24d90d462b28e32867f0034009890702010cf635282bd19be497414783c11ff90cde7fe8461168a20d43b487b6865b163c3af86850e76164c34c43298d4a15c2193c6150c26485212acdfd1ba6370412a8de486430a5c175430b8ea2224c38240398d1200e2178cdaf16ad096e633825b04aa09846ee42db9c663b1417882db1cb1084e78c821304c63a5217ece4104c6384a0a8c1510fca09ea052c70901490bb6047809114d50b7614b87130e1a1c5416e8a990da50b760c092f10e260b742af85570b962944660888285bb0bf4061829703024bc400887130e1a1f5c17692f103021c5416e42fd852e060497880110e261c542f885f711e21d2416e82ed9a9a220a171d0cd0f290b7648d81ac83030bf418582c925e230bc17180111a1a17dc2f881810e2a0c846098a5105da2524540875d00d2474416e432185fa0c2c16492f103022d5c17180111a1a17dc2f88715255e330c2208949097a0ea435d881719590c4e03491df1c5d0c2e17e82c903022d5c17180111a1a17dc2f886470e2a13cc2348c131fde29441768a8110460c4c35d91d10ce20c2c2744313938e32c46378ac90eb6023c96283f923a2315a17ec64705c6060438a86d305fa0c4c02d80b31ac237945e78ac9075a321c6374313a5e230bc17e871505c61b4c3238e35108606043898c7114a2304c061923919820fe470891d1202a0c3416ec2dd0a010bf638a82e30da6280a172c06919e638ba171c7130e1a1e4c40241818e261c3417182e50afe0602172c2e505c63744176c70d0e2a1c4c2cc869905da17d4389870d1a0e251422884d085db1a9c52842e58e261c3438a80c31ba218d42cc8d07022e374489d849907f10b8e17287130e1a15fc3c980110e2a0b8c72a896a85cb1c5436942e38e2a31ec36942dfa41601a471742d380d2482c8288e2e859b17fc352890d11610b1e3b48a7280e301c4329867d19f50ae62bd8ef6856b122477942a79fb2045a003c0071c8900b60168e78853b2d5c54489f085333fd43c9428594be12c4532427d935a0a444d841ad835a1e0a13cc115244109c619683d480570b5401582ee821f0c3c186810f0652) (ReplayFast.packedGroup 6 0x7c62f083fa831f4ddc0c7872c833b076c1fd406f852e122202cc06f033a01620e5c9ff0756279a0d9ce33186a370a0d1c0f70a9211a2007cde70206003c27f8102801f003c7ac410385c63bca03fc1a306c60d8403f80710206072c031410380a201c40d980751fb20d8c03f83f509f6040c5cc84c3140106ce1b1836100fe01c40d981cb9f4222620d9c25300ea3f641b1805100fe01c435983d303660df427d806307ea36746dc85790dfe195433d8881100e0ef424881f0836701d41b1807f00e2018c1fa8fd900a209ac14d83ef11321b0c3b58003173a0a3427d83e121e22e6c0d98a2708221e4c46c875283674dac20c852c80ff01c40d1836106c63f640348907229e027c23d807f2662193403a846521e2237c0d9828d04b209449b5901505ce31e472d83f48367193402882eb01a6187c95486b921de10448a092d318f2098c63c8e5b15c9068e7f7864d17f211a20cdc19b152e27441a68a928337066c4eb834713a5066e1a983491549053e5f8819b06ae0eda022c14f0fce01120b1c5e10a1e2e32038d0050c9a01c20a0c56b069d04f65298a4b061628da074c0bb03e62dec13d880a80e31b140388b0d1f7e06ec7f785810b6e371c3e040cda4c2047408f8a9e814303c48f84071819a004407482a901ea0284362858112c216dc0b190f100e216540d186e7027a40bc6789305027f47942f08488827b1b140b180a101d20aa400880cd0b0225842db90f10346165403880f50d7e2c3409e813f09be136c25080f1028104fe93c88e326fa04fc42e85628347165407a86bf0d8a2c3414c84130d0a49e401d8795211a238a09ecb0d2119033636281630b0216dc2ca86bf12c23e8c07482a901ea02840668b0d007604f4212826b0706436c0a08df7260a42320a0d02f23e206ca09ec0e905520334078807104e5033658681a281432c3435f923f01d21b142c08fd912c223542db816321e2237c08b8f49068216540e181bb028204f41008685057a0c147df86f505520284868803506520334586807114b644340e588b51c8e370a100cb0d0b0223542db8f490d8a058c50a86e9175d072e22f8d0313e103a635f8b0d0b0208040748fd911aa045c5488f4906820a340e5828b084208f411d857123b600d2074c0e9050e3422100cb0d1fb2045c14685811522235410080d108c908065868fd9022e0a342c085b70b2a2a4446a86c504b628543e7912f0d0a0a641498201205d0a4e586917484b72c347ec8117051a16042db8595152243c4362816311aa258413a80b90d7e096c6d182930472104c34286e700760fd4034847305b638bc17b8ab085272c347ec8117051a16042db8a91053211a47018dd71dc90a161718bac84b716042db85950d8a40bc2058685053208062d58dd71c0611a20f8cd831b020dcc71941759066222a081cd8f04c636da077c2b51c5d03ae3048f71209900b60168e12815f0cd41844033a1421a52007c0312119002e019864d040200cc007855b20a6002c9584033801e02bc007857f0e3e096c2ab855b20c20c347bd864d01de0a3c13f8273006625a42a480ea81df414c93884b6801f15fc4a090c704b615642ab828501de003c82980130c9a094425b40ef8ab2096c2bf859700921c7c0ba82d1124e005408180ef04e505d62bf894107820a44100400f8afe0a3c2ac825b218e2504142871f0ab6003c2a481f0801f3dec2bf827f04e6156412d90c712820a142cb80490ab6003c3e881cf218e05d43738266850b165c2ad828d1c92414c8008959002a01341f090c8815f0a341ae9000801f15fc0078019002a414c081828f015e09ca12dc5970dd215fc2ab88d9197e16ea100c5bb03ff0a3c1654105820a0d9a087c30d021e0afc3e8820081db0d7407641bf80220dfc09941a981ae0ffc4e689f703fe27ca0c1c7690d46050c34b86208227044c46741658176231a089c2851186258a061c1a9014901460b28b870226059485c864700a2210c17980c306de0dac0f7806924a222641528c13079d030e323805108ca39c40618e5d123e17f435285cf15ad05963238dca82c32bb45ab8b49133a2d949088b588227191c0288468816b0d8c05a40eb87c207c204ac09f00d1014614b81bf00ea30bc14b82a1018e0eec1ea8051012a05848da80eb03da073c2ff88431a0e1c3438a826719a6385c08988c10d4644220b0c095052e30bc03a83bb07aa0a840c1859f12364b42075c297185e01d41dd83d5236a025414b8c2f00ea0eec1ea82a1018e03dc0e785ff08c23c54683832f1865025614b8c2f00ea0eec1ea82a102c216ec1b6821b043203ac89280f1012a0594149825a82cb16ec74790310d6903ae03a816106da01447ec80eb24f9058614b83bb02ca399414b83bb02ca30bc03a83d502c20d7c02882971c6a089c460830d262e124a0b2c5fb11dd058614b8c2f00ea0a841dd818325c60f541b2832f123e0dba086ca870dd2273a028c1e5052e30bc03a83bb07aa0a8406380110bfe38d40b0810d217246d40e7816502d2154407884610ac6166c39f817f00a20cbc68381a7204233341c343bb877601d469a8460877725d43a08075052e17fc4868747228a0dba149c29305b10cfe2b590c685970abc76b8cb2855f0abc9718597190e093415542af8ebe004415782a50596174434585cf0d461cfc23242cb8022)))) (q (q (q (ReplayFast.packedGroup 6 0x3b8a00fc05700c200dc1a28017000208cc14087c1006e03d400b80f11e3601448de80c9068a0794000801f25723c44225862f034a13cc6819302803f09fc0358219043a007a035cf1b00a20c7c3178089034a073c0188f7b15e5018601b8345002e000414b8489046601845a792df16e9018614b8489000203cc14b8489112a46941718b6680af005c1904037802e073200fd24506d9005e00b80010216007c07a80a91e36079400b8101006e43440b48d2105aa035c02880b907b62e745eb8e4700ad014e678839900c1007e0548017034e13cc03a80011be201e4981401781ea000400b801f25023eea01fd0db1a05007e00f829700a5007e14b90f101ea01c400b80e703ca0a3c00090eb039e3eec2d5811118f1005e00880a901ce07940008297002e01c42dd801f1bf200fc12082770f8100fe12c8ed721d1007e14b801721e2156c038803f01520a3c129817705aa000406b801f225605cc8ad82511faa01ac2b181110ea905ce14b801700a7156c87880a9225609ca00fc29721e203d40548f1b00ea0794147840907c6100c97184b6802f05fc180834501ea071c1368625002202a478d80e700ea0794147817705aa000406b8017115e0db4434805309e609dc0358bad1d4623a45c74017860e03d4136862501523c6c07381e5002e0a3c129817705aa000406b8173128e238c7518b45171e013c15b806b003d05ce9bc817303c505fe0a181c7059203d400880a91e36039c03a81e5051e000490d805304ee09040d9405398a205fc02941c78152096416480a900ea000412c80971ffa43a40d9d0d71f761324860418fa3e245ba0a1c0010f8104fe315888c82170b246f840f396aa2d2c4f68b4f169a2bac17181dd0c122c3a075c07506d9030614b8b810996088204bc00124b100ee351803a806b4c0c24485e1170222545aa4001806a00041904035806a01d40608097260a4bb437d803500ea4c1414b80f2812f030403a810b0f2a0a5c07588df01ea116c01a85bb031e025c0f68965065a276c09f8cf082170a5c075803501e702dc2dd40eb8182025c01a807508b603d45a2859d066e220a060c0c101ea00d404b9293006a03d40788097001e3bd2060c097000201d422d829713e22d2c2448b6707ce2c1a04bcb5700ea025c01a80c103da0a5c484902f12ca276c37d40c1812e177c03a8001006a0a5c06080b70565030601a8103012e0b7414b916d012e0a5c7ae92e3006a1b4c96e4097812e4b7205ccfd500e2189204bc097006a01d481780b78df61a9403890fe812f1da401a800101e207b422d80f5052e035c89491f11b46398c8868f7709c20ae41d188cd016e226c48888f51d21020e224865d1fad00d600081ed00ea116c04180b9006a00fc35c809706ca42c46b18e7f070a2c7204bc1ed0106259414b803511be02e4351845b028600fc35c8211202a2c3421c4035810607b44b280b901821a8c3b4800101e201d422d80f5052e15045a2890f249a00c401a88c50936025c3149015261e4c4421181c721a211d201acb45249a2e3c351805101ae3dfc4b783c506ca16640e192d9060e434401a86251d464a04296907d0de601ac47581b28183020c05c81ed12ca1da402880f100ea03d4060854101e63dfc9be8365006203aa079c05101e6083c1b280eb860e042a060c0750002020c05c86a303da259402880f108b603d414b85a5007e237c35c814316ae084488690151c8e28dc5238a4f1426292c3ad80c1083603aa00dc01b1e81060e5cb8b7f25a5042e4f78e4716ad02e62558b5a810701d41b7836d0002020c1808ad2810701d4000836f06da07cc1818ad2800303d4147811700ea00041b7836d08b6020c1818c36810701d4000836f06da116c62581f28003000404181ed01ea03c403a845b15222594028810b00e602e438588ee821703d404181ed018e2a443b485d50d2e23bc0c140b980a20d14039807111de1b6488680730cea13cc14b810b01722f5c7518c95261a31a2085cb8f1266380205cc26104ca3c32039d2d3172e09948a0400181ea0a3c08b828f2466020c07a81ed052e0a3c03a80c701720f54617807308b61da40c185d50002439c3db90e7052e4b4c5a28cb3126900063b481ed018e020c03981830baa116c07880f5052e0a3c03a80b907aa3ddc61780d7130a4ddc240837b1faa22648a08b9725a6073c31d810b05aa0d7c10581470f8e23043cb8177217200046fb89348307020c063845b0306150205cc0f503da03c45488051051e0a5c577845b0b62020c05c8201130a44346fb8aec840303d4147845b0b62080205cc05112ca16ec7478ae080e703d4147807300a2045a039c45b010603d403a825b03da0a5c14780c707aa01c454881af00e61da44b288ef230602e424081cf167e126c0a28365060e04d49c3407386da01cc5e3425b81ea0a3c22d85b100e208065a28aec817301c414b8af903da2a442a58b45068a1c2c5db8bc5140e2f445e181db1145020e0f680f1051e116c14b87410e6a1cf430e82830106243403680b911ee21cc00a854b12864aea05cc075051e1cf430e86190106080413a80b921721a341c0836f05a5080607a828f052e1d04041890d007e04d45798aec83e701d407a805103e5020e07a8283007e0a3c03a845b152230e4906805106da020c18092631e3e2f1a0f9c08306dd) (ReplayFast.packedGroup 6 0x2c0c4558b54807f003c038803700ea005c00080f50faa4a0446b400f80ea005c039809706de0d94352800f00f20272007c0f701ce000c147809702ae01d400b836526b2358c07a800f168a01cc56f801f06de4834078803700020a5c3dd80a1054600fc5b440a1920a456c2b1409d80060a3c07b80e701e2007c00b81cf068625b43dd8d650ace0f8a04bc01f001e11b43698037000203041fe4089868a1b4c3c1400f80060a3c03a8017052e16ec044800f068a1e5420586a50781003e0448003002e0a3c03a8097115e0d9404e8ef91ea203d4078800f0006005c1478075052e3b9405086ff11e5028601b8017000228942648c3a813b01d400b8003051e022404b88af06ca0a5c2d2803700023d4c5a08c2720da30946088c2917de1c040af4097812600dc000811301120a5c00185bb002e0a3c0788075003e03d48b7800f06ca1b0c7ff81c9096a4792049c00111c5022607b8003002e01cc078801f052e237c073892712da39d40e78079828a050a039c3ef01e200dc000923a806f000c00b8079127e000c1478079006e1b043af8003003e01cc044871d0dd2456c3dd40898a4a08b2039c037005e005c0348079018a0d1403a8001011213cc04980731c6614a49b58dc28127033444a8cf2811300dc01780170ebe01d400f871d0dd203c44468dc306a101e600b807500f21e0c00182c900ea005c000808905ca024c44a84f30205024e00b820680f300dc0008071245d00de01b801f00024ccc1c64073803e03c461a40378006007c00b82c903ee24fa001c2290002000c24b8229000627c425f80370126007c03984f30e3d01ce1148073000627c414b8001197a3f7440587fd002e30b45ea83a7006e1d7c049801f012e463c07880e718b601e438b86e719720e6c115825680f3148c65c811f095e435465a8c43028a01e204bc22900e6000c4f88297000232f47ee88130f5e005c6168bd5074e00dc3af8093003e29e408d81890e5e32e2001c093006e007c38f809d012e024c9568093006e01d400b836506de1d7c35280031131027604b8093003e03c461a84911fe5025e04b8093006e01d400f8017000201a460e80e71a2e027405480a105f20d9450f81450a7d02a601b801f000233bc931900c813b007c0498037002e01a40738d17183a079403a829719a244a444685ed183609c41b24097a23e01ca049c0730152024c88f8037012e00bc00b806900e601d4000809c812701d40008037012e00bc00b806900e6024c04ec0cd013a38ca049c0a9006e025c0178073012610b42848fb6812702a403a8001006e025c017801700e6007c07a8a6f005e00441a280690ebe460428883ad150e0434049871d24ea47cc48881f911a248f409240a980ea005c00089f1015212fc52b40a9806e025c0178a7900e601d400b80011aaa0d4404ec42d1745024e50087db13a1022603480cd1c5d01ce01b8093000201d45de809d0112039c00b81e5003e01ca044c29700ea000463f8c730bca005c60b8a3d023e022204ec075002e01a40008093182e28f408f8a8d1c65024e25f89f100ea12fc5028037003e005c000809300d207940738073a4c601cc9574093897e024c03a8a05052e28fc2f28037003e005c0008cf3255e00bc1be409380ea281414b8a3f0bca022600f8e4080f3345c7194073805e1d7c8c7807b0c76345c483914f1282107c1279082806f000407c81cd006e0004806406f80622d1201bc297000200dc5f3806b80ea005c000829716422d3c4fc8b8305c60674244403780d60a5c03a85e7003e00045ca803701e2381c74282611e2d00de03a806b0002222401b80012356079403a801701ce073c0a28364806f0a5c03a85e7003e005c4e780f11bea024c01b8abc80d70d1488f401f80d6007c028801700020a5c7558c7080d7007c0788051012e01d4617801700020a5c03582cd20b6287404e406b80a217c42fb805780222b4200fc051012e007c3af82970afe01c475d90f111e1007e14b9154802f007c00b8685012d005e02b8051003e005c000829700d6318c2dd406b80ae014400f8941199a025a02bc0f5022e025c00f8485065a015a030c5f72545015e430801f802e018403a805700de007c1478a83000249cc536860b0e4229e2030c07300ea2d5400b806b1bae0182035c06b00ea01cc5aa8057003e01e444a851116e501e61a2833d19e101ce02b85130ada01d45a4807500ae13244f6406ba1f2015a030c057002e00043a78fb680af01d40008b4f00022e0c000801714fe0ec40379273052e2e0400b80010e9e0fea00fc29700ae007c0008cab14c1015e00f801700ea00045f59273052e2f9c5b68b4f17063d3c1fd401f80ea3454030801700020a5c939803703ae0ee486c851300ae214c3ed8c4d0fba007c63a84f904d2048c63e403794ea0ebc01b8fb680c32bf400b8a6b21b2216c40a8c4100ea2baa02bc3a521b2214c3d58513202e097c40140378a1e29e200fc2970bcd005e14b801700ea007c09a8075003e005c00082970912018402b80f10e8e031c01b8051002e079400081c10ebe1a144858073201901865f485e5092d007e00f80e7006e01440f280610e3e148c035894725a6472c2088145197603aa035c03700a20df4030c01f01e200dc02883070d02434413c9386803f007c0f28037087e0004078903b0602)) (q (ReplayFast.packedGroup 6 0x35c2025c0410d0a48ca020c64d0096010418780410c8e250498e8419052a0a6c75a89570ec212cc025830d0e9600cc14b83e106ba03b4036903508fe01e2020c29b052a191c20c80111d6a1b8c37286c700ee0dac0208a5080f306344b94077852e3882025c29b052a191c20c80330ec20a5c31e807700d2249467c89072172250476e86cd009501de14d82950c8e106401989131d6a255c036923280970a6c14a8647022e0dac036804112e500ce3268297006601dc10a863d00ee09ac03c80330a920a6c32384590042012c14b91471f1e1d841488e510a3e4644279808b0106473452e809d11ee3afc5a28303204629dc1fe8b491ef22ce204ec6e90e16043c082408386de297203cc04b052e451c02580330a5201e403b82970ec2191c14d826b004211847c780110dce1cbc072868914ba0bd41b640798ec2008414b8f8f00f2020c37380e514ba0dac3578a331689020e03b829b004201e4041809d255e0d541fe409d898e2c92041c077052e0a6c0108291006613cc0458083164a4abc44a87570341020e14b808b0096008403b829b006613cc957889514fe22544dd83a907ae204c3d78f9f0316056c4e5407980ee00cc279803500420a6c57a8bac80ef4a94025c021140500ce019804b08c601da025c297228e00cc7c78a5c8067191c38f82970c9a00cc059919d05220a6c03c83030106116404e804b1cfe2d1204ec297006602cc14d802106d9020e010925880f30a5c01980b3053600841b740338c8e1c7c14b92c900660a6c04f8d6d084e42e401090370dce1d843e190a106da0d0c95e91268067027c6b686470e3e0a5c21390b9004242840198af1052a0a5c415836b11ba0d0a019c6470e3e40dc374803319b20a5c213802100220a8402dc36f06da3fc4346403580b611640258fef06c200d40798c9c806b012c02d8fef06c24b2c4f78001133a012c02d8fef06c20a5422c8311006a07641fe8b05010601e400080dd01220c92041c1d901be01e63cd87e11062020a025c04b1691019e000899d14ee2d7c1fc8aec80b7019c000805b068a3882033c29b00f1016e0258b4900ce016c4de8cc31efe1dbc14a863d008222bc174867080cf016c1b089bc80b701e414d807924b20d84010876f0002016c06c8255052a18f44888957070622ca02dc07924b20d8400080670042016c6bb4079809628dc25f8c6c809703845af83d3000202f421b804b068a1164064809d01f201e43cf881107ae30fc151835f07f901e603c8a76813b032422c83d3000202f421b804b068a0274352835f14ee039c1eb88130f4203ac03c829c81d730c407540e78c8e065c274409d817a29dc025834508b2032404e80bd0562039a04ec001053a027464440e780960f4c1b780c9000202f421b834501ce05d41cb8c57098a28c2073c76d0c8e480484d81b9041e2942064c45907a6000405e843700960d143238991137e270406480e7138e1d5c61f8813106e0c544e286591f5609f2073c987068a0f4c352835f136a0ea41eb88130f5e18f413386d70dce26e44e28505162103264df898713221db44e48c410a36204c06487af138a039c352835f136a2c444dc863d1f45039e4c384c5138d02f60708b5f00960d141e9864700021db422c90b903d203c407c80f507fa1d5c5b280bd21f62dec84e808b01b221e4139863d052219dc073891712ba067c3b98ff2817b03c422c80bd16b103d6025834508b242e407880f906be03d207cc001053a03de6448eb1192903d601081df21720f4c07a8a5314320eac33c851510f204f207ad0b901ea1d445b240f588b203d400083f511ca308207ad0b916ca0eac0ef83df101e1fcc28a811f0cf20bfc22e83d9055a1b648ac8b3881e300044ce404b81c20f4c188800100961acc4848b5f08b203d44c389c103b630fc07b80f1136103de40587e100023f5c10684b922a6270a07ac0010eae11641e986b3121203d487d829d0eae0f4c359890921f600045bd809101b2077c61f880b0fc2204c41b829113de2d6458280838972020a07ac459017a03ce2628a4681e30a4471040eb9f2a322203cc07916b1012e1fe804b0d4a039e3578a5081c3039c2a190f901c2238a073c54324b21a9407383450095039e5b2850b112903860f3864d0d4633348df863d068a23bc44a86e70a1a13d456240dd806a037206bc06901c103360008468819307543e9823f076210ec83840c780021192062c26304c23802060c25100321fbc83b40b9824238ca058c921217902a63c187951ffa244204bd309012d028613982a0813b2164649409793363edc4d14093981e273203cc08f216901d63b1843c80731bbc850876300721c7a035c3c902a1013e05d812d02e21fa418b8884807f0044384870f0f26394a01bc907065500d605d80bd17ed007e16d82d71c5e0bdc1708e56802f006400680ad047a0aaa007c0010551000e97a8db88003003c07b80e7007e05a40e78075002e000403c83648003000c1478075002e000400f879503561f0200fc01f006e01d4000829704de00d477b400f80060a3c03a8017012e003c90d91530f2a01aa007c097001e01c407a8093168a000c9ac800f01e200dc03a801f002e00045d7840d080e013c22580b1031d025e1a2806a80e72aac2a2406b80060a3c01b807500020a5c2448109006a4c0c035889513da) (ReplayFast.packedGroup 6 0x66c172406b94d62e441e180b302e22ea45dc8bbb017604ec0ad815300d621142354157922218841e6824301f105361c983a913a904e60dd8156824b01440c041218c8e3d7208ac709213d04161608120804b0094203410382720fba076c64f048d038620b8b9c802b1a8c46286290ce2006400a81150d962f7444b845324ce06941168ff50de2031c2d89311175e0a4481c82c4816f00c42288453045a242c44c89f5030501161e4831906360112044c26d255101ee076819e80eb191c028819c809304a402480570c8e014403a8b3d21fd01d68c680498092015c02886d300f601d4323800e80f701ec25e404980ae01440248f5280eb3f64028811700ae014436980490c8e0a341368f53239e2c5c3698b451b363e341a58ef480af00fc023c07b025100fe323807900ea17c42c18051007e015c0948647018e012438a870f0a9606ec19d8047069637440818b56808f1c24387858308a2011c20e40758d1e01c409480510c4e1da40bd40498252012404482cf250a19bc03d80510cd643fc1a5864700a201d467d40898112005402482270abe4cc47d081290946014405b82c703f902de3698a50811301447ec816f022d01260948051016e1bec02481ef024a09b476f821e809304a402880b70df601ec024858321c501ee0288fee8093012402881291fb202dc37d864701120bbc0d091cf1b490126094807b0666191c66d8f5d19f603840248b9e81c3191c094805119b63d7405b86fb011201ec199833502623f0c02482870afa18842a3864700a2040c55a82d91e1501ee03d8b4300a205ba03dc07b025202dc028876301c2152c0c08fef0359038602881bb06821aa43568105054d01ee0948051016e1bec32385830cce437c8d68763018e152c03d80e1037a1ab40c781050f8a045a05bc051016e46320a2c21b001d05060c381b110a904a632380cc820f093c12440f38ebe1c72071c28b001d02e602e8e3280fb0f2405d814c80b714b47448526804f0c543b1871d0dca016c84d8fb5217233942748eef004d016e85c805b004e038c4464027a13642e401380d680b7426c85c805b14f2307c01380b880b7426c85c8fe919ca13a2013ca79183e0e7462940118a3e1d8c02d801100fa041a008c0270066004402d870b0d0619f4477805f81c2031a02dd0b9230a3d2c28f8763218e03ec44c4011a17246147a5851f00221cb423c889880233fbc38590b9233a03943b180330746492c02d80c70cfa1a0c0088141080a4a9c5a2405ba17208d401980d7018e13a4008841480733ed449890bd0d821a947f78f75062500b6342802794a206bc003d19d000e1a048c2805103560c5423e84830d0a1a241838b0d0dee009c385805b07fa00e4859802d01c2177403792da805b16fc1fe8235005a094c73b8b01021e13140d4405b80a2001c340918503560c5423e830700a24e1a016c1fb005900e63b1855f0b3204a2013c0070d0201440d58763046a120c01980390e3a157c67283030d0a016c0074007800e009c0ba91850cce0b3c11a826b238618a47bf40278dd20e2c8728482800f00cc0a2800f0eca05140d9805f230a475c0718253161a00cc37b805104d60f848ce846f115e256c1b586830cfa05fc008925b000e18a44a58086800f1894359937d013239dc9c380f30b7e009c02e8b011c66001c7148e23088a0dcc37c8e1e82ff1a0c586891d045a186c2a58086828b05141b2828d036505160d9805f230a475c146814506d20f1447e817e80bf0144017805f03720a341b441b9805e0dac028805f115d06ce11a81afa17206ae01980cc812f00d41b5401180220cfa03dc01100f5016e008805a8003000404b4037800200da00bc001002d00e60088038828300440a041a78022468a0d2c0011bc1068600083f481a300040684029800200a20b0c00102c1030e00880c2833f00040e8419d80020aba0cbc0010471063e0088400831b0044346418b800211c2093c001024d0096000802482ff00440fc41758002109a02fc00100bd05ce0088c5e82e300040e9416f800209320b4c00108a90466008811882bf004427b4151802240820a1c0011c7904f60088ace825f00443a2412d80221b1a094c011150104960008f4c824700044d241218022488a08dc001132d044e000911882230004984410f8002269a086c0010539042e000929c8213000482f410580221bba06cc00101b1040600086fc81f300442da40f58022134a079c01107d903b6000898881d7000493440e58002451a070c01107d1037e008831c81ab000406a40dd8002264a064c001133d0316000898a817b00044cd40b3800226aa058c0011331029600089be813f00044d1409d80022602045c0011351021e0008466810700044d0400b91aa01c4005407b8b06437c1f480a480f30004155407784e6021c86d404b80221b9434183f11196186c2304041845a2c54446401f8536012c08b829700963e2c71583e503720a5402080710536397c019864700ee19f4342855302520b3c00f83eb00da2b9203bc2fb00970a6c02080330c8e0a5402583e100ee0c1c036812f100201e44f88a79023a0bf471940798c8e2f5c0628d0280ef191c019806d00ee1d8405890390496288c0b740778c1e01ec14481af02dd012e919804b008200cc14b802f0d8219f434181eb14d601a40be80d9045a))) (q (q (ReplayFast.packedGroup 6 0x147c62a91af01c500de0139258801f007c007403384e6009600f82ea8043007c388870b007a00840c685250f861c541168f652032009c01981752172021c2158037061200b40124037a122066403a40338e221c2c01e8021031a00d421585250f861c541168f65203200cc13980e5021200b40578226806b007c06340338e2a1c44385803d0a4a1f0c010822d1eca406411a806d004e48ca010c01f00420332015c01f00f1009613985c28043009c85e8525045a1c44385803d0a92015c19c91e2803f0f2c00f864d068a191c97f83630066116401a829111a600dc0108b0516b22d245b2860d0ea203a2010c6470c9a3f6401580250042006a01bc6471fb200ac32680250042006c07840358c8e19347ec802b004a008400d801f07964bfc1b1803308b2002c0b040338c8e193400f83cb25fe0d8c7ec802b068a0094010801b050900ae0198497006600ac4f88fe7003e0f2c1b18b4b0066043432683450c8e0a444698645192a02940b28bf4806704344f8801f0c9a0f2c1a2864708b208141b18b4b11a6130c07b80a480570434010864708c603f200fc01f13e200ac14d80210c8e3f6408680fd09862f0a00fc3cb0056193401086470c46007c7ec803301fa084c20b808d012d00ce0158fd90536009401086470065007e015829b004a00843238fd9003e00ce06c8b9c803f19340158fd905360f2c00f80210c8e188c07e8213082e025c5b280b500cd00ae1e5864d06ca3f6401280210c8e00d400d84c313e100961e5802b00661a8c01284590f8100ce015803305221d9c01286130042191c03b8620806700ac01b8363004a19342258459068a3f640198b4517962f0c7e3850f01fe4b645b24037804a1164019900d004a184c01587670042191c148803700ee244201bc29b06c900ae012844b00560a6c22c80bc8057009422c803317d100960108f770c8e09cc01b804b004a00ac01982a106c648ca025cfd9004a3ddc30a804b0862157c2eb80b316f22d12025c6151fb23ddc0068019015a19342d88b44806f00cc57640259fb20092015c02b07950096012811680573ddc025802b006e185444e85d701da1ccc8b1836e806f00ac7bb80210c8e0282015c03305360f8414a8ae50c7a007c3b780850e7611bc05c80b7006e07147e68069005500de00f80850e7611bc05c80b70ede3ddc0198021071e28e404080cb01d6035401b813100c62b92065c46f0ede00840e7833106d634cc06b80cb006f00dc15d40cb8262032a06bc54f019700ac57240b988623684040c0130032020462281ce810b1dbc0198021122e174c3108431221a003404080650462192c53580d91ae1012e1b880b90ede0f8414a82230272174c042804a817300941b88f7700660a847ec836f06ca1acc3b386a50196244472185d3162a443427286eb01ea0e547bf8aef081e0b8c6d440259eee0092019c0210c8e01b41298801052a02e47bb8253183646bc379845911a244fc07683cb017a23bc3519029050200cc8b740bda4fa0db205ccfd904a6085a019c64d04a60b8c7ec80210c8e09747bb913f08b2061401980911b9900ce05e8895013d009676880219fb2193401080d7004202e43b7803308c20a6c67282350202254c290863d01f622646ba8025168a4b7205cc02114ba0db401a8b4500664a0405c80d788b2496205cc36f06da118405c876d06020af454d81e926fe35ac1078b8881733c7c79040b791de1a72059c5b124ce0a2a03ac8bf02a1017e5b28a7720ce2d2202bcce31276012e9ba81ce807f40145a2402f804e1b4a00dc0e10035005e013875f113244248b3893902da47ac066400b804e00bc005812b033a33fc03f807903fe003a005c02700a21c7c65986e50dc600bc67590c712821d7c3978363032e439c096814300f2002c00b803f144e031c02581790346043405b84568097014401783631fb2009c659871f19d6065c37186e5025a050c86390e700f2002c00b803f04d6369c0bc8b9d1b8500fe95480c6805f009c03a8cb30dca1b8c374819700d23b5c873812d00fe01e41b2800b263e040a013c071005e017c342805712e200bc02f868500ae3394013867d0d0602cc360813d0f824cbc901402f8d0a00bc01f86e9036e02a201fc685007e017c07940418aca29e2013c027005e017c323875f0e3a1b9c45e90a10066007c34280b900be191c3af871d0dd2009c33e868302fa06fc019801f1fb200bc9408b451b86012c09f40278cfa1a0c0be81bf0066007c3238fd900be1a14017875f08b2426c85080270082370c94040b981ce3bbc77540b38d0a012402f867d0d0642846de405f80be1a140178069017102a606b8fd9250101ae1a9889480bf19f4341806b02fa017a035c70b11de01ac7f7875f1cc21882035c70b0ebe188435180a90d061a14488815700d623bc38a802f0166066c4be80f9075a47cc50040f9895e285a059c235053e0b7a054c06b0e161d7c31086a30d0a00bc54e80a909522aba054c6850e161d7c31086a3016604cc477851f25d202a48ba40b38d0a00bc034406b8d061c2c3af86210d461a14017806b085a0e4c1d48157155a12bc0a6406b8e161d7c31086a311de24443418685005e01ac0ab8ab705ca066c1ce84af145d01ae341870b0ebe188407c86a311de244433e8685005e2a1c1c8822b0bb609149b4806b0766) (ReplayFast.packedGroup 6 0x82013c011000e005c01690c1039627fc033809d13e2419c013402d813a077c4ff8067007e27c417183fa804f2734012c00d001d008601280210017002c92c402180ce00944fc8021003e182c4ff872113e100964f8809d0006001c00f8067007e27fc1fe860b0c5a42943a68875139a21c41178e1913ed008e286811d028100860f081dd0139007e007801f1616000c1fe84c513c9007e25f89e48037005c7d7930500a622a467840199882204c40487af0762146436d830b0312122c26a401793da130c5a44015802a1acc97f401587fa01dc00191c88027052c0a0401193e2019c04e8ded002a006400b801b003e00444eb8a3d0042001c52140119bda005c00d801f0032027400a801114c6277400980218e9a146c1dc844110f6224482140119bda005c00d801f0032005411a809d05da001c0018b4313be41fc008401f941a28140018a0e802f006400b401b87a600aa00ccded0bc2179450680071421005e6f689f9000e27fc0038b430d66027400a82ed046a145433b8e071c1614b434780711c121af46f583031bea4dac1d040158056005400b800713fd005e6f689f8802b37b400a822f13f100564fb89e30a06005435985e5013a0244031922910f620bc221401587fa37b4015800313f1004e0058a64802329a40038a62801b07a40b3888f0ff20fcc11d82c30e7a0034482828b009a478c0b9812104e5003606781730b5d002658b84c313cd00167f288510fc2215c42d860b16a21ddc3ac8ced0f0a3fac442802300b20dd41bb807d000a01140a486b706b61fb486e40039fde02ac1b18fd900fe01440f78771000e000c04a8ce50012003429680a90906470c5658b45118a026456a81a0801b1a8c03f854103de1dc4003822f0076005430b8039270d002604a8fd900a207bc3b88007001208bc0ca816911324e1c5d788ff168a015a004c0351fb207bc3b880070a5a02a407291850906051c8e18acb07a22d140e784e31465000e672800301560d8c7ec800d00fe01440f78771229e241c034822f032600242a081690a9e31540c14009845e001c69687cf222610cc1bd86250036340c06d805716ca0e7c1da801e800700d40558363001a01fc0288771000e000c69686c1001230d400880190cca09e47444009889a338c31084df00b5000e7ec836300a207bc3b88899000615049068fa10baa06842278008801b04344f88fd906c602ac0038da7001a047c2618c1e801b0d145b980c9165e2c640ec8137076a0554577828d0f4e28b45834007a1720034009802f0ec6001c38c86e30dca00b44a0800b19b6009c3f781b5002e4db40198025020e30cc01a4017800e008400687630a3e004c00b800b085100be0068075004100b6009800d000e147c3b190b912821fbc491402780263b0a010c763000e00340098cdb2172062c0058fef118206d48028061004e00d4010870b023209cc01e800f025e356a013c007001a1d8c28f8013002e42e43f781b51d86250463c8dc31246060a009c00d000e147c2a490b900a2049438a80470092002c0da92ed1106042c0498013078d005e80a91130dc61c62006c00d004e4bfa008cc351bf64e1a006c00d000e147c00840138ce23e343f5869b08ed004621c8898801b00340059004801b42e400991df000e0104024800d0022005c00cd1df00923f6400d4017800e3f640374013800e01240068011006a15243b180130016294461a80210062149422789411c9d004e0038035040a009c0d38541017e005a006c02f001a38bc0098fef0b89004e0068e2f000e00bc27990b900262c947f7807b029e012c00c875b0752302c94440199e4a130c5204013801a38bc0178fef1e4a48d4025400d805e42e404284c123bd001e0098763001a00b404090b9062a4284498800700ba2762003c00b0026426c0068065005a42e438f800714f227c41a8804f097201e2006c0130e3e1d8c38e808121360c540068019011900b604080130e3e01943b1871d21360c54006808d005a006608a8019088e2322040c06500261c7c03ac30719b501967f7800d001d004e0068047001d0036046800d062a304c2f885f7006a187c04482090185003685c80a1011a00d430f80d30112002c80285f70be2025c7f78763044a356c219800d00260064032815f088e1cec38480df00ea02040438ae701dd028604b876321721c7c38e86e501421a240c680a5015a46141018309206a086c08240ad814a09cc04640a5a136025c7f7808d001642e48d7826b111a370c9768ee4814302848d7800b012e3fbc04690b904d6223497682068143002c3b190a1012e3fbc04690b904e624c43c18a2b040d025e028871f011a002c146809704e600b41b74097811a0a343b180510e3e4284005827f06de0c0c2a581f506d90236672802a810f121c57a408599ea2c92040c1bb094e294203cc4c5196d013e592839d18b900ce9b68fef051a00cc060828d06d9011630580bb07920114027407784a600aa00fce7d1db61be479b4017803e005a03ac01f028901b600f80d080cf007c2444063803e0fda02bc01f05e1012e00f83dc807f007c110403d803e049a01cc01f026900de00f8b808053007c0914021803e1c542928021006e147c8d78c55051600a401e80370a3e1c447e7844b2172009c8ce802d007e00e201ec0371fde007c2928021006e)) (q (ReplayFast.packedGroup 4 0x2e005802b07fa019c0088017099a001c5b280012506204443b81db0eb6015c5ab910b05c6007c1fd921d001a0642005c06700220ff4266800700be2d5a002c2bd02ba070c1c44001802e001c0108009004e000424b800b260a001487a826f1f6d0016599916e8003009c01080090252004400b81db00ce1d6c03b800705c63f9442887e1005a0d347db802b0002375c08980052386003c29582750036004c5418a710bc21c8403982bd0c0e227c7704013811e004c21a401b85c604a40338ec10bc22a0c0478022800b08ac11d8feb003d000603b8011002e076c013817705c6001c01683591f6e00840338001000a007c0048345069a0ff4017801b0d4a0c9c0518129006209fc11e90cd02a23482018c6a5064e028c139402f85c6019c8db816707e608ec93f888f166a05ac36c87310bc2058c2a285a50cea010a000c011002e001c0ed8027005a0b8c010800900ee000406e811b07e6003a016c06705c63f9442d8815256a005a013c0210012004400b81db00ee001c033803716da2e0c04f8af705c6419c00783fb14fe435c0b383f304760e247d78b31055a23ec38381370e560c8a010c011002e076c003806705aa0d4c00582e3004200dc5c18b2107f5008603580168017026c003c0070015005600a8aec802347240088027051a) (q (ReplayFast.packedGroup 3 0x2dac6ac8b3a8033005c00881db000a002c0038ece8017019c17181f0800b003c0058011002e076c00380670faa375c11b823b000a00641d88a7914e217841a6813711f64ad4451872b101e29ec3fb80a700d9006600580070faa375c11b800f0476001400680170022019c5418b7319e2023c3c0805516c9004e1718832801b01dc06e80070116004400b81db00ce003c0069045101a21c400980b1199e0322009c08b1ab2032401490ed0105003600380170002004c007807701ba022c1d5800d0221004e0078011002e001c04580c503b601dc06e801d00320564009400b8016043a006c00d0011004e0418d590161) (ReplayFast.packedGroup 2 0x48e4800325fd0006008801703b60034000800b09862d5a000c017001a0eac004839900020014003800f002a009459c400f89860042006c00706f100160068011002e076c0038067000a4114409800f1506004c5b9400f80ee005c00881db000a002c5778a7900ce411440987af001e006408e818912ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29306 : (runProg 6 (evenMask 217) (s29306,get4 s29306 0) p29306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h42 h44 h76 h82 h84 h88 h94 h98 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29306 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4938 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,Z5517,Z1809,Z1809⟩,⟨(R Z2804 u102 102),(R (R Z6999 u34 34) u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R (R Z5071 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z5749,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨Z2998,(R Z7263 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4222 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1317,(R (R Z5210 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u42 Z2355 42),(R Z6228 u82 82),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3197,Z7687,Z3197,Z3197⟩⟩,⟨⟨Z689,(R (R (R Z4734 u20 20) u76 76) u84 84),Z689,Z689⟩,⟨Z1490,(R (R Z5307 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u113 Z2569 113),Z6733,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3327⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R Z964 u84 84),(R Z4976 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R Z5543 u100 100),Z1894,Z1894⟩,⟨Z2855,(R Z7071 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z276,(R (R Z3907 u20 20) u84 84),Z276,Z276⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5114,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2236 u108 108),(R Z5774 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3049 127),(R Z7412 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4290,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1357,(R (R Z5231 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2378,Z6444,Z2378,Z2378⟩,⟨(R Z3229 u94 94),(R (R Z7737 u34 34) u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z719,(R (R Z4779 u20 20) u84 84),Z719,Z719⟩,⟨Z1508,Z5335,Z1508,Z1508⟩,⟨(R u113 Z2636 113),(R Z6818 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3732,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1057,(R Z5010 u76 76),Z1057,Z1057⟩,⟨(R Z1948 u40 40),Z5606,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u88 Z2898 88),(R (R Z7135 u34 34) u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4060 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1265,(R Z5149 u100 100),Z1265,Z1265⟩,⟨(R u44 (R u42 Z2256 42) 44),(R Z5813 u102 102),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3101,Z7484,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),Z4454,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,(R (R Z5254 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6540 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7766 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4860 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1553,Z5372,Z1553,Z1553⟩,⟨(R u49 Z2706 49),(R Z6905 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3774,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1093,(R Z5051 u76 76),Z1093,Z1093⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5694,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u113 Z2940 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4150 u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1294,Z5192,Z1294,Z1294⟩,⟨Z2330,(R (R Z6063 u34 34) u98 98),Z2330,Z2330⟩,⟨(R u63 Z3140 63),Z7628,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z643,Z4542,Z643,Z643⟩,⟨Z1427,(R (R (R Z5274 u20 20) u84 84) u100 100),Z1427,Z1427⟩,⟨(R u113 Z2531 113),Z6596,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z767 15),(R Z4920 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u88 Z1649 88),Z5408,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2767,(R Z6960 u94 94),Z2767,Z2767⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u20 20),(R (R Z4943 u76 76) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1813 u100 100),(R Z5523 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2814 63),Z7034,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1171,Z5077,Z1171,Z1171⟩,⟨(R u42 Z2143 42),(R (R Z5753 u100 100) u102 102),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3009,(R Z7296 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4240 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5214 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u42 Z2359 42),Z6264,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3208,(R (R (R Z7693 u34 34) u94 94) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z694,(R Z4749 u76 76),Z694,Z694⟩,⟨(R Z1494 u94 94),(R (R Z5312 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2597 49),Z6744,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z4985 u76 76),Z969,Z969⟩,⟨Z1912,(R Z5550 u100 100),Z1912,Z1912⟩,⟨(R Z2881 u24 24),(R (R Z7097 u34 34) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z287,Z3986,Z287,Z287⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5128 u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z5779 u100 100),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3057 127),Z7431,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4306,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1370,(R (R Z5235 u20 20) u84 84),Z1370,Z1370⟩,⟨(R (R Z2396 u102 102) u106 106),Z6462,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),(R (R Z7742 u34 34) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4783 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1512,Z5341,Z1512,Z1512⟩,⟨Z2668,(R Z6835 u94 94),Z2668,Z2668⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,(R (R Z5015 u76 76) u100 100),Z1070,Z1070⟩,⟨(R Z2002 u40 40),Z5658,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2902 104),(R Z7190 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4098 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,(R Z5155 u100 100),Z1280,Z1280⟩,⟨(R u44 Z2260 44),Z5865,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3112,(R (R (R Z7578 u34 34) u94 94) u98 98),Z3112,Z3112⟩⟩,⟨⟨Z573,Z4470,Z573,Z573⟩,⟨Z1397,(R (R (R Z5258 u20 20) u84 84) u100 100),Z1397,Z1397⟩,⟨(R u104 Z2495 104),(R (R Z6554 u34 34) u98 98),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z750 79),(R Z4867 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5377 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6913 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3496⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3800,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1100 u24 24),(R Z5056 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z5708 u100 100) u102 102),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u113 Z2952 113),(R (R (R (R Z7238 u34 34) u82 82) u94 94) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4178,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1298,(R (R Z5196 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2341,(R (R Z6131 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R Z7641 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4584 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1443 u76 76),(R (R (R Z5279 u20 20) u84 84) u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2535 113),Z6668,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5413,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2775,Z6979,Z2775,Z2775⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z4951 u76 76),Z935,Z935⟩,⟨(R u44 Z1826 44),(R Z5532 u100 100),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u127 Z2837 127),(R (R Z7042 u82 82) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z263,Z3878,Z263,Z263⟩,⟨(R u88 Z1212 88),Z5087,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R (R Z5758 u100 100) u102 102),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R Z3015 u106 106),(R (R Z7333 u34 34) u98 98),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4258,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5222 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2363,(R (R Z6311 u34 34) u98 98),Z2363,Z2363⟩,⟨Z3215,(R Z7701 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z702,(R Z4758 u100 100),Z702,Z702⟩,⟨Z1499,Z5316,Z1499,Z1499⟩,⟨(R u113 Z2621 113),(R Z6762 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R (R Z4992 u76 76) u100 100),Z1038,Z1038⟩,⟨(R Z1920 u102 102),(R Z5558 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7117,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4014 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1247,Z5136,Z1247,Z1247⟩,⟨(R u44 Z2247 44),(R Z5786 u100 100),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3068,(R Z7441 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R Z510 u106 106),Z4378,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1377,(R (R Z5243 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2401,(R (R (R Z6496 u34 34) u94 94) u98 98),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R (R Z7747 u34 34) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4803 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1516,Z5358,Z1516,Z1516⟩,⟨Z2684,(R (R Z6842 u34 34) u98 98),Z2684,Z2684⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,(R (R Z5019 u76 76) u100 100),Z1075,Z1075⟩,⟨(R u104 Z2009 104),Z5662,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,(R Z7198 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),(R Z4114 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1286,(R Z5161 u102 102),Z1286,Z1286⟩,⟨Z2295,Z5960,Z2295,Z2295⟩,⟨(R Z3120 u108 108),(R (R Z7588 u34 34) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z583 44),Z4498,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1404,(R (R Z5265 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R (R Z6559 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z759 15),(R Z4907 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5381 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2733 113),(R (R Z6922 u34 34) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3823,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1118 88),(R (R Z5060 u20 20) u84 84),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2109,(R Z5716 u100 100),Z2109,Z2109⟩,⟨(R u113 Z2958 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4194 u20 20) u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1302,(R (R Z5200 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2347,Z6156,Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R (R Z7646 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4646,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6713,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z810 u76 76),(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5422 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2788,(R Z6988 u94 94),Z2788,Z2788⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R (R Z4969 u76 76) u100 100),Z960,Z960⟩,⟨Z1871,Z5539,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z7050 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z271,Z3883,Z271,Z271⟩,⟨(R u88 Z1222 88),(R Z5105 u100 100),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2229,(R Z5763 u100 100),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R (R Z7354 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,Z4267,Z459,Z459⟩,⟨Z1350,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1350,Z1350⟩,⟨(R u42 Z2367 42),(R (R Z6409 u34 34) u98 98),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R Z3225 u94 94),(R Z7730 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z710,(R (R Z4772 u20 20) u84 84),Z710,Z710⟩,⟨Z1504,(R Z5330 u100 100),Z1504,Z1504⟩,⟨(R u113 Z2632 113),Z6791,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1048,(R (R Z5003 u76 76) u102 102),Z1048,Z1048⟩,⟨Z1933,Z5581,Z1933,Z1933⟩,⟨(R u104 Z2891 104),(R (R Z7129 u34 34) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z300,Z4046,Z300,Z300⟩,⟨Z1259,Z5144,Z1259,Z1259⟩,⟨(R u44 Z2252 44),(R Z5807 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3085 44),(R (R Z7450 u34 34) u98 98),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4422,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1387,(R (R (R Z5248 u20 20) u84 84) u100 100),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6535 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7758 u34 34) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4839 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1520,Z5367,Z1520,Z1520⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6847 u34 34) u98 98),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3464⟩⟩,⟨⟨⟨Z163,Z3763,Z163,Z163⟩,⟨Z1083,(R (R Z5027 u76 76) u102 102),Z1083,Z1083⟩,⟨(R u104 Z2064 104),(R Z5671 u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2927 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z364,Z4134,Z364,Z364⟩,⟨Z1290,Z5183,Z1290,Z1290⟩,⟨Z2326,Z6040,Z2326,Z2326⟩,⟨Z3124,(R (R Z7594 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),(R Z4518 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1413,(R (R (R Z5269 u20 20) u84 84) u100 100),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z763 15),(R (R Z4911 u76 76) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1628 u24 24),Z5391,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2744 113),Z6937,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1142,(R (R (R Z5064 u20 20) u84 84) u102 102),Z1142,Z1142⟩,⟨(R Z2131 u106 106),(R Z5724 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u42 Z2984 42),(R (R (R Z7253 u34 34) u82 82) u98 98),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z406,(R (R Z4210 u20 20) u84 84),Z406,Z406⟩,⟨Z1306,(R (R Z5205 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2351,(R (R Z6192 u82 82) u94 94),Z2351,Z2351⟩,⟨Z3186,(R (R Z7651 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z682,Z4714,Z682,Z682⟩,⟨Z1464,(R (R Z5291 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R Z6720 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,Z5510,Z1788,Z1788⟩,⟨(R Z2800 u102 102),(R (R Z6993 u34 34) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R Z4939 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1810,Z5519,Z1810,Z1810⟩,⟨(R Z2805 u102 102),(R (R Z7000 u34 34) u98 98),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R (R Z5072 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z5750,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨Z3002,(R Z7279 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4230 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1318,(R (R Z5211 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2356,(R (R Z6254 u34 34) u98 98),Z2356,Z2356⟩,⟨Z3198,(R (R (R Z7688 u34 34) u94 94) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z690,(R Z4737 u76 76),Z690,Z690⟩,⟨Z1491,(R (R Z5309 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u113 Z2572 113),Z6735,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R Z4977 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1896,(R Z5546 u100 100),Z1896,Z1896⟩,⟨Z2859,(R (R Z7072 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z281,(R Z3939 u102 102),Z281,Z281⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5115,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R Z2237 u108 108),(R Z5775 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7413 u34 34) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z480,Z4294,Z480,Z480⟩,⟨Z1364,(R (R Z5232 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2384,(R Z6450 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R (R Z7738 u34 34) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4780 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1509,Z5336,Z1509,Z1509⟩,⟨Z2645,(R (R Z6819 u34 34) u98 98),Z2645,Z2645⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1058,(R Z5011 u76 76),Z1058,Z1058⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z5621 u102 102),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u104 Z2899 104),(R (R Z7136 u34 34) u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4070 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1267,(R Z5151 u100 100),Z1267,Z1267⟩,⟨(R u44 (R u42 Z2257 42) 44),Z5858,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3106,Z7486,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z556 79),Z4458,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1393,(R (R Z5255 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2454,(R (R Z6546 u34 34) u98 98),Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R (R Z7767 u34 34) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4862 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5373 u100 100) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3793,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1094,(R Z5052 u76 76),Z1094,Z1094⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5703,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u113 Z2943 113),(R (R (R Z7228 u34 34) u82 82) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4154 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1295,(R (R Z5193 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2331,(R (R Z6064 u34 34) u98 98),Z2331,Z2331⟩,⟨(R u127 Z3151 127),Z7631,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4550,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1433,(R (R (R Z5275 u20 20) u84 84) u100 100),Z1433,Z1433⟩,⟨(R u113 Z2532 113),Z6608,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u88 Z1650 88),Z5409,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2768,(R (R Z6961 u34 34) u98 98),Z2768,Z2768⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z889,(R Z4946 u76 76),Z889,Z889⟩,⟨(R Z1814 u100 100),Z5526,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2815 63),Z7036,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1181,(R Z5078 u100 100),Z1181,Z1181⟩,⟨(R u42 Z2146 42),(R (R Z5755 u100 100) u102 102),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3012 u106 106),(R (R Z7297 u34 34) u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4242 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5218 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u42 Z2360 42),Z6272,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3209,(R (R (R Z7694 u34 34) u94 94) u98 98),Z3209,Z3209⟩⟩,⟨⟨Z695,(R (R Z4751 u20 20) u84 84),Z695,Z695⟩,⟨(R Z1495 u94 94),Z5313,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2598 49),(R Z6749 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z4987 u76 76),Z1023,Z1023⟩,⟨Z1913,(R Z5554 u102 102),Z1913,Z1913⟩,⟨(R (R Z2882 u24 24) u40 40),Z7104,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z290,Z3998,Z290,Z290⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5129 u102 102),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u44 (R u42 Z2244 42) 44),(R Z5783 u100 100),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3061 127),Z7432,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4310,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1371,(R (R Z5236 u20 20) u84 84),Z1371,Z1371⟩,⟨(R Z2398 u102 102),Z6486,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3241 63),(R (R Z7744 u34 34) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4788,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1513,Z5352,Z1513,Z1513⟩,⟨(R Z2670 u20 20),(R Z6837 u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1071,(R (R Z5016 u76 76) u100 100),Z1071,Z1071⟩,⟨(R u104 Z2004 104),Z5659,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2903 88),(R (R Z7191 u82 82) u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4100 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1282,(R Z5156 u100 100),Z1282,Z1282⟩,⟨(R u44 Z2261 44),Z5870,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3115,(R Z7585 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z579,(R Z4478 u102 102),Z579,Z579⟩,⟨Z1398,(R (R (R Z5259 u20 20) u84 84) u102 102),Z1398,Z1398⟩,⟨(R Z2503 u108 108),(R (R Z6555 u34 34) u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z751 79),Z4894,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5378 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2727 113),(R Z6914 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3498⟩⟩,⟨⟨⟨Z194,Z3810,Z194,Z194⟩,⟨(R u88 Z1105 88),(R (R Z5057 u20 20) u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u42 Z2084 42),(R Z5709 u100 100),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2953 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4182,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1299,(R (R Z5197 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2343,(R (R Z6132 u34 34) u98 98),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z7642 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4630,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5280 u20 20) u84 84) u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2536 113),Z6672,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5414,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2776,Z6980,Z2776,Z2776⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),(R (R Z4956 u76 76) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1827 44),(R Z5533 u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u127 Z2840 127),(R (R (R Z7043 u34 34) u82 82) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z267,Z3879,Z267,Z267⟩,⟨(R u88 Z1216 88),Z5102,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u42 Z2155 42),(R (R Z5759 u100 100) u102 102),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3016 u106 106),(R (R (R Z7343 u34 34) u94 94) u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4259,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R (R Z5223 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2364,(R (R Z6312 u34 34) u98 98),Z2364,Z2364⟩,⟨Z3217,(R Z7710 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z704,(R (R Z4768 u20 20) u84 84),Z704,Z704⟩,⟨Z1501,Z5327,Z1501,Z1501⟩,⟨(R u113 Z2622 113),(R Z6768 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z4998 u76 76),Z1044,Z1044⟩,⟨(R Z1922 u102 102),Z5573,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2886,(R (R (R Z7118 u34 34) u94 94) u98 98),Z2886,Z2886⟩⟩,⟨⟨(R Z297 u102 102),Z4018,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1248,(R Z5138 u100 100),Z1248,Z1248⟩,⟨(R u44 Z2248 44),(R Z5787 u100 100),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3071,(R Z7442 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4406,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1381,(R (R Z5245 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6527 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7755 u34 34) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4815,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1517,Z5359,Z1517,Z1517⟩,⟨(R Z2694 u100 100),(R (R Z6844 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3460⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨Z1076,(R (R Z5020 u76 76) u100 100),Z1076,Z1076⟩,⟨(R u104 Z2010 104),(R (R Z5663 u100 100) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2920 49),(R Z7199 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4116 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R Z5163 u102 102),Z1287,Z1287⟩,⟨Z2300,(R (R Z5990 u34 34) u98 98),Z2300,Z2300⟩,⟨(R Z3121 u108 108),(R (R Z7589 u34 34) u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u44 Z585 44),Z4502,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1406,(R (R Z5266 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R (R Z6560 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z760 15),(R Z4908 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1606,(R Z5385 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2738 113),Z6934,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3826,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5061 u20 20) u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2121,(R Z5721 u102 102),Z2121,Z2121⟩,⟨Z2961,(R (R (R Z7248 u34 34) u82 82) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4198 u20 20) u84 84),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1303,(R (R Z5202 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2348,Z6164,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R (R Z7648 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4678,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1452,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1452,Z1452⟩,⟨Z2541,(R Z6714 u82 82),Z2541,Z2541⟩,Z3317⟩,⟨⟨Z811,(R (R (R Z4929 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨Z2790,(R Z6989 u94 94),Z2790,Z2790⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R Z4970 u76 76) u102 102),Z961,Z961⟩,⟨Z1873,Z5540,Z1873,Z1873⟩,⟨(R u127 Z2849 127),(R Z7052 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z272,Z3884,Z272,Z272⟩,⟨(R u88 Z1223 88),(R Z5106 u102 102),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2230,(R Z5764 u100 100),Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z7356 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,Z4270,Z471,Z471⟩,⟨Z1351,(R (R Z5227 u20 20) u84 84),Z1351,Z1351⟩,⟨Z2368,(R (R Z6410 u34 34) u98 98),Z2368,Z2368⟩,⟨(R Z3226 u94 94),(R Z7731 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z712,(R (R Z4773 u20 20) u84 84),Z712,Z712⟩,⟨Z1505,(R Z5331 u102 102),Z1505,Z1505⟩,⟨(R u113 Z2633 113),(R Z6807 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1051,(R Z5006 u76 76),Z1051,Z1051⟩,⟨Z1934,Z5583,Z1934,Z1934⟩,⟨(R u88 Z2892 88),(R (R Z7131 u34 34) u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4050 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1260,Z5146,Z1260,Z1260⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z5810 u102 102),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R u44 Z3087 44),(R (R Z7451 u34 34) u98 98),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4426,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1388,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6536 u34 34) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7763 u34 34) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4855,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1521,Z5368,Z1521,Z1521⟩,⟨(R (R Z2698 u84 84) u100 100),Z6861,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3465⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3764,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1084,(R Z5043 u76 76),Z1084,Z1084⟩,⟨(R u104 Z2065 104),(R Z5676 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2929 49),(R (R (R Z7217 u34 34) u82 82) u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4138,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1291,Z5186,Z1291,Z1291⟩,⟨Z2327,Z6054,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R Z7595 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4522,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1418 u20 20),(R (R (R Z5271 u20 20) u84 84) u100 100),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2528 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z764 15),(R (R Z4912 u76 76) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1629,Z5392,Z1629,Z1629⟩,⟨(R u113 Z2745 113),Z6942,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R (R Z5065 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),Z5739,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2987,(R (R (R Z7254 u34 34) u82 82) u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4212 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R (R Z5206 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2352,(R (R (R Z6194 u34 34) u82 82) u98 98),Z2352,Z2352⟩,⟨Z3190,Z7664,Z3190,Z3190⟩⟩,⟨⟨Z683,Z4722,Z683,Z683⟩,⟨Z1465,(R (R Z5299 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u49 Z2548 49),(R (R Z6721 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,(R Z5511 u100 100),Z1789,Z1789⟩,⟨Z2801,(R (R Z6995 u34 34) u98 98),Z2801,Z2801⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z886 u20 20),(R Z4941 u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1811,Z5521,Z1811,Z1811⟩,⟨Z2806,Z7007,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),Z5074,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5751,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨Z3004,(R Z7288 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4234 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1324,(R (R (R Z5212 u20 20) u84 84) u100 100),Z1324,Z1324⟩,⟨Z2357,(R (R Z6255 u34 34) u98 98),Z2357,Z2357⟩,⟨Z3200,(R (R (R Z7689 u34 34) u94 94) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z691,(R Z4740 u76 76),Z691,Z691⟩,⟨Z1492,(R (R Z5310 u20 20) u84 84),Z1492,Z1492⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6737 u94 94),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4978 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R Z5547 u100 100),Z1897,Z1897⟩,⟨Z2860,Z7095,Z2860,Z2860⟩⟩,⟨⟨Z284,Z3978,Z284,Z284⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5116,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2238 u108 108),(R Z5777 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3051 127),(R Z7423 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z491,Z4298,Z491,Z491⟩,⟨Z1366,(R (R Z5233 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2390,(R (R Z6454 u34 34) u98 98),Z2390,Z2390⟩,⟨(R u63 Z3235 63),(R (R Z7739 u34 34) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4781 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1510,Z5339,Z1510,Z1510⟩,⟨Z2647,Z6826,Z2647,Z2647⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R (R (R Z5012 u76 76) u100 100) u102 102),Z1064,Z1064⟩,⟨Z1977,(R Z5653 u100 100),Z1977,Z1977⟩,⟨(R u88 Z2900 88),Z7170,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4078 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1268,(R Z5152 u100 100),Z1268,Z1268⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5859,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3108,(R Z7567 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),Z4462,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1394,(R (R Z5256 u20 20) u84 84),Z1394,Z1394⟩,⟨(R Z2478 u40 40),(R (R Z6547 u34 34) u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),(R (R Z7768 u34 34) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4863 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5374 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2713 49),(R (R (R Z6907 u34 34) u82 82) u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3493⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3794,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1095,(R Z5053 u76 76),Z1095,Z1095⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5704,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u113 Z2946 113),(R Z7236 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4158,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1296,(R (R Z5194 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2338,Z6108,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R (R (R Z7633 u34 34) u94 94) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4568 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5276 u20 20) u84 84) u100 100),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2533 113),Z6660,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1655 u94 94),Z5411,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2769,(R Z6971 u94 94),Z2769,Z2769⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z4948 u76 76),Z917,Z917⟩,⟨(R Z1815 u100 100),Z5528,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7040 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨(R u88 Z1210 88),Z5084,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R (R Z5756 u100 100) u102 102),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3013,(R Z7321 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4246 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5220 u20 20) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u42 Z2361 42),Z6288,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3211,(R (R (R Z7695 u34 34) u94 94) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z696,Z4754,Z696,Z696⟩,⟨(R Z1496 u94 94),Z5314,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2609 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z4989 u76 76),Z1025,Z1025⟩,⟨(R Z1918 u102 102),(R Z5555 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7107 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z294,Z4002,Z294,Z294⟩,⟨Z1235,Z5132,Z1235,Z1235⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z5784 u100 100),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3062 127),(R (R (R Z7434 u34 34) u94 94) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4370,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1375,(R (R (R Z5237 u20 20) u84 84) u100 100),Z1375,Z1375⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R (R Z6494 u34 34) u94 94) u98 98),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3244 63),(R (R Z7745 u34 34) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4789 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1514,(R Z5353 u100 100),Z1514,Z1514⟩,⟨(R Z2671 u20 20),(R (R Z6839 u34 34) u98 98),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1072,(R (R Z5017 u76 76) u100 100),Z1072,Z1072⟩,⟨(R u104 Z2006 104),Z5660,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R (R Z7192 u34 34) u82 82) u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4106 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1283,(R Z5159 u102 102),Z1283,Z1283⟩,⟨(R u44 Z2262 44),Z5882,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3118 u108 108),(R Z7586 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u44 Z580 44),Z4482,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1400,(R (R Z5260 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u49 Z2510 49),(R (R Z6556 u34 34) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5379 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6915 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3813,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1106 88),(R (R Z5058 u20 20) u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2095,(R Z5713 u100 100),Z2095,Z2095⟩,⟨(R u113 Z2955 113),(R (R Z7245 u82 82) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4190 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1300,(R (R (R Z5198 u20 20) u84 84) u100 100),Z1300,Z1300⟩,⟨Z2344,Z6136,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R (R Z7643 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4638,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5281 u20 20) u84 84) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),Z6700,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5417,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2778,Z6981,Z2778,Z2778⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z4966 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,Z5536,Z1828,Z1828⟩,⟨(R u127 Z2841 127),(R Z7047 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z268,Z3880,Z268,Z268⟩,⟨(R u88 Z1217 88),Z5103,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2189,(R (R Z5760 u100 100) u102 102),Z2189,Z2189⟩,⟨(R Z3017 u106 106),(R Z7351 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4262,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R (R Z5224 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u42 Z2365 42),Z6344,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3220,(R Z7727 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z706,(R (R Z4770 u20 20) u84 84),Z706,Z706⟩,⟨Z1502,Z5328,Z1502,Z1502⟩,⟨(R u113 Z2623 113),(R Z6782 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3684,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1045,(R Z5001 u76 76),Z1045,Z1045⟩,⟨Z1923,Z5574,Z1923,Z1923⟩,⟨(R u104 Z2888 104),(R Z7125 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z298 u102 102),Z4030,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1256,(R Z5139 u102 102),Z1256,Z1256⟩,⟨(R u44 Z2249 44),(R Z5803 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u44 Z3079 44),(R (R Z7444 u34 34) u98 98),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z512,Z4410,Z512,Z512⟩,⟨Z1382,(R (R Z5246 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6528 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7756 u34 34) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4816 u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1518,Z5362,Z1518,Z1518⟩,⟨(R Z2695 u84 84),(R (R Z6845 u34 34) u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3462⟩⟩,⟨⟨⟨Z159,Z3761,Z159,Z159⟩,⟨Z1081,(R (R Z5024 u76 76) u102 102),Z1081,Z1081⟩,⟨(R u104 Z2013 104),(R Z5666 u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2921 49),(R Z7200 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,(R (R Z4122 u20 20) u84 84),Z349,Z349⟩,⟨Z1288,(R Z5164 u102 102),Z1288,Z1288⟩,⟨Z2318,(R (R Z5991 u34 34) u98 98),Z2318,Z2318⟩,⟨(R Z3122 u108 108),(R (R Z7591 u34 34) u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z586,Z4506,Z586,Z586⟩,⟨Z1407,(R (R Z5267 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u113 Z2525 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z761 15),(R Z4909 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1619,(R Z5386 u102 102),Z1619,Z1619⟩,⟨(R u113 Z2739 113),(R Z6935 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3827,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z5062 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2122,(R Z5722 u102 102),Z2122,Z2122⟩,⟨Z2965,(R (R (R Z7249 u34 34) u82 82) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4202 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1304,(R (R Z5203 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u42 Z2349 42),Z6168,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3175,(R (R Z7649 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z669,Z4686,Z669,Z669⟩,⟨Z1455,(R (R Z5288 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u49 Z2542 49),Z6716,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1786,(R (R Z5464 u100 100) u102 102),Z1786,Z1786⟩,⟨Z2794,(R Z6990 u94 94),Z2794,Z2794⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,(R Z4973 u76 76),Z962,Z962⟩,⟨Z1892,Z5541,Z1892,Z1892⟩,⟨(R u127 Z2850 127),(R Z7057 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z273,Z3885,Z273,Z273⟩,⟨(R u88 Z1224 88),Z5109,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2231,(R Z5766 u100 100),Z2231,Z2231⟩,⟨(R u63 Z3037 63),(R (R Z7359 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4278 u102 102),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1355,(R (R Z5229 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2372,(R (R Z6411 u34 34) u98 98),Z2372,Z2372⟩,⟨(R Z3227 u94 94),(R (R Z7733 u34 34) u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z715,(R (R (R Z4774 u20 20) u84 84) u100 100),Z715,Z715⟩,⟨Z1506,Z5332,Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R (R Z6808 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3706,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1052,(R Z5008 u76 76),Z1052,Z1052⟩,⟨Z1944,Z5587,Z1944,Z1944⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7133 u34 34) u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1262,Z5147,Z1262,Z1262⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z5811 u102 102),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u44 Z3091 44),(R (R Z7452 u34 34) u98 98),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4434 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1389,(R (R Z5250 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6538 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7764 u34 34) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4857,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1522,Z5369,Z1522,Z1522⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6891 u34 34) u98 98),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3467⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3765,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1085,(R Z5045 u76 76),Z1085,Z1085⟩,⟨(R u104 Z2066 104),(R Z5678 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2930 49),(R Z7224 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4142,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1292,Z5188,Z1292,Z1292⟩,⟨Z2328,(R Z6059 u94 94),Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R (R Z7596 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4534,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1421,(R (R (R Z5272 u20 20) u84 84) u100 100),Z1421,Z1421⟩,⟨(R u113 Z2529 113),(R (R Z6567 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z765 15),(R Z4917 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1630 u24 24),Z5404,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2750,Z6943,Z2750,Z2750⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3832,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R (R Z5068 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),Z5744,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2992,(R (R (R Z7255 u34 34) u82 82) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4215 u20 20) u84 84) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1308,(R (R Z5207 u20 20) u84 84),Z1308,Z1308⟩,⟨(R u42 Z2353 42),(R (R (R Z6195 u34 34) u82 82) u98 98),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3192,Z7682,Z3192,Z3192⟩⟩,⟨⟨Z685,Z4726,Z685,Z685⟩,⟨Z1470,(R (R Z5303 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u49 Z2550 49),Z6727,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,(R Z5512 u102 102),Z1791,Z1791⟩,⟨(R Z2802 u102 102),(R (R Z6997 u34 34) u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3604,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R Z4942 u76 76) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1812 u100 100),(R Z5522 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2808 63),Z7032,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),Z5076,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2142 42),Z5752,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3006,(R Z7290 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4238 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R (R (R Z5213 u20 20) u84 84) u102 102),Z1330,Z1330⟩,⟨Z2358,(R (R Z6256 u34 34) u98 98),Z2358,Z2358⟩,⟨Z3201,(R (R (R Z7691 u34 34) u94 94) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z693,(R (R Z4741 u76 76) u100 100),Z693,Z693⟩,⟨Z1493,(R (R Z5311 u20 20) u84 84),Z1493,Z1493⟩,⟨Z2594,(R (R Z6738 u34 34) u98 98),Z2594,Z2594⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z4980 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R Z5548 u100 100),Z1911,Z1911⟩,⟨Z2870,(R Z7096 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z285,(R (R Z3982 u20 20) u84 84),Z285,Z285⟩,⟨(R u88 Z1232 88),Z5127,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2240 u108 108),(R Z5778 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z7424 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z502,Z4302,Z502,Z502⟩,⟨Z1369,(R (R Z5234 u20 20) u84 84),Z1369,Z1369⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6455 u34 34) u98 98),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),(R (R Z7740 u34 34) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4782 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1511,Z5340,Z1511,Z1511⟩,⟨Z2664,(R (R (R Z6829 u34 34) u94 94) u98 98),Z2664,Z2664⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,(R (R Z5013 u76 76) u100 100),Z1065,Z1065⟩,⟨(R Z2001 u40 40),Z5657,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7177 u82 82) u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4084 u76 76) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R Z5153 u100 100),Z1273,Z1273⟩,⟨(R u44 Z2259 44),Z5863,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3110,Z7577,Z3110,Z3110⟩⟩,⟨⟨(R Z562 u76 76),Z4466,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1395,(R (R Z5257 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u104 Z2494 104),(R (R Z6548 u34 34) u98 98),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3260 127),Z7852,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4866 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5376 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2718 49),(R Z6908 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3495⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3799,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1096,(R Z5054 u76 76),Z1096,Z1096⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5707,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2947 113),(R Z7237 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4174,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1297,(R (R Z5195 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2340,(R (R Z6130 u34 34) u98 98),Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R Z7640 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4574 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1442 u84 84),(R (R (R Z5277 u20 20) u84 84) u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2534 113),Z6667,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2773,(R (R Z6972 u34 34) u98 98),Z2773,Z2773⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R Z4950 u76 76),Z934,Z934⟩,⟨Z1817,Z5531,Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z7041 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨(R u88 Z1211 88),Z5086,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R (R Z5757 u100 100) u102 102),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R Z3014 u106 106),(R (R Z7322 u34 34) u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4250 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5221 u20 20) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2362,(R (R Z6310 u34 34) u98 98),Z2362,Z2362⟩,⟨Z3214,(R (R (R Z7696 u34 34) u94 94) u98 98),Z3214,Z3214⟩⟩,⟨⟨Z697,Z4757,Z697,Z697⟩,⟨(R Z1497 u94 94),Z5315,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2610 49),(R (R (R Z6754 u34 34) u82 82) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1037,(R Z4991 u76 76),Z1037,Z1037⟩,⟨(R Z1919 u102 102),(R Z5556 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7108 u34 34) u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z295 u102 102),Z4006,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1236,Z5134,Z1236,Z1236⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z5785 u100 100),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3063 127),(R Z7440 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4374,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1376,(R (R (R Z5238 u20 20) u84 84) u102 102),Z1376,Z1376⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R (R Z6495 u34 34) u94 94) u98 98),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7746 u34 34) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4794,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1515,(R Z5354 u102 102),Z1515,Z1515⟩,⟨Z2678,(R (R Z6840 u34 34) u98 98),Z2678,Z2678⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1074,(R (R Z5018 u76 76) u100 100),Z1074,Z1074⟩,⟨(R u104 Z2007 104),Z5661,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7193 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4110 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1285,(R Z5160 u102 102),Z1285,Z1285⟩,⟨(R u44 Z2267 44),(R (R Z5915 u34 34) u98 98),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3119,(R Z7587 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u44 Z581 44),Z4494,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1401,(R (R Z5264 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R (R Z6558 u34 34) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z757 79),(R Z4905 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5380 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2732 113),(R Z6921 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3816,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1112,(R (R Z5059 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2099,(R Z5715 u100 100),Z2099,Z2099⟩,⟨(R u113 Z2956 113),(R (R Z7246 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4192 u20 20) u84 84),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1301,(R (R (R Z5199 u20 20) u84 84) u102 102),Z1301,Z1301⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R (R Z7644 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4642,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z5282 u20 20) u84 84) u102 102),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2538 113),Z6712,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z794 79),(R (R (R (R Z4927 u20 20) u76 76) u84 84) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5421 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,(R (R (R Z6982 u34 34) u94 94) u98 98),Z2781,Z2781⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z4968 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 Z1838 44),Z5538,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u127 Z2846 127),(R Z7049 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨(R u88 Z1218 88),Z5104,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u44 Z2191 44),(R Z5762 u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3018,(R (R Z7353 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4266,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,(R (R (R Z5225 u20 20) u84 84) u100 100),Z1349,Z1349⟩,⟨(R u42 Z2366 42),Z6402,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3224,(R Z7728 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z708,(R (R Z4771 u20 20) u84 84),Z708,Z708⟩,⟨Z1503,Z5329,Z1503,Z1503⟩,⟨(R u113 Z2624 113),(R (R Z6783 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3686,Z88,Z88⟩,⟨Z1046,(R (R Z5002 u76 76) u100 100),Z1046,Z1046⟩,⟨Z1932,Z5577,Z1932,Z1932⟩,⟨(R u88 Z2889 88),(R Z7127 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z299 u102 102),Z4038,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1257,Z5142,Z1257,Z1257⟩,⟨(R u44 Z2251 44),(R Z5805 u102 102),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3080,(R (R Z7445 u34 34) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z518 15),Z4418,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1383,(R (R Z5247 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6534 u34 34) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7757 u34 34) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4822,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1519,(R Z5363 u100 100),Z1519,Z1519⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6846 u34 34) u98 98),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3463⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1082,(R (R Z5025 u76 76) u102 102),Z1082,Z1082⟩,⟨Z2029,(R Z5670 u100 100),Z2029,Z2029⟩,⟨(R u49 Z2926 49),(R Z7215 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,⟨Z1289,Z5179,Z1289,Z1289⟩,⟨Z2319,(R (R Z5992 u34 34) u98 98),Z2319,Z2319⟩,⟨(R Z3123 u108 108),(R (R Z7593 u34 34) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨Z1410,(R (R (R (R Z5268 u20 20) u84 84) u100 100) u102 102),Z1410,Z1410⟩,⟨(R u113 Z2526 113),(R (R Z6563 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z762 15),(R Z4910 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1627 u24 24),(R Z5388 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2743 113),(R (R Z6936 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,(R (R (R Z5063 u20 20) u84 84) u100 100),Z1141,Z1141⟩,⟨(R Z2130 u106 106),(R Z5723 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u42 Z2977 42),(R (R (R Z7251 u34 34) u82 82) u98 98),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4206 u20 20) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1305,(R (R Z5204 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2350,(R Z6186 u82 82),Z2350,Z2350⟩,⟨Z3177,(R (R Z7650 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨Z671,Z4688,Z671,Z671⟩,⟨Z1456,(R (R Z5290 u20 20) u84 84),Z1456,Z1456⟩,⟨(R u49 Z2545 49),Z6719,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1787,(R Z5465 u100 100),Z1787,Z1787⟩,⟨Z2797,(R (R Z6992 u34 34) u98 98),Z2797,Z2797⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z963,(R Z4975 u76 76),Z963,Z963⟩,⟨Z1893,(R (R Z5542 u100 100) u102 102),Z1893,Z1893⟩,⟨(R u127 Z2852 127),Z7062,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,Z3886,Z275,Z275⟩,⟨(R u88 Z1228 88),Z5111,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2235,(R Z5767 u100 100),Z2235,Z2235⟩,⟨(R u127 Z3045 127),(R (R Z7360 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u42 Z475 42),Z4282,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1356,(R (R Z5230 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2377,(R (R Z6412 u34 34) u98 98),Z2377,Z2377⟩,⟨(R Z3228 u94 94),(R (R Z7735 u34 34) u98 98),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4775 u20 20) u84 84) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1507,Z5334,Z1507,Z1507⟩,⟨(R u113 Z2635 113),Z6817,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3730,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1053,(R Z5009 u76 76),Z1053,Z1053⟩,⟨(R (R Z1946 u34 34) u40 40),Z5597,(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R u104 Z2897 104),(R (R Z7134 u34 34) u98 98),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4058 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1264,(R (R Z5148 u100 100) u102 102),Z1264,Z1264⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z5812 u102 102),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3099,Z7459,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),Z4438,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1390,(R (R Z5253 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6539 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7765 u34 34) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4859 u100 100) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1525,Z5371,Z1525,Z1525⟩,⟨Z2700,(R Z6902 u82 82),Z2700,Z2700⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3767,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1086,(R Z5046 u76 76),Z1086,Z1086⟩,⟨(R u104 Z2076 104),(R Z5679 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2932 49),(R Z7226 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4146,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1293,Z5189,Z1293,Z1293⟩,⟨Z2329,(R (R Z6062 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u63 Z3137 63),Z7604,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4538,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1424,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1424,Z1424⟩,⟨(R u113 Z2530 113),(R (R Z6568 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z766 15),(R Z4919 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1631 u24 24),Z5406,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2753,Z6944,Z2753,Z2753⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R (R Z5069 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,Z5747,Z2135,Z2135⟩,⟨Z2995,(R (R (R Z7256 u34 34) u82 82) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4218 u20 20) u84 84) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1311,(R (R Z5208 u20 20) u84 84),Z1311,Z1311⟩,⟨(R u42 Z2354 42),(R (R (R Z6196 u34 34) u82 82) u98 98),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3195,Z7685,Z3195,Z3195⟩⟩,⟨⟨Z688,(R Z4733 u76 76),Z688,Z688⟩,⟨Z1471,(R (R Z5305 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u113 Z2568 113),Z6729,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5515,Z1808,Z1808⟩,⟨(R Z2803 u102 102),(R (R Z6998 u34 34) u98 98),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29306 ok29306)
