import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s28751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309923) (lf 9002920932959310135346) (lf 90117)) (node (lf 2214830105) (lf 7084306414808068325404) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 118760074739724) (lf 118211393151111) (lf 118211393151111)) (node (lf 16913465589) (lf 7674674271766769500168) (lf 16913465589) (lf 16913465589))) (node (node (lf 92368171745412) (lf 1135014318951071772) (lf 990899677409542212) (lf 92368171745412)) (node (lf 1548459) (lf 113260972589096) (lf 1548459) (lf 1548459)) (node (lf 14027448465) (lf 936842187357421610) (lf 14027448465) (lf 14027448465)) (node (lf 139105067245789) (lf 828739304498331660) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 114909770817677) (lf 1080943082922508304) (lf 114909770817677) (lf 114909770817677)) (node (lf 65424767508531) (lf 688180) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029609626) (lf 909830485197799484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 9002893894868871446548) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957988797898440714) (lf 131951059927056) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227823600260169882) (lf 131956025983066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 134154915053663) (lf 7181262891) (lf 7181262891)) (node (lf 3506485) (lf 945853783786012720) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3252619) (lf 972885284000137272) (lf 1597587)) (node (lf 30239724216359) (lf 100066027552796) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328513094792527882) (lf 860288693830090772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2039929) (lf 972885280778911752) (lf 2039929) (lf 2039929))) (node (node (lf 7453250302387237781643) (lf 13086916660) (lf 120960775454812) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 11677368366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 981902380672499858) (lf 111063492804656) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056863) (lf 9002758786880050085908) (lf 1056863) (lf 1056863))) (node (node (lf 14161207443) (lf 7084306408210998558736) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 936856481008582724) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 9003001981259928535060) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569877) (lf 927833887449874456) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091067) (lf 1004384089891045384) (lf 16980091067) (lf 16980091067)) (node (lf 16175194343) (lf 6567707497755597504520) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 936852081955274800) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1220741) (lf 3539325) (lf 990910677626093624) (lf 1220741)) (node (lf 1035923583082487942) (lf 136349911810076) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832771269) (lf 118757188689940) (lf 14832771269) (lf 14832771269)) (node (lf 16712114361) (lf 9003001974662858768392) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286285) (lf 1116999922454822970) (lf 1286285) (lf 1286285)) (node (lf 30240126951443) (lf 9150449847353957941294) (lf 30240126951443) (lf 30240126951443)) (node (lf 12617996332616565440534) (lf 1004406082942500914) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056383) (lf 81371108605972) (lf 2056383) (lf 2056383))) (node (node (lf 83418980840614172431630340) (lf 864770297587728400) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638497305) (lf 136351925076026) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990851) (lf 118760544133190) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 972885282792177702) (lf 3359007) (lf 3359007))) (node (node (lf 6936696433977169445004) (lf 5637570584) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 936823495659749384) (lf 1581121) (lf 1581121)) (node (lf 13577380161132188794928) (lf 7231871349203642138632) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3539273) (lf 108858899480624) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355901063) (lf 1080971122617221136) (lf 7453376426261984362564) (lf 13355901063)) (node (lf 11342766217) (lf 7084369471799921393704) (lf 11342766217) (lf 11342766217)) (node (lf 131405666967751) (lf 882796792805621798) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250171) (lf 846753699786522636) (lf 16846250171) (lf 16846250171))) (node (node (lf 7600842263877932630150) (lf 1135026965952036954) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 100061195714612) (lf 31339638579221) (lf 31339638579221)) (node (lf 16644776150) (lf 945857083193573432) (lf 16644776150) (lf 16644776150)) (node (lf 17249018097) (lf 828743702544842772) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429905047) (lf 9297996761853464100880) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261800) (lf 13825114190) (lf 136352328261800) (lf 136352328261800)) (node (lf 16577781927) (lf 122610043715664) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 828755797172748330) (lf 3326251) (lf 3326251))) (node (node (lf 1319067) (lf 12885426200) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 747674510333100044) (lf 680003) (lf 680003)) (node (lf 16846315699) (lf 909801896485978120) (lf 16846315699) (lf 16846315699)) (node (lf 3359063) (lf 14496399408) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3260781) (lf 9003001997752602951730) (lf 155655)) (node (lf 4362346521) (lf 783712100559470620) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575395639430) (lf 76973062479884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121147479) (lf 828737105475076104) (lf 8121147479) (lf 8121147479))) (node (node (lf 1006739467) (lf 963877533915988008) (lf 972891882009526342) (lf 1006739467)) (node (lf 12617859212) (lf 117659019165736) (lf 12617859212) (lf 12617859212)) (node (lf 50033618231379) (lf 122610043404330) (lf 50033618231379) (lf 50033618231379)) (node (lf 141304224719037) (lf 7674728317161321299980) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 936836693155233932) (lf 6420169578360718196752) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 65424633258023) (lf 14630469684) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 118759873044540) (lf 51133398294557) (lf 51133398294557)) (node (lf 3195149) (lf 9002902902068126203924) (lf 3195149) (lf 3195149))) (node (node (lf 14698127515) (lf 9298239956233342550032) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 136355548954736) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250155) (lf 134148204101727) (lf 16846250155) (lf 16846250155)) (node (lf 3506487) (lf 1098976173398310960) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 7453376419664914595896) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 8855274910680699322396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772278987) (lf 846758100181942292) (lf 15772278987) (lf 15772278987)) (node (lf 1693419988264583224) (lf 972886380290555912) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 9887580933094851559428) (lf 138551552344116) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695688745) (lf 7084369475098456277038) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995625029) (lf 14497079344) (lf 51132995625029) (lf 51132995625029)) (node (lf 974959) (lf 972870987932844052) (lf 974959) (lf 974959))) (node (node (lf 7748434236364146507923) (lf 9297915697060171284496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 138550679928886) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 3408153) (lf 801731996492890150) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280076) (lf 1116985074618007576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 860285394489851912) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040943791) (lf 7305577260705321746440) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 103361341259824) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1098979471933669432) (lf 1006706695)) (node (lf 31339370061863) (lf 6715398561528040243240) (lf 31339370061863) (lf 31339370061863)) (node (lf 120960239354052) (lf 81371108990996) (lf 120960239354052) (lf 120960239354052)) (node (lf 16711884985) (lf 7231790286609372577804) (lf 16711884985) (lf 16711884985))) (node (node (lf 3154255887) (lf 963883583041880142) (lf 3154255887) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 11677630510) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415315) (lf 936846585403932722) (lf 135804250415315) (lf 135804250415315)) (node (lf 1958111) (lf 7305712375291212873748) (lf 1958111) (lf 1958111))) (node (node (lf 10470203538) (lf 1080943082922737680) (lf 10470203538) (lf 10470203538)) (node (lf 66524816023593) (lf 9150512907644345892928) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852564549) (lf 108858899685446) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 118758396756006) (lf 3162407) (lf 3162407))) (node (node (lf 8117414155484147122316) (lf 131948911951896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288176160) (lf 118756383383560) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990771) (lf 6789167505832317108232) (lf 1990771) (lf 1990771)) (node (lf 3293515) (lf 111057922768944) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13745036271623) (lf 107215269134360) (lf 9002902928456405270596) (lf 13745036271623)) (node (lf 12416524425) (lf 9297978760649094119464) (lf 12416524425) (lf 12416524425)) (node (lf 131405532684431) (lf 122610043371558) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727732084845) (lf 118756651433996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143082815497) (lf 1135039060579942512) (lf 18143082815497) (lf 18143082815497)) (node (lf 64324987412501) (lf 1116992771199516724) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 990893079467360312) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162371) (lf 7453331363877431509012) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 105562780467216) (lf 31337759285257) (lf 31337759285257)) (node (lf 94902964506261946789871642) (lf 136353267253326) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711999657) (lf 118761350226002) (lf 16711999657) (lf 16711999657)) (node (lf 3457327) (lf 882798992701292586) (lf 3457327) (lf 3457327))) (node (node (lf 1826977) (lf 13825064984) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 1004400582834143244) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 990866690986606600) (lf 68727597867093) (lf 68727597867093)) (node (lf 3359067) (lf 134148204101680) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 7674692312553558081592) (lf 1138821)) (node (lf 12953329809) (lf 9150368772665060474908) (lf 12953329809) (lf 12953329809)) (node (lf 5436399625) (lf 1004393986301149204) (lf 5436399625) (lf 5436399625)) (node (lf 16712130791) (lf 7453331357280361742344) (lf 16712130791) (lf 16712130791))) (node (node (lf 2885804043) (lf 963877534318641198) (lf 118760544239686) (lf 2885804043)) (node (lf 61026049810471) (lf 136350717116456) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 105015306240048) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153060609606975676) (lf 9002893890470824935436) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3422724115) (lf 702640712344371216) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1135039055815114804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846287716380) (lf 103361341546556) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3375377) (lf 972891878654083092) (lf 3375377) (lf 3375377))) (node (node (lf 14698111115) (lf 864776894657298456) (lf 14698111115) (lf 14698111115)) (node (lf 35738221977629) (lf 12818571312) (lf 35738221977629) (lf 35738221977629)) (node (lf 1639378441600868458) (lf 6936606350433440595976) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359035) (lf 909828284765110320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 9002902921859335503928) (lf 4630683653)) (node (lf 96218610196615) (lf 8855301932278463594524) (lf 96218610196615) (lf 96218610196615)) (node (lf 129207314800843) (lf 1004410478975811604) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905775554777) (lf 972891877848776712) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1206980094371930116) (lf 963877534855512118) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737416572945) (lf 7084387489496965791790) (lf 35737416572945) (lf 35737416572945)) (node (lf 46734814781461) (lf 120952655151152) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105595) (lf 846758097833033748) (lf 2105595) (lf 2105595))) (node (node (lf 46731190509587) (lf 7084333429808762830864) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558553) (lf 8855301948771138011194) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 1004423676336767044) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 118758396264486) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230805) (lf 864786790262095896) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 1004403881100640264) (lf 532543) (lf 532543)) (node (lf 8855513644349823500462) (lf 972858892499451912) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227973) (lf 936856480001851440) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4765048839) (lf 107214597963811) (lf 8117450201319434911804) (lf 4765048839)) (node (lf 10920724719606218145800) (lf 95668786282536) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 120959836651660) (lf 105014500917286) (lf 120959836651660) (lf 120959836651660)) (node (lf 8255135803) (lf 8117234002149041668108) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 688163) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 131953073193006) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 105015306715186) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067569) (lf 6936804515414115024916) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 94300641405253634983526424) (lf 1135012667535818816) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6912794663) (lf 945866978798223434) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 936842186350526506) (lf 3309863) (lf 3309863))) (node (node (lf 778273) (lf 100061195714584) (lf 778273) (lf 778273)) (node (lf 1153027620231151800) (lf 105012488142856) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7718199347) (lf 7674611221371986198536) (lf 7718199347) (lf 7718199347)) (node (lf 3457359) (lf 990906273405468720) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1677860873) (lf 136352529055768) (lf 936856481880997956) (lf 1677860873)) (node (lf 10994736874783047434250) (lf 102265856147496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125265038) (lf 1099000915765919782) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329366077) (lf 9002812825677532119052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 44533509398537) (lf 783705503086870544) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325524299797) (lf 927847081589604404) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 1098983324787834936) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 8117414150532183326740) (lf 3260675) (lf 3260675))) (node (node (lf 10330428896601853558792) (lf 113259361976336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399648939) (lf 14630469716) (lf 103916399648939) (lf 103916399648939)) (node (lf 16108011688) (lf 115455969452114) (lf 16108011688) (lf 16108011688)) (node (lf 3244337) (lf 972888581595545642) (lf 3244337) (lf 3244337))) (node (node (lf 1826971) (lf 14362001432) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 846753702135431180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 112434676557187077582389300) (lf 6936777487219280986120) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3539291) (lf 972880885550907442) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 9002857885863061717048) (lf 1204359)) (node (lf 417827) (lf 85767544537116) (lf 417827) (lf 417827)) (node (lf 180325276221448) (lf 122605479002132) (lf 180325276221448) (lf 180325276221448)) (node (lf 16577880247) (lf 8117414143935113560072) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624270987) (lf 1080971124630487086) (lf 1098997070293794896) (lf 13624270987)) (node (lf 131403384971431) (lf 819750793317351470) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953375891) (lf 105015977410608) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153060609204125884) (lf 9002956940865608237068) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10403094675) (lf 6420223621556246741008) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 8855301946572114755638) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 891820491177246788) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490065) (lf 9002956945263654748180) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025421) (lf 783718697226534936) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900736126696718364) (lf 120959097626716) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7584211023) (lf 630578721870413832) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 101162317971504) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 9002920936257845018680) (lf 13221568645)) (node (lf 127005875364007) (lf 1134992876326518812) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027415693) (lf 936830092729516052) (lf 14027415693) (lf 14027415693)) (node (lf 17249018101) (lf 945830695786921992) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537279629) (lf 1135014320695902262) (lf 10537279629) (lf 10537279629)) (node (lf 11215908654132681310224) (lf 9297996778346138517550) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327672045589) (lf 134148203995184) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105535) (lf 936830091722620948) (lf 2105535) (lf 2105535))) (node (node (lf 46730922074117) (lf 9150368766067990708240) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524279136281) (lf 1135009369000935482) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 1098986069003329604) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 7231952430489609371686) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682645) (lf 1116988373152940056) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 882780300131205128) (lf 1581247) (lf 1581247)) (node (lf 13577380161132323242064) (lf 747672308155727880) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3162439) (lf 107759387836464) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 878301992559493136) (lf 972886383780216892) (lf 13355786375)) (node (lf 11342766217) (lf 864783491727261736) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465358) (lf 1004403883113906214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980598971) (lf 972868788372684812) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 138551552344148) (lf 13892706443) (lf 13892706443)) (node (lf 133053122240658) (lf 9298239972726016966702) (lf 133053122240658) (lf 133053122240658)) (node (lf 9076798002144061472918) (lf 882810542673657912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8657969217) (lf 7674674278363839266836) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 7084387473004291375120) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184553) (lf 136352327729216) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892519) (lf 111057922941002) (lf 1892519) (lf 1892519)) (node (lf 3162411) (lf 9002812842170206535722) (lf 3162411) (lf 3162411))) (node (node (lf 188431) (lf 864793387331960856) (lf 188431) (lf 188431)) (node (lf 1597507) (lf 860268902083624972) (lf 1597507) (lf 1597507)) (node (lf 16443662515) (lf 828737101985349640) (lf 16443662515) (lf 16443662515)) (node (lf 3195219) (lf 990907372917112880) (lf 3195219) (lf 3195219)))) (node (node (node (lf 92918464454791) (lf 10469269532) (lf 9002956971651933814852) (lf 92918464454791)) (node (lf 15772016811) (lf 105564391079976) (lf 15772016811) (lf 15772016811)) (node (lf 5436465169) (lf 1004403883382341674) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792889672658288700) (lf 7453313345080875483148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 82209907429036952849072136) (lf 864770297587499024) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11363716799950966136852) (lf 1080969471201902644) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 138003407855771) (lf 1004410481660166204) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326211) (lf 7748515297854340235284) (lf 3326211) (lf 3326211))) (node (node (lf 6107144219) (lf 1134986279256752144) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 119861129461846) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449976939) (lf 14496399423) (lf 7449976939) (lf 7449976939)) (node (lf 3326259) (lf 828760191729549360) (lf 3326259) (lf 3326259))) (node (node (lf 1564815) (lf 16912449560) (lf 1564815) (lf 1564815)) (node (lf 6912860231) (lf 891789698409218060) (lf 6912860231) (lf 6912860231)) (node (lf 138555110105330) (lf 6936804508817045258248) (lf 138555110105330) (lf 138555110105330)) (node (lf 3318163) (lf 882803390747803698) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 9002947954557074407474) (lf 155653)) (node (lf 2214830097) (lf 756690504942682140) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 118756651819020) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2023543) (lf 7748461248061741924360) (lf 2023543) (lf 2023543))) (node (node (lf 92368641532038) (lf 107213658423336) (lf 9003002007648207601732) (lf 92368641532038)) (node (lf 1400973) (lf 11274977320) (lf 1400973) (lf 1400973)) (node (lf 16174948497) (lf 945860936517435434) (lf 16174948497) (lf 16174948497)) (node (lf 139105067245757) (lf 9002839847275296391180) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 720655664502898824) (lf 1116971880478343184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772698647) (lf 131948912214068) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 936852082962071612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 7674737328758622568468) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 136349106503696) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 136354072559706) (lf 1548349) (lf 1548349)) (node (lf 16040943819) (lf 120953527591004) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 118759201587248) (lf 3359031) (lf 3359031)))) (node (node (node (lf 873778601320824964) (lf 3375481) (lf 8117450199120411656248) (lf 873778601320824964)) (node (lf 56628540203047) (lf 9297978754052024352796) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 828743701672427540) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1693423836756623476) (lf 882780301003620360) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1155085) (lf 1597492) (lf 1098999269853921372) (lf 1155085)) (node (lf 1071961176664227982) (lf 1080959575597154350) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089988771729391762) (lf 111057050353712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1007735) (lf 765693303735009300) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 756683907872915472) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 1004417079266902084) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 1098959680724369428) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569869) (lf 963862685005709336) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 860278797419986952) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175194319) (lf 6789068426640514777096) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 945859281344233520) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 118759604715576) (lf 13221666949)) (node (lf 1035927981128999046) (lf 138548935098396) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027366541) (lf 122610043224084) (lf 14027366541) (lf 14027366541)) (node (lf 136905641107641) (lf 1098953083654602760) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1171471) (lf 1135014320964337722) (lf 1171471) (lf 1171471)) (node (lf 32439150206995) (lf 9298023799943902789678) (lf 32439150206995) (lf 32439150206995)) (node (lf 12618104422856248672278) (lf 882810542271004722) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023663) (lf 1098959680723877908) (lf 2023663) (lf 2023663))) (node (node (lf 83418980840616371454885892) (lf 927820693310439440) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119913) (lf 138550948364346) (lf 66524279119913) (lf 66524279119913)) (node (lf 133056612319426) (lf 122610043633734) (lf 133056612319426) (lf 133056612319426)) (node (lf 3440927) (lf 882796793678037030) (lf 3440927) (lf 3440927))) (node (node (lf 8117288054694580748428) (lf 117653515960344) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222010417) (lf 1004417075240370184) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175194321) (lf 972868788104249352) (lf 16175194321) (lf 16175194321)) (node (lf 3162443) (lf 1098987168514752560) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 13086654488) (lf 7674737355146901635140) (lf 13356032135)) (node (lf 12416524425) (lf 819747496795750440) (lf 12416524425) (lf 12416524425)) (node (lf 114912858267791) (lf 909832139229970470) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846119099) (lf 882782497342357516) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 963870381587218484) (lf 64325255864371) (lf 64325255864371)) (node (lf 16644776150) (lf 1004418177973239864) (lf 16644776150) (lf 16644776150)) (node (lf 17249018049) (lf 9002839851673342902292) (lf 17249018049) (lf 17249018049))) (node (node (lf 963870385950048390) (lf 864770298930003984) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 117661569302606) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 990906273606893648) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 7453367404769078444074) (lf 3359023) (lf 3359023))) (node (node (lf 1319063) (lf 1080969471201902616) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 860280996711710732) (lf 1614019) (lf 1614019)) (node (lf 16309182643) (lf 936823494652854280) (lf 16309182643) (lf 16309182643)) (node (lf 3408215) (lf 134154915053616) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3309933) (lf 1098976173398786098) (lf 155659)) (node (lf 4362346513) (lf 7084333436405832597532) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 1098983321835044876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147447) (lf 9002839845076273135624) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812045835) (lf 13087604776) (lf 9002947965552190685254) (lf 1812045835)) (node (lf 1433647) (lf 9298122875837170237480) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 105014769844266) (lf 50033618214931) (lf 50033618214931)) (node (lf 141304224522429) (lf 7748515293456293724172) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 936836693155217544) (lf 702640710196887568) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424633159703) (lf 16107044916) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 122610043551804) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244301) (lf 972888580119150612) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 756690501989793816) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 138554572243056) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772246187) (lf 5460866824533992112136) (lf 15772246187) (lf 15772246187)) (node (lf 3522871) (lf 846777889042399280) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 7674737348549831868472) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 9297996768450533867548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 1004406080929234964) (lf 13893197963) (lf 13893197963)) (node (lf 1693423836756623416) (lf 9002902895471056437256) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1206973497100812292) (lf 878304194132918326) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35737416622097) (lf 100067235512366) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327672045651) (lf 14496292912) (lf 64327672045651) (lf 64327672045651)) (node (lf 974943) (lf 9002776801278559600660) (lf 974943) (lf 974943))) (node (node (lf 1220629) (lf 783705503489703952) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 9150666024534118629430) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827023) (lf 118760409915460) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 846767993437683750) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736230924) (lf 1134999473395925016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 1004400582565707784) (lf 16980091037) (lf 16980091037)) (node (lf 16040911055) (lf 7453151213295266594824) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 1098981670956531760) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 7305793462074738245692) (lf 2617319431)) (node (lf 26940786663433) (lf 6862972514117985091624) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280788394124) (lf 1098983322371915796) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9445854497302812229816) (lf 7674512144379207122956) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5301739535) (lf 13826023502) (lf 5301739535) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 1080959575597416494) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748119) (lf 118760075051058) (lf 119311441748119) (lf 119311441748119)) (node (lf 1958079) (lf 7674647256766074994708) (lf 1958079) (lf 1958079))) (node (node (lf 10000416900) (lf 1134986279256490000) (lf 10000416900) (lf 10000416900)) (node (lf 66524816023577) (lf 12885590080) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892455) (lf 1098987168514957382) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 828755793683021866) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615890572) (lf 136347495333912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268019740704) (lf 122610043125768) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852679251) (lf 6936741458422261956616) (lf 7852679251) (lf 7852679251)) (node (lf 3359055) (lf 1098989367538040880) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1677795335) (lf 113262784528408) (lf 7674755369545411149892) (lf 1677795335)) (node (lf 1400875) (lf 7084387486198430908456) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 990896932522786854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926889558125) (lf 990868890009862156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 26939175837705) (lf 1135043458626453624) (lf 26939175837705) (lf 26939175837705)) (node (lf 33538930286613) (lf 1135007169977434164) (lf 33538930286613) (lf 33538930286613)) (node (lf 67626072694859) (lf 105015709368376) (lf 67626072694859) (lf 67626072694859)) (node (lf 3187075) (lf 7674692292762348781588) (lf 3187075) (lf 3187075))) (node (node (lf 84626873552489231146975240) (lf 8855301925681393827856) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665770) (lf 138552290541646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16712081577) (lf 118761349439570) (lf 16712081577) (lf 16712081577)) (node (lf 3506479) (lf 7453376411968333201450) (lf 3506479) (lf 3506479))) (node (node (lf 1269911) (lf 119852807913496) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 860288693293219852) (lf 1613893) (lf 1613893)) (node (lf 68727597867061) (lf 74774038839304) (lf 68727597867061) (lf 68727597867061)) (node (lf 3391835) (lf 6936804531906789441586) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 972880885953560632) (lf 1204357)) (node (lf 105563922071696) (lf 9297942725255005323292) (lf 105563922071696) (lf 105563922071696)) (node (lf 5436383241) (lf 860280997248581652) (lf 5436383241) (lf 5436383241)) (node (lf 16712130775) (lf 7674692286165279014920) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033385995) (lf 11677319203) (lf 1098997069622706246) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 138549740404776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020455122562727954) (lf 122607492284464) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9445872513900345000124) (lf 972886380558991372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5570207763) (lf 85771570872336) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 7084387493895012302902) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846287667228) (lf 1098983325056270396) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3408145) (lf 9002947938064399990804) (lf 3408145) (lf 3408145))) (node (node (lf 14698373275) (lf 10469212184) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311925) (lf 107764958093380) (lf 68723839311925) (lf 68723839311925)) (node (lf 1639378441399517284) (lf 7231754255613330292744) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3391803) (lf 936849882931986480) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 7748542339243313807416) (lf 9463472261)) (node (lf 127005338443943) (lf 113260167282716) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 891794096455729172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905775554745) (lf 936823496532164616) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731940491) (lf 13087719478) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446953) (lf 102266258800686) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135158293) (lf 12818677808) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105591) (lf 882786895388868628) (lf 2105591) (lf 2105591))) (node (node (lf 29139004497941) (lf 783705505637187600) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023607) (lf 9298023806540972556346) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 107764958199876) (lf 942187) (lf 942187)) (node (lf 3244315) (lf 91266713255974) (lf 3244315) (lf 3244315))) (node (node (lf 121508719730843) (lf 95663149137944) (lf 121508719730843) (lf 121508719730843)) (node (lf 516155) (lf 846751500964691976) (lf 516155) (lf 516155)) (node (lf 1974385) (lf 8117233999950018412552) (lf 1974385) (lf 1974385)) (node (lf 3260741) (lf 945863679390810160) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 878297594512916496) (lf 882808888305942588) (lf 9597689991)) (node (lf 10920724719606218145800) (lf 8855220874082240544808) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 120960239304844) (lf 860285396503117862) (lf 120960239304844) (lf 120960239304844)) (node (lf 16980599027) (lf 9002677717688710758412) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745239183) (lf 688195) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 136351119769646) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 1099000916571226162) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658067521) (lf 7231952420594004721684) (lf 8658067521) (lf 8658067521))) (node (node (lf 3691192343) (lf 8855256889685120040976) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719529) (lf 117660629778496) (lf 106115288719529) (lf 106115288719529)) (node (lf 1958119) (lf 118760813355082) (lf 1958119) (lf 1958119)) (node (lf 3326247) (lf 945849385739485226) (lf 3326247) (lf 3326247))) (node (node (lf 221207) (lf 12214255640) (lf 221207) (lf 221207)) (node (lf 9445602264933595545760) (lf 74774039224328) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577896691) (lf 972870987127537672) (lf 16577896691) (lf 16577896691)) (node (lf 3490127) (lf 114356457701424) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2751602697) (lf 138551552344088) (lf 9002947964452679057476) (lf 2751602697)) (node (lf 10994736881380117200906) (lf 9297996775047603634216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 105014769352746) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329235005) (lf 6936804511016068513804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 82209907356971112272592904) (lf 79168327057424) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11363464596172608782356) (lf 105558753935412) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 138003542139091) (lf 1099000916973879352) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 846758101054357524) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598984) (lf 9664364560) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393267) (lf 16107044948) (lf 138001394393267) (lf 138001394393267)) (node (lf 16644882600) (lf 1099000918718709842) (lf 16644882600) (lf 16644882600)) (node (lf 3162419) (lf 9002920928561263624234) (lf 3162419) (lf 3162419))) (node (node (lf 1237135) (lf 14630469656) (lf 1237135) (lf 1237135)) (node (lf 13222035588) (lf 1004406080392364044) (lf 13222035588) (lf 13222035588)) (node (lf 112434528969722038816768052) (lf 972875385174114312) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3178845) (lf 9002857882564526833714) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 7453367412465659838520) (lf 1597575)) (node (lf 1384581) (lf 10469408796) (lf 1384581) (lf 1384581)) (node (lf 1663051) (lf 860285395295158292) (lf 1663051) (lf 1663051)) (node (lf 16577781975) (lf 846751503984590856) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 107214597963828) (lf 990910679370924114) (lf 11476885643)) (node (lf 131403384971407) (lf 837765192095268910) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 122608163455024) (lf 133605092909203) (lf 133605092909203)) (node (lf 1056891) (lf 118756651925516) (lf 1056891) (lf 1056891))) (node (node (lf 12013707411) (lf 756683905725431824) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 9150449851752004452406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 891820484734795844) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 990910675210174484) (lf 3522833) (lf 3522833))) (node (node (lf 18143888187405) (lf 92362466721816) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559227) (lf 860264503768612872) (lf 12953559227) (lf 12953559227)) (node (lf 7584210991) (lf 6124985639985762959368) (lf 7584210991) (lf 7584210991)) (node (lf 3244349) (lf 1098979471933243440) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 972891881070002232) (lf 10000375941)) (node (lf 127005338427527) (lf 117658213859356) (lf 127005338427527) (lf 127005338427527)) (node (lf 14832722117) (lf 945837291984273428) (lf 14832722117) (lf 14832722117)) (node (lf 141303956283609) (lf 990910674404868104) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537279629) (lf 107214866645050) (lf 10537279629) (lf 10537279629)) (node (lf 11216124826914795094032) (lf 864786791604420654) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 64327135043605) (lf 860288695843356722) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056439) (lf 945837291111579668) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 9297942718657935556624) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542185) (lf 117660227125306) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892547) (lf 1099000917779185732) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 972878685722312742) (lf 3473693) (lf 3473693))) (node (node (lf 121508719763613) (lf 100059182432280) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564859) (lf 1004410478170505224) (lf 1564859) (lf 1564859)) (node (lf 13577312605488510795824) (lf 6567788562548890320904) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3211591) (lf 1098986069003108400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 107212048072720) (lf 118759873151036) (lf 11208351879)) (node (lf 1384615) (lf 11274715176) (lf 1384615) (lf 1384615)) (node (lf 100949364644900102929432590) (lf 860290894061338662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315739) (lf 6789167508031340363788) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 14362894422) (lf 11745222791) (lf 11745222791)) (node (lf 133053390676114) (lf 9298276001523035996206) (lf 133053390676114) (lf 133053390676114)) (node (lf 9076798001593970114710) (lf 882806688410271800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050873) (lf 7748461254658811691028) (lf 17249050873) (lf 17249050873))) (node (node (lf 14429642899) (lf 837748701165731856) (lf 14429642899) (lf 14429642899)) (node (lf 105565532897448) (lf 138551351017536) (lf 105565532897448) (lf 105565532897448)) (node (lf 16040911047) (lf 1098989367538212938) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 7231952432688632627242) (lf 3195179) (lf 3195179))) (node (node (lf 778263) (lf 12482723864) (lf 778263) (lf 778263)) (node (lf 565315) (lf 666609717040283660) (lf 565315) (lf 565315)) (node (lf 16577880275) (lf 846751500763267080) (lf 16577880275) (lf 16577880275)) (node (lf 3227987) (lf 115455969345584) (lf 3227987) (lf 3227987)))) (node (node (node (lf 92918464454789) (lf 10469531676) (lf 990910678431400004) (lf 92918464454789)) (node (lf 12550758539) (lf 8855301938875533361192) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 860290894329774122) (lf 62127843434513) (lf 62127843434513)) (node (lf 114852675792889672121417788) (lf 7674674273965792755724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82209907429036952849055752) (lf 79170474541072) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 1116998268757737524) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 891816086688284732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 972885281584218132) (lf 3350935) (lf 3350935))) (node (node (lf 3959644179) (lf 117657408552976) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8255283307) (lf 14497079404) (lf 8255283307) (lf 8255283307)) (node (lf 3375413) (lf 846774590507466800) (lf 3375413) (lf 3375413))) (node (node (lf 1826959) (lf 1117024657037197336) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 909804096918732812) (lf 47834057990151) (lf 47834057990151)) (node (lf 138555110105330) (lf 7231952413996934955016) (lf 138555110105330) (lf 138555110105330)) (node (lf 3514795) (lf 9002893911361545863218) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 118759202062386) (lf 286725)) (node (lf 4362346525) (lf 92369446043676) (lf 4362346525) (lf 4362346525)) (node (lf 963883583311200390) (lf 990868890211549196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121147507) (lf 972878683709046792) (lf 8121147507) (lf 8121147507))) (node (node (lf 92368641532036) (lf 878301994170105896) (lf 1098986069003436100) (lf 92368641532036)) (node (lf 12684976269) (lf 1080956277062533160) (lf 12684976269) (lf 12684976269)) (node (lf 131955422773392) (lf 118760074985514) (lf 131955422773392) (lf 131955422773392)) (node (lf 139105067049149) (lf 7674692288364302270476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7674566190327676371080) (lf 1134986279256260624) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424767508519) (lf 138546787287092) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 945860937725395004) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 972886381095862292) (lf 3326217) (lf 3326217))) (node (node (lf 10537361547) (lf 138548129792016) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026805) (lf 138553095848026) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040943787) (lf 1098999263142862940) (lf 16040943787) (lf 16040943787)) (node (lf 3408183) (lf 990889780730806320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3408249) (lf 882806689282687032) (lf 1089541)) (node (lf 56628003266567) (lf 837755298235498524) (lf 56628003266567) (lf 56628003266567)) (node (lf 99740291233317385788735498) (lf 1004403881905946644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13872528070710259515448) (lf 9002893888271801679880) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15944059559947) (lf 131954482479156) (lf 134154915053676) (lf 15944059559947)) (node (lf 35737416622121) (lf 1135002771930906670) (lf 35737416622121) (lf 35737416622121)) (node (lf 1089990970752647314) (lf 114355585286192) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1007727) (lf 7231889370199221420052) (lf 1007727) (lf 1007727))) (node (node (lf 14161240211) (lf 92368640737296) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 945863686705791044) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 6789167522324991524902) (lf 3326229) (lf 3326229))) (node (node (lf 85835946946058649289785356) (lf 11274616856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 747672311309844488) (lf 12953559197) (lf 12953559197)) (node (lf 16175194287) (lf 6936642379230459625480) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 118759872757808) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1613957) (lf 3383707) (lf 1098997068683182136) (lf 1613957)) (node (lf 1035927981531652230) (lf 9298239962830412316700) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832771213) (lf 990873288258060308) (lf 14832771213) (lf 14832771213)) (node (lf 17249018073) (lf 666609713886167052) (lf 17249018073) (lf 17249018073))) (node (node (lf 1140973579) (lf 13087801408) (lf 1140973579) (lf 1140973579)) (node (lf 63225878454323) (lf 113261375242286) (lf 63225878454323) (lf 63225878454323)) (node (lf 12618104422856248573974) (lf 1004410480989077554) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023647) (lf 6789203541226405904404) (lf 2023647) (lf 2023647))) (node (node (lf 85771907383428) (lf 79170474770448) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279119897) (lf 9298239979323086733370) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852630117) (lf 990900776048754758) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 972886382303821862) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615939732) (lf 119852807651352) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96716463925156082222497824) (lf 945830694914506760) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 17248952529) (lf 747672312182259720) (lf 17248952529) (lf 17248952529)) (node (lf 3244363) (lf 936859778536783920) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 107214597963800) (lf 972886384317087812) (lf 7305658333200028598407)) (node (lf 1515689) (lf 100066832859176) (lf 1515689) (lf 1515689)) (node (lf 131405532717255) (lf 945847187588923430) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298289549712696230074) (lf 891789696731316236) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26939175854093) (lf 16644595832) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538661834773) (lf 12214255668) (lf 33538661834773) (lf 33538661834773)) (node (lf 2031833) (lf 118760075100216) (lf 2031833) (lf 2031833)) (node (lf 17248952513) (lf 7231970434992514236436) (lf 17248952513) (lf 17248952513))) (node (node (lf 13745439023113) (lf 7896071233846752313360) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487979) (lf 119860592590926) (lf 33539064487979) (lf 33539064487979)) (node (lf 16712081639) (lf 114356457824336) (lf 16712081639) (lf 16712081639)) (node (lf 3408175) (lf 7674728333653995716650) (lf 3408175) (lf 3408175))) (node (node (lf 1319055) (lf 1116998268757737496) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 105012756086796) (lf 1630403) (lf 1630403)) (node (lf 9224480056519836713138) (lf 945830694041813000) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424599) (lf 120953527566384) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 7231970454783723536440) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 95667980976156) (lf 10805813393) (lf 10805813393)) (node (lf 5436399685) (lf 1098955282677751820) (lf 5436399685) (lf 5436399685)) (node (lf 7986667575) (lf 7231970428395444469768) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885787659) (lf 107214061076526) (lf 972892981521170502) (lf 2885787659)) (node (lf 26941189349415) (lf 119858042454056) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020456222141603906) (lf 93465736896554) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664395965) (lf 972885281047347212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1204243) (lf 6862891436130552741904) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 16643981364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 990895278490615868) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293453) (lf 9002920916466635718676) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 783712100156669976) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126030764498567338) (lf 630578717843881992) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3178809) (lf 882806686598234160) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 972886383511781432) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 864776895999770652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772377291) (lf 882810540257738772) (lf 15772377291) (lf 15772377291)) (node (lf 1693423836756607032) (lf 972888579313844232) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1206980094371930122) (lf 927848737836482614) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 62126769446959) (lf 8855256906177794457646) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995624981) (lf 14967046192) (lf 51132995624981) (lf 51132995624981)) (node (lf 909407) (lf 801722100888240148) (lf 909407) (lf 909407))) (node (node (lf 29138736029715) (lf 6715398548333900709904) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524279136309) (lf 864793388674187322) (lf 66524279136309) (lf 66524279136309)) (node (lf 876645) (lf 122610043617348) (lf 876645) (lf 876645)) (node (lf 3473689) (lf 882796790993518630) (lf 3473689) (lf 3473689))) (node (node (lf 86322065875085) (lf 95661001654296) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898730652) (lf 860288693024784392) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911023) (lf 7674512142180183867400) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 891820483057057840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 7674728343549600366652) (lf 4764803079)) (node (lf 31338833174537) (lf 7084333443002902364200) (lf 31338833174537) (lf 31338833174537)) (node (lf 114362766885004) (lf 1099000914557960212) (lf 114362766885004) (lf 114362766885004)) (node (lf 8389615707) (lf 7748299120674179547148) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 1117005970372755534) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 119858445107246) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 118759201955890) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445859000902036996286) (lf 972875385979420692) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85771907383428) (lf 7084369458605781860368) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279021593) (lf 1080969471202066496) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449927719) (lf 1099000917913403462) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 846770192460939306) (lf 3227943) (lf 3227943))) (node (node (lf 270359) (lf 138546787024920) (lf 270359) (lf 270359)) (node (lf 106115557171361) (lf 990866691188293640) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852679219) (lf 7231889363602151653384) (lf 7852679219) (lf 7852679219)) (node (lf 3408207) (lf 945870276460675120) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13745036271621) (lf 117660831105048) (lf 972888583340376132) (lf 13745036271621)) (node (lf 32438747488267) (lf 837761895305265192) (lf 32438747488267) (lf 32438747488267)) (node (lf 8191291231262545068174) (lf 105014501408806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926889492573) (lf 1098955282677366796) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 44531361882121) (lf 702640708586242064) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524332597) (lf 12482723892) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 101162318291000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 7748479269057321205780) (lf 3219847) (lf 3219847))) (node (node (lf 10330320810210796666888) (lf 9150449830861283524624) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550665754) (lf 981902372551442516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16644964582) (lf 122610043732050) (lf 16644964582) (lf 16644964582)) (node (lf 3522863) (lf 7674737340853250474026) (lf 3522863) (lf 3522863))) (node (node (lf 1269903) (lf 688152) (lf 1269903) (lf 1269903)) (node (lf 6778691653) (lf 1004403881369075724) (lf 6778691653) (lf 6778691653)) (node (lf 66528305913909) (lf 1098953083654111240) (lf 66528305913909) (lf 66528305913909)) (node (lf 3473755) (lf 7231952437086679138354) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 8117414170323392626744) (lf 1597573)) (node (lf 319523) (lf 819740897712701468) (lf 319523) (lf 319523)) (node (lf 1477224662940811272) (lf 1004396185324437524) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16712130743) (lf 7748479262460251439112) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033517067) (lf 11677491246) (lf 972892982192259152) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 9298239969427482083368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020456222074355730) (lf 105015708942384) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153060609606779068) (lf 972891878117212172) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5570453523) (lf 8855139796094808195088) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 864791189650931766) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 1098981670956818492) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 972892978165727252) (lf 3440913) (lf 3440913))) (node (node (lf 8043618171440365453450) (lf 1080949679992307736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 115461539487826) (lf 68723839311901) (lf 68723839311901)) (node (lf 1639378441600868452) (lf 972854494452875272) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3440955) (lf 118759604289584) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 972888582535069752) (lf 10000343173)) (node (lf 100616656707719) (lf 10469670940) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027415749) (lf 1004411578487455764) (lf 14027415749) (lf 14027415749)) (node (lf 16712130777) (lf 9002947931467330224136) (lf 16712130777) (lf 16712130777))) (node (node (lf 9731940485) (lf 1080971125167358006) (lf 9731940485) (lf 9731940485)) (node (lf 62125695639569) (lf 8855274920576303972398) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045637) (lf 7248535600) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105583) (lf 891794094777827348) (lf 2105583) (lf 2105583))) (node (node (lf 46731190542357) (lf 95667175669776) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 113262180548666) (lf 31339772715033) (lf 31339772715033)) (node (lf 106994141370981130044981282) (lf 107759388057668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 1098969576328527910) (lf 3375389) (lf 3375389))) (node (node (lf 88521223348365) (lf 11677319192) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 1004406080123928584) (lf 516151) (lf 516151)) (node (lf 70926084186193) (lf 666607518889443336) (lf 70926084186193) (lf 70926084186193)) (node (lf 3293509) (lf 118760409694256) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 79168327147536) (lf 9002893916859104002108) (lf 10134560903)) (node (lf 1333096279248805896) (lf 9297942731852075089960) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1695823) (lf 1004400584578973734) (lf 1695823) (lf 1695823)) (node (lf 16980599019) (lf 747674507178983436) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892722831) (lf 1597524) (lf 13892722831) (lf 13892722831)) (node (lf 102266796662930) (lf 138550143057966) (lf 102266796662930) (lf 102266796662930)) (node (lf 8191327264458147414166) (lf 860290895269298232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8658034801) (lf 7305739396888977145876) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838675991) (lf 9150404794865009737744) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184567) (lf 119859653066816) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023655) (lf 118760812568650) (lf 2023655) (lf 2023655)) (node (lf 3424553) (lf 1098971775351783466) (lf 3424553) (lf 3424553))) (node (node (lf 221199) (lf 1080963973643681816) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 1098953083654496264) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846332147) (lf 765686710691774472) (lf 16846332147) (lf 16846332147)) (node (lf 3539279) (lf 1098992666072973360) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2751668233) (lf 878301993364799516) (lf 972892981386952772) (lf 2751668233)) (node (lf 12550791339) (lf 7600923341861002149928) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 860285396771553322) (lf 1712209) (lf 1712209)) (node (lf 68726792364093) (lf 7231952416195958210572) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 82209907429028706310520840) (lf 819734300642705424) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11363716799950966136882) (lf 963875879145439284) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733439131) (lf 882810542942093372) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293443) (lf 9002857866071852417044) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345582600) (lf 1080943082922999824) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001394393259) (lf 16643981396) (lf 138001394393259) (lf 138001394393259)) (node (lf 16644964520) (lf 120960776134748) (lf 16644964520) (lf 16644964520)) (node (lf 3227955) (lf 972891880130478122) (lf 3227955) (lf 3227955))) (node (node (lf 1564823) (lf 16107044888) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 882810539720867852) (lf 1630279) (lf 1630279)) (node (lf 112434676543674628493180980) (lf 801715507710803976) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3244381) (lf 7674728338052042227762) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 7674728341350577111096) (lf 1204363)) (node (lf 1376388) (lf 1080949679992504348) (lf 1376388) (lf 1376388)) (node (lf 12175328519692063694914) (lf 801722103908155412) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781943) (lf 9002857859474782650376) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 107214866432052) (lf 1098997070428012626) (lf 13624369291)) (node (lf 855780147877691534) (lf 864786790262145070) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361344659) (lf 107764957872176) (lf 133605361344659) (lf 133605361344659)) (node (lf 1056887) (lf 9003001976861882023948) (lf 1056887) (lf 1056887))) (node (node (lf 14161191059) (lf 6715371526736136437776) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 113261912113206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 909834889686761540) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178773) (lf 118757188796436) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 819747494782369816) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 630578720997998600) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449731119) (lf 6272559592575707807752) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 882808885621522480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3473789) (lf 945857084065988664) (lf 1155205)) (node (lf 819750800968704134) (lf 119857237147676) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13624713357) (lf 1004418175557320724) (lf 13624713357) (lf 13624713357)) (node (lf 141303956283577) (lf 118756383490056) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187981) (lf 963877535123947578) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 105564793733166) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1004403883919212594) (lf 1761367) (lf 1761367)) (node (lf 2056431) (lf 118757188304916) (lf 2056431) (lf 2056431))) (node (node (lf 46732801187861) (lf 819734300642934800) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542169) (lf 119859250413626) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 936857580520210502) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 828753598149492774) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 102258474123288) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 891787499385962504) (lf 1564855) (lf 1564855)) (node (lf 111225898279995991998988336) (lf 6789149491433807593480) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3227975) (lf 936857579513495600) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 963877532305375248) (lf 1098997068951617596) (lf 13355835527)) (node (lf 101716168335497) (lf 1080956277062271016) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300615) (lf 1004406082137194534) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315707) (lf 972870987395973132) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 1080981571400237142) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322962) (lf 837769590141796404) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16644776150) (lf 1004411580903374904) (lf 16644776150) (lf 16644776150)) (node (lf 17249050865) (lf 972878684514353172) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282159239) (lf 102264245534736) (lf 12282159239) (lf 12282159239)) (node (lf 136352328261814) (lf 9150666030031676768320) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911015) (lf 945870277333106768) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 7453313361573549899818) (lf 3244331) (lf 3244331))) (node (node (lf 778255) (lf 1135009369000722456) (lf 778255) (lf 778255)) (node (lf 581699) (lf 1004384090159480844) (lf 581699) (lf 581699)) (node (lf 16577880243) (lf 882780298319101960) (lf 16577880243) (lf 16577880243)) (node (lf 3277139) (lf 1098993765584617520) (lf 3277139) (lf 3277139)))) (node (node (node (lf 756683911430455428) (lf 13087506460) (lf 118760410021956) (lf 756683911430455428)) (node (lf 15772115115) (lf 9150449844055423057960) (lf 15772115115) (lf 15772115115)) (node (lf 7583965201) (lf 882810541734133802) (lf 7583965201) (lf 7583965201)) (node (lf 114852565098911132447113276) (lf 972878683977482252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 114908697059469) (lf 963849490866044944) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 1135012667535654964) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 1004411581171810364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178761) (lf 8117450179329202356244) (lf 3178761) (lf 3178761))) (node (node (lf 6107127827) (lf 119856431841296) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029082) (lf 136353804124246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742795) (lf 14496399455) (lf 7315742795) (lf 7315742795)) (node (lf 3391797) (lf 882803388063301680) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140627507527822) (lf 6420223628153316507676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 936825694683004940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16645005554) (lf 7305739390291907379208) (lf 16645005554) (lf 16645005554)) (node (lf 3162467) (lf 972886383109128242) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 1098997068280528946) (lf 90119)) (node (lf 2214797329) (lf 8855193845887406506012) (lf 2214797329) (lf 2214797329)) (node (lf 1035941177349128326) (lf 105012756578316) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147495) (lf 8117396129536604045320) (lf 8121147495) (lf 8121147495))) (node (node (lf 1138699) (lf 927848736896958504) (lf 972888583474593862) (lf 1138699)) (node (lf 1548429) (lf 1134999473396285480) (lf 1548429) (lf 1548429)) (node (lf 1728595) (lf 118758665084970) (lf 1728595) (lf 1728595)) (node (lf 141304224719069) (lf 9002857861673805905932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 936828446616682632) (lf 6198808649475800924176) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 14362001460) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725718605909) (lf 118760075132988) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178765) (lf 891794097328144404) (lf 3178765) (lf 3178765))) (node (node (lf 12550643867) (lf 9150666003643397701648) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 9298239996915272777818) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846250187) (lf 134153237332076) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 97863783039024) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3424633) (lf 9002893914660080746552) (lf 872488965)) (node (lf 56628540137479) (lf 102265050841116) (lf 56628540137479) (lf 56628540137479)) (node (lf 14698537163) (lf 860290892853379092) (lf 14698537163) (lf 14698537163)) (node (lf 13872528070710259515448) (lf 7748524298456525225992) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15944059559941) (lf 138546787147828) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941189333009) (lf 6863008546213539004462) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056095482002) (lf 115461539381296) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1007711) (lf 7453250299084138692628) (lf 1007711) (lf 1007711))) (node (node (lf 14161436819) (lf 8855193839290336739344) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 136351656640566) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 945863680263340100) (lf 1827035) (lf 1827035)) (node (lf 3375385) (lf 7453250308979743342630) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280084) (lf 1080956277062172696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 105012487651336) (lf 16980123837) (lf 16980123837)) (node (lf 16040943823) (lf 7231790284410349322248) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 990895278289027120) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3408255) (lf 9003002001051137835064) (lf 1105927)) (node (lf 1384489) (lf 783718697629237288) (lf 1384489) (lf 1384489)) (node (lf 14832672909) (lf 105013293449236) (lf 14832672909) (lf 14832672909)) (node (lf 17249018041) (lf 6789068428839538032652) (lf 17249018041) (lf 17249018041))) (node (node (lf 1140973575) (lf 1116999922857476160) (lf 1140973575) (lf 1140973575)) (node (lf 92484965266054652776169490) (lf 9150512897748741242926) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441748167) (lf 1004411580500721714) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023615) (lf 6936777493816350752788) (lf 2023615) (lf 2023615))) (node (node (lf 85771907383428) (lf 9664102416) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953443865) (lf 113262583201856) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315693637) (lf 1004423676470984774) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 972891879862042662) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615939724) (lf 426008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 118760074706952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140753663541456) (lf 9002758780282980319240) (lf 140753663541456) (lf 140753663541456)) (node (lf 3260747) (lf 118760812396592) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 107214866432024) (lf 891820485607211076) (lf 1122313)) (node (lf 1384585) (lf 9150404808059149271080) (lf 1384585) (lf 1384585)) (node (lf 113813078204559) (lf 118760074952742) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072701) (lf 936825693676109836) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854089) (lf 16913031292) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299827) (lf 1080963973643681844) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 122610043519032) (lf 1794139) (lf 1794139)) (node (lf 1157563659344281792) (lf 7305757411287486660628) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 31338296188949) (lf 8043645186436697161744) (lf 31338296188949) (lf 31338296188949)) (node (lf 67623924949035) (lf 131955220676686) (lf 67623924949035) (lf 67623924949035)) (node (lf 16175128745) (lf 1098992666073096272) (lf 16175128745) (lf 16175128745)) (node (lf 3440943) (lf 972885283060613162) (lf 3440943) (lf 3440943))) (node (node (lf 1564833) (lf 1135012667535654936) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 860285394758287372) (lf 1663171) (lf 1663171)) (node (lf 2007157) (lf 118756382998536) (lf 2007157) (lf 2007157)) (node (lf 3490135) (lf 1098999263142838320) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 7305757431078695960632) (lf 1106053)) (node (lf 12953329821) (lf 8855220867485170778140) (lf 12953329821) (lf 12953329821)) (node (lf 4765294601) (lf 860278798225293332) (lf 4765294601) (lf 4765294601)) (node (lf 16712130803) (lf 7305757404690416893960) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033271307) (lf 878301994572759086) (lf 990910678565617734) (lf 5033271307)) (node (lf 61026184060971) (lf 131952670539816) (lf 61026184060971) (lf 61026184060971)) (node (lf 102157552558725185994768402) (lf 1098983323848310826) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153060609606975708) (lf 882782500026875916) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1812111379) (lf 7084252365015470014480) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 16912449588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716436) (lf 105015977803836) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3326221) (lf 7748569341049868779540) (lf 3326221) (lf 3326221))) (node (node (lf 12550627467) (lf 837755296490422296) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 105013293342740) (lf 68723570860061) (lf 68723570860061)) (node (lf 1639371844329750628) (lf 6789032397843495747592) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3277113) (lf 891813885987192880) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 891813888537444408) (lf 4630618117)) (node (lf 100617059377319) (lf 105563585773596) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698504331) (lf 882786897200971796) (lf 14698504331) (lf 14698504331)) (node (lf 16712130805) (lf 7748569334452799012872) (lf 16712130805) (lf 16712130805))) (node (node (lf 1206980094170578948) (lf 107214598209590) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695688721) (lf 9150404811357684154414) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135158341) (lf 120959097602096) (lf 64327135158341) (lf 64327135158341)) (node (lf 115457138689183988937637950) (lf 828743699055116308) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46730922074131) (lf 6862972500923845558288) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558569) (lf 105565599039546) (lf 35737953558569) (lf 35737953558569)) (node (lf 942181) (lf 990899676537126980) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 936839987327270950) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 819750793317302296) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 828737104602660872) (lf 1564735) (lf 1564735)) (node (lf 16040714415) (lf 7748299118475156291592) (lf 16040714415) (lf 16040714415)) (node (lf 3195205) (lf 909834881834975280) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 3539327) (lf 972885284268572732) (lf 2617368583)) (node (lf 31339370061833) (lf 783718699776720936) (lf 31339370061833) (lf 31339370061833)) (node (lf 120960239353996) (lf 860280998456541222) (lf 120960239353996) (lf 120960239353996)) (node (lf 8389615675) (lf 972858892767887372) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 1135020368882270286) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 9298140893534214635566) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 122610043469874) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658067577) (lf 9002812830075578630164) (lf 8658067577) (lf 8658067577))) (node (node (lf 10470203524) (lf 819734302656217104) (lf 10470203524) (lf 10470203524)) (node (lf 94300641436780481776877608) (lf 1116998268757901376) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 7986798631) (lf 936859779543466058) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 882798990016774186) (lf 3260711) (lf 3260711))) (node (node (lf 270351) (lf 864791188308672536) (lf 270351) (lf 270351)) (node (lf 869299194305118368) (lf 1004423672310235144) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986896947) (lf 7453250292487068925960) (lf 7986896947) (lf 7986896947)) (node (lf 3440975) (lf 118761215098928) (lf 3440975) (lf 3440975)))) (node (node (node (lf 22541666230281) (lf 1597464) (lf 972891881875308612) (lf 22541666230281)) (node (lf 10994736881380318601250) (lf 8043618178033072422952) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092566125297806) (lf 1098983323579875366) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329366109) (lf 6789203536828359393292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44533509398541) (lf 756683904919994384) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864341) (lf 1135009369000722484) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 122607895412792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 972880883537641492) (lf 3227907) (lf 3227907))) (node (node (lf 10330428900450345598996) (lf 9298023783451228373008) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 14362001492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136355549855912) (lf 990907373118521426) (lf 136355549855912) (lf 136355549855912)) (node (lf 3211569) (lf 972886382572257322) (lf 3211569) (lf 3211569))) (node (node (lf 1564827) (lf 136347495596056) (lf 1564827) (lf 1564827)) (node (lf 6778560517) (lf 860290892316508172) (lf 6778560517) (lf 6778560517)) (node (lf 68727329169461) (lf 6789203534629336137736) (lf 68727329169461) (lf 68727329169461)) (node (lf 3490139) (lf 9002839868166017318962) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 846777892263657528) (lf 1138823)) (node (lf 352291) (lf 864776894657495068) (lf 352291) (lf 352291)) (node (lf 180325276237832) (lf 105013292957716) (lf 180325276237832) (lf 180325276237832)) (node (lf 16577880279) (lf 972880882732335112) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 13087653934) (lf 118761215328336) (lf 11476770955)) (node (lf 96218744414351) (lf 9298275998224501112872) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 122607894986800) (lf 133605361377491) (lf 133605361377491)) (node (lf 1139548161054572732) (lf 9002947933666353479692) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10134659219) (lf 9297861653864642740240) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 1099000917242314812) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 8117513229723985657876) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 1134992876326060056) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 14497079391) (lf 68723570810909) (lf 68723570810909)) (node (lf 1957999) (lf 8117197971152999383048) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 990893079265738800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122437) (lf 3391869) (lf 909828287046959160) (lf 1122437)) (node (lf 127005875314855) (lf 1080949679992766492) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832771275) (lf 909808494965243924) (lf 14832771275) (lf 14832771275)) (node (lf 16712130745) (lf 972892977360420872) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731940485) (lf 1116999922186387510) (lf 9731940485) (lf 9731940485)) (node (lf 62126769446929) (lf 9150422825756193669166) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995510293) (lf 134153237332016) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105567) (lf 909808493555744788) (lf 2105567) (lf 2105567))) (node (node (lf 29138736029701) (lf 8855220860888101011472) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524279136297) (lf 12482936890) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925351) (lf 1098986074036666436) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 9002812839971183280166) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638229) (lf 1080959575597105176) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 882810539452432392) (lf 516143) (lf 516143)) (node (lf 62129722499121) (lf 9002677715489687502856) (lf 62129722499121) (lf 62129722499121)) (node (lf 3342661) (lf 990899676335603760) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 107212047810576) (lf 7674737350748855124028) (lf 11208302727)) (node (lf 12416524455) (lf 819747494782468136) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 860288695038050342) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980599003) (lf 6789149493632830849036) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 136352529055828) (lf 11745222795) (lf 11745222795)) (node (lf 133053390700723) (lf 9150666020136072118318) (lf 133053390700723) (lf 133053390700723)) (node (lf 9076798002144061571222) (lf 1004406083345154104) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8658034753) (lf 7453313349478921994260) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838921751) (lf 9297978747454954586128) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297257) (lf 131954281152576) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892551) (lf 990902975072010314) (lf 1892551) (lf 1892551)) (node (lf 3457321) (lf 6789203553321033809962) (lf 3457321) (lf 3457321))) (node (node (lf 778267) (lf 1116992771199516696) (lf 778267) (lf 778267)) (node (lf 1153027620231119008) (lf 1099000913752653832) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443662547) (lf 801715503818473480) (lf 16443662547) (lf 16443662547)) (node (lf 3162451) (lf 118761349333040) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79790579942186610048679940) (lf 878304192388087836) (lf 8117513256112264724548) (lf 79790579942186610048679940)) (node (lf 11745452171) (lf 864783493069537320) (lf 11745452171) (lf 11745452171)) (node (lf 7583965263) (lf 860288695306485802) (lf 7583965263) (lf 7583965263)) (node (lf 114852675792889672658419772) (lf 7305739392490930634764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 82209907429036952849072140) (lf 837748699420622864) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93091568025198314593337364) (lf 12885426228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855819) (lf 882808887433527356) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 1116971880478834704) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 16912449620) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925227) (lf 120960775348316) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 118758665191466) (lf 3309875) (lf 3309875))) (node (node (lf 1826967) (lf 16643981336) (lf 1826967) (lf 1826967)) (node (lf 5839118407) (lf 882782499154460684) (lf 5839118407) (lf 5839118407)) (node (lf 139104933028083) (lf 9002812823478508863496) (lf 139104933028083) (lf 139104933028083)) (node (lf 3277149) (lf 972885283597484082) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597579) (lf 3342709) (lf 7748515317645549535288) (lf 1597579)) (node (lf 1368103) (lf 1134992876326256668) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 1004400583371014164) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577650871) (lf 7674728314962298044424) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 107215269134388) (lf 9003002015344788996178) (lf 13624500363)) (node (lf 1071961176664260774) (lf 95663149187118) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089990970954113218) (lf 107758515421232) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056879) (lf 747678905225494548) (lf 1056879) (lf 1056879))) (node (node (lf 12013723795) (lf 6862945479326081286160) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 12214501430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 909834883244310596) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 1098997066267262996) (lf 3227925) (lf 3227925))) (node (node (lf 51129237020685) (lf 864783491727163416) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107357) (lf 666607518017028104) (lf 12685107357) (lf 12685107357)) (node (lf 16175194347) (lf 666607514862911496) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 909830483788398640) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 9002956965054864048184) (lf 13221601413)) (node (lf 1035927981531660455) (lf 131951865233436) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14832722061) (lf 118760074805268) (lf 14832722061) (lf 14832722061)) (node (lf 16712114393) (lf 1098997065461956616) (lf 16712114393) (lf 16712114393))) (node (node (lf 1155205) (lf 13087752250) (lf 1155205) (lf 1155205)) (node (lf 32439284441139) (lf 8855301942174068244526) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 860290894866645042) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056415) (lf 990873288056373268) (lf 2056415) (lf 2056415))) (node (node (lf 83418980732527781374738436) (lf 837748699420852240) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023605) (lf 131953878499386) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 118760544919622) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 7674728331454972461094) (lf 3522845) (lf 3522845))) (node (node (lf 121508719730837) (lf 105557411659800) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 909801897895477256) (lf 1564847) (lf 1564847)) (node (lf 13577380161132323012656) (lf 6936723444023752441864) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3424585) (lf 118760543928368) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 9003002003250161090620) (lf 11208417415)) (node (lf 12416524455) (lf 1134999473396023336) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967755) (lf 882810541465698342) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250203) (lf 828739301008605196) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892968591) (lf 14631329882) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286643) (lf 864791188308672564) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777878) (lf 1004413779926663224) (lf 1777878) (lf 1777878)) (node (lf 17249050817) (lf 8117396136133673811988) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642887) (lf 8855274904083629555728) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475176) (lf 9298239982621621616704) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577781959) (lf 118761215221840) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 972878685990748202) (lf 3309867) (lf 3309867))) (node (node (lf 86441664369572614215221262) (lf 105558753935384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 860278797688422412) (lf 614467) (lf 614467)) (node (lf 16846315731) (lf 891787497708060680) (lf 16846315731) (lf 16846315731)) (node (lf 3342675) (lf 120960775323696) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79174032212100) (lf 1116999920441557020) (lf 1098997069488488516) (lf 79174032212100)) (node (lf 1053944579064422538) (lf 9298023796645367906344) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16174948559) (lf 882798991828877354) (lf 16174948559) (lf 16174948559)) (node (lf 114852675792886373586534460) (lf 8117396131735627300876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 114908697043081) (lf 9663873040) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796951) (lf 13825065012) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 909832140706365500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 882786898073387028) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 9298140877041540218896) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 138552827412566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742763) (lf 134154915668084) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 936846584397054000) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 756690502795198492) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 945832893937762316) (lf 127008023109831) (lf 127008023109831)) (node (lf 16913441010) (lf 7453313342881852227592) (lf 16913441010) (lf 16913441010)) (node (lf 3228003) (lf 9002902918560800620594) (lf 3228003) (lf 3228003)))))))
set_option maxRecDepth 524288 in
private def p28751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ce295847289f7149c27d443387ce10ca236c52b08d911ae295846a88e314ac238431d877a0c72190c3bd06410c8e1de8322893f0fa424f438187760e021bdc3bb06f50de61dd837889430fa4250440987ca102226dc52909b5136629484d889af14a426b431b877a0c6a18fc3bd063d102e1f2840a880f0f94203440387ca100a202c3e5080912961f484a489a714a426944d58a5213521e8c3b907a10f3e1dc83ce8a07149c28144ff8a4e13fa27ec52709f91406293850081b70f9406d518787d2461a1d4c20f075143ce29490f2a1ff0ef487f514982220b248a48142a36b20642f9472b90521caa8d9c56f236314e42fd475590521d523f3c7fb0fcd1e1e4148786a35f01bc6ec51ad830e07028d5c00f043946a63da881ca34f083c1ea51a58e46207206dc0630ac6102a06bc0db01ae008a8d1c53b00360902735cebf1f4e06747354899831e22628d0d1a1096612bc77d51a19e2a12ec83a44a387d2128a83bc4b320ed1cfe3d5873ea33f05fc328848909d9467632c837a87e700e41f9519b8ab215ca84fc5a10b3e150a413c829104d365e84f8d970342068c6c54d979b6606746cb51998ab215ba84fcda51b22067c70c50839e42420c258909ea32f1acc35d868e8947178c25151958dba1a426b9cc4d1ae612c469d51939f763b0c2588fdc8947049c251519187ce162c2a148038a76006c121437d87760df202bc03700ae01f23b0c57f011a14d413888030f3a1d828c7c11d0949463600c807ca31714a4270518980ae090a8c3c5270a52127a2b0c5610aba1b32164c219059146162588e2095830abc560518387d2047425151818cb20df2890c6dd22410f4e36f83d2a2ff0fa425147038ff21c0a408c3e50aae101a3b1c559047d1bee40887628b9f032414a43098a9e173c1848535045a1bec401437f87760dfa8bec3bb0cb20dfa8bdc187038d45e636785eb0cf10a8e1df82a2a2ef0ee410783cea2eb2bec8b85173853e16a62d685a90a8545c610b808d04e545be73e81691c9d45b6219845f08a52bee869870695d32ba46ec80ed1cbd2ba607780f11b1d272e58d89cb15f62b7c1a58ae895f70cc419c8afa93972c6c4e589bb066626fa8b5c041028945a61dd85d50bb20e02866c3df0b0243348b15167805e45828b2c3bb0baa17641bd5163842e025413951618a8e0fc23acc5470afe0f6c10b808d005e09cc3ac83f08f6b1fe43da515f808a0872391c7f90e4545761a685f2a2b71a3430051598f6e1c963ce8724a2af14dc29c8664a16b158c85a5155827a069a8a9c6df0d29454640a88130b7d0a4e2cd83b7055e032414943a98752453e36f83d4a29b1b4c1e3514b84220f52888c08d22211f762a287dca293042c38e5147a26e1b6c36651458c6e191c3664773812a09c2085c8310ee5041e08581e5020d450e020821ca2830aa41598930a27f035408244a7824e129a187c3b5061d1ebe37f87aea27b00ac0138e88a2770f9402e80df08150b4601190bb05a20c7a89cc8450ec51cde41c8736a26f19543298542a26b160c2d843d787721b8c1aa83d6a2670ee41eb51318c8215ba897c211021544b60bc84eea2570eac34b512981a6041a893c3a70d214496328817f06d9448e1dd86612243167c366511f8bc6049c16c511d81a6072e1088102839307240f081caa21b14d48868592a2370ba425d811102851bfe41986fea23316942e351178afa40d288ac7e1108a1c9a889c66f0b25444601380ed0155443e2c78535221b201441887fca21715f42c751098afe163a883c6710b21441601b807ea2071ec4403c821100d440633885f4a1fb065c0a34759a1fa1d62379c6f3103617d287fc61f02c20c7a3e1c7c321fb20c43d650fb9c0a03ac7ca50f9802e004403f50f78a9200c425d83f0a1eb12cc0898142a1e7187c0b084d6a1e30f842e5811309251c864078720a1df1f0c4188706a1db18bc31c86cca1d718ac874c72f0ff620b2873c47f21cb168c2e350e383ca078c15186c3064143862d282a2829f0ed40a9860b062218ac3c188451045052632b84fe810b053c0098148810702140078082a1bf15b486ec6350c8a1b3218bc55904be0c5c2cac05f048516462ca852d0b21436e3a98144a1b315f42c950d78a8616c42ea86cc8ea7046408b81fc85430efc15046998a5616bc23946978d2e1ac434c446f8a5611ba37dc6fb0ea543168628758a1ab1abc2df88431023211440847b990621f0a375c6eb0f71434e4188758a19f15fc8674005800a00042bf82708fbb19c42c947bb8de61f72376c6ed0f7543463e288210fb5433e4028592a19b1084865c6f70ebd43262c990c78f86431641888048f931b442df474b90661d2a14ec3bf05391bde37b87c8a1871d2c419875a8e9320c43a450c187c60fca3aec8210eb942fe08e814c8e2f205438b50bd82b6057c01150bb82ba056401143d587720f5285cc657031213fa85bc0c9055603e285ac063048542ce3c8884510690f261d883c8a163046c16c407980f201ec0114b1ba1622c6c1a2832d139d2c6e8588b1b06562792858c33f064e0cf44eb50af8236176416c50ad83ca07b40e348998d721ac413d837e90c31ae4358818706f9214e429889905562182497c2ad056e24ba855c33d067e21c2429c2ad056e214a854c05b00be07f249cc2ad056e24e2853c03b0299) (ReplayFast.packedGroup 6 0xdfa378c1570c1a077c3c4830e858b0b1416186f10f76124a073c203026601c4907817481cb05dc1d9820301ce069407280eb0e661cac0b540e78e721cd439586f901ce05aa93fd27f031a0b52944c04b045949ae2d7926aa50f07cc191528580e205ca93fd11f24fe0b5a941c1330402069a8edc72f0f1106ae8ed81aaa503497c0d3527f8bc213fa93ec03500fd49ee0ac831aa2f703041cf917aa4f30afc8705277857e0db23c5c1570f1549d608d82d4a4e7058426c478b8a460ecc30682bf061e1e2c4214fc19bd6103c7e0527184d645ca937c0d7054549b61f483e709f949ae06f82a2a4d31834187484b806a212c03f5263884e498a8f7d1ef0f9d499e39887d485a30b442a15265850245ca8cfd19f01f1498e35886b50a0249860f6846ea2c303e48b081a6a4970d4c89986b30d6a492a92fc73d0f2d49763c98764908305dc32788410351496e3958732a4b31dfc17c525784820c8292ac73f0cf1494e13b82a0a4a30ecc3c886f906da054415e831ea49f07b42805249845e0a7c14e86c32491493621b8502a49708bc151924983e60c82923c56300c610228fac39b23e9491613a917381be45ca921c0ab24831c3c3db523f8dea1d7a91ec7c50ddd48ee14082a0a473104c8065237817644fa91ac66104fa0dfa88dc0352236008a919d05d1dde12ec82752318e561e8c1e551cd8cae4732917c11b029548b629e85fca43709ec90d522b817a48a6083922784ce46f2912c26b06fd488e1e481a924431cf43d3521f8dba44628fbc265228547d68fb827507aa07840f291f4a43b07941ea521b859a008a0c2c183030a01e23cec1770f3948660c1818500451e761c7879ca42f054c0b952158422453a909c189038d4846039916ca41f1c5407c520d8d661aec34a520b8b264826387880ca40f096c8a152058c2e1b322eec5dd0d99159e2b39136a4071b941ea52018d6a0a8a8ffc02f015d47f62c4827ea3f709ac14451f98f7e105a8fbc2750d621ad41bf81ed23b947d68ee86bd06fd1e76327836e89db1e7427651f3845e0c840f990b8a3e31b7487351ef8fca13128f6c07101f147ae0c491cc8e2b1cac38a51e9a2721c428f3c3c7237205ca8f2d0bb0641478e066845a816b198c28140b3816a02cc01151e18792471c07b42d38cba062c1698380a3bf034c8eec2750541476e39c872b02dd210633d873f8e7e21028ecc17f0ca20dba8ebc17f09dd47561208322a3a7156412051d18aae11aa8ddd1bb02d9473e03980f8a39b109c280469f8326198c28045c1826a069a084c0bd021116ee2e0869f0b75472e10291c98db20f228e3c7190f4d471606982a0a38716842b951c18cae14028dfc7a9102d46f601b821ca3771cdc39451b98e5e1e9a8dbc48909d946d687180f8a33f1f2c388519d8b4a0a828b9c5af054145b607c90e30b7d458638b873aa29b00dc04051418f761eca896c7d723691d0e3da8742a2433e647a58f8d0eb2397a88dc05300aa07f2889c1df0ffd438e38d881680fb005c03e50cd895e3aca85bc5a5053d213e09385e305b52136007884b803205323b0c2170ec121261f3916c85a30ef41684309842a0c22423c3bf22e521168d0907e90731514889414f8672053a41bc521233d20ce32a91209063025486645cf876e173a414c2b522810ec61d8914c90430f6c8b047738b021dca40ac6e50b8d1fee290912c8ff3079c87147ef8062446a163c219058d0f2e1d883ca84df085c1374273842e09ca138c21704e110961ef84248f57082c85b4311876a0c42116c215045908ae10a822a845308541144295876e0a52210c3df08410c361da830c86d70ecc1b542cb84320b2a1e3c3b1078d0f161d883c487e30f6c1f8449187c212421fec3dd07f912361f0848c892b0f8424a448f87c2123a277c52109dd116629284588e831eac3a047a98f561ea23ccc7ab0f311e2e3d5878a8edb1eac3b647318f561cc238dc7ab0e35077e3fd81de8e7b1fec39e47d38ff61f4a3cec7fb0fdd1c663fd87188e5f1fec397400d8f3a0032387c79d0e1d1c163ce87048ef31e743bc46f58ff21bd2386c7f90e19204e40a88128fa320543e84769902a1da23abc8150ead1dfe414877e8fcb20a43f247bf90521efa40dc839106d1fae41c87ea8f2720e43c9477d90721df23a3c8450e8d1be642286f88fd321143f447e1908a1f823e5c8450f951e4642287908f0721143c1480f901e206a3fbc80f0fed1e3e407878e830320840c047f590421fd23e2c8210f891e6e410879a8ee320843b8470b90421c2a3b7c8330edd1d1641887448dd320c437447d790621f5a357c84b0d5d210e42786ae9003211c35747ff909a1aba3fec8490d5d1d1e42186ae8a6b1ffc29a47458ffa14d23a1c8010a69077e3a281de8e831d1c0ef47338e86077a37cc74103bd06063998180801b1be400646f58dea0032378c6f100191bbe377800c8dd31ba4006518f88661174229436987660da21b6c3b306d90dbe1d9836e89db148427644c38a46130a260c5230981131629184c488b7149422d441f87be107a211c3df084510761ef841c89270f8424943f38776467212cc3e307e50526293814880af096402b43d387720f4a8c0c3bb2301458e1f4918ea24b16048b144a78bc6129a87bc3db21ed43861d99124a1730efc87045198a3242e214fc3bf053d)) (q (ReplayFast.packedGroup 6 0x179c3388691154a44341118aea8e43050c39087b307e1024662f881c809f0854048804f0019229e1dd83bd07722b7456f8387142914c629882c890334c444058592866709bc1dd83bd077e4c2c98782d505ae4b1c00e853d04fe0ccc6258c0b191e0a1c6898cb7051a17c41328cf08be30efc1dc82eb26290cce1dd83bd05aa0b5c29e83bf003a09fc2e4810d180e4c3c98592eb04de322c5ec8333050e2fd45f18be5051a17c2199d30b261e301c1de83bb05ae14f41df82d5003a09fc6458bd90b9204349758c570d821ae4348833318fa320c5778c7a86670bbc137857f066619c467a85f1051a32622f8c4bb00620bbc1de83bf07722a646078a9c866709bc10a83bd077e0ee45528afd15d6229c11183330e8a20642f84bd984de1b0435c83bf17b2304c1438691184e305c1768d0499174b1c9858c8b04ca3082645c3bb077a0b5416b853d077e007413f810d258e301c98792eb18ae09bc36086b919162fd463e82870d2233d49718c9c9a0b19c41468aa4991709bc36086b9077e361c14386911916329c6828c8325c70a3417886711549361e1328bea99171b0435c869115de099466a4aef897600c41dd83b905e219c48808aef15fa20741c392e2980f4c3c6c3930b188e301c98c8ceb05de09bc1dd83bd077e0ee416b853d26120a1c6458d0f262e32ca98cc265258d4c5e146931587862a72975d2eb0a92151469952eb87760ef49758547189e361a989c3f12206163a988c7b521ed4c3e1dd83bd189d4c36025816900ed440625985cb22014bae15e92eaa6170eec1de9274a6130eec1df8096a60f12bc2f9530589620fc241cc57f10714c0e04784e908452e6e5cd802b004e2fd25cdcbb7005e2e6a980c80b0e1a4ba297fc75f0e1a288a97ec2af056e26c2137c26f077a0efc12d8762a5f7175c8bf52f98c7e15b297bc08d011e31f49738d1c828f06fc0a352f582aa4a7c874d0e902dd4bce15b82af15754bc640785f2a5df175c8c152ed801e00640a552eb87760ef469b8c4f1985025e04b827ea5d3023405552e787760efc972c58b013e09fa3f3c7e70ffd4b8e3918142a5bf160421052c98a4a03340ef51a591ea0ccc47c515d898e31be02c840898db02542c0842298d7023c0574c63898e137a62fc7b507e1316e008827e98af0eec1de8c53824e178c16e4c51808a4302607c33306622cca5d1c5cd02222e8c164877702161c8c40c915d02812e8e19a8337166705048d285f284df09bc01292c904ce2e8c0158c5e84df31441378c0f1666316c63192c904ca099c62b8ba307720f0c5efc169137d2cce137828716662f7c62892c918a603ac1338ba298cf2be41558aa298a74b241338c5318ae303c0fc81e71746040c0b488f298a709949644b33981e4b2459983bb077a0b841778c5298c70eec1de82f105ca314e6378c53189f176416b426f98da319c1378c6f077a0eec93a8c530d821ae41dc8c4f18b61a44173867115fa287c1c38aee989f09bc637854518ce0ef41dd927518a64b241dc83ad0cce318c1438c4f18a22f7c2bf808d0b26201440590d30e1a09c405582ab01d62e8c635826305c6315a635c3b915ed319e63683bd077649d4629826f18c6313c0cb8c6f0afe319c14381bf17be31ac0468839241202ba633cc6f0d820eec35c8c5b0d220b9c338836515dd318e63792c90d821ae41dc828118a231b43488c5b05ce19c457e83c31667099462b426f87760efc1378085032e2ccc627828317be02bc043808f25bd2cce0cb8a2301822f7a511c08d015d09be6368c670e1e203438390d318b60ef41dd927518a60ee45118bdf0506314462783650afe44941378c6325c64b94635867516660ab42c852e5837a0212971c6c10d7210fc34a4a2398b60ef41dd927518a6288c6359171189e021428d804107760efc2ff853d04fe4b8600e814aa2e30d94515c57f22e1288e05186c107761ae40f381ef077a14140d18675038e1a545118a2b057e287a633c70f101a01041dd83b9050231b4627857f18ce0eb433392e10b25319e1d58c670c014b862a38c5fa182317a633c63f18cd4b7e631858b04fd4b760de90a6a5b7131c8c152d9898e4b5e2ab8408a5ab174408a8490a59f04740a552cb8cce065c1d6404380864302964d2cf077a0efc1dc92cb15be295c9648a98a59f0ef41dc835b259d4b4e2e685f2a59f4b2c1dc92cf18ad4b462eb9162a59f4b3c1978335137d4b3e4cd833114b14b361de83b906b54b2e9638c53077a0ee48a18c0f05c20d6c62b52c9854a3142963c3bb077a0b54962c01304394b0e1c983b0a5830ecc3278746a3c31b6410582b723c14afe29c8407257b126c26d45dd8bc2177233dc64f0cf5494e01180d724a508ce15082a304f208cc2a152bb8b3611f415785bea573079423752b783d6140a95ac0bb041a071a959c1930cc613fa8e3d1c707954ac60bb92af8c9e0db2956c3a507a94aae10892a986b24a92953c7870f294a96371913290830e3c42052a38a1614245bb43118672054c3058310a543058426d529f8c12189a090c125024207f294ec20907261b4c19e83c6a537061c1bf52998dca439a90bc071242d4a5e23b8b68a52b16bc06f8470a4d3055c934529386de1e4c3d051d78ca2475a948c51b0d294a3e2ec85fca51b082c14986d922721e7c1e5528b82f214248aa520f84ea) (ReplayFast.packedGroup 6 0x1362316c5d70bf918a6316869d0c51503626c940d09a53dd67a3828d1ee9507e8ed830ea83b140c0f584daa3df04ec09a8a08819b03340ab91eea83719e439f81a6a83317bc58648258d9e2094316436b8c9e0daaa0bc41b0a0505d62f58174a3df0fdc30691eea82b1e1c187511580e24452994d329015d2096412867ea1d343a4313541395560afc559430d8f061e44186828d06d528de0b083228987055c2614677946e19dc50e4a37826604d45814677827628da0bac1750ced47be8f7845aa8231224261540f841a4e32a03c2bd230144560aa9407222a05caa06c15b0949501e0aa9406a817054c9d454098a0213ec0c6917ea80f0fdc262c6090989209640d8824a80b054c0b7540388ee2d1a92dd25b02dd500636991e6a6bb0824099839126ba05c29ffc12303f94ff62a883fca7f7064c0c584a4a7f305841905319a1a64eca815c55126313db680e8e01081e40aa6e8cf651eda103c6e8509182421292312ce3d20fa103c84841cd8c9215d20bac6a30c4905c60ba81cd02e14fde0e981a6a7eb17ac0998ef4a77b4f9c03193bca7e7140c28e53f1a7e24fcc479832d11e94fce19c834512794fc64aa8b0d0656240a9f7d3ef161a2b9c19c89c8a7df4fbc1a2832d13a94fbe595832b13f5479e10491e6a7db213c19153eb8a2a1a3a9f4c19307014f9e0318240a1d7182c87592168ddf1df43c24181878e2b74315410f8bda04ec78f40938bd61b3c0658525040e189c41688230e5e1f4c0ef92c10e8e05bc0b98459021e024c3268133026e01a40c086eea7cb018426784088f17193c3c553e38d9e17ac31353e18d9e4f7e305815322254f763e9882ca7b7430c11553d986460d6a9ebc46100c6101a8fcd1f90f9d4f5657d92e8a7a707cc08153d1842244ca0d5c20103554f3e32184e48163182c31540ad8162000405653cd80b22042995c02f26554f2e10680bb02054f26069829ca78f0a642d853c583c207b408153c3841a07029e0c059080d4efe2e6811105954ef62d7939aa77711849cd53b982224dda9c0c47d27012e8e1778ba2846716a411946f18a461bc2424c58310914d262a393488a6b151c29a530580624c12986c24d26191c8e2a28722a42f081c90b53b7805e0fc29d6c54721b14a3615b928c84c309849d653b58dca44ca9cbc15d272d48de2409236a57b185c95e52b1871e4ac28e6c515239947ae28b91eaa2cf0f6c8b34773842e1dca28cc5270a314ece046857f04e1051e0208146a76310ac06c846ca75f00d40a552738c3e49ca9d6c63f23354eae2a985550d994ab610792aca753182c18753a7831213fa9d2c53b0ad94e8e9d18413082241929d1ce29081a38829d0c1eb03c6070a95fc01902b64afa9cfd39f08f211f45b3539f92e211dc4c0539d8b0610ca9cdc55b080d4e6602e81fca72f08d4190539588f22d1a74ace9527274e4c07680f11cd14e4e6ca80ef1bcd3a567e78e3101d63a529c8c20d01a207f29c7c5dd05b54e3629580d503f921b64368542a7170814105820911d94e263fa87daa70f148c5be49dfa70e4e24579813313bd4e2609e8135137d4e1e4c88a17027628b29c2c385070e286a9c1c2bf05ed4e062cc9150a42b0e9c90a537f8b4e150a9bec6bd08dd4dee065847b0b32116a9bcc6b50d7a1a3a084c48101aa08440845237841a48da9bbc5cd05914dd61c181c0a6e70ad407c53718bb217ea9b7ca050266296a9b6c25704394dae2568d6c99bb190c8c540db8a5214ac66e80db18b1462612e9188a6d3085c1468772a6cf06fc0425365818202129b1c15526c30cf49afc16f26bb46e41e34535805e0f6c2bf82170a6a1d14886870b0f5a288c2869166a2070f6c25a88392206459a9adc2f70efe1e529acc197015d4d5e08d8144a6ab2cc41578ab0a6a70fc492080aea2c3080c8b0448b837e149c99d43fb89160fec37453518a5214ac63480db1a854d3e25493371a594d362ec934b82360b6a9a4c67521b14d1e511924110414d161ea8360a6871f0c41053418afa1f6c3dd87c50f66108c00088208de71bcc3d950c9a1921eda99fc5270a564cf604f858b08654cee346851ca673176416d413f805a044c1f084b1027e459a99bc52909bd071e0f481f10182071a99ac5290a4e129a999c9f9138e17ac4fb5331932627cc28589f8838b07a40f881c3050e07128acc32105ad04fe8ac813ea65f1c2c380532da2a20f2a995c82124824402994c70b0ddd45468a887a4a64f0a3411553238a52149c9915325823645aa8c3c5d7230d4c8e08e84a0894f0fa425353218cc6064c1bf531f872a0e3c4ec531d8afa4c4e2a39312a6370e1417490e0a633014411553178ae215cc2d19144a62b19242b953118ab24b1a984c80125d71e4c1b652e38cae13ea964c0eb2203023c05550f58312140a40ec4e50c26137a210c08f0afa1082391c2f12202067440e872321e94b1e1898242a5431964348522386260b623efc7df21931c940a04d878c3e4a82682c08f0afa43242104cf184560aec3b8874c991f45041f84c0787760ee40df8c0699170bf45f54c83851a32a263dcadd0c4d317e321915a9827175c31f85fc981f08149114c0b85fa33aa5f1c11517c5301e34683ac97c717442494bd9a5921ffa57ec00b05952bbe2bf859295d7190c3004add8f5220ba50ac26f042a1b0435c83bd077e))) (q (q (ReplayFast.packedGroup 6 0x81ca4994b92895534ea4f8aada9061ad49f894d3130e513c48983d50402078455654d584ca0f42a69d48313052ab64a88153128e244c09992fd02de1c9c3c1940b057a0afc8c0895c925b2ab449652c1a92e2d6c960838d28bd225e42f889729a30aac46254cf95ee0aac55054978dae525aa66c0cb01922b12a65cb1705562aaaa64cad71305531e1cb8b42a98b0e241ca890ca80f0abc56441aba98a28fc592813302a606ac0b786a10e4e510c3c18b3f280e502aa62c6d5055e283455581ab82a604cc35e86b5289605bc2f387270d261e0c282940b05ce06aaa60c07102e14bce97994c11699530e1048201121d2b669fe82ab15b153061558acaa97f0804a4cc133293152f64b18975055a24ca72ece5d12dd52ee35e86b5050e1a42a5cc5e7211152ce1c68b30955b52cc15b8aaca7ff4ffc01147e58d6a09943f2828707a152ae55082af1615529e1578aaea9430ab448451a586960aac19f89ac96bb049c2524ac19c16103c81347e584ca1b0c5ae9397290650dc2e185a30fca529c8d284e3158252aca5c8af7068a5282a5cc34b2941529e2a982650d862d749cb94370b46101c3f285c329064694a53896da97252ec4b6834511f152ee19e833f120552e65868941069623caa53c4e3294d422e839908b081e38d2a59d4b316312d765ae94370b86272c132826709ca52aa5aed483139603045ae8968a96f28c4a5ac2af14154ff65af82af15852b1e02893fc95832b1c56051a5806601fa3f2c5530b3e168c3f2492d929a24b44a9495592aa46941a58339129925564b6890306622552a59c2af155152c61d3915296bb260c4a3895116ba244aa52d4a507260e5448554a5922e0e444a55493a94a0abca4954a5941a529455054af8dae1b544b54aad85562ab2496c2ad125952a6a54892aa95b10040324c6798ce0adc1578a9ca95325241568940a94b2aaca318ad4a93f2b4ca29c2af17114bf64c288ff128e2544a318912a1131af435a91269cbb24ec15689889693103c8494ac7958e0aac72e8b48958f2b1c72ec07108f238c272cc5eb28a52d76102860b2111261e5ae8987056e52925aece5d13012d664f082ab13692b5e56982ab16b12b064f282ab1371261e5ab82ab15a124e64c3893916ba0aac56b493992722b024c3ce59130d27ee4fd89b9055e240a478d49f25fa23e415688f0a94b0abc55e549f93c6240415589b6a89f26d44fa82af11fd4e4e9ca8968a1130e440c04e5d926a0ab44b44e59927225b2678ccf101d6374c1468dc299e339641468e5c86bb0d74361947921760b3ca27406ba95250dc2e185a327a616cc2719483048e1ad4361828704ca096c140806b272633c4a4f93f11eeb44cc7a3c1e3064133c6a528e0480d738c48448f471eea01c4035855119e152a6a549436a9573814078903aa953170c2d193d309c61ad413283d1293e529e702903b294b104481654a392fa2e041578acca94327dc4f0833f138d527ea4f834506962bdaa4fcb0d293b0cf45ac541d8d7a1b0ca0e549b8e1a02aaa4cc2bf2501525e3678b5aa92b11dc4f454538266193ca29430d8c9e0c3441153ff8d961b2408f93fea92728fc5858b8b28c62c925ecca1b15422c3c57f8ae517b22bb2a41d22729052f6610083b702ee193c305852517b1524636b83c6a91f28bc597838f16b50b4619282d0a91b0ab4564548b855a2b52a44c0d508d9060636b8180a90f1af4142837d28f15216992839f2695423e83d8e3b081e423aa41c483286d51e62c2827ea7474e8c718906f081e4222a10d479145d4f4e2ad8402a157078c9e9501985ca3fba7f5cb5f14620e3c59848c7a0323b441748fea90d327d44f082ad13690b464e58869272e0b4244fd427284121a643490ab161a0d2c4314869913e231c1a28868a90327841008a2ea89f513c1ae547f89c651f63619446a8f702f40834483817a120aa3cca3f055a2832a3bd477055a284e1c88393142551de1c88393148951d61c083aca8e72c2c1568aa081c3003c00880e0a8e30174203546f80260b52a36c49d09fd51ae4c99469827a271aa33c161284a0c8aa32c34514b10ec61a583b0a16742cc33d54638266080436785eb289551861fa84da8e7f213c18f464d8c9a142c0bc873e821f043c58f545f8ef60bd2a2ec3391531516e2eb84e52851516635e86b50d21515e1c8928a898311e4103807109811f96361939721fe05849cd942509b513061fb815523c61f3c39587bf0fca05b420a84b109814f5e2ad93d6a8ab154c2b8545382a64e0c15f830d0ef5514629c853d0b614fde099839104024fdc1e3544f84ae0c8a1d8c13504120e5428683b127ef1e8c3d3872b0e7a4fda39fc1a70e7e45e2a26d39b09b5512e0a9860b21d1512618f831d02ba0902a23c4e509b1120e241810698f70d2c94e85eb18f551163cb836ca8870e2c072544183c20f52a0dc50d283550fe04284e51db950f635e86b5252150ee09982bf23b705bc8ed93a8a7ef4fdc0b75281a5620e3c0bb9280a8734e6c6c354378aa615b2087c4e5021d50d61a993d0a6ff16ac9bf543389be192a88ac207222950c677d8f05081e36c2a17c33d26bf08249af542d867a2c32a15c22f06ae4fe29afc13307224d7aa14c4d709a6057c203542787d20f94269542587d2178c2a1524b86a6492c11787f8a84701841915421a17a) (ReplayFast.packedGroup 6 0x24c2d185a10d7a1ad436186d726be4d749fb815100ce1414035868f28b651f41f2909e88b32b74314435d816216842cf87e50512086c13d835d0a850ec673d80eb1c01043e4b783971281024e05885a30fca520c35e86b50762024c4fb89c711fe264c4f489f9266626d4a668203072e14941db845907360f441ea81e106fa1934192810e8c9b03bc9b88e8688b3271c4fc8993072e1af435a85970d86276c0bb864f08b2274c1a9913324a207840f18835063e45e4427850509fe4cc222cc64f0d9e182c15f88010f264ac2087c3b70a4a271c1cb86cf0d7a1ad42cb83d107aa0d4c0f081e313a6182c08789f108b2447c1be89db02ee193c15f930888b3165c36184db07ea189c9ee91e2821f274c4e386bd0b2e043c1be878b13b5043e4e986bd0b2e0af488f92690de21e240bc87d313e6505c22c4093876202c42d1877d299a1e14394809305ee0d14087847914650bde23c8afe821f02c4049877d07621e142d194cd0e5211e4326409381620ec43be85a3299a1e1439486b50b2e1b0c0878a33141a21ec43c8a1b076e0bdc5108353272e0f44899839b03c60c7c4278093289a28ea049c3450c12055404942f794360d142d18a3310f221ec2cb860b02a6024a087c0b107621df42d194cd0f0a1ca410386b50b2e1b0c0878325068a0ce41e8913315fe2a8457283830736078c29283b70ff9043e05883b10efa1e142d194cd0e521b3c10386b50b2e1b0c3268733026617ac1cb92f5021e0d4c1e891330736078c18f82bd109e0bdc3c0877b0fa61e4422d92b107ea361c59d410f81620ec43be87850b46533439482070c9a1ccca3180850c02043a399c5250d9e1ad42cb86c315420edc399835307a244cc1c1839b03c61ff6576831f02ee193c15e884f06da1e5c3e981df08b605541fa8d87160d1cce55083b70a4a1af435a859715ca054c5ec839b07aa07841be82bd223e502c3c487d303be11640bc841b0a062c22326c6cf040e1ad435e8aff026617ac1cb92f50c9a2d8c5b29463163a0d4c1e8913321fe0e6c0f082bd109e1ccc59a4729840e168c5208b690ffa11e439447fd961a04cc35e86b50d860c9419583d122662c9c1cd81e103c62d0418f82bd109e4a04282850b09fe2e0a394c5a316d2149435a8b0d072e04cc10386c30ffa0d4c1e891330736078c5a0831f02ee193ca2182bd109e0db40aa92810f2e2df428587d30e522e0a3fec5a316d2149458681330d7a1ad4593815328862d041cd83d503c2078c1be82bd223e1ff43bd82f28ffb165c36187830f9649a422d946116f91e162d18b8d14862c3c5b583450a4a1e145878133068a081c35e86b51652054ca218b4307360f540f0837d057a476a3c2cb6b0a4a290c35a8b0f02661b0c1a9939707a244cc1cd81e316860c7ca21884f02aa50e45bf477d8762520c4c18985128e244c3678345026617ac1cb82010c9a4bd44be897b25fa080409986b50d7a0d4c1e8913321fe0e6c0f082bd109e2574399d2810a0a13fa2e0c84f1b0d0ec6a4185c116b2520c05885a30b820c4456b83b1272a520c05885a30b822b5ca4b94cf06220ec42f58207068a28bc09992f516a62d1c55e946329960d142cb86ef00e20fd40b8926723c50ec61558a0d07622b22394c59708b611641fa841b283908b6028822c8ddf49cc0b0947e8b8325b44b4898311fe26144a3891327165294a4885eb026649643d1431196b60aac56a41ff872652ca0ccc3ab287902c6a4186b501624ab44c340b1a9061af435a86c3016206641a983d122660e0c1cd83a703fe07840f1831f057a213c188944f0b8228341578a3e8b83527c2e08b0b02662cfc5c592810c9a141427f94a28b830abca55834502662b5455985eb26b64ac2188d44f1226260c4a381330622141427f89850c9a25f2188c985250225720d5c50d0b810666a41898683035314487838f12b102c6a418199070606041cd83a7016206aca278311164a0abc55543118b2e0ed419c860b06222c2c3778a4514521b3c15f864f28161e143c387930ffa075c1b646ef967e0c36099815306720c32188c2af141a0abc18894ab026617ac19c8ab328264e0c377940a8623054c19c8aa5157204cc186c2bf02ee510ca0586a725d61e120d5c9fb0356529c59541ab961a514c0a9832b156e284456d82bf02664ac4a2187950d565052058c59727e2260c058890111ea23b447988f7120a1b541da860b057e193c95887950f261e1c40081db275102c64a8898327e202c44a48915126e257c72c89888163054c4c1860b27e202c4484890b122e24349f182bf061902c636a81ab28c624ac49f8311104602c20d5c20102a6252ca1d8960830306641c19483127223c4496872918ce06ac1d0820702a60ce40c094b7026605bc393878328160afc9aa41ab8e52319ca4188f1127224b40cc8383040e06ac0c093fc86231e0c3c88311051a1e72394d48311e224b449c8199070652a439483a12986054c19c8181121e50ec4ac4729925a52bca548e5d0c160ce463d9463121d0be6859879c83571b3c305833918f6518ca5b41818c160ce40c041998d6a066419283d113950666a698aad2906261ca2794b9147e2b4459283b70192182c0a994ab02661ad41ea81e1040e524c0d5816f21121ca439585e70efa43a417c86a103321ccaa5cd4ab055e28340998aab0daa)) (q (ReplayFast.packedGroup 6 0x12d46bb4bf9897231022c0cbff272a2fe45ce853922b910962928521012a1604212515da2ba300a9aac41d26aa4e0a9d4c40327822f242638bc4a6bf1494290935ea72b2ffc5ed8bf925b6300a9c1c52127054e2629085230b961232287c5210a46172c255850f27121232287c5210cde12ac287538b8b6e327a9c0c5210a4612bc2e5938110414e0e337850ea7034504246441d8a4a14842be841ca6bf023c20f405998a234e4209840d17aa352c02c914d84ce45329adc5210a46044c24753558f721fca164c5d1059144ae28d912aa6831b7c1e853338afa108a998c5f726fd4c5e1de86150d994c3615886d914f5158e0318562a61315942a150a9a152091297ec91b00e2266a2b1c563080d4bce03a807311e5236630d84d891af177416b431984860c6436648a19142236447585ed1151228697588d70bd62282975c5e92831176e2ef85db0d994b7e30b86cd0bbe136a960c8110aae51c403190b8a57f156412152bd8baa174c366529784be466a8e7c2b1041611e48e74ce78dc24462672cce719ca07f2945c6110c1e150a942c3cb03b21e8c39591b8a4cf082c1989231242d471e10591c6a2db082c06586d90b3211ec8b6525fa20243bc2105259841601bc15891c7a38e03e2262c1550989484637193d0a373081c9424607a372181a905c6db0d1d1aa635485bea3c7164490480aca3b7184c26c51a5893a140a53dc59b01922d72529c03f2181249e8d28a53124e0aac53d5031a5e652f22afc55f0d9938fe9d5856c969341fc5a48e3e95832b0481851bf881e3eea633cc67295146968d282b7055a24628d2ca4d055e24824a1cb0b08fa11dc4a1519387ce0f8c228515184160f228a5c20b0db24e041e451358daa16fa88ad1c701ed43e62b690e98a7217f2870c5390ad943363be90b38aae15b23fec7fd1f69422629c947095b72b6c7db8fe709763afa822c4b71f6540fe7db8fd909623afa80fc3a522953f060b0927321e62e349f64fbf818207227dec6bd0d62171a7d6c565226d3e3e2ab8570940f27f450382ad14013c5e2a992f89dfb067c0d18eb096830f945a04edb940229fc1c78a6a948b0e2452247cd88b2523a3dfc7cd0f7d3a2e014930c8e4700b43914aa58b0a2a923f2c1bd0fc93a1e10394c29cf71854a154e598672502a6efc59d23c5303e30b92be97b3187c9fc4b8d8ac64f9a5c4c15b257928562a28a14858b0f8416243fb87ba0fea5bec52b262d2d7623e921096b315749de4b418ab6150a27ac4f503292cee12987550f452cd6a3390f29657154c2d8417382e62ca68dc83c4964f0fc456ec50f0feb1fd43d847d589663a2a302c7d50c0a464a56dcadb1d8612d47594adb897212dc7dd4ad9854a0acc5654ad7a1560c82537c17902ee29ba55cc0d302052ade2ae823e8f9b1f3415282b315a11efe3df8a78955b269c4cf82ad133116f62de8606954b15749e34a418afa15fc7ae4a218ab611842d84a11951e11dc54045bda37e16f24fdc09525bd24fea4d875e921b293c53b82ad1509225e7698ee3095e3b6a43dc87b097612c481f487ba04e12cc80f4879a6822f8a3fecfe309763af23f2c03b217d1f568c984b309763eca3e9c5cb0be91df63be8fb10fa637723bec77d0fa610346ef477d8efa378a3e9c41108263eb23e8cfbf1f6a103c6f3478b8f163f3a3e7c2a913611f365ab82a915791efe54782ad14a11c9e1c387268f17379c2098fb48f13119489a47858bc62d723c0c57f011a482c055477d881e3ef23bdcf8d1f1e103c6ec47339f823ee222dc45b29011ca636c915123951c9e0bb8c0e8de30ce4a2546ef9e2e12bc77e464da8062d5a303c6d9079516f636c85bc8c0b433475d4535a37e4722082c1e303e6041222dc209040a264a22cc45907120e54513445996860e1c521441584ea061c1cf837e86bb04742f24311a52e2e22168c38b21c2497c94541999c1603ac7414175830225ba079c09328ee0e5ca5b40b1a752074c1b6409395b20adc9fe406b80d6066403586b5255a024c5ac8093016201ac35a92ad0b46165c10382d108b2533ca668311292e2af45a39395068a17ac1db852500e20d74597838d0c9e19341fa845b0f9e1f343ea87d10e561efc413879310361c6c3578173082a19e40ba80f30c0a181c0e9853506dd193622c86b500d64ab41ae8b2f05a2024ca6783450162168c5a3911516a61bbc05885a30d6a01ac9568b470a4a533c18885eb0b2e532c30582bf25810d7604986b500d64ab416894cf062217ac1a29483112e1af40c3839f06fa0d749b884e5208911661688093040e01ac35a92ad0696533c18892c30bd61162168c06b0d6a4ab43944093a90623fca4186b500d64ab44b494830d6a01ac956896d299226144a385eb08b24a72035c6b5012601ac1d394d480d71bc45ac86f10e5201ac8d2834515ed01ae378806b145e0aac506406b81621bc439482d1299e01ac1c185a30b2e04cc3268b2f299a2d1c9ca8525222a53040728b530e4e05443e5845b07ea51f2035c7e50162024c2d185a10b3e520c35e86c3232a0a24a3c801f21f2150ca2d806a85a31f9404980b10b42167c36183a10512086c13d82d10de21ccc3bd82ab145d1dee50687338de21ca4a6781330c9a231404983a106ba50fa394d48329911bc6a4188ff2906244ca41896d128e53244b4864d8162) (ReplayFast.packedGroup 6 0x14942908b6508ea0264237852316f201ec26883ff08020fa401b80590a3e10a421585430bbe126c0118079016e2e0c370856b0d9a4c5c54683bf04de2c8c1108acc816f14845b8851f0bd22e145cb86dd0bb501e62908475170215c423e897d016e01e408340998a4214945b280370b4616bc5c08acd286e2e545aa82ad195501ee290852516ca148c5bc83e9006e11d404c84710d86168c5c0847d12fa35049d894550822227c03d8bc8813314842928b650a462de401b847503e6236426c86c30c2e11ac01fc4290a8500de29285210a4611d404c819116f22d9401b84c708d652242d1897d08fa2e0201bc47501321494290819116ca148c5bc88df23e2016428f846d099a0ffc01b846f03da07940fc80d512fa11f45c0803f167e44dc670403f8a4a14845b284cf227e430401f81c30a362e142f48b8324331b84873513fa27e349c25d8c3aa27f12bc89f44cf8a4225f402189f309ca01c42b58083178a12bc5dc40378322148423a80990a462de42928b6508da100426788df0d96168c5c0847d12fa493c9c69299147a486401b9236a53314840c8852516ca168c8f8805903b61a8458485ed170627cca178b9516a9493e29081db0d4208341088a3d16aa27cca178b08967f148451e8b850a3a143494c446d88d611b436181f309b506469e380990a462cfc0c883e9249e4e549c58b7ea49f148c23a846f08d607b426391cd16fd064659f93c7013211d46748b9307ca2e6404c86bd0a0611d49e38b3f19d22e4c2d1840109fa493c23e851503222612927c099278e168c59f847509fa14545c5513f896630ba674c47509fa148c28a8b7e967f47c402c85230bde2c1c04c93e308ea4f1c5c983e5173247c49e3805908ea0264927850527c602d45c983e5099a1af487a8b3f0a06168c200847d27da06460c6819103c20f9401180b7227e01e47c74b3f8b461af40e88b3f147e4dfc67489f4a7db1af40e8891312ba4dfc47f8ce98bca04d467453e388ea016404c91f1278e17bc1f49261098e125c9eed37f08d549862918b0696f711aca4485a312f611f45bd524f8bde148c27e924f098e2c1a927c46b08da1af492744fd89f613f435e9260a78f149402c91f1272a4f7205ac19301694e5628a865709ca191434751f18a422dc42928b6108ea02648f8939508d60f945cc53958b461af43618475013247c446a8b7326fe11f424b8973283a140c2f280d5080207840c893ff016e44fc12c844ca717125c9bf51f18a462dba674c2bd25012e66235846f098e0ffc0f6865f0a052e4ea0e846a8cbf196c04ec65f0a8502662928523013a109c5b18ce9013a109c216809900b2149428f8b690c8a2d845c98b9923e24a666b784af096634bc0218c44a3e30f9c8f84b938a4a02742138ce916d22d84322842d07ce016428f84b5095612e49ca8b931a4e47c627b8497278d33a604e8525084e01645b085ed15fd338636e86cc813b14942908b65013a016423a8ce10a422e0c6748b850bd62c22674c5210a4a47c45b24ce1970250dc2b6847d0aae25f406a8470813b02645de83e700b21494290851f13e62d945b884290c92191404e8b5507722e542d1856b26122a342ed85dd21fe2c8c19a8ce1095633a25cac5210a4a2d9423a8b8108fa25f406a92ab0ae251545ca409d80b202645de852116e219242928b65085627cc1f3929912fa03549c5809d19d20cf4584409d80b211d425a84ab09724e546938c2f098e0474238809d1a354e5612c8043173e30ec20884c718654e2e2908b7127162e142f78b08a533026429089f307ce01640ed86a101c611f40388b8125324e2c5c2867323ce0d1c2b58a8ca7171b847d6868ea5332f342b58082977b14842918b7881331484291809916f22e262928523084e2d8a04cc43b013234d49f185211712026421d843f27c64e541f380590a4a14845b285a325322ef42b284e4977b2ef42a152998a4a14845b28d3517ee076c35084750ad64a645c18b55193e439c07786dd12fa2e14083867113e6019c1a591e6977b2e4c290851f151a15cc322864913e6177466d90ff066a2c8a5cac55708e12e269c58b80813b1484a2a8b8108fa10444be80791771026620993e3272a2e2404c809d086607b41f38475177a131c09284710b4614845c0840d17292ef69f193951712026404e843303da07ac1f3805908ea2ef423884cd07fe14840f7851f16e24fb425d84af036230ea5c4d3e307ce016429285210a3e11d40f181e503ce2d945c48bbd08e213341ff8b71097612bc61d81b927d94ff61a28b08a7db14748a384e4977b1b0c23284da97134f8c292852116ca079423a84c708e2168c1f3937f17122e049d8840d08262e5623e8bbd12fa01e4a2a4099a7c614942908b65172a131c23a809903f21b2c2384099a7c62e5426584c707ce0164290851f03fa02645b884bb0a3e10342098c33177a047488d4b95a7da4f8c9ca83e700b21494290851f08ea10fc9fc84af172a2ffc5b293c108564ff426d90bd006a04145e280ed12f94ff6267846703f94fe62908b70a7db01642a4843f27da12bc9c487bb0f6643dc1f8802f17b54fb69f180590a4230ec25d8b70a7cf14942908b64a7c701642928515084e2d849eecb6b0bde2bfa9e3d3ab0a854f062aa86170a854e562169394a77b1b742e353958a4a14842148b64a2bb)))) (q (q (q (ReplayFast.packedGroup 6 0x2c25cdc0df0bb64242110c2b504422e66064859b0b9e47a407c4b958d7a1b2435a93ab22612e4e77084b12049225e43d889696f714dc29e82db28912c863c28d86954f05c41049230859304541644a3b8ad2150a2b7c5370add126624c90648e9714dc2b647238c2a0c7a37bc26f07760ef41df8c9d0e4631f459086f717ea0ccc6619227176e092c1438cf506ca2a9c52582fd04ca336237bcc9d04de2dec3918c7d1a66327459093b30eb61d2c137902b1a321bdc68e86cb172628ec22e93cc97271c8c63e8d33193a2c849d9875f0e1a4bdc0518bb717362e3e07580aa8def1c8c63e8d33193a2c849d9875f0dee1c34051842108aa4f345db8b9b25912dee1258b7a8e470a0c5fa8c9d0e4603ac5bdd227176d1c8e1df83bb25ca3474699828317ea15f41408cf50e46330c9138b9b16f6440469b870f101a1f72391c3bb077a314c987930b1a4a34dc3918c2c96f70efc1dd92e51a3a34cc1418bf525ee0f7c1378215176e2e6c02591010e0e1ee43749333022a04442738d2525a230b259fc01d00220512590c26f051a31f251dc55704ce15c42b986e10b8d27c631f85728fc71d4c9d740cd8b3a03323d4cefd1c8a06847304783a412288a313c217011a1ba2267cc511a62489c267451f8c7e137228cc32b125913f6294852b007d133e5e785290a56103c01f8d468933424c257908c890f044c25985cb092511b69ed827081630cb415f864f0bd6517c3c18791016111965c680df0ac510c6038816c8803078c89943ff8c26134a04ec7eb0fc500fe2ab8402806f00dc232803e806f00dc04e8105a182003c408409d88ca121a03dc3a5240500fe01b8b3f279a100201ccd0d19ee12dc614403788ea00e401f807b006e498c34385fe807f148401f809d27fa27ca05bc211079d027601f8105007214840e880b7013a2e0205bc6dd0dca2e1405b8b54820b00dc2f386ab0d42189a05bc82f0f524b0c584409d8a42148c5bc803f0c4211d42d9847d12fa035424c856c807f00e45de807b0d6a148423a88df17061b845c0847d12fa035424c803f08dd01ee03d80370bae150401c86b90d6a1acc290852308ea2de404e84d703d6078c0f9815b13e611bc21580b70a42147c5b88d6b1792096488d8d2b0962310205bc52108ea019c0388b3f12fa10f4082409d80f6148401c80370d561a8431d90e10c762e0c36e86e5170a2d544f98c7b161101ee01b85d700721ad43588475084e11ac05b846e807300dc23a807b013a00e42ea85d70ba60ffc23693f9099e02dc26b846f0b463c5a1ffc07b0a42109c5b8426982662c0201cc09d08ea13f4134803926fe109c5cc403988ea027427e82690a3e00e2134c3e907ce0f945c94039a6fe00e4134865f0a8610c423781f907fe1b3227ec52100f62dc204ec52316de01ee04e8621006e1804290852300f62de401b84750a2a14842918b790cae109ca0485d709f913460c9866306f9027603d852313e201ec9c385210a462de401b809d14762c1c09d8b2116fe14649778b8f09a12c86333852300f600dc9c3809d147614845bc85ff0baa47aa04ec523160e148c04e8b53077204d40cb85e70d4e075c0e886a1010a13445bf83970935134629188db0a422de428f865726624c5c3668b210c660cac611409d826a065c29188db0a422de4353851f03ae074435083c1013a2dfc32b9331160e021419e8b8f184618cc366409d8bce126c1cb839515e901ee04e807b0a4203544be847d21ce2e021ffc6bb09a202da04ecb7b00f607b48e681f90a3e00dc95e85f916f611d4213846b07fe0f9403d81f90a3e00dc95e8613013a1b325bdc07b03e600dc361846909b218fc361807b03e611a4a23449b8a1a49540d544998b560ffc238407b80f6119601b841f8c7e139203dc0370a4a1484291847509361b0c2d784990b9217642eb807b09ae11940f58d551ad6333408a84950fb61f14212841f26be321c04394871805126e01b851f08ea11bc238849b07fe0f9c01f449ba57a175c2e981f509ad1266361942726fd00e629c83ff04d100de01b8039090f100412c8d4108222f2202cc49700b100e62ab803880b3185ca144039807200dc02c8407001e121c2928b61218235ac2578d2a890f101c0078037090e43049d484131a5509a69bf846b08e210c40f988d90a8500e624d803916f6125c1f4847504d2109c9ee44019a5610346a042698072109c628847516f6100424d84d1007212641f480371a56104c5e4826908de03640118033089909a635a85a328aa50dc134864a96f700e401b842716f62e542ab8c6f167d2e5601c842716f6155c5ca4b7b8a4611d45bd4b958812003c860449b8072109c24d4b3f9a56104c5e4449b8a46126c01c805919d22dbc2f78b06899f07ac0f9937d0a05126e01c803708ea01ec24d86c30d7a119495b84d6893711d401c849b03e6064224dc475006e01ec01c84d70d7602dc0c8c42708dd02de0f684670a0501ee26a84d303e61b0c238403980b200dc01c807a81330ce4875407b8a422dc46b584af096634ac0218c4080f348841e34039806e016429285210a4611d45bc8b6500f610041ff84d100f207e406a80d908ce25f423e8b810072026405f844c813314842918b7907d2147c011849b023a150c5b88bf9106635dc22680c10a3900e6860852100722f2403889f280f3) (ReplayFast.packedGroup 6 0x21cc0a2815302660caca218eac9af71b7c1ce9441230135a68fa8d689aeb21f428588de9ad3492c43e850b11be22fc45988a324da2edc0f092a911c9354e74e8e4101d63f9a6a3c13d0bde506a69fc5af07ca0f9c06f84729a6f426c83d84af214534ce25684a91b4d1a6606f8698889311d42244d319dd23bc42748eec9a4b4ce44278123029134761aa83d09a330d5430a831f03c60f5a686c5df093d17a62f4944a9a0f1b941b04cf588ca0a82674cb4b056225ca249d1410925112e242844a99c31b3427b8cd885f30e3c17c4cd98bb61292665d2e508a1330e1cf91ac990b32145474caba3f2377a654d06f213212ec78843758b120dd413f4c87990e296264ec33d06562982643ca5d055a291a642c925055e29425afca5912360aac5234a15942a0f5259ac61f16692a165af8a84972f2e5c15a82b311f1320e2eb85fe950b2be4542894896bf2d7c4a082b514b12d7e15982b7123526264c482b116bd2f1e1598962968b0ac45ab49958cee265409e89c8934f2f1c4d34a4589e21472514cfeb148a28a41ca8b44948b0e1c5224c3f922a0aac5074c0183ca1ad41504b19a21243143b949d593aa2c64198832b15f12f1e48082b113c52e5e477899f056e269a5a6c5f70a852cce1d2917693b3279c1c689d89633272419389e2955f0cac5574a85856229724bac975150a0ac45a64afd856a0adc53b4ae38d7a0a7a56cc6df2541275657389d5067a2c6255dd3691ec928de8b3802f2485146628c88f092df4f54027493795b22aec1548b4c926724cc15382a512c524ce55d82b11265170629e85c0905320a44b78936942b0794151496f854e0a944b54937926e0ac455f48a79e760a347af487986ca2bf413947ff81a60a8a3f3c61f146d1d6e27887848e8b4bfc515472584fa19841c045c184f2211a2a7c38d057e49e4953926885771d6c3b782ba8a9b11742b14501851a293a276c2430ec6016c15044eb88ba101a262c5d709e212921fdd05f09764142165c593218a44920d4c177071e06a2113c5c121fd089629e85fe81f703ec49482b714fd03ee15982b512dd013e14693b2800b001462886f6800b00146bd400d896a4eda002c3bb077a00146bf800d189e332a006c1f503f2079c0f7800d190a03ec01e82871a0e089416f804e844b0a1c683836504de0eec1df8c83153503ee600802f001a32142a380fb032e0a2413783bb07720eb43338aef19522014146931881f709bc511870721a6320c9d9400d800a35fc2a3826f03ea0eec0fc81e703de0ef436383bf25ca354c2be800d1a0e089407d8197050630040e0808f015e1c1c38791430f721edc21183f109ce09949688ce509ae35a417e82df09122b8a112c02f0506300207dc00d1a0e09bc0fa81f903ce07bc07d914304ca33940a0c2fd05be229a07dc00d1a0e0efc1dd92e51aa630fc141857d1802023c0ce80af0e0e1c3c3dc880d08464eb49a484e70cce14746ba400d877e0eec97280051afe0fac142800d02821a34228400d800a35fc1df83bb25ca354c1378215050a003461f857d0a8e089407d8d690bae079c0f781c30d1a17fa112c3bf07764b940068c3f02220a1460080051afe0fac13784510d1a05040cb83fb044e089416543fb877e0eec9728d53011e00bc1ed826f042a4ca2165c3bd077e2aaa0a0c3bb07720eb2006cd53000a35fc36081ef180e14046ba92d11ad213a42548878800b00142578d69097630fc08e84b51aea003496e8c00801b001425d8c3f096a35d42578d69023a051c683867118ae332c2a3800d1aa64b9c6428aef218a45c2006c005097630fc25a8d75095e35a408e81471a0e315c665800d0b9a0f6c2be8a14801b0b9c64340058a8e0f6c1dd83bf000a32149728d530afa0a0c600802f22ce023c3d687b70f661ee4392880f0846108422a800d187e050417882811a0d05063eb857d04de08545cb83af02fa332c62b8d690b96044c24887d309d60fec3a285f302821824262866b0a9a1f9a0bec10b042a173408887450dd2089c9bb400d84de08545cb83af00824c2c66585cd0e8a15442a7854d1a7e4f345e3804b001a04540be82cb0be617d436786690cde13b43ff42cb83ea07e40f381ef05c6013e10e826519c900160278005193a35a2027c57f0a8e2e5c13783af187e0b2c8b3804f1666332a165cc3f0afe151c1f58b9704de0ebc1998ccb21ee013e17481110b9a00c41ed82150f5a1edc3d9810b0e8a1c94027880f26ee0b2c2a687ef028217cc2fa817706ce08049f04005995600146004cab823a315c66591030eb235d41b28c87828e341a002c54704de321c402880b1952434c3da828d000a0fc264ecb33199617342a3826f022a32741f89167180232a4146800521a620146434c9d8afe151c1ed826f042a1eb43d890d30e8a201c6438c01011a4ecc112802f0dd1321e2bf87dd050e341a599c57f0a8e0fac1ed826f042a4c2c62b8333187e35a4017808d22ce044c2e587ad0dd2434c3a2822527651d4e29492048e8714e42b9436982ee0da203dc20f00f51aa62e581131665073e3a9814a81f70f6c98285d10e8503d607a81cf01f518ae354862a98fb082c15b80cb233e4dea63dc361064131be1c391cb02ee4a4a629c6a306d930b637283d0985319648a94c23874e4d025fcd227225d2fd637192ac979f14e42ff4bb7871a)) (q (ReplayFast.packedGroup 6 0x5dc103885100420f8c00a83e507ce0fa444d8145071604cc6ce92831b3636ac6d78da91b4206941368d3309d2014405382c4835306a4435488991360324103802107c600541f28875028a04cc6ce8d9b1b4e36a4146840d01f1221e2b588b490e721cc440c33d114521fe198833d113521ce192886b118a1b8c43983d090ef1854190487387362312438c6e307360f42436c6d50131130e24484c290d713941a748679e2612bc77b4865817a1142431c07110b1217610680b91571214e1a0834d1619207e15a8b5c88970f941f4844a8f2b50543ca48038da6471a3c7c6d9055a16fa3a7c2b7055e1d3a3bcc06f04411d3e05888908e6b07c436644578a9217341648779103e4c1a1f7c61506390f662a4854520f90d3e00a821d04ce08b218cc5230a421252116c3e307ce0d3c836831907ca14ec83e857d0ada16cc74e83e920ea41941ec825b1e8208542a8822d20fe172c2a2910e845b0d3c1f183e51d3a091c18c853b20fa15b42d9825b1e820fbc83285410042115c3338591100a1d2411682fb05fa0b647fb4457863215042fd444982d23bea1f7ce9d07c60d3c132902086333a741f1834f1c420f9c836831904ca096c8108f4107de413c14382811d1a41f47b3802701d61124880434f8a820f8c1f283e707d20d3c207802b210e423422b85b30c4a4c7424c84b11e0a450c2b585fc88af0d3c20783e506320f8c9d2853b0ae2099481683ef20b2096c7a2862507ca00ac14382811d263dbc075896e88932bec02743ef87060f0c46283d78dc60f421a7c45707ca0c641f38e291c5a11241f7802f1b2a3a74123826504b638146e1822d0e9e1d343c7875d100e1cd49d283d7050e0d3c6f982df1c2d1cd61f283e30b66442c312444987ce38b41f48e3707ca0f8c29d8449048e15c42d98625263a450c8c28db088930f9471483e90e6a096c22491a31b0e34fc44483f7110d1cd61f38e2d07ca38a422b83e31b8608b43a688070e6a16cc312873b8a8e442a39ac3e51c52370c116874d0eba1d3c3c7875100a208541f38e2d07d238dc18c83d90a7615c49d282651c0a0d3c1eb8df3022a0b7c37a8e17012a0a046e943d787ce38b418c854100420b6416d861506c60c8489281e303e6374c1eb828304ea23140818852869f1504010889b069e185418e888d05b609d4924434f910618842b5834f055a229222bc54105f6008416c8015043a112413283e508ae103c7fe902d05fa3d1222bcdf31c0a0bf46e14449803614ec1d4c25b04850c661f183e50fa10a1635d86b10c9508b62a8822c82af3c7c258909c81ef1aec34840b1875202c407b88c5004200540a28157114621f410883d50a821b8c2fd91f5050a239c47293f510dd0a161cb838b1185055e00a8211003614ec0ab92a907ae090c9e48285010244720abc015004205142a091f505b634fc1f28319161a233443f88c110e20ecc0bb82010266055c45b82bf0656054c76485250a8217ec1f388a11e1a115c92d431987060054010814523ea228c22483190e69112645085410bf647d41f283e90892230c45d88670d9e04f41a2820125ea22746c388bc8893150401091f505b6055c39d844910e51cee0bb820102663b3c15f88af1172193c3678d468e6b21dc4408bb710e90ea60589215118905fe26f881d09b503de05888c5002a0c6429d80d3203e4f2c59986b523120a8a058c8c5016203dc39a887d11460bec42f8d3f07ce0fa48fa83a9255a1ac437190f502fe23945db88be8e6b01ec43e46f9840e01bc9b940f781ee23121dac20f255103de0ab88b28163231407b885f0a0a34fc1f283e904061cec8fa80b1076a200c0ab88ad113622ac29280cb071a04cc1d981770c9e069c39a873d0df220fc0a8815522f222c445b861309b5200e00a831911710ed605891f510be34fc010854105f60b740cb83b5119e22a446143b5917e080c2829499114502c642f8d3f0162032c43540b190be02c44328157a4963a72058cd3f02ae47d4058817710cd055e292886a816347d41da820310e6219c1c780b103be1e5c95882bf10c502c62a0853f0a760f941f4815102ae21b426d861310e202c4431473b918a308c19291f510be080c69f88cb0a4a032c45f886f11aa0ecc0bb813524b60f941f4815302aa22cc6c388da889721646c3885c81ef03dc42f4319a496087207bc8c5063203da224cbb710c90c6603d8d3f07c60f9c060844a8353083c952417f91d2230c46788e111d621cc45c85990daa0ecc0bf85250196194410393de81ef231469f85410a7e464c05191f510fa237c224873b111619946988d75099e03dc2d286e503520c6498b8285100642da698c8e71117150400d853b0dbe52c461183a707aa1af434b81e50546090c1aa85fc8e7739041428ee8835314ec2b940f7840603dc0d488be81ef080c39d87171116232c47180cb056a03da44ec8ab10ce230444e94631185237e925820323ea028c45f88b311be239c6b481a90e6a1e4495882bf1145237e01083e707d2377c1d390a71146237c4378133071634c2224c3e307ce1122774c3e707d249b427d81ed0d7a0a8274ec015043939061f383e924da13ec0f086b107a9377e1f383e925c50c6637285a523ea0efc2a0801b0a7e14ec9018c2d03c207940f4926d2172199418c4d7f83ca4672454c52511520afc4408021002a) (ReplayFast.packedGroup 6 0x15642b84afd976a103c67e4a3b9476348c2078bc295734cd41914a3b881a10445dd4a198a52263a4d3c5f50a661f724bad39f1ac125be87b80312191238e05e81ca8a9f33945e581691885036e2a781c501b62c0435b81e911c644cc5a581fb03ee07c4672833d12dd238e4ba826511c52646320857492eb091c8de82470a9e26444ba8bb101b62c041a0896e9323264412391430a9e07ec0fb81e903e207144b78c4302d233924c8c2470a9e25d632085fd0a9e19043a1496f81b627b2471c0db1505147e4718b6081b7153c29480db095a25bc28f8043188525be9a780db8a9e461c06d896f1a5212dc0428c3c92df153c8c3896f008630f24b7c54f230e4cdc9b5454f8d6e1afc282868f01b625bc2a78b7692df149c16e896f0a0e290a4b7c52705ba28f22a7c0db146a149c2858b70838f14ac2b58484838b18fc8c540db81b614140e240db838e0eac99181c701b6153c283852912de2c3c1d2897519c635b44c7c64909c125d65ad833d13f1153e0e383830a0a07a40f8852701820e941d581c316aa149c5c286d30256149c584852916f227cc104936281b7036c2938b7081b7071c06d83ab16ed036e0e385050a5207a40f88b6f018245ec1d281c3166e2c045a589750a9e2c7c8fb852916de14ac5b081f70d8a0c8410f83f701b525d619e89ec838f14140e3496f8a52149c5bf8b8509122dda493c47b16c123ae6949335198923a62d7852b077e2e6a473c5ef0a1a19e2472d31f131e0e244c8407d802201f2471c47b16e5238615582b114a1237e5c692728d530bbc0b486a891bb0b8c89692d48923044c25884908de7152425a866f0de6208230bc61702b6135246dc64126e1235632b93ea919f1c1c51148cd8c26192a227c427089d006e19e801a9197196c24e93a680c301849cc48c981ba008a05dc0bb2785231634685d727f6460230bc4d324e6185c16c42bb85764eca461c6570d212306113856317b120ce2a188330ad922fe1038071236a44d245ec5590c7243b495e85890a85157e2ec933905ae004c117821c8163156c2af409d813a02c200ac015169922ee00a926e8b8300542e048b9802a28ea32fc0150cbd22de00a93c08acf00542b348b5802a3eb2459c015251522c600a91e4915f005499848ad802a4c22455c0152435061600a8184915300549bf48a5802a494a119c015046516a600a85a88167005405948a3802a427a423c015108d228600a9146913b005489b489b802a435a448c01521751e1e00a90bc804700540114543802a150a187c7a30f3e1e1c3c8830e911f16dc98e488d873e05120b9c20902e51d3e3a7844c8e6b07bc39a488b856e452a261c6d309851e3e2cd878e91131b2c5ca40598a720162443c20b2619221606591ce91071b8c68e400d8a920032440c6e5223121fe0c691a490fb00dc61c4875806e3292439c0371a4121be01b8bc090d700dc6b14867806e3322431c0371901217e01b8bfc90b700dc6b24859806e353a42bc0371ab9214601b8d66908b00dc69e4837806e357a06bc01501ad0c361c5830c835708040d54829867a4fda3d4c20528ad1d3e229851708651c4e0f183228cff00dc681467d805e288a321c35907ad183610792128a831ad490e453f853a1ad40f291328a77032c8e344c38712454222bc34724b1027604e8836889704cc037817088031cdc3d083c486370c7418d86b3080105ae103806f02d50c3e629830e87d319fc34d867c87cf131c92343e5806215245d143e38c6218ec3664157a342055c422434f802a1974330930885bb14242868b84858b1ea47354245840a080c4b441a99052249a053c0a707260e4451c40a7960a0e5450c408192ea2bf45e3892280ff05a46f340218db24cb200fcb97134d005600a88a2803701c48e3401590de235400f801500420d3c00d814b0101007e00a8021069e052c053847d0352007c43583e307d201fc42d40818276007c43583e307d23c3c76c864310cd01fe31f8649112d006e1a780a710d6008400a83e507d2091446d8d870c2622cc437814b09b6054c0f581e303e6006c74e92a900fe231442f86d9056e499a03fc0a710d64aac46293cb0db250bc43e401b90de029c00f886b00360054033808100fe4aac07f88c50db24d748f3937510f9091625e84de845b0abc6ec41a586b2308a053c8e3014e3a72058c60d0985029e2b5886a803f21bc00f8873064a21ac2a080210a760b6c0538615110202c446292ab2891029e00f886b014e4aac0d241a987ca0f9c23a84772912232a0d2c87f1189029e053888306562212053c341066a226a00fce9d10e60c9443585410042007c0588331034a029c43141a587ca0fa40d2844b0352361c45941a9816234fc43588b1119218548f988dd0e9e45b20d2c0b11a7e21ac0d288ad10b211e41fb8c7d110d069643585410042029e11780a6803f091400f801b002a01fc0d2822d10d618fc17d88730c42150401083e307d20b6c0d48dd71bca37746f682e308ad06a6439886b0a82008416d81a91a325342136c7ab23d2173a0d2c01f10e621ac2a0802105b606944464245803e01c40d4c87310d6150401082db10ae069668c833d1189029e16d83ee803f0c94439887f118a007c19588a2803f006c29d82450042150416e801f0a7e09fc00a807f1156218c42c888f03522224389873710ea))) (q (q (ReplayFast.packedGroup 6 0x270ea1a8353016e1acc1438ad692cf0364067848480b3100c02c933c92cb4644226495783fa01849dd493b85c62e5a47ac05f00b607ea248c5cb092123ae17493b891af2d6467a8b8c835b06b40fd46ef8dde235c78c84b51df1235e25484ab1e011bbe3778f20917b032c2cc881e8ba717e404e85d30baa170c2e281fc813b43842fc4061813a0182450c09d117902c604e80b09067027441943e3813a0f8a44dc09d11ad1f8e04e8ce08f53027466c41cf813a073a366c09d21b91b2604e87e28d8b027496f46bf813a4e3a35bc09d1c7d176e04e85da8bbb027495e4561813a42a22a7c09d262d14a604e93908a4f02749d54501813a1772090c09d024113f604e8560899f02748a244a7813a2282244c09d21d9100604e912287ef027486f43e1813a226a150c09d21b507f604e86cc83f702740fe41f7826a1bc20f8c205072210043d441e99166192a0e3d24121ed07163a185fa813b489c04e40db8a7215c204ec6b703d2036c04e91330d8a07dc9038321038a14a40f884e11396071a0f8c6b70a521b14a19409d8a52137c06d809d0a9e271a0e3c0db177507160e2918701b635b40f881c70a9d07c604e85290a4e27044e284891385071e02090c1038d036e13280da838f13f41f040db843a003c5ca915f23ee036c26786c903f6071c15181f107ee0a84346937112c90a861fb8a1903ee1b141508ab906bd0fde32483e196ba350a150c09d02ae2c020f8c21d007a47dc06d84cf0d7e1adc0f481f10a4e07041ea83610c821a4428e422395ea0fdc57841c7a2be087c0e38649252d071e5ae9350813b071c47a809d04461b240fd828104ca0a8410e800f23a631a20e3c8f5195a087c0fd86c9054602741f081c704ca457a0e3c1c70496027411188f5050209942808c8887c3489c47a8bca838f02748fb83e1038e14a429388eb19a6129c6b948eb813a088c1c191f712ce071c25984bb11d523d650c809c87c3088c06d84cf0d1a027462f81c711b6333a12fc25f2621088e111809d0d6e07a4913826522be087400783d5172a2f5c04e864106c1088e04e8265043a003c5ca922722be088c1788afd19f1088e04e8265043a003c5ca922723ee457c608409d838e027436486bf03f607dc35b852903d207c43628527197a129c67183e111ea33cc2e58b8519ae0bc46129227240e2ec41908c590546325c93a821506fe4cfc1418cdf19de1a445f681030a8a15f433880eb221a255c111893a970b0a0404e92271762071c65e8bfd184a00a42938529094e338c089828717da0f8436481fb18f233bc64b82a112aa31644b6c25b0ab22f0c10e4955811a085c025895491eb02740f881fb03ee07a45c241c7813a07ec0fb81e903e2071c17382e511ea25b467281c705ca027417381c511eb23d4626496d8c820e0c5d041c7813a071c174896d19ae345c66e8d0a9743099435b81e9268925b60e382e9013a07ec0fb81e903e225b46798b85838a339258dc25b147746ac1d4496d92da071a4bac8f1027640c24b6c2e9057a1b240fd922704ca0a048af821d0542003c5ca8bd712cb036c26781f70d8a1a3432085fb06be14e48ea41c7813a071c4b28c2512cf1b240fd81e9244e09941408ba1050e2f1c1508c1517ba3064081828d049603ac48c49658432027499191f719c60f8408a9227240e2ec4143828119de31645f68c79192e012c013808d12ab48fc02748f5a3ee33ca0e3c09d19ae47dc615409d81b6133c5e0809d038e324c2458c1905d6326c34693710c7e32b2245c041245d071e04e8bc101b6133c17082df1832122c64d409d8d6e07a419291331782489c0fd81f70d8a02744aa89650206071c18f8b1b0c7e310c0fb83250d8a0c7c91382e117462eac07581690a5723d419388f8838f2f0436481fb038e156412d821d001e004c12091dd2671071e5e085d903d2489c0fd809d12aa259408181f7064a1adc89986c50a560c8458d82d90c7e004c10e856b038e25d24b2cbc1064a1afc0fb81f10d8a00f41438283043a30ac1bf825b05c20c846278cc092ab02745e09227064a1afc0fb81f10d8a0e0c17582df0786307c2ec8955007a0a0c10e837f04b645624aacba103d20c9435b913303f62f7408180eb12da23e431f854e813b1adc0f4832522662f0491380db099e1afc0fd81f70a5207c436285270082481c2458321245e0df44aa82df07862eac51d810317d203ac4b1894d12b2259c04e89649477489c02080db099e48bc22392dd003211145ca8a3b198d2556020920701b6133c91781fb0d920a8c19286c503ee0c8424591430d6e07a4899922718ba330417e8955170a11142e3892c92ab2ed435b81e9064a44cc0fd810317e624b4075856b12a92ff606d8bfd099d2f060f481f7064a1b145e0821f06421adc294913328662c6a5ebcbd71a76103c6a64c1198622e842078c349783036c2678bc105de0b8c1768bc7240e315462e8bfd8236051a5e3c6c903f63044615825b0ab20a0410e82a11787003c1204bc18d9207ec638920704b61564626821d05d6003c68b923b04812eee0fd81f703d207c46724ba399820a1c5f44b9ba1ee1eb408581110b9a4ee42a490f712de1ecc19c92f0972f0bf41644b958a5214ac20243a98ab20ea25c2c1fb03d202f40814b7f86562c5a2a7c1fb03ee07a40f8854e96bb2f2c2078d2c969b) (ReplayFast.packedGroup 6 0x5c257cc4f109412a8e7168031005e391254bc20d198529f657c82a5154529768af844c86930d2454b8a5d069650b252ed46514f913f62a784fc948f3a4c52e891b055e291a749ce93054e0ad45514e9392920aa44954b9b8dc618545cd4a0f8e5605aa505c34113d90cde19b89ba83eb07d430d4a07941e282c1598a069d1b45fc0ab48e78976239a742c1fb052e21da4b2c53712c939de33a81a323c539ae7948f2d1d3e0f9479a4e418a6e15c2516ce4105110dd60fe87ff06e924de15a8a2c921b24dc4864e419c824b92507ca0f1461393636186bd0bca22a2724cfab1d6212ec7ce4e4189a24cf271fc58b08a131362268c4d08a5348e254909c947329945498d23134911de23b8a3e945b0acc4b44a25944a28e41c48a2c83cf079c0e04e378b520a8a716ce63005a3aca507ca07054a283a505ca070552282a3f3c7e709c138a630e88b09ac7004c8c64c6d8ee6432c6364b9b86aa3dd202cc53900b10d3e370834e83ef08040fb48e785d22e6a354c4b30d5116761cb88e68983167426045e98d9e17a24e2c47d13890f9625d83e49ac300bc9a34d2d9ac635822f0c5e11a5921fe32d887e8937080424d45e9867217a26a3c3971a8d383e104936084db0aac1364b198a8e2c626f2c61f1f8129ee15a8a7a8ec33ed47b3907f1e82419483e8e8d1fee0f6414683dd0aa217343b04a4fa0f641fc25c8efa924724cc49149658a7a2592491ca7712460aac5274c7b8642192463d4dab9b5636be6d78393072a286a6efc34115ed374e6e189e115ee0d0453c4dc39b860cf419d89a49b87271c1a38a5a9123224418f4c71895a31c483c4daf95ee0e5c5174dab94862d6c1c88b0e9b432d441cb8a2c9b2b178c9fd884e969f0d145a749ef867e0cf44f74d75a0423814207902c8577229c15d8f5e8b1f163c88b90429ae7176c26b4d6d850251d25bfcb7f1ad335a44e3832713a535a6198833d15c9359e79d8f95049638126b2c12303f5358e137824d04922e9a6b0c26f192a092c5d64483a44e120a62dc58918b5357e88092092215163e8108e7d208640d42a3802f0b1e48248804d5d9aba357c57b838b165d357e9c2839115d935765179385144d29c65328a9314b62a445db8a709a9f0b5460782d69a9b2ddc59b83891695350e56a8aab15a62a845db8ab29a7f1e1c26b4d3d850645942ff4c69a10631a483b86ee88b3116476d40658f0e131c032412182421ea269dc5630aae2f64201461b8c3607f2699c8b5099d34c636e86949a5b0dcc16b4d2986e61afa691c153280134862ee85fc9a3b1af434a4d17a6024422685c5d91145340e5c685572846102246fc8df0fcd0b3e167835a814307ac050889099fb128c0ab4cf986fe062c5ae837a93cb269453c833114c90d26429834906760d0c4f24349961a0d341a489be893b12740a44cf5802a1a42354c0290d5133ce1de85430c3a1404a244cef8ac61f9a54bc99b133e0cfc4d44a5f94be26ac1a28a9699cb005c408499791ca265a671c2071225338667082e305de3b2a670cf1305c2400a66fc61d063d33760f9831705452eae94390b8955f1874191496f897625ba4dcc339068a2b924d7cbab135e0d1455749af935e26e262ac527226126368f7898d027a26b235bc6830d6d0e061c0865d18a933660ab89ec8ac315642b04cd78bae2e3a669c6c30d6a192a46cc65d0cc222e23a9c55711b110061dd81fd08021d4a0fac6c703ea1362667c65d07013326810903b08263812662c6bb1989331e8128e09081e40ba4d7c32d135d33162c6861c9983198c9f44c939926153a65ec91d065623ba656c5db22fd07e60f381f9020517ee2ee85fa994b01842044c9b849e09246e14c97841a070a345c6850d15324e35d8373063d322602d824299031b6c2a74c7d898e4f4a63cc5a5077e1b8445981fc89fb13f41214617a23e185a638c4b70ddd31a637784bb21052dfe57b8b7f13c11d4e32e85428c371d4c30d854298bf271c19c8ae498bb00648824c59928223cc198893c98ab19842a14be997d238f2629d16f1b293136278933c98874cf428a8452987b12c425d8e98987304848bf4c359c92394c2578e4c8d171a2c0fe4c31986212dc25c90269863408c25d9046985712d476f4995897612e483d40b18162101a30ec61d0c32150a31ec58703f918ce319863d03f923762e688dc825304a406b46778cee26544f64c25a8e20a8a5ebcbd7184a383c2068e0c984b1044209904a8acf159c34a4c1f9bf24034207900e9833363c73a840f1ced305680892391bf130461e783d103ca48025fed3c527852fce75281691eb52fb674280ef01d6384a5f4c1691e392f7636d869097af415c709840f20992f2e45984a6978f1b7c50a4bc388fe100a5e0c11b004523ee33786751f5523b647d8bc111e604f44764bc1826a04ec48548fb91f625140998910977745d49744bb5a6720b5c0ac8ba09763197c39a4bab961a51744d644fb8cbe13ea5d1c6b30d86171a0cac19503f52e8643b83210aaa15b25cbc2a705622a725cac935054a25a25c7c61328512e1697486270e0d2d7628082d888ef11dc5194afd95fe11dc58547358b0e10ca27cc4f90e690b2e2bf82ca95eb2cec1e5434f87760d3c0fe4af1831e062c0114479924a11e45404ad799ce466a55cc027171d286670b840f20b127162cd82af2269)) (q (ReplayFast.packedGroup 6 0x1b9412782491b7d265e2298997089928e608d86be8a5714ac62c49e7a1f639f23b0c761095e38bc2068e268ec3112471a46f389921f8a2c7c40d1b51157e26f80b109b50aee1bb8dde849b0aec370824d0c2a2f64629943287cb1b841a786be849b0aec2b58483049a0ee41978ae8849b0f9415d856b049a0cbc60a84830b66157c2d185c313cd157e15d856b0abe18d41f2824d065e30541c18c530aca1b8424185b30d9a129c32f858f124a26940388a3914f10f9615d856b049a0cbc6298f9b182a16cc7c6828722860a0475784bb0ec1093615d856b0de63054629824d07ca2694520ca5b065629921f2d143043a0e6ca3783e4849b0aec2b5855f0de6305462984831482170c36685e1049a269461880711bda36e46eb82fd05c6295a618ccbd123509368a1824c948315ac37085c721ca1df48d5939a8de70aec3709133041e305462985650ad6120c2d9855f0de630c42e186cd0cbe163c4d2892500e237ec7048e0b21ce450c10e82811b46004425d8bb11481163e752828722860874140858f0026335c3d4889698630aec370856b090616cc87289e793ce11e470089a500e224924f3c9e71d4a0a1c8a182810a8e0ec42c78a671a2e30c2379c56b0abe18d42b28dc10b861b34253865f0bc21bcc8a189ce982b0aec2b58c2d065e314c370855f0c6a30542e1834f03fa316c93590b90b824b040f988ad0d8a137a62dcec9043a316c1444c15985a15ac37084830b8e3ef4872859f232a3054764821d076200443a7810e98a715ac31f855e95d334b41df83b9192a2eb457489248c3b12ec98943e59a16093c1f2424d9a1639ac126861c8de73e647c68dd91f363de401585cd0de614747cb4be99f563ea43378fa68dcb3cac1268dda81bb057c06e43e58492366c6dd83e51b8d18766f68dd707ca367a224c40d1c550ca638680ac85770ca419f82ba865330b415d86e507360ca4140828704364ed40f283a7255a16cc64d8bd91eea0c6c271861d26ae4dc4427857719fa33645f48c531ace112264dd0b90dca0ee44d784e509064fc474a85c30bf6226c6788de71e623f8c7c1807105c626ee17e89ba86530ca464d4dc59b8a0a346ea432989c62f641944e779c8a03b475c4b19851a24aa2c7cd8f0496395a15dc58f16320aea66bc9e719ae30c66e4824b1e49163e6188b1909ca16cc2c74b199862139458c40dd81ba52b258cc5b32042410c7ca82831ebe229c58c8cc9887240d2618c4e51991043ea52810f121d30ae6188ed318563b8a2c7ce0520863e5473e901301d6163c73b8437208129065338a408577139415d47619f1a3e6472f8cd71e950aee2d98e0520861d847ca8e7d01d60a0415d4a4194824c4a6e0cf8d1bb2104c7c94d7385d23fb26b3c02f2625335e01789a98afe4c4a050c1f301410cfe4d48cd7067e278266bc345293927de17382f11d8926a65868af70696271a19fc33f13ed0cde10188fe865326a4194833697870fbc1974ae980e23b2a3a9c7530a8622dc6b949e58bb6127a3b0cae91acd157e76d85650abe457c5e18ae9000a3b6c2b286e10b66335c1428cd30c96153c3078613116627942bb8c2d07360b5c8a1821d1d920a040078013004a10243128761195a055c9894cd79db637042e185a319ae4f4c9d14dc19db600142b28c709a17342c124824f1b81342e6ee824d1e59157e68585c30abe3aea685c5650dc2339c5d185c70ec65124685864a9d771b84142864b0a9e22cc75d823e8abf170c10f826f0dc218bc45085dd069e13b44568b7b233a07cc2af872297873b6c702915f0aca1b848108ef90b862f0a77cd0211dd3104c81d4cd78aca1b842e390e519ae228a5e1c40f205a3ba4325861317853ba60028c709db73b6c1a486e52336326e64d85550ae53b6e8af85730aae35d250cca19209d3b2e4cf82ab1331326e1a48f7515d226a64d4833695d3326c5744ec9807a087275dc27909d93a967048f3d04963e624f3cf8d1bf6092c79c432f865e27924cbc4270a392396472899713ce0e1c4ee4e2196a212226efc5890cc9368608f82d8994b155c6524d6583fa149c2d84ae99f2a379c1268f3080ff3e5403f8ebc87632ba41d88f92998b149c2a1444988923882276c55909d913d600b801909ea018264ec61d063929f6a24876294cf00ac0188da293af16142c484889353275c4d4832d1339275e1a28a668677275c53e432f867632744df832f137532761a3833515bd321e6e18ddf13c12dee8e9801916f5165685a859523b531c631c862f094e17742ff4c698906246a5a8c5d50d0217fa59cce070cde3822596c11f05b50ca64298343065128965768389161d029e0538da115e50e561ca8a2516a20e3c5964395944a0e541c38b3898872e2c4c2847b16d506ee621844c836706ec0d981fa955b197c27f43398d86331219bcb0d066e2c3452b8339133526de35983d08f9f2ab43e789b7054a278a08fc11f1ac91bbe63486ef097231c23e7c2b30f9d29f64ce8327133d0d3653e8c86866f0d3419b49d78682327227cceb309523aea090c4f902410ca619489d694cf214c1958a66939f3abc7cd82e91ef106561dc83cd0736065219dc34106760ca44e74c118502304254ec8ed056a19da53eca7d05660aa454e4e9f802a147231ec5830c793a764ef8ebc9d331cd49ce854e9c5b52544fa4cc38266) (ReplayFast.packedGroup 6 0x9c7c4870b1ff63fcc7ba8fef0786093c0758067043e0934209840f1ef2400c7ff85570ada190c1f78b4f0e121bfc3b78e8b05723b3c145851925da12044084b4f815a44040d19001086e4022385cf8901d6009c7f98f751fde457c12d8f371f0a1c0438580ad2202068c5a74f8581d63a2c0218ece9f074cbc03b4f79881e15c42ab8ffe9eeb489c6fb826522be3fec2078fff1456401a7b7c26504392d3e800843b201128ae132855726290e3e046875d0e16201c51580af071e2bba47ac8f5257d17e631f8cc50bf127de02092ce93df023c9d6920923fd1e264fb90191dc5089e5ec8b8d044d0d2e4f6834b13de2d3a1a5cb0d06962bca2b3c6db0ad22fb21d5d12b0f120eac2b386db0ad2227494845678ace43e27b3c5f7117103de35980f69e4b195413f41e783de079a3c4c3ab0182450c3c44cc58d0e1a042ee8cc48acf1b741d580c10a361e242b391429cc3388c1258f429b9b450c69dc2651e493436041824c97e71a3c32a865311711fd63fa83f0913334347308898892734ec6c3400b97e63732000c5cb00160004257849307e13d2e88f92b324fd3d1615b847d0dad05e60bc91b69e831eb41f843cb85660d1c1e548bf8192166c15788be8daf081c03886d706964a148e34f3d863a17642a14d658c7a3592139c57f04e52f0e5e183489e630ab429a878e80a315440284d1d8d6a34725e3c3a7178d316e62d8a829e5b170c2448d209e57120c1c18325078630b449044eb8aae13aa794c6470b8a15d228cc51918cd3c9612d826704993c8633a85928ba718fc2e94f1985d24efa61cd26b09091e2628d81c88d3f1a7c2adc55b0f11238e06988e2945328a45ad48fb899630e2280c67311f63fa2236cfe50ce23f9a15dc501057607f2028c28d00a211b277ecefd16e51cd646a87350d1d3c3e31f90f89e0b344c25d8c269e0746ac2024b038afe20624e4caf313922c0a77ed48d16953be67588fa309623e72590cb2121fd1f7e3ef90f09de3018c0114edb8cc6493495948b7916e136a766ce4305e236d2762cec51dfd3b2e2078f029d8b0bc484248198a8a206275dd2d727451ebe01583f10f5e01da752c48108053a5e1598a16928302cc855433784020cda495c94112553a568ee83ac9d233da40468e8e8c2f49cc30b4dbb845e49aa5aecdbb16b939ae75f8f8505d23f9a730c4b509523f720a2c1af028939768ce8c89053d177e1ed83dd20c107d645b85df03e92d8e291852516c5316e62d8a929c6b45a41d64b978c8246ca5afce351d2e03ac7ea4a49855629224a0cb9716bd24ae48d8941054a24aa725c0eb1c9522667ec84af1fcd0b3616688989a53028443b449d8d6234a20c6c18d093930d62c58c34952f02e454b4ad9873a2b625dac5d9176905f6174817c80cb003c0324d3d850e34f235bc6890d6d25560138954917f11f445f4d298d7a34a267ac6db19e9290e5218a348a3f147c4b94c0187a230041e74e5187a20f3c35a92b89c5f38ac0d181a11c8d2bee0468a2315f609c2715ced1202a067c7394c31935e4fbc15793f082470b6416b812322f925661178bd8922f0abc4ac4181922e060254ace0b1bf612bc70148c79862231a2dcc6d50b71283e02082a092c33e2c7cd82e71ef108de11b8320922f245c76182eb1f55245e17682ef1d610e1e49c834511e106067c58f9b05e23aba08fc11f05a905d60ba818112c20e1c48b44578db20f2c22b87a303b2283a4c4c2b72969016e85a869900b5226644c802281f703ec4c48a949c4f3c6c85184b32135229611888a49be7004c6efd2230a724b1a4ecc4b913b1177e2ef84d288e303642384dc7826628d26e0cb0b08fa251a6ddc3bb05a91b2613b80d683831b240e04db99f8646fc6f64a9f8c922ba24e4c2ad153d26b66f98ff7081e3ff2479c9c911e60abc4d64db3923a247c5db89288127024c72e42d3908e0b4c06b4541853a150414f4ae984ca15d237dc6fb0525295e5748a569b43368482e8f1f05ca401a06bc0d70539289e513838b298d348e6918ebe9b53166c5504da19b420bc41748ff09b433b341738eee9b37260c4aec98512a22edc4ae4d37856a0a9c5684d2da2760a8a691cdb301d63942087c11d22d503ce63380f3021d34367d98fbb09563eda685d03f095a411267ccaf7056e2c2a5c5c1b1109928a6a458b8a88b328a422c80fb056a060255bd1730ac6211c844829c93bb029c3e683790ddd276625a8ee491933bd425b90548ef30de43e64129853a07b40f981288c3707b40f281c086bb0a7c423829d0d861af406b811b06b908f64ec83850726277202dcb8d047a2adc02d847288f723fc4f4847b13e9036606c88c889af081c3bc41b98c36135a0d8c1b9036207ea678c01125c130f632b8d0c937f176c8c149bd9a6e26f425a8c3c937b348c83f4389937a27341c489be86f34c843c2837b06f2177c9fd43fb87f63bc2521ca430a0e28f266cc7852642213a65eccbd19af0b5ca28889a997b0dfc67c81ed28a23682513ca43071a289a64dca3f122611ec51946c7961e286c1c78aec8c371aec36186c70c3530f62559074986b027c1bb827e8a07197c28147d5986a30f43ea8e9098b714345024c5381d6497a618cc3105de0b8c7634c319dea0b847f94c15806200ac6d24bed913a1a42574cbed01de03c46c84a579cc23e840768dda8dcb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c9218acf6f00260c541329227259a003c8af8413212e18940b2855727760f942b9483b84ca3b2474d467b84ca3b2433d8e9a904f0714412c3a706c119ee13280490bf619ec0758fe08cf702b438787b721ee466c32090a48bf7489c8fb8db504ca457c2fd8efe893b0994320849c8bf717ec78e4049a3ee012478e826523ee489c6da915f1dfe17ee515840f1e0d0126024856f8c92139224ed1b3111215bc66241c58c8209940e243e98b8a170c2fd43d9862a176446d86870d0207f44518c548093099491392cd1ede004c0078ec922be3a6c0ce905b0092401424e86251022155c5be404984ca3b2474d819d20b6489c71e8fe101d6067c850915f064a0124852868d0c822e5c24183d90266241424183e91076209c314890287b3252c4128b0c80933a6c0cd819f033a35e46be907d07b20ba402445f59456419a0b2c5710aea155c3248624809312ec1ed85cd0052044487b896f0f5a1ecc0b2810b101e3c6496985f50d9e012217cc04d0aa2092c993404982ee19ec42082f9107e189c02481de84e72d7c07680f11cd902561b2809504e51f7e08987de9c5f17348a44d93805a364a715c45308a211fc99e4d93805200c46c944ad9c4e12e4256909c9c433a240ce904c932b293c4ca84b72145269e3388545134d312e62585331031163e2c784131d95163e2c78dac989715142fa91a922cd2bbe132857290f319c42a2857f15de2014869810b0b9a21e214ac59b052930a62ac8846980f318c3024229a44e367a0f7c6bd087e51b49ce4121a18608a2032c1ef0241005e00b80648003152400043cb84120f2a0bcc50902f1177e6038c4a862b1b0c18a439d873a30a224ec6c1093906d61ef85de835b06d40de81ac8abf20742af49dd870627726e3c13b1b8d115e159845696f72dec3b14195874a0652379c6f3195904860f081209b6f0efc742444b8682112a643c247190d312e710915a97db0054905407984120e4419e807922a906160c293c4968309941ad4a219c5e38ac73f819d1dbd27ee0698e36927f034c11945ab8b56474234ccf1f127e1a64789493f93f624fc5618ea0927f314478092271b6e087c49f89fb1ee6103c784855727ca15c42b68ba10c6a0a043218bed0d7a16145a0846118fa28842f2840304ea353a5f6c9fb0ada19145f68ef5244e36dc2b88ec3189624fc1418e5301d618d477183f70cbe236415d87cd0e162ff416f8c58927f3aac7868ea118a23c049138db700563c8c761828d1e56103c7848ab71ee2394c04693b301d624fa7b8d2271b6e314478089fb081e3c242ab856d0c8a36dc6288f011d86103c784855713f60a1c77a8bed0c86030405e80f29e57314478089fb0ae2155c7b84f0d93f62b0a34ccc510d323c024fdc5b31e463b0c4fd8e53244e36dc01380eb18a23c0468b8eab1a763c341408ef51e563b8c7b9c40f1e3e28ac7844f0d98a234ec76192271b6e092c1278ea11dc6466c3248f1e9a2f151c68b49fb98a23c8c7b98f0d1d86489c6db85b31e02151c8858283100a3aac86987b9081e27ec784936908aa158c7504f73887a3c0434c84391e253dc62078f088d33104c9138db6871310dc34c423d847a0e2217bc2f7128d3dae6288d3a99cb33945d84c8983e60c7c64448b78f0e22da5f4c6bd274e4e72280d1d3049911b65f4850108d93d8e7bd8fab05c63e2a4dbc35322ee2cfc9928353136e22427aed40716e53d667da84a91fad0b2e2a382ca92c3258479bc2df05da1c2a793c6e10c953b3e08d80c122d52d0e9068d1d094d28c65188989121d1a4e65b84af194d06f614386930fca06f476786c10d7207bc21f869127e51a4e051804306663c9c76783bf07720a0c14380bd130e1ae43608693077632dc6488caf18e63264339836516852a6e1b28a9a9e4f3c9c01d821c9e4f1b2c35c8f269d9f1b2c35c91431d9e3c9e2e384431a753b3e7878004853309dc14c86c3043622c2753cb0b0906251a507c3bb03c207b40c38a0e9ce300bc9a941a1834212dc390c0310e41185e30b84a2828b03043a74119823205126fbc26506c1373e2a485f4911b046c4469274848316249f284a70cbe0aec66f4047800e011c138828b04812f7e8af9227157d0c56359831516b92cee49b8980867301d410486d916760f2a050c0a106720c825a7cb4f244e373a5a7cb4f017a0a225a7cb4f18a23d8a5a7cf710906103c7b585570ada18fc7b98bdf04ca0a1c5a783eb1eba091c793804b01c637dc753936708a137de2a4816909761eba5efc48322be3d8c2b88557081e3daa5a7c4831587096c5a64abf8aea466c126465b85de25ba250c557023a4b6c26384a10cb600fc23083f6935f00d485f476fa4ba173a385c70b050e0a048058e711f123d649138df7004e03ac974870721a6013c9d98f37051625b2385cff31eea3fbc3858e71007a0a0c8058f891eb20f0c9138ec904b63cdc14689af0ede2afc7fd844720121a5c33a8ac2957f3fcc3858e71007a0a0c9138ec904b63dd47f78f891eb23cdc14689af0ede0f0c80583eb1a762d3c55f85b7200526be1eb8c01063626ba5a7c70b1ce23b241f58d3b1f120a0c12d92271fe600f43b780c1017a111434b80f28edf37dc7ba8fef1f120f0c1ae8ecf05d62f7a385c70b244e37da385cff31eea3fbc7c480eb049e1c2c7fd876f1e6e096c7958f788edf) (ReplayFast.packedGroup 6 0x81c30391b88283111414440bf817e1f341c180e9051102fe3e683831d9202fc09fc0050d7a03a41bf818f031607841bd86b50d86008c0768cbd04ca4e5a076c23101ad03a613a827d165502be4b08f62814b27b404ac98b027a266a049c0a50dd1001662880e9012a0014057828303f2024c07682712616335409f8cbe81db024c5f781f9184e0efc1dd92e519fe1bdc1dc827119aa343c09f857d197e4c3c7828d131ace0bbc1b3409384de087c0498271049207e41de83bf0772319c4ba85191841024e0fc83bb077e0ee46e680850756319c049838d072607fc48b8ab0815f0a240518333017a0712002c09501d231cc1df83bb25ca328464c86f704de00140de8be5005e023c0768197015e1c1c387810b0f72203498582711922325465982fd05be15f499987dd0592139c65b92d1194d03b600291f7193200141378c9526160504648400581da489c1388c95182e2e9c0b48c990d820eec35c83b911ca1a4420f800481db03040f34095812a32cc0b380ed012a09bc1468271188e17c46754167812a03a468740ed81d206f48fd409584d603a404a81bd05110256138826b01d209bc1de83bf012a0a3407680a30666059c6138cd5197e0bf41708a9882cf09bc14683bb077e059c6108cbb05ca2a6a0b3c26f077a0efc1dc83c30be22aa417e8c1a812b03a41dd83bd0772305c64c8c95244e0bac04a8ba7192205a419789cb189e159c11e409584d6326437b854704de0d9417e8111058e06841448775195e1d7421f8095194103b614480e98dee09bc10f80e901da09c414381f90502059c124cd3b05f107161388c75027e31da0b3c271077a0efc1dc8c6711e214645f58c2118ee33ac09d81331ac104fe13783bd077e0ee412482fd125a34ec5308a49123903b60748c17070609bc10f83bd04be028c0fc813f02ce32441388c95244e0b8417e8ba7049a0714076893c82cf1bdc1dd83b918ae4c3c6538693196e044c2a490f70f66203c0b3872125961f4a0b3c2ef04e2325209fc25f014607e460b86f7077232cc0cd816718ae4c3c6538693027e0824103896282cf324460b826f077a09c464a82e102ce26ea138c2652599097e1438be481d306f4160930b192207e41c186f704de0ef41dc91f72286489c64a8d3b174e0bf420980e915be0a4449e40e984de06f41608be51966450c123930b192247dc64a82fd050231cc9138ba70096048437b854707b615fc184808d082634ec0178b9107061b2c1718315196e03a42ef827104be32ba090c12127650c565dd82c317090b060de81f926161bdc1ed826f077a0efc1dc91f72286489c1408d3b125a319c1cc831505820bf41938c7517520a340758930858309bc65d8c7705822eb21ccc26f19162f9a0fcd22703f10d9e2d98c668653013c3af90d30e1a1ed4402867d07e214342c942c18582255218ac26f1816334217cc4831a190a4610581c484e30ef41dc89d484bf09bc148821507760ebc1de83b91e622c4c1b382c321aa1ba433690ce838b0ef41df83b915322b7c7988ae6828715fc30e40ef8ab229f2054c4c725f5012691382651ede457c764800f0026009402480ef1c463a3c0a182811f723da474880eb01521c1c3a481c51ff2377c7a182f90bea41f20e2c26522be03bc0e290851d923a3c9138e2302863ee40758f6f004a01241408e9101521c1c08585fb11d60bec83e864906bd0716132915f1d9203bc0a186f70c82071412f8b9707d2114a12fc6411049050e132915f1d9203bc74786f7244e388c2fd80491ede004c8fb905302860724138864104be3ee4075839d1ff20b944ff890b1cc2120c8cc4271a102414c84286971d8a19cc50f425f84ca05967648288828703bc132915f20a63b2437b92270bf601247b7801323ee050c1ec8ff905ca19047478e231f720c548cd8f42828703bc132915f20a63b2474792271c4617ec0248f6f001e47dc8428ec51f7203ac18a8f430752097c17d8ff911d60ca43bb40efa44e099476481651b3217ec0248f6f004a003c6f580ef0502375404681430c8219ec5118e710e0e14b486982710516474c6e241c58d1a07120a1d22704ca3b240b28d9901de0a046ea808d0bf601247218549097639c2077d22702ca37ac1328ec91b3217ec02491f71c36050c7218ecd09760e6424e89ff0c36189448580ef054e0ac415a8e331412285c50e85c30b8a2852312c48301a628741548a088c37186c485848303963a5c50e461b854e0ad450490b9143912765fe861b093a2a1452392012559127603d90b912550e662fd80491ede009400792270752097c17d8e2f1be9050e1328ec9051205949138e1b1bd636645e885fb00923dbc012801323ee190433d839d1bea044417281430e3e1e6c24e839900f60d821ccc39913fd127632082651d920a247b7801123321274312439997a2120c48580ef056238cc1cc866707d10e761ec933911b6072413a8377073a34c4503467b896217f42eb8e38862b03ac12589ff17fa246a0b2c56f04ca457c8fb92270cf620ec18a883f0e3a3d247f08da101d6092c63481648e3b19ec41d8315107e0f6c2fd80491ede009414090a5200a04443f78f491eee1c740258626907f099432088270c8209941b0864104ca4b347b780111d920a24312849d1a0e0f541af81e3245a2aba312c6011a3a0d848a98bc71af6)) (q (ReplayFast.packedGroup 6 0x341468f43c982da069c0de871d0a8a149401793810976154421b83c91a0a30da2a8c525086e34146a844cb8a4a148c56343c9834e137c2658085023a06c41e4804101b10f2629285210a2e2d920d3cc5107fa06f438e8d2f0d8200bc9c08d6f023a1c540178525081e3514658873b18a6355a0b6cc5107fa06f438e80a302da34bc01793811ade34bc228873b02df35142079227179905b60de871d0ce20ff4292852103ae07440ed86a10aa2139431989e916ca145c5198135034e1ce439b872b0f4205b40b7807100ea0c944b88a8109064aac5b38b4706620f2458e82ad12b22b12319c1bd0e3a17bc29084810c66145c58446338bde19c40eb81d103b6271c4a38a1b035601c409a91ba8aa317bc93043fd837a12d425584b90aa20ff46288d268aa312d4288cc511a550ff638e81bd0a0a028c1fe8c511a361cec22843fd8cde14942908c51185e04742a885110fe61bac3dc83fd0842347a1fec11d07fa1b2a2a8c04121f90ff602685250a460ff42a88c611586170c2e286328e3b1c746288d348e3b35f438e8d490e42318c6b8473b898e11745b14721837a152425786cd271235643dd84370f6600346c1471f991e4e2238ec40f0cdb489c5e944f387e619b48b184c909e607f238ad3af17991bde42f885910e6152425d86cc8de7148400684b515b91b369af87c3276d1b2e9d78bb88d8312d425d8c448d17238453c82a7157906f66c488510a4a489c5ea81bd1a72110c21a8c0d1ab6009c6298cb8837b1b049138bd510a214941f585470056360451581bd049a32e42758d5b0afa10743dc880518a630342228d851e420a1c68a44eb8aae15b431a864527ca2e8422e84eb0bbe100c672800f0a86131c34585e5031e353a364d0c70e751b066a5922717aa103c6288d388b5b01c416f871502d9125e046808f169d0f2e28b8b2109bd0ce6105911481032434040828b06710c9e0ec82de84630c9459941cf8bd604cc34c418580c220420adc483039e0f040c28327067226cc565890d046102ce0ad80b28673061419381cf09060ce4a2a87fe8673087c1e08b7313da321c159833884d327b41348a34864f06145414255a44e1f42118c6d907960d1c3d1875500ea09520e0c1c113a20c9c4e041c1867a0cc4570418595920614118822f075106163608ac9039e0f040c29227092e034c14e87ff0b5a1af435a86c30b8222e43648281050633d489493c50a3a10dc0e08502892f489c069829d0ffe1af42e086b50d8649ac24b88b88d930d5c5a0449784ca314414193c508a24cf427f81c18bae125ca1941859592034c14e820d10ba02e40c2828103811b16140829c8d83096c56494830ffd073e3608ac88207073c01a803b02051b065a5922711c51afe2418ae8895b12b4713869909563c5235cc133002d0016002940e8d6f00145a144a1800a12822fcc0050bf11a4e00288f48d1700146b245d3800a174a33ec0051e5919ee00288fa8577001415d411f800a047a339c00519ad070600281c08cdb00144df463d800a2e2a0d8c005036118ce00286f287cb00141f24627800a28e2312c0050ea5187600289e48c370014690455f800a157a303c005195917ee0028b2c8beb001465244f5800a13d22f8c00518e1178e00289d6836700140d945df800a18f227ec00509f90dd600283748bbb001469945db800a1a2a2b0c0050d6d14b60028560816300140584529800a18ca293c00517951406002895680c3001403044cf800a2282266c00510650f8e00283e2897b001444d44a7800a1f8a24ec0050f51073e00281ce891300143664465800a1b121fbc0050d7d0fce00285da87d300142ee43e1800a14a21ecc00516f90efe00284ce877b001425343bb800a12221dcc00507ed0e7600283e08543001415041fd800a07f20fdc00503f50be624186e121ca4e4c913839d19ce15ac17c8a4d00e615ac7188649075d0be61ce86e10b8e228c8728ce70ad62e8c1dc8a75133e01c47188cab0c7e19241fa8a7705f2314470f42f98ad60fac3b082f90bc603ba1dcc2a700e6378a1cec48319ce15ac1ce43af843a457c0078500873b248491388f900ea378c71886491c020d044954399966a0d6a1bfd22727450dee16e851d211d0b7652192a305ba2dc209fc4b7027d0d9e00294510bb50cce09e83158bda1a620c6c01d245a17f40c6843286130e2c00b42df840e47b2091c12307e50b5600286451ac90b262d491c4858f3e3c9d142c185ca0b9c34c429984025012137c01104dd0a4612b821b031d09c6924822f05321ffa137c01d0d91097e45288ba84930d4c61142418c4e233a11ec0050a4d08d6213847283ff0bc43388c4a83f30bc44d341c5915608d40c541a181b638dc0d44017802e3144772401783420fac00b8067081e104c7738eef1dd6155c9f28a2b1da206f41268ba10ada3ac41eb8c390a3106f60028a2b0aae096c5618b59248e11948cd90b5171a1714266919d04821b3209fc4b50d31005e0fc8621244e36940e286991de6314477285470906103c0de8ac31dce3bbc77585570c9219142b893e51da221dc10d8481080e51c42018019002e12f477684af11ba3b1c16a813f16b907160e281f9a44e36946288ee50906103c2b685571dcd079e12d9198838b18fc77741bd9dca104c0d0d2271b49063e13a82d2831709f413d8e2882cf) (ReplayFast.packedGroup 6 0x27a40b7861325da0214203939b03122f3c0a486db023a129a01ac16d0a4a040458e852116ca10bc0a78009006a18fc0a7816d0a4a14845b2842f02022c7427280358a4a015c4f4812b02de184c6a0889f081e00d45e4416f8a4a2da400485e703a21a843784101829e040400490ff02de4f3c939416f829e05b40808cee82db053c07e80090a4211740b6842725a2361c591416d801205b421392d082db03f422e8115029e04ac0b680fd08ba053c215881d09b601043c3416d8012179c29081d10d42134c1ff84d50d7607ac27f8b830de227ca0a7cb891779045621b80fc820303f40048437269a42bc290852302024acc9f3845d1b0e2de2080c0fd001210dc9a685d925a213dc2138101010a42b41d185fe82030214004922f006a365485785d9230605840fd92d101fa14940db92b50c1a27a42428b4712e22bfc0388d31067a2f245758bae81fb03f4004863f106d03f600480fd251e219a07ec03b10b603f400480570a8e1494080810d022a215c2eb84c510b2341433385fe8203216c00485210a4618042fe86670b92175c42b84950fb6201c2c885b321c103f602b83eb08a5015e628803b193e21cc2929227177203ac02b848308fe25c202bc0091e1e34aa02ad35f21de31aa029c5d1022a0c6201dcc030012217c2e9803b17b60eac042403b90be002401d8c051806174c3338c0900a600c629084b70062151c593405398a22fda01dc85f007611045fb403b8076217c00484b117fe300c2eb85d30c7e1a0434384dd047a1324266403b80762fdc018885f086e2fec0d38c088077110442f400998a2053c0de816f001200ec5fb8d2f09724d94617403b801205bc0a7867f037900260b7803b001200ac278816d037a014c20787b90fae4e2421c85511ab210941418c8c80a700ec004802b037a15247a0403b82de05b40a781bd17ee34d40298d2e801305bc0b6814f037a00ec5fb8d351a5e0024029d3550872347a004c03b177205bc697814f17ee00240de84b9095630bc0298d26807700240b781bd0076015c25a84af0d822f346b78053a4fa26bc02a80530359015e01d816f00ae03f49b28c4481fb05bc6c1816d0062069c2754057837a015c01884710cd9015e01d922726ca2e7a01dc1bd001205bc0a78c09180a2e7425a850f270613c43f980310dd6015c5f084cb0b01002600480bd029e489c5ce4009801205bc0b6814f00ce10ec5fb8c2f020203f401d93cb054110ee0a781bd0876196c33fc4b5095e1b046028d6f00764b3a32dc02b02da06f427881a708e213ae21c8d5688e31524238443b989205b40a78c09007603f4033843b1ae24f2c85f443b837a360c25a802b0a921c7a004c0e302de06f4290812b087600a433f82ef02d213ac2a486c1081e1f7c2a88cb5049e196c00487ae89d710ec33f80e3037a34d42a2816f1a5e05b43378d2b064a120c5618c611d161bf438086eb100e132c86c8d1b09d6347a33fc43b02de19fc66d8d2b0c921afa33fc029037a04ac36085490a420fc43d687d7081e121c2a88d7d1a9235c467684c7131d15460de854907e21ecc3fb816d034e4e0c6b78d571a8a1cec6bb443b825605bc0b681bd08761b0401884f101fe2f4c0d38439177d13c60de8549029e302460284718fea4e0a21dc16d029e2fdc07f8bb887fb120c0ad828b1df9069e9a1841c82df05b40a781bd088a10dc6048bf717f615f420e87c70f721eec3d6880521ee2f6c0d3938902dd069e0a78c09037a12bc0b7cbff023a051c3ee8bf082db05b40a7885f02de111c439416f829e217c0b681bd10b605bc43e90f70f5a1ee420e843f10b105be0a7936510bd05b60de885b0a8a21ac0b6816f10e64e0c3fb87b307e200ac913886e82df053c42f886b02da216c0de843d26aa21620b6c1bd096a12e4439804310f9053e0de816d10b6053c435866f0de6069a0a7c16d037a216c1fe81a702de215c41b85450146148429183eb21ee12ec37b87ad0f6613c43ad86eb0216203c5b68867098e0ba447592d3108a053c4f543fd82da06f442d816f10ae20dc2a280a30a4a148443e811d0792010433f86711a0a216421d84f10eb62be443384c705ce21e44318c4d08e24a542d19459159e21d49148b87055e25fa1e4c11d028d05be0b781a798a221ca0b7c02f270105b60de871d0a8a05b41e4802f27020fc436687b30fee4e0c0b78d51086e35ba0b7c1bd0e3a05b41e4802f0a8a0fc43d987f727061b340d38d5702de35da0d3c1bd0e3a05b41e483fd0ce2151436684371a0218cc23f848112e60a040d38ca287fb00bc2a283f10f661fdc9c183fd02de10dc6bb416f8e7610dc0b743fd805e15141f887b30fee4e0c36685211aae2dc428a8b76879331441e4414f8d42132c0a743c98792347c0b6871d014606f41fe8d2f27061fcc3fb86eb101220e463f8551084e18ce2928b608aa3027c2c58521267a463c2408d1b12fa132c63089f300ae01c45dc43fd8aa20f260b681bd0e3a149421087c70fee4e0c6288d2f0a4a14845b08b7108fe120428a897316ee19c467b8281193e069e8b98f5c82db06f41fe816d034e45746288d2e834f05b438e81bd0792069a2a8c4371a3d0f261e484411a550f262a285250976310408e84371aaa341433881471a11069e2208d2b005e4e046b5416d837a1c742a28c5102da069c1e48525086e))) (q (q (ReplayFast.packedGroup 6 0x3e6481290491d0215240cf8087011e023481b8f61086e1cd416a827510ba0eb43e69016833f38247408ab9198e1c3c63e87b7033e40f20a0cac32791040e24180d519a60994a2a40d581aa31442c18865044a1614346814081ab489c24186b5286e154c36185430bae035408181b9086e11149e593c50a063a7a081c085041a040a06ac48301aa034c1ce41b9890650dc913855318a23c5c05e85430bae005435a86bd278a42ac64b84ff037205b41bd415f95860c82059d0ab02be02ca18cc3ff0bae5032130d1fd05762eaa11fcf6b1d91076e11f8b7b19e5018e370824d03b6018c35d84fc83eb4f3412641df9ed6457a0eec5650dc2153c32f8615077a3dac2c482bb115a0fcc8798d03248e34b20edcf6b0dc2093432581d7899e235a0e8c5c11c5106f614083d0835b14f40fa41a7a0e641a42088e2481e339dc0788e4a833f4094740802f07e22e4c25781892091063631f8f170e9643842fc41899b9a3c3a0c3c7851189060e4c494a082e704cc1c8801682df049c42786170d3e129200ec68d0d064a3c62882870bb21a240b7854f11520e84228868d0d12176416d8d25003905be1d08c4e803b007474c818c82db118420140038006444a072c00301c9053e00192508293000c0ef412580061d0208ac0030d5d0406001884281ff000c40040fd80061d1a05ac6890d0607f2054cbc11121026636d8bf280af13940194055916a153a029c84f0c0900e668584f9207d00de241855f06ce458a01ac9d9119100ce5278995027e3c6a018c28d18d900261f485428007002401a80030aae00c42888a530c7e21cc2b68055007200da018c035006220dc01980311afa00c441b8547006a10e46aa841d0afa1ee44028f21050e342201bc5c50006155c01a85250a4210e487384fb16c900c61f580030012155c31f856d1a7627c2001c003006a21142218d1b1a920a1c01b8cfb186600c40294055807200242eb84c701521cec24f8019024a47048d88408806319d40184053888a351201bd3650069000e00180531a56000c207803680070024609805500a6000c01a80091a4e103c5e282611ae2319426587bd0f8a107421c8d5080ab014c4399227081e21ba029ca530069000e01a8a53000500ee12d919a8073111401a4003800634ac20f8008806711146bb4003800612a4258803300a61f64376803a8067103c02a8035007200d40198057245e219a02bc03501fe31749d74055806a21bc2228bcc807321f42228c448007000c3d686eb0fae4d6c01d40038a42148c01c848f091a000c29783f08077489c265840f174a481c5cf40398fb21bb4265840f07d6002401b9227174a18fc2ac919b1a7615b201bd227179100d601a8057007600242928521006e015451e809907da00e405a933b0a3a199c07e819d186e341462440fd8a4a34446828d00816b00e402b83eb08a100e602a8521013200dc51e8039026a27ca01cc09900aa148402b80fd086e00d41f58037147a052401c852516ca10a4240897d03a2077435686a108fe2e0440f8a8d0012311416e8f670ac102662908b7100ab03f401d80090bce1a9c29281d70d42040428284370a2a045405a805501322d845bb814f166e120423f819d12e62dcc33c8835107a1e44409836f04d645cc95d8ac88133040428a80fd006a002404c85d31881026602a813528d1015608a810101fa10dc01b803b00ae00bc51a809900aa12c46a8414f806a00ec02b802f186e069c6244115820200242eb85150bfe0022080c14f0b6600dc01a80fd00ae00ec29285210a4611fc5198101022a05b48b38d670f5a14cc3eb848d1876067c6b7416d822a149401b814f01fa11fc5198101029216cc01a80570012179c35381d703a21a840b68b6b283614342588d6e82db4acc29280090cce164457f8d25100a04f460e87d700a630ea08ac05707d6053c29280fd08fe114400484f70c6604545b586dd0cf90456292803714661a9c0eb81d10d4204520a7c14f006e03f429281db0d42120451989e9029205bc5b59215168e18cc09a816c82df149401b8a33029200242f386a703ae1a8424d8b60829f015c1f580fd090a109c2284149806a00ec0ce81a31889040601a803b1892067c6c1403781fa065c0048037086e146c2e9803b00ae00bc02a8d54813300d401d8057005e015461b403781fa0404240803500ae0fac29086a12742114422e8427029e25f401b91db24e62e0c591809913e500de29080fd02021204213897d08fe2e040a7845d08be00d40e483832742065c01d8057005e00242f380370d5a1aac35381d70d4205240c18187167a05bc5c18623104620ac3c8881306de16e44e2857f15f505be309863b094e136a0a4c52101fa0404240897d08fe2e0401a81c90706076c35081c3041e27cc5aa8071056e499c0b98b23064a2c82080c5250a422d940c48035020203f421b81c3041e2d1c4f481c90706076c350814902db383c57f41498a4a2d844f4813b15fd0406290852516ca015c1f58148806b040401a805707d602140a4c51708a104566a38afe820314842918b7900124b4401a803b022a43cc6aa8d6b215e040208ac52113e614945b2812b01fa002401b81d103b607749e7848108fe25f45c085ad056e2d545998084820333349af90d100a500d608a812b00121494290814f02da2d940808b1d006a) (ReplayFast.packedGroup 6 0x18c123825b04363cec10a804b00ee0434374808f206a117402cc05923210436086812f029604fa027c0271a2e4ba42d9870721a62b0c0278f3a82c33144207902080c7457c70290210826103c0b0903b205a170c0318abe82c3103c7c7902c80bf156402f825b23a60c5c56181b10486058426f41b791da277c15b8676835f06bc0db81fa87db14dc14b41a7834e422a1dcc94715422c3c58589c701921f2487182de847b455c11e43a3847a0a5a098c20b1e61024e97992fc805b00b40988092873b122414b4315a06224e4633897506290e260fe837307ed0dee50f813513990d9e00c917e85ab05644a042978ae63dac2b6426191b2122211ac749021614c494441f58c9206320eec437189906c67b58bdf031b1694370848303ea0efc2b28f6b031a39742c488ad07e618dc1a785dd0cbe0aec320922703622fd428e82dd010a12b44f681dd01c237a473592f283bb29b45438a5b140652fc53141b183ea3dac1ad818d83ea0d542b285a5077e197c31b834f0c82177466e823f1ed61b8411a827703ba09840c682970c3a0b540428043036238aa16acc51244e055c6a68281143108d67b581f5244e0d542b284830b4a0efc32f86410dc242dc46b818d22be450c30e81570fa233a454141f58dc216940fa861500aa153c79385d50bfd07d62b28f6b0b4a39742f8828504f231e20c6d2730b2903364d08999134603344ce416d8f06442209fc13f05aa3b640b684411da505b6770813f05aa3b640b684451c8d05b60c6802f0a8e0fac09f82d51db205b42d984831ed6170c2e28eaf086e3b5c0478d5f22164c7407588051016368c3dc870d1ac64ccc63584e7032e127499d889682db489c6d1802f07d604fc16a8ed9081e3b5476e8557086e4be476b816d22ce1eb43db87b90e1e108422a81f501c644020c6ced1005e151c09f82d51db23abc21b8ed7011e15f49138da301d62ae46af870f0b66203476e818d0fba1a6209fceaf18a204fc2288e47244e368c0758da31dc23b4c76f82d51db2103c76a8edd0aae153422e81bd19ca093434c8c2b0ae215b41dc866f013200dc4bc413f9dba0d9c7698edf1dc20b5476c84391dae04fc2be8ed30a8e4364790866f1da208d434c413f90161ed49138da314ce2084207813f058e3b521b3c2d508863b6216ac2d518a23b4a16ad2270826368a163c557037908d631f8bdf037a3dac2b091b0837b4be47b589f082db155c44b84c702da0b520cac5ef0d31038607086e321ce1b8c07081bd032a44cc0f2824718460f441cd85710aae08f411a9156832b038437190e70dc6091c0ca92ad0c92489c8af91f70ae2155c54e9430837b03842d1824728a906b68af82c6832b04240704163a2660f440f286c481c30d9c123922701c20ebc07083670dc644cc0f281bd23390386123835514760d9c37180e10b4a0e22070c6e30c6e19241aa836709061594123915f1ede3b24007801100260384408837f0b860efc1a7865f23fa0a240ca8163035a50321b3c367048e457c37192ad244e073406d86411ede47dc764800f002620441bd90ab23b63a340ad82a90cee50c21c4c29f050228521bdc247244e12141634367848e489c37193d122660f441b3939f03c60e6c8af82811c82036c56191430ae222cc42383210aae3a4c33982c71eda18fc6704367a7a212120d3c1a70826112216ad2d9098e0064303864509b907d6242856303e906e643b832e833f425484c84b31e21057e0aa9410829b173c10f8b9a828322d424441038d162e5449240e98406264a06ac0410bfe0eac0a640bf8c920932058c3890909021e2078eb4806f02f4241943700161ad4081864927a22dfc0818649244e42ac361848302bd002e24081030c92035462886bd0d86489c241819f00163e6c72f8dd91f1a009c01b843705aa3e5c14584b502b500de7c68e5f1f36038c2288f91006e4d9c0428f8b032e19c44f740379cbe023c7cd8eaf248643da005c19f0902040c32480d518a2154c35e86b5244e038c00590271d0600bc01b903922021c3c56087b728e202c463e91672796213444b400b833e1204081864901aa31442a992270906002c73a803708a239e42be80870b62161460c82891cb64f5c63e93671cae1f54146815a810f489c24180d310ba021472388190ce22b0c3628e72806f120408186bd0d86120c16a8141158609ba005c19f0a8a120435a81030c924f4406a8c510d7a1b0c913848301c600dc6fd8027001610dc16a93792046217405f866f201a1e041d680e91eb5002e9138dfb004e120c0718451203644042be87070e121c3c86986ff101a2b0ca2a87dd1e72091c806804b009e4d9c140800b00ed00de0cf84810d6a040c324922721564f1462886bd0d86038c01780870836023c88084510e0e1c3c3dc87b7101a4ccc87b93ad09ce199c28e820d07c2217428080371daa103c6d14087805e067c24081030c920354628922701c6021c055870f0f6e459c25781b9086e05046788c2a837337fc819840f18fa40a2043c4810206192406a8c510aa6489c24180870282125c6ff85850b620a2c42e840f010a40a476b8c7d10f6056a0a0c4810d6a040c32493d1244e4f1406a8c510d7a1b0c24184370e6a177c16a843310ba13fc05f8c7d0282217413a83ad183d067e24086b5020619249e880d518a21af436192270906)) (q (ReplayFast.packedGroup 6 0xbce23a844f124d094619e84c30f42206c3d1877f0eaa193c36c86790a0a4e8417a82bd057e2c7c30a82510e4505ae19e84c30f461dfc3aa872b027e0bcc15f83e7163e05441ab816b15050f9e15e82bf163e1854128c35706462a0c10f806f04a1054e5b98973029a2d2c00d8b37146a2c040a98b1f13da021419e8133027e0d5c541847d0411054e0a989ec878f22bc05a401b96e605345a5897308420f1c5648b01019211f436c801b13d90f1e4b9814d0842491421d414d92e627b45fa833707ce02144f68b73146a2c0409983c7027e282c1958a83163e492c5648f5d0b3605345808a3513da04cc3b3872b16de055421843e797ea02144b989ed066e2dcc51a8b0102660f1c09f8a0b06562a0c58f8bd92496087c5648f5d00e211f45cc43c782660d6454184dd00de08a2187c4df009d08160428677027d054e0bb833d040a0e440a982bf061e0f1c34d869d0f2a0f9a271c69b0d4a16fa26ec0e10101136e8358abb1e7d0d9e263836688d321b45864335938e0cd4572442f872e1ae219bc33719c500260048639052d102e157817887b300dca3d40598aae0162030c06108d2102a11fc23f09a6029211fca8f09a6489c217864907b208fc26d84410a3a10dc2738ea91c9e3c747858efb011a1b2499944db98b6120c26d43d998b63c6c28e84830aca197c1ec84791e21136e6918924885f19240c6842f09b613741cd837689bb4b9404b8a5c89b710bc2e1834f04fe13560088f6e89a701ec54744cd8c1e17920c1ca31030630fa265c92f156a0aac4af43d5913a1b7c89343779ede00440078f6b1d92132c8af922706ee1924144842f04fe0d3c2e185a327364e8a1bbcf6b06ee0d82078c0f11b590dde26583771ed61d0c451881486ef2bbc2aa83ed1ede00447b58ec912da171414483a304fe0ddc1b083d50e260d7a265cf6b0b4a07d426685c5252e132a1a7c637069d133644081f51ed60d82265ca1506c1132647f847d13e913160bb864f00050746924827703a1101624187cf140e04cc1a64403865e013a04ad36f012906be0d7884c86cf100c202853906cd12e635986bb074512ce195890085cf173417386711b9d12b69b6800f1be512ae62f8b0c891f123c46340a5a6de02920bcc98d1591057e0bc86a302bd129e340851c837306e41a444a585ce21e224dc45d08a112562b0809c84130d1c10443e787160f9a076c00f01d9123e0b0878880cb07b4032447383e611ca22bc041136d064e0c98eda8413082422b448d864a2f0a239c1e30cf511c60f181f30bf5016e02d926a82cf11f4038880303b2059a22fc0d127a111261678cce88873d647ef443b890a4e7c02e442f8b0a16241df4427969a211a210cb73056e2d2a1dec15301c90ec61df85a327350dce240933c842f18541de419d8dc6220c68c854f06e6189a098c947161604c45504175a766432c2104047850a00b62b485f0801b003411f8d8e801b09347b585b3001a372410b85591bf600bc1ed8e090a8e05b4884857f1352345c90388051b46434c023802c801b37ec1268f6b0b660a046fc8e0902ea17142e18abf099e382c883880b0f6a459c00690f7152a381c03184f3027d05d66ec82811bf230b47b5848301460ec40ce890f120e0a944848275243e05d20cecf6b050237e40ce9143027d104630a88b0880f138c027438d9ae6409a1b6c0d1242108468d882968397193c15f838d06d9042605b80d1842202f40848bf904ca034479483d481a3099491381cb01a242ac24186bf039a101c40891da880f0e948af92271e061f440709143134a4dbca1842998266054c30582bf283e0a621f3c17724ed0d464e5804e846b12142158472831318b4641884f0bc600741bc4091804e1ba43839359010901767e780910086109c1a8809103124b6c29c93e525b2017431e409198a202420c4cc510312024675c83e71ed6096c1328f2f1f26024411a40d5823a03520c4d22707ce3dac0218fb11fa247dc56181891f263cbc7ea84b5080e10440488f7f05fa2b8206ac5d701a9109e913877c87cf31441a892270efa0f9c5158425849a3e3a203d1f71f260104171821d240e3dfc7b5809086a3101c7ea8fcd06a23ae40208c511f6212bc7e993651cce459c3d6810b084a48bc7bf4425a3ee3e4c49d92071e5d0d462038c5106a1107631f8f6b21d24be2203c40707d6489c163877c81233e4c913877d08223ec42ab9227037a0a5c88f8de31faa18843228fcd06a200ac2a484af0b963ae4020811b24ea42c45ae8363031e14f42ad85b11f8a115404885f305da20c47d082811ea102460488fb088231e2c3be8ba10813155c9f2440798a23ec21a8cfb11f9a489c6f18fd50a920d443be83ff8aae0a5a1a8c6210c921aa47c942359efe0b84088824705fa099c6f18f6b02d208d43c683510c423144866431795b6458c44c424389ca013a0fdc08513be04fa0b0c2ed05d61a62086c1c113da27241958b14809f013c9138e04809f04348108ee9009e0a0c66490431ebe15fc0b08ac31f2a229c08690210a8e00ac027877318da1d7c86984450f6a201482083f10a0e164a0b0c0671ed6018a086ca53009f410c73e80671f2a279c0b0902d18a240840278f5f0502404c013810d220202b481a81a3208210dc774410d8a8e0f6c2ab802700ce1c1c384870f0dfe1edc20983f12076) (ReplayFast.packedGroup 6 0x9a2084c0370059034619f8242813b0db424185750906117c8708297013a155c2ac92271386485408480d118a22ccc1cd82d709ca013c042811b135a2d24a1882e325d60dea08dc08501a2013c628922713da0b1c6e394308223120446040d78a6a16ea005ce091bf6002c6c740b9841a4f2c05c81ed038501de309831880a3283c1be404d80860036026800d00a249ac5618ce707fd0146006804d00a2155c960857080a3096c006804d0aae49ac13785c10436063c55b829705060a040dd904d0e9e075c3e6404d801a013480e8a2b20dd01360069227064a01345c68424809b013403b906e809b096c79f8f6b244e387c915805d18ce013414382811d123d940758b18809b0c9432183d1079e05ec618400d80ba48ac028800d009a489c9d181cd203a01dc523404d86fe035c006864906be418c06b92271c3e0134838800d00a2017417d837712da3b241408f3f1d123d94125828d0241035e913824d001a01448e9800f043a003613380511ed6099480e80d716664e8c03b922b00ba23cc042800c81af0144915805d18ce4e8c03bc41f20e60bbc17682e31dee41347fa93650236051c229405180ee099418e9063009a01dc1ee922b00ba087476491f70282003c0128e891dee41cc0758051123621541258f3f095a0ea47fa831302221ddc37a870d011a3d941408e21015901460a0907323ee3bdc7648e8920e20ba41788ff5209a12b414080511ec901de915805d203a01dc7648e8901ae387c12780eb203a450c00688ee81af46f403bd01d252a0a2c831805d048e086c12d82671e7e09bc0e88e1f009640ac3a8874d0e061d743b880770506035c14e8847053e136c0f681ee80ef48ac02e8e89227a03ac15c807686270bec18988eb1fe90c769138e1e85730ae4198833d1279014679f857f011a09ac051805d245203ac1258051051a418c55b891883ff12ec0ff42f58f9a063c07942c583020b12034c06906390bce4e782ef05c63ab2163c9b916190b1623682c5143d0b0e241886884a317bc6418698848319641d08bdc8457132c558891709962cc20cac13b032902de628824103ae00cc0ab804f016e30b41158b330ffa308c1e883cf148a147435986b503c6079410d8251186208cc43f825e84a30c7c66c81c5109d08ae616822a848345dc042422b83ae15d210bc34d090624aa0f4cb0b1b520ee20ebc0a507ad07560ab814c814b03441aa864903d2075c0ea80a5223e055c1bb814c814b19240f481d71b42489c32481e906b2034404986e3234e02940708de6814b02946d841e9a3ee0f5a0ebc14107ad0756321915e837b14fc14f409d8dc61b7c04e41a982921dac14a417b8d663d1a0b6c141083e013a0b5ca270d8d054ea3581350276286a0a0c14106ee09944c841418c8212543208f6b104d04de02082a08107250c64d8c43085e11ea02cc4810865003670f81691ded002e6b08dc8800f31440038e01026e37ea003cc51000e00346ba80591ed6155c14b85f10016118424240598aae0a5c2b885c303ae0932003cc51001a18fc0de83ed0a72154c2fc8e09000e1142006cec9083a013a003cd8f086a37ec2a384371c0e05042c5809f02a64edc3d687d7000e15648c885d70bb2380c6f78be309ce21240044007886a37ec2a38d8f086e381c0a993b70f6e1c3c0a080831ce2001c0568dbd086a37ec2a38dd9086e381c0068153276e1ec440387ad0e9205040b580591ae905ae31f81bd0aea152c123822b055e1644333809c82a712a425b8e0301aa04fa041cd8f0346020a0a0cdd90872363c006802f0a8e0fac6e4857f02820ca46de41418ab2017c0a085430bb20024361831f163505062ac85870b060eec1ce90b31ae90036017854707d616cc2e2800d049a170c1f481970ab205b48c88dc880b3117402c4137881a013c1638dfc81070a046fc4015809e0eac6118137002a020c09b83ab244e308c00a83d90059005691384830db60cbc72084050c2a192c04280150aae50c209bcc2300aa06a42b483ab0306319c818813d0a32021410b861519a64e5c457939b229a50c2041cc230db6192c30a82850d22334c7b58287050207a404c858d0a3210dc914407d939635d202ac07d00aa487c4b6407d80aa4ef4041807d1ed6120c2d081bd26f2111c68680830d7a1b7432483a2810704dc0418f6b238504de02a93bc8107120c45a856500fa015436e8f6b01064ef42d1859f002a07a45f68cf5088e4e8c9e983a7073104b61a48406812322d41dd407d80aa1b7403e90e50b8e167c2d0801511aa314422684d5273901f602a86dd0b8e167c2d0807d002b005414b407d80aa1b742e390e51ed623546288483049a113403e939c80d3017c18f4055804e01540138f6b104a0dda02acf6b17bd009e2e186dd1ed622d402a8141031a177491383bb0d1e1d8c220824c8037006c1d58152803727b4096814d1696006c6a68b7702a6065c59b897308422dcc23e812b1602130c3cf879111a2234c1048a83004e075406480cb03962b245b08dbb163d009e261879f0f221e9c38c864f0416478407c802700d204dc16180910482022c1b74137a55e0dac0bd8240825b2c040a68b4b12e6108400d8b3716ee130c3cf87910f4e1c646a68153032e082c4698b73018205ac09b812d04a24c6c1748b71255e0dac28b81d505e6478407c80690481)))) (q (q (q (ReplayFast.packedGroup 6 0x145c00e8483012a07f40108a97047a15c414b8265008d008602c8011017a08349138b51278a42ac002818500f24f2c06783e1008200848fb8284812b01641069227017a4f148558005030a01e400893cb019e0f8400e809d18a2120c35886e70c72191c04b8041178206fc4fb8861143235340278b49093202541e182ed0445025e91380bd21560074241809d0dce191c04b831f00b208349e28005030a31445bf8d74812f489c05e93c500b2083400e8483013a1b9c3238639215600140c2807910ba314467e80ab003a120c04e86e70c8e1ac402c820d244e02f49e290ab000a061442e8c51012e0252054c5390ab24562029c059002202f491393c52156001402081bf02960a24607858900a50166008843700b1025624487d080b3034c04e801d010a02540688059090602a4a3980d3003a0164241809d010a025406880a914521b4ca1082c30022141441440d38022021404a809d003a034428e819316962bdc1288b5a81a30eb43e68016815725b419040a9806e477a04ac0590022007404e84830a3a277c33b82b3055a05e40ad80d3012a086c119887f006e097a02cc085002202f400e8c5101c62a8c02c8faf1cc63ee4047857d22021c1c3dc842309ce147202cc0bd010a02a4068922701c602ac0a98058815702f404280a9081e03446288aa3083e04247328fc3097602aa084c41f01a23144551848301c6301c0558e6d21ee1edc3828ac3145639547458e5e8157038c055808f092e3f247e581ff05023e7a055ca370156071c7f440d198a2489c0718d9f1d6639147608eb7011e28dc207841f180e3ad2054c0851d7a314405e80e31f8e39a47f08fb5011e054c51b40599b1a37ac9958de0804302746fb84070152272a008c0bd18a2114401080bd244e4f14855809d002208349e5800503860f8406784330082008c46580531bee1394054835080a722e48a14011817a014c29c801106e601640a080d11e96042497289fb04760ea2084d227278a007404e810c81a3489c05e90ab0ab20c8202cc01106e6027c02985390042489c05e93c52156007404e80d1127e016413f8f4b021903460298559244e02740298011013e0dcc0688df7168214e401080bd2156120c4fd832304fe30d495986490211034629c8021244e02f49e2801d013a03447a5855913f609fc086c6631ada1342068c021244e02f4855801d013a120c66f8321264a08e413f8371058a085c50384051442058400b401180a614e491380bd2156007404e828905920eb40088663256633047a58059043a003c0688127244e02f4855809d090637dc9118c7b021305bc1df40d1a3a60c82059c357046d016613282368023014c0108059002202cc10e40b9902205fa059c265013a15a40684053804202f491393c5003a02742a180530bae2ab41b98e350511014e01080bd010a150c91393c5003a027462880b302120a241d68381284a064c37782dd1602014c05c8f968213150c0598085244e4f1400e809d05020b1408687cd02110436042865d06fa50940c980528167489c9e2801d013a0994059828102121f3432e82cf06f90426042811b002d02ce14484490759008605e801d013a120c01080b30bbe191c37340b398a21142010c0bd18a2114405e853d00420d8c13e8661244e4f143929235073e521400e8483013a177c37385830a7a0074628842d0166089418b912105ba2c0405ccfe705de3afa059c3bb00a7027462887850dde0ff2010c53d004224fc29b80bd244e4f14855801d013a3144241805305120eb410d820d279600140e183e1019e17fc05489f7102211445f48587073a26f43e88097821a35d2029c0bd18a238fa010d143017a007404e8c51244e02e410e8021075a11442c582888043004c007853d0a6e489c05e93c5215609f439282c924ae0b6200ec01d0282014a00ec0b317be02cc04e83ab08b6014c23a84830bee021404b85970b52007409f820503f61014010401d80a617dc04b85a9016602749138483065e042400e88af02ba059455281b882130cbc36194490aba123204bc0530166027404b86150c62100a04bc3ab00a61b6c0598c51016a07f40b286550cae19642538097099e1ffa04bc097199502ce0298109016501e603c84d88167014c24190f880f3489c059405380f2027402981111396159c197411180a603dc03c832502f61b6c120864b0222137a0bdc05301ee01e41d58085064a0274628922706920d2c0ae831f03de213c251878502f6230a0f7c4e502ad014e03c83ab010a0c9404e8c51244e0e840f789cb0696057402991970e7e1bba029c079013a07bc4e58325069209c4913815d06960e841d5808518a2014c30c861f09c23a3467e803b24f5014e2ed831f00d6014a0f7c1ef0d0a01e41d58085064a027462880371902176c197881d0c1e24fc00a8d691d3907be36d8079064a027424191970c96137c0c78099065d063e5ec8099169905ee9cb90ff04360b32090c64902ad01e61d58121013a37dc36d82650756120c46a8079132627844e389f5134a27b40c789f280f302741d58df704823574132811b010a005c36d88d5090605ec03c418f856607c203cca8f14f2296c5418a05151a29bc36c850900f105ee34c80bd244e199c62880e300ea362c6da8da7005e15143c082811b3905760ae82d48243021409f811b82a6) (ReplayFast.packedGroup 6 0xa8c0f681e503e636dc20140bd80c600340d081f3037205b2031c00d1585009e0ce81af257d003e06d8426801b1b84006802700c6063431a85650b86122432f81f5244e077c12680cd057602f400780970502450c2478a5903a6069a066c5c30802467464492c507ed018e00685c3244e159437080d3001a170c05e8027001e1b842d9806322be47dc7b78013019a181c11f812104490336006800f00c6170c31b8f6f00260f9446f810d06b5018e2e180bd244e11d43708285119a153c87380cd1482018a069c6490c6a077c20081db049901a606982a71361003e00685c303f60ac40c68635244e077c126821d001e004c1d483e500d10ac605d81fb801a170c07086e10c9207d40a0834f22be47dc7b7801306b63794303812103f508ee14484d523f900363709119001a038417c82a505620612006c6e121ca08ec00641d391c206341e08a5b058e0e4c0e942c780aa2a4a0e9c20b244e269419e929d0f461e7c39586e1083e192431a8071242e46e434580011c12382c53281d902a2074c2d286690bde053c6498b3684d31efc13a8237043a004c06d82da846f07c48a1828102da123a09ec13d002d004600881c8839f09a411b8b44803b21a4a108a290392073c0e1401180220072055c01101550b16008852a83ab00440ea41e9802207a2115c01104550b0e00882f48107004404142b980220cda00dc01100350536008814c8567004426442ad802210ea04ec011013904c60088130846b004411a429d80220c52049c011012506de00881b681630044058427f80220bda081c011020509f60088c38834300440d0427180224e4a07dc01101f509a60088b3a84cf004428c425f802230c2128c0111b65093e008895c849700446e0424580220e1a121c0111b3509060088c84847b004422c40f3802203ca11dc01108f108e60088a46846f004449b42338022147a112c0111245088e0088c58842f00444254213802223b2106c011048907ee0088932803f004400f41f180222a120f7c011125907460088e868393004463341c78022261a0e1c01112710706008939e836b004410941b1802225120d6c011128d069e008891a8337004448341938022247a0c4c01111ed06160088934830700444c1417d802225ea0bdc011122105e6008897882df00444a74165802225da0aec01112b5056e008898082a70044477414380222542093c01111fd049600888fc82230044494410780222532077c0111225034e00888f8811700444b4403780222612018c3b3006d00760c19031045604f41844005850e1a5c143818108da2c12000c00109ca385a000ce17003a376c0eb82651bf23dac12d8001000a107c70e8031011249ac63382e3091637c2044c005090900c60eb8f6b000a005c17780d2803b000410e915f2286003c0098e0d002e00742e1847f10220ddc50c8c1f17be107c31a8e1d07ca239c6f8401da286005c00080050aea075c00e841f0c9238746fc82ef150a376a00ed15f0ae2155c50c4001806200046f8801d1bf2022412d8f6b1b7e0bf404581d707de2752045c3ed07fe438464e8bd715ce17f4021848e8113022403c8ba315ae03ba044ca8f15861b9200ec26506ee0072000c0010063384c6ed85b71c350006000803123ee37e47678f6b020e295c4a484b312a6115c4b5833d120100c68a18001822231447068c150062005c70e84bb024e10fc6288e0d182a387400b84bb1c36384c87b812708361edc38780310a0a2ecc6c88ddb14ae16dc51b80ad2626022c044819b0af6050c09287f10ff6000404a8e148287386c70e80171c26314470690f70f62201c0188c1509761eb40938ddb0b6e164433593130af615e46c88a57146e022c20d87d70a0a2ecc04a8e150922121c25f84ef0fd603fa093ce1b1c2638340938e108063386c7098e19028638340228ddb02a616dc70a815b087a38442748ec904b636fc14180311b95054e0a18e0d008a386c70980171bb616dc0a9815b9b2e07240838a57122a3dac10e4153808a3dbc6fc8e191c36054c70e86970cde0bbc8af8f6b1621054e764862d190606247b341439c36384c70c801707d6305425b84531bb616dc4d482831b95049e4478dda8223107c70b410d8b6601542698085047d04265178af7168e032c07340e5868e46ba071c1c113da2c541958af281a712149358c66811f023c089923d2605033e7c19110812b1d6c2264025807a3dba006d227012a033c91380bd0b6601240ef91f71ede003c0128fbd06ee0a0400683b107fd003600681a70b1e050c6e840cf9ed60eba04ad2271ed6339c04a915f157d02f60a0841f036202ee7b591bd075d02ae935843a8007032408080030eda0c0c2e7409d92a211f45924097812a30b49da82811afd02560fa874306ee2bbc1408c2880f3457c126405984ea2b8c20a4053843608bc0e8403782ee0522010c1330716039200ec1cd0359004691380bd020e001600280110c2615547528005002218dc31a8c51244e35d400280110c2a02745bf40118972001601b8059002202f410692270a2e0084272848909be014c54b801d21564f1400281850c8a1194332857701764f2c067885d0c920f2c296837502fe1e1420f8437032e02745bf8c51036a489c071813f198e30645608d93015a125c2a287070e1e1edc87b8fed02fa3ce2010c0590022)) (q (ReplayFast.packedGroup 6 0x1a6417188d507422d545a582d1165d01b6016804d0266004c1c1800d07422cbc03680771ed6071a03bc00d1cf6137a036cb1716fe0ef2031c27108fa439c5ab404d8756116c0168013070628bc077899300e2013400682b71ed628fa026c993067a0f143d1872b023605c2016c02d0756005436d8a1b00c60134282868f0cae2c242848b0080c711d412590e504fd013600a86db009a2354584404d94b6004c1d08aed074e2bdc0d683ab143600341c1865100c6475c026888b00aa2c2a026caf7035a004c1c18aff00da2c2c44386d9009a31bc0ba872680db1b6c8734063835a01cc3f687f10e2e1e6444287ab23b22bfc9388aa0805b005404c802d00261a14244402d9ed6092c0d283ab00260e0c324802d0b5e022415684df010a39ec9138287036e04fc0788026805b04c457b4013802600542b3401380260eac00a8bdd0d2e22d400dc00d18a2021400d86490301006e913824b012601746ee80011bda37ac6cf844503fe3632009c6db002a2f7407b94590cb2194c1428655115a075c7b780251586004c11d83f719ba4f6200ac6db0036018c20f80151a3a1a5435b802d0cae155c0068077187a31442214015812217dc31780b50b520f1c0a0841f055a314400a406380c61a341d58085002e0eac08d40638d1a075c06b83ab0036018c2cb85f7115216a445180e101da01b41c88abd1aba2d1c28a818701f60c945bf80fd09262d4a07ec4c1003503ee2d488a3038e22a4326810880db0ae409d8477284228bc50694cd147e0e1419e86d9154e4a342de833900da1d12076c0d7075603b40778391011503b634681d681c3049c1d589930bee018c45489e901ae0e442fb806311461a3407081d713c503862fb80630b5226d434685f700c6035c1c88203114622a4716838b13c2032c34082af13b606944d280e1044203e44e9871106aa44e41e9829303c24892070c0d7072227840d280731349035e4e383ab143606b42fb806311462c2c2fb80631152228c00d83ab0b521a3406b81a515fa072457f8aa1299a3574070871105bd038689c87cb0fc21fa4149937b04d60fd4990837902462c246c3815f160d035e2fb88a911462bf400d81350b52165c3468a5b01ae082457b40d7801a2a84a668a5b09ae1be4572871106aa44e41e985cf03c6087c43b40638d020eea00dc0d70db6006c070854f01c6035c00d852900c5006e2fb88a3003502462fb88a30121035e580868301c20eac06b40e180aa053206bcb4b146a02140b989ec81a733e40d640b38c2202ca003c141000d033600c80ec80d701ac00740bd82822ed2052c32d0531011e35e8046810f019c139408192ce08d203dc35700a501a61db8305060e06a2032c1c9145217ac0e1406188fa022a02ccd9f010e3aca026c20b01ad00d601a83fa806f2dd41a28b00804f088c162833d0656041a010c1c1011201341f593a2801f003c0068574801f003c1bb80ba803f2b545068001072e2a82007c01f001e296a00fc00f047216cc00f82a71d4d007e550800f803e003c03d8102801f007c02a800f00420a9c506800f00420a9c0068ad30042003c1538ad5001e17ac1a18027105a18a2013c2a70e5e112c4da4021830a007c0108055006d00860068183001e03bc1a185eb0d9e0084013813304024bd40be40278bd6003c1a182a500d21b3c1cd8189024a18240138823253d009e32783b70f2203f4147879c804300841cd8102804300343338027049d007e0078d37030a0aa40ad400f801e00843df8a8f074a007a010c00f004201841d5839f00b101864fe8a010556066a02cc00d15220084032834906c201845db8407044e298452482508043003c03d8a04801f0034548824100b2040c02a839b001e00842f586cf134a29c41a2813325ea089c5444021801a2a444d5811114be29cc186802114d205541138a8a80b3003402c836080cb29fc52a82ab022101865358a4b0556064a02cc24100aa2a4c02c8133134901660068a910d9e17ac007839b06be0c944d292f51512009e2728de4801f08041018152801b003400787bf01c2090200fc9fd055e066a007c061001a009c007805903e247dc1d580fb003e0654040406182820162007c059028200340308281001d01867648061004e02f48af8059001a0a2413c86471ede004c032945917ba194c66e86251d1a0202032cec922be00340308027051209d405e823d24660202030d1f700b1009e05e915f00b200345fa81410c6e02941e680270aa616bc03281d500822cfc08c82a11a7e01840694065804e16bc02c80a5079a050400691f517ea02f48af810f00ca053401984f51021019601385af01a5009e02c80a5079a18dc0a083550dc602f48af800d19ba033493580df004e1a4c03281d4819b01641aa80cd01a702f48af92272746003404440cda16a155c9358c24817b192402c406387c6013a02cc06300b21b8c0b1405980c617040068059019a1b0c2a980bd1e7a0cbc04281b7027d03360068063053e0a8c0f981b904d102f68a1800d03e2036c10e8013001e09d414082db091d0166006806300b207c400f80bd06820cec0dc848d0ff2034a05ec063017a079406682a2817b00340318059017a0fbc43b80d383e6036c2fd40bd80c602f414f80cd801a515205ec0bd0c8a018c02c800d046e047c14d84bc817b02f40318cd3053e) (ReplayFast.packedGroup 6 0xf4143936501823b2401a80250c8606dc00b825b0585009600c803526ca0a1c14180c11d92015401e8025019a013402b81b70d7a0344578920e804b00649b2829d004a139405b4035a6ca0a1c14180c11d92015401a86970026111c222803680af0064026829f036e095c11789cb027d015602a801300320154a2c8057009a0a7c0db834b04ae04fa02bc01913da2dcc77e8ac918462b64157835302ba05ec0d88165014a05ba02ac01913da2dcc02a804d15920abc0bd8179085e06c202ac019036e029c00b404d8a82095c600403789ca32a201ac0c100320a1c02a80370c860a0c9b2803500d652ec8b98082806b00641438475050600f49b2807701060134628828700aa00dc321803526ca015a026c51d087e06442d580d90cbe21fc026854280ef0064143805508ea1a5c1ea843f0b56070202ac019006a0a1c9b280550756004c03b81c928420ccc0e1407780320a0c8b981c080ab006401b803505060a1c9b280c100aa45cc57e805500be005c0688161052204fa02fc019036d015600c81c901e604f4a104037850e0a0c01b80190506003c8b981cf142100de00c800f001a079c2a0403580320a0c01b8035001d00de00c8283007a0a1c9b28037006a3bf201bc01916e6190c4f68037046645cc5648f6f055e2ccc109813e806b45cc119400598a200641438697050600f49b280350182277400b8f6f036e001201ac28726ca00d4143869705064d947df89dc80a345942fe40498092139400c8ac3083e014400c804100ba3dbc24580af049501469b282890086107c2268965001a027c45c856909160144972926b189a2ec4266405189162364028404980322b0c0208043083e0a0410e835d09ca191431a856926ca114c22683c9037e01242ef848b132e3934293404989164d949b38a2c807f00ac9138dea805700fc01580431f7100ae00c8067007e0fac01584130e663f8402e841f081212847f48fdb0a9212bc2e583f10f5a1ecc085880f00922b0c02083ff1f3221dc7998621127617cc7c382ed111a3ea201fc0491fc2314400c8ec11f32489c20f8fe905de1ccc2048fb91bd605a4561896f11ce2e840898f87223e3f6a00ccf6b007e00648cd403f9ed600fc9138078807f3dac01f8055012e003a02ac0191ed6489c8af83ff09ca1f4201fcf6b00320d7c1b08bd9025900667b5800d244e00642e180550c92457c3c5401983be00fc91386490032077c126401980ee006402f817e80ef489c2b286e11ed60fcc45681df00ee1924244824d0cbe16243c284ed08e61c8a03bc1df007f00649138f6b001a1f4200cc56524321b84408803f0032184c0fe865f093a158c01f92270aca2e3c08280be8013155c1f6800880db031c07c40638bda0b0438540558b4a02ea017d2270017002c6288dfa8017382403b80551c0e12d40498d8f005e015470388210f661fdc1f5800b16720a0400081a30a25015603d936500da37fc2be805507d6363c005800722ce382c3d888070fba018a036c3eb00f6015421f80071c16363c8b387b3101e002c2458def05ce018a02ac05500f6151c1ed811d0126363c0468e0b012201b40278dff0afa122c0a38def000208642e686711a0a443422a83f906ce37f2048c0911c02024c0468e0b1b1e01ec8b387b1086e201c6ff857d0fba0262048c3eb012602347058d8f00f611d40489167012a1ecc6f7880f05ce02661e4800081274d9403d409180f61f941f5806d0899023606a807a80ab0fac02a406d886e0fac005809f00f63804020808d00da04747788090811b01040058007152a04740464091881a37f2046c09f00462be406e81dc80f70fac03b808d000201ec140800a811b04fc6fd81ff1b1e01ee09f8dfb000e382c25d90f70f661ec4407880703f20a1c000400b801601de0038e0a8017363c6e48dfb2206381c03d813f00ee01ec6e48dfb1b1e440c046857f005e151c8b38d670eb2002c51b87ad0f6205dc869838f27660abc064847d22c101ee6c78dc9011a15fc6fd84bb21ee359c51b87ad21a608b49d940778bce2a5424583c91bde1294000406d9b1e37ec0178dd900ee015403689a91b9101de2d9825b001a079a036cd8f1bf601548b387b1100e001c705910700c70a040004055800e2a52026c5a70b1900ce36a802d102e20bc315402d8e361cc416f81d9237100561d5808500c6013401680150db6235462889ed02ae01541598637244e0eac0da8013002a1b6c0198ca90bb60224474846110d21f42031c649009b015401682b300c600b40098383009a278426f881d00da176c2cb89f5056e1ca2036c3ab010a005404c818f02360cbc09f4063802a1b6c325860f0c2a0154142868f119a00b41d5808511aa127c159830f01c6067c2208156805b00b403883ab244e046c0428db0805b01b403883ab03a2004c1c1804d005a018c19e8b29198501b6006856b038e01b40068071075601ec06981c1011204cc03b8b7f0122010410b8f6f1c01024609f82631b5901ee932801280ef01ec006406d875628bc02a82b7147d018e4f08071009a0eac01686db00c601b403b8a791ba6112c07381090e5a03243ab8abd24d6087c129407793c21b6c031806d075606d4016804d026601c403b832501ce030c0648abd03ea02ac09b825d1b3d01de4f086db005a013409983ab08b6004c00a8085027e))) (q (q (ReplayFast.packedGroup 6 0x45c97692cf00d649ac05c4023a40e122c9b28011010a33c401184e506b201ac01acc51014649ac2e0874e804700343f3835e80230044245856f083e4d9c05780028023489c050804100864d940248011006a1144214842b09be037445b811d004500b60398075024d00ae00884528003489c01e808b002a2d6c01581971b5e29e4106804d0da222f45a38a7b157a16bc06f80731d2a0002015c04d007a28bc1d58b5b0da2022c4f0820714f2011445e8a7b168e2af46e9922700de0034005802d0f82205c20b84190b760fd41f59295014a00ac71d866f02822d22022c061009900ce0629328805f081c19384308023126c01c4003805e0c94023804500662bfc0178051035a271c02d8003161a12ac92588bf1541000e028802f064a308c58786d100ba286c02281ad0c860e6c576864f02ee00445728003154245cc135879d0f2e1cf40668b00802301440d6924b1a322e6c5508011057a087c2cd876f2561016e4e3802f064a296c4298871138e00bc52d885301862c3c19a8615035a01bc02882b500ba286c022803315fe0c940498aed02d6193c0bb805b01922a842d79227033a046c6cf405b80b61be202ec231005d01160d68207138d00ce0d680cb00a2166422a802f064a0114576805d1666286c6118b0f02d61b440338ae5249600ca033c64f02ee0ecc033830706020524a2240678c9e0ecc08080c70f320bfc958405d835a014422a8a5b056a00d202dc14f0e21011622a91f50067004401a402fa44e00bc033803300a2296c0d682b5012637ac02e8035007a05040388af701860d5405b8b0f00b610dc022407180a200cc52d81ad056a019c36c820b110e2bd405e8aa0806700bc0198051035a0044047924b06b22b9423489c68067019c0178051012606b40198af70db214ec8e38aff01922a8412b926a806700bc0288093035a0d644e380331619011e02389c6805f00bc0058067835a01c44e3402f80ce00ba023c1ad00e2011c5bf802e808f2bdc067808f008e02ec5504047835a01440498af7011e1b5c586801500e2033c103859b0f5609b43888717043e44e43d28bd90526472413583831b56289494d84df008d033e0d68a5b1b8601bc01740cd86c6199c50d816b02ee06aa063c2030989030e1d380128183099401e4069800a0a22001c59b01920abc1db80690005015e60881bc80ab014402b832b00a902fe5558aa1065626d2032c3a10736019204ac28b012902f610f80aa817736ec01a40218816084a00cc0190041019600c8064803b006400e40ab803202aa05bc01903d102d600c822a8163006416140a78032081204ec0190139020600c8080814b006405840a3803209f2050c0191585027e00c8b2a8133006413340978032438204ac01904bd024e00c824a81230064122408f8032034a046c01901b5022600c8e40810f00642b04083803202f203dc019174101e600c89d480ef00640f7406b8032071a031c0190385016600c943680af00645924055803227d2028c0191615013600c8b568097006456840459bda19bc6f4403fa2be0092015c019039900960159227004a006c1794025a44e00ac00d8181004a00fc02c82ef0ef500fe00c8281050e2b0c1ff8ab708122e842f084890ab6113400c846101110096913801b0ffa009200dc01904ca2a7c00d8570805700ac913803f00323e3c6dc403f8032489c6f6802b1f761a64132825b1f360b8438584131fc601746dc83ff0112102423086450c6a0c8413084bc80571a6412c8ded005201148af8f6f048e096c00281811f363cd4736828102d20b840258f550e1600ac21a805d010e033a015c2591bda00ac7aa857f1e6a012c10a8e6d005202847e5911f07be3f74089808f170a354c2208086807b00642ba40398032022201bc019056500d600c82ac80230064a5581ac800b030400c8037000a0a0c01e828726ca00e400b803f002600d42fe85d70bb201349b681290021013600c9341036d00fe01e821d0032001414393650072005c01b86010c8606da01cc005007a0a1c01c821d0c0234f432187cc807300f410e8019050e0a0c0028035002600dc9b28039002301ac00886df0c3500e61438005002617f42ec85d7050600f49b2825b025100de1438283000a015401a80130cce00dc01f93650bfa175c2ec8039088e0144026843f1df20d9457682e51d660b2c75b4039a6ca001401b8055050e004c2fe85d718a200e202ac005050600f4143805500ae030428e93210f9a0874321860080af0014143841f1f490156002803726ca31446418038809b01347a740519efa3e042588eac809b3d4c2588ea2806f001401e93651ede107c9138024806b004c028402580fe27b200dc5570fa10016060828705060094002801b006a11b45bb4035850e0a0c0128005003600f40518445087e00645b9803f00ba16d4282851d04664c8401a8f6f1ca100d600c823308aa28d45a583950e4e3e7c4188f4c803700645b9803f01461a5ca2c8505088a10fc02e8a35046616d423781ed03ca45f48a78b4b0e4e2cda002c025050e4d94002869728b2111c72487fd0c0a006400984450a2a10fc02e878509c2131c2358afd00c60c42002cc5100324d9401287fd050e2b6c002801b09c900169b28025000a314427287fc800b0094141828726ca190c00284471c921de430240258032) (ReplayFast.packedGroup 5 0x86c12d922700d21854458807b17b20fbc0c593970136078c2fa808300be50ca00acc5100d60a04143825b0436014c0318033004e00541d6806f00a200e43a7406ba44e0a04143825b04362dfc30a807b17b210441f78d29272e07ac0f181590bea017c2ef8389085601b202fcc510d6a19140408eba808b03ac022401780be02c400b4035851601aa000c03500010196145806480430a2c010405780ae000200ec28b0039014e029800080eb02ac0004073851602d2038c0a3000101be137800080db0a2c04f406785160262031c2d300010186145809080bb2adc000405b86ba0002028c5c100010136935800080970a2c03b40498516018a019d173000100c64238000805f09e4000402d84ee000200fc59b0f1e1f245ad401b9eb64ecc812400f810e0842003c007024e0abc2cd80c9076e27e44c989db0da2193c0bb800f052a087c00d87970f2600c407f81510c060c2c4e983530641006e0e592af13a60af41a9831a801f05dc327876b0eca1da40188793022a05440e592af0c06274c15e8353063d001e07481268003003c0008a5100962af400d8ac9005a007c56a8ad315b21b544da85e7075628340fb8007155500b60178ac9001e2af40c2800114a200b432189b500060d4c5698207027617a4555402f801e2af41cd801a805b003c55e801b136a0e6c001806904f62ccc9a083cf07a2283456a81e10d6210bc1be8041109a2f02007c00f136a012c5698f450309003e025818508fa00b40cb804b030a00cc44a8893136a2b24007929d0005003e3d387190f461cac15b820b005e003c0b3402d8096061415b820b078200b40018a1323921e9440987a1103600cc36c8a0d08fa2b24271859c80670f0456a802d802a061200dc9b500362b5400d801f156600045288ad304920e9c55583ab000601a415f8a0d04d639641c592a706d1007e0008a51034a2b5200dc6670002294400d820f16664aa4016401b8572283400d801e805b000452883531a85007e5698667000229446a1800786a6001a00dcab3000229441ac92a9000607840f18133008e02fc39180b3057a213c94085050a162ab4566400f82d204bc09c80f901ea01b40194007800604cc1a280468003091c000802d14a1000600d8001074e0e6c1d2800314a2003c56a8a0d003e2b4c1a185eb244e001c6f6401f9566000c0008a51001e489c4da83410266002c114835524ea2aac15f8dd68037000401e8bf5244e030c00f4001830a2944007922718a200044da801b01c9011e0278011027d01161748e6e8087155423880a8806f00dc195809c804751c42338463089900469038023010a2ccc00880410296)) (q (ReplayFast.packedGroup 4 0x9940018005000e3144913800107fe35d40b08a18800b0994002400780021392002c00100063144012825b012e0a04018800507360e841cf801c800b096c0008097050200c414b83ff0006314401283ed000a489c0218c9d000e0e9c04a8243002a04fa003cc51000201244e5804b00e604fc6638ac1176e0afc1c68b031ead00060038001001a31440468089083e150c2ab8254800f001c02080010439001e0018001001a00fa000c265000e004c003804f000e489c005813f00523144002825b0006086c20f8025003e015c0008cc71582306417880eb183e049c140813b026602b4383870f21a61edc410801a800301bc0268c5100ba01c400082810376005a00fc41f000e489c005802918a2001412d8003003e331c5608c1905e203ac60f8127050204ec09980ad0e1e1edc4108f5b051a3ce200fc01f07ae00d200fc409000a31442b48007004600ac0d98021014d005600580450331004e0958046800f004c00380a100ad001e00983b5010a004c001825b003e096c5cd8643244e0e6c1c180c3076a000c02a801500fe001a00fcb9b18a2004420f802500aa005615781270656050a009cc51002a004c00f825b04360134034802d005e01d401c8145002f021400b401f802a000c034826b002600cc033802700f200dc37d801e8067) (q (ReplayFast.packedGroup 3 0x1640048007000a05046118c510022489c00180190fa235d4030804c801700148fb8c51000a004402080010016000c91383ff143235d49178f368017001c611800100760fb404b8c51000a00441d0934b244e0ffc64e807c800f00140088001000e489c0018c5107fe0304108800b1aea3cdc50c400b80020a5c0608097000e01a400280410086071485840078142001c00280110082000491380030502002c02d800d18a2025c0608d7516920194171934b135900369138007000a004462887d0800f00041ff400598a200140a0800d000e000c913800107fe35d4a1882eb14310036002800b8002003a003c41f000b) (ReplayFast.packedGroup 0 0x1007a000400582970ab2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28751 : (runProg 6 (evenMask 217) (s28751,get4 s28751 0) p28751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h48 h76 h82 h86 h88 h90 h100 h102 h106 h112 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z7611,(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z5062,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z6082 u44 44),Z1809,Z1809⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),Z6822,(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4188,(R Z7764 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5288 u48 48) u112 112),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u102 Z2060 102),Z6323,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3209,(R Z6980 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z394,(R Z4748 u76 76),Z394,Z394⟩,⟨Z1345,(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),Z1345,Z1345⟩,⟨Z2345,Z6503,Z2345,Z2345⟩,⟨Z3353,Z7136,Z3353,Z3353⟩⟩,⟨⟨Z643,(R (R Z4898 u48 48) u112 112),Z643,Z643⟩,⟨Z1499,(R (R Z5863 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2719 49),(R Z6687 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3569,(R Z7495 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7647 u44 44),(R u65 Z32 65)⟩,⟨Z922,(R (R Z5123 u48 48) u112 112),Z922,Z922⟩,⟨(R Z1894 u38 38),Z6122,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3071,(R Z6843 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z244,(R (R Z4396 u90 90) u106 106),(R (R Z7844 u44 44) u118 118),Z244⟩,⟨(R Z1179 u88 88),(R (R (R Z5427 u48 48) u90 90) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2131 u106 106),(R Z6370 u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3235 63),Z7067,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5639 u48 48) u112 112),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6543,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,Z7169,Z3417,Z3417⟩⟩,⟨⟨Z690,(R Z4929 u76 76),Z690,Z690⟩,⟨(R u86 Z1535 86),Z5960,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 Z2837 127),Z6735,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R Z7515 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3879,(R Z7678 u44 44),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z966 u81 81),(R (R Z5188 u48 48) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1961 102),(R Z6151 u44 44),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u116 Z3112 116),Z6880,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4508,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1238,Z5462,Z1238,Z1238⟩,⟨(R Z2211 u44 44),Z6408,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3256 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z483,(R Z4815 u90 90),Z483,Z483⟩,⟨Z1408,(R (R Z5703 u48 48) u112 112),Z1408,Z1408⟩,⟨(R u113 Z2537 113),(R Z6583 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z7357 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z718,(R (R (R Z4972 u76 76) u90 90) u106 106),Z718,Z718⟩,⟨Z1606,Z6003,Z1606,Z1606⟩,⟨(R Z2885 u52 52),Z6769,(R Z2885 u52 52),(R Z2885 u52 52)⟩,⟨Z3660,(R (R Z7537 u88 88) u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,Z7733,(R u65 Z129 65)⟩,⟨(R u116 Z1006 116),Z5236,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2009,Z6255,Z2009,Z2009⟩,⟨(R u127 Z3165 127),(R Z6948 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z349,Z4708,Z349,Z349⟩,⟨Z1291,(R (R Z5514 u90 90) u106 106),Z1291,Z1291⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6471,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3295 127),(R Z7116 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4848,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5819 u48 48) u106 106) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2635 113),(R Z6636 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7432 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6039,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2956 113),(R Z6798 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3716,(R (R (R Z7559 u44 44) u88 88) u118 118),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3814,Z7629,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R Z5088 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1815 u100 100),(R Z6095 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z3024 63),(R Z6827 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z195 1),Z4232,(R Z7777 u44 44),(R u1 Z195 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5299 u48 48) u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2084,(R Z6332 u44 44),Z2084,Z2084⟩,⟨Z3216,Z6994,Z3216,Z3216⟩⟩,⟨⟨(R Z403 u88 88),Z4753,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1356,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1356,Z1356⟩,⟨Z2355,(R Z6515 u44 44),Z2355,Z2355⟩,⟨Z3373,Z7144,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z648 79),Z4902,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R (R Z5869 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2744 113),(R Z6711 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3578,(R Z7500 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7652,(R u1 Z37 1)⟩,⟨Z938,Z5135,Z938,Z938⟩,⟨(R u102 Z1900 102),Z6127,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6851 u44 44),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4420 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1189,Z5432,Z1189,Z1189⟩,⟨Z2141,(R (R Z6382 u44 44) u88 88),Z2141,Z2141⟩,⟨(R u63 Z3241 63),(R Z7077 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z455,Z4783,Z455,Z455⟩,⟨Z1396,(R (R Z5649 u48 48) u112 112),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3433,(R Z7307 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z695,(R Z4935 u76 76),Z695,Z695⟩,⟨Z1542,Z5978,Z1542,Z1542⟩,⟨(R u127 Z2847 127),Z6739,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,(R (R Z7520 u88 88) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R Z7687 u118 118),(R u1 Z89 1)⟩,⟨Z975,Z5209,Z975,Z975⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6163 u118 118),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u116 Z3117 116),Z6891,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4628,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1259,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1259,Z1259⟩,⟨Z2218,Z6423,Z2218,Z2218⟩,⟨(R u127 Z3260 127),Z7098,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4823 u90 90),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1412,Z5730,Z1412,Z1412⟩,⟨(R u49 Z2549 49),(R Z6595 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,(R (R Z7390 u44 44) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z722,(R (R Z4976 u76 76) u90 90),Z722,Z722⟩,⟨Z1630,(R Z6011 u44 44),Z1630,Z1630⟩,⟨Z2912,Z6781,Z2912,Z2912⟩,⟨Z3668,(R (R Z7544 u88 88) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z146,(R Z4080 u76 76),Z7740,Z146⟩,⟨(R u116 Z1016 116),Z5246,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2022,(R Z6276 u44 44),Z2022,Z2022⟩,⟨Z3182,(R (R Z6954 u44 44) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z364,Z4728,Z364,Z364⟩,⟨Z1298,(R Z5519 u90 90),Z1298,Z1298⟩,⟨Z2300,Z6479,Z2300,Z2300⟩,⟨Z3317,Z7120,Z3317,Z3317⟩⟩,⟨⟨Z579,(R (R Z4855 u48 48) u112 112),Z579,Z579⟩,⟨Z1468,(R (R Z5833 u48 48) u112 112),Z1468,Z1468⟩,⟨(R u116 Z2682 116),(R Z6654 u44 44),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3540,(R Z7451 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6052,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2977,(R Z6802 u88 88),Z2977,Z2977⟩,⟨Z3733,(R (R Z7566 u88 88) u118 118),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,Z7636,(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z5100,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1825 36),Z6108,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z3049 127),Z6831,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4348,(R (R Z7789 u44 44) u118 118),(R u1 Z206 1)⟩,⟨Z1142,(R (R Z5308 u48 48) u112 112),Z1142,Z1142⟩,⟨Z2107,(R Z6350 u88 88),Z2107,Z2107⟩,⟨(R Z3225 u118 118),Z7000,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4761 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5585 u90 90),Z1366,Z1366⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6527 u118 118),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3392,(R Z7153 u44 44),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z659 79),(R Z4910 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1512,(R Z5899 u88 88),Z1512,Z1512⟩,⟨(R (R Z2777 u22 22) u38 38),Z6720,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3589,(R Z7504 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,Z7659,(R u1 Z44 1)⟩,⟨Z949,Z5145,Z949,Z949⟩,⟨Z1911,Z6132,Z1911,Z1911⟩,⟨Z3100,(R Z6864 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4448,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1199,Z5443,Z1199,Z1199⟩,⟨Z2145,(R Z6387 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3248 127),(R Z7084 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z466,Z4802,Z466,Z466⟩,⟨Z1400,Z5660,Z1400,Z1400⟩,⟨(R u49 Z2515 49),Z6556,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3439,(R (R Z7315 u44 44) u88 88),Z3439,Z3439⟩⟩,⟨⟨Z704,(R Z4955 u76 76),Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5984,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2855,(R Z6743 u44 44),Z2855,Z2855⟩,⟨Z3635,(R Z7524 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3922,Z7693,(R u1 Z104 1)⟩,⟨(R Z991 u18 18),(R (R Z5218 u48 48) u112 112),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6238 u88 88),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z3140 63),Z6897,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,(R (R Z5503 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2229,(R Z6442 u118 118),Z2229,Z2229⟩,⟨(R u63 Z3266 63),Z7107,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z512,(R (R Z4834 u48 48) u112 112),Z512,Z512⟩,⟨Z1418,(R Z5737 u106 106),Z1418,Z1418⟩,⟨(R u49 Z2610 49),Z6607,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7404 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4984 u76 76) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1654 u88 88),(R Z6022 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2932 49),Z6786,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3684,(R Z7548 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4116 u76 76),(R Z7752 u118 118),(R u36 Z159 36)⟩,⟨(R Z1046 u22 22),(R (R Z5254 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2028,Z6292,Z2028,Z2028⟩,⟨Z3195,Z6970,Z3195,Z3195⟩⟩,⟨⟨Z372,(R Z4736 u76 76),Z372,Z372⟩,⟨Z1307,(R Z5534 u90 90),Z1307,Z1307⟩,⟨Z2326,Z6490,Z2326,Z2326⟩,⟨Z3323,Z7124,Z3323,Z3323⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4879 u48 48) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1478,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1478,Z1478⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),(R Z6667 u118 118),(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,⟨Z3547,(R Z7463 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),Z6059,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2987,Z6807,Z2987,Z2987⟩,⟨Z3741,(R Z7583 u44 44),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,Z7642,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5108 u90 90) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z6116 u88 88),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u127 Z3057 127),Z6835,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4360,(R Z7826 u44 44),(R u65 Z233 65)⟩,⟨Z1168,(R Z5418 u90 90),Z1168,Z1168⟩,⟨Z2122,(R Z6358 u88 88),Z2122,Z2122⟩,⟨(R Z3229 u118 118),Z7026,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4769,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,Z5605,Z1376,Z1376⟩,⟨Z2384,Z6534,Z2384,Z2384⟩,⟨Z3397,Z7162,Z3397,Z3397⟩⟩,⟨⟨Z679,(R Z4922 u76 76),Z679,Z679⟩,⟨(R Z1526 u22 22),Z5939,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u63 Z2814 63),(R Z6729 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,(R (R Z7510 u88 88) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7666,(R u65 Z65 65)⟩,⟨Z961,(R Z5177 u106 106),Z961,Z961⟩,⟨(R u102 Z1954 102),Z6143,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u116 Z3108 116),(R Z6872 u118 118),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u86 Z287 86),Z4468,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1203 u22 22),Z5453,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2155,(R Z6399 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3252 127),(R Z7088 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z474,Z4811,Z474,Z474⟩,⟨Z1404,(R Z5692 u106 106),Z1404,Z1404⟩,⟨(R u113 Z2531 113),Z6567,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,Z7333,Z3454,Z3454⟩⟩,⟨⟨Z710,(R Z4964 u76 76),Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5991,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2880 u52 52),(R Z6765 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3642,(R (R Z7529 u88 88) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R Z7700 u44 44),(R u65 Z118 65)⟩,⟨(R u82 Z999 82),(R Z5224 u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2001,Z6248,Z2001,Z2001⟩,⟨(R u127 Z3154 127),(R Z6927 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4672 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5507,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2240,Z6454,Z2240,Z2240⟩,⟨(R u63 Z3273 63),Z7111,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4838,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1438,(R (R Z5748 u48 48) u112 112),Z1438,Z1438⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6623 u118 118),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3517,Z7422,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z735 15),(R Z4991 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1659,Z6030,Z1659,Z1659⟩,⟨(R u113 Z2947 113),(R Z6794 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3699,(R Z7553 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4173 u48 48) u112 112),Z7758,Z173⟩,⟨(R u86 Z1053 86),(R (R Z5264 u48 48) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u36 Z2037 36),Z6304,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3200,Z6974,Z3200,Z3200⟩⟩,⟨⟨Z378,(R Z4740 u76 76),Z378,Z378⟩,⟨(R Z1314 u18 18),(R Z5539 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2340,Z6496,Z2340,Z2340⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z622 15),(R Z4888 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,(R (R Z5853 u48 48) u112 112),Z1494,Z1494⟩,⟨(R u49 Z2701 49),(R (R Z6681 u44 44) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3561,(R Z7489 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1771 36),Z6067,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z3012 u106 106) u114 114),Z6818,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,⟨Z3756,(R Z7595 u118 118),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,Z7617,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z5066 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R Z6083 u44 44),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z3018,Z6823,Z3018,Z3018⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4200 u90 90),Z7765,(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R (R Z5294 u48 48) u106 106) u112 112),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u102 Z2072 102),Z6326,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3210,Z6981,Z3210,Z3210⟩⟩,⟨⟨(R Z400 u88 88),(R Z4749 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1349,(R (R Z5569 u90 90) u106 106),Z1349,Z1349⟩,⟨Z2347,Z6507,Z2347,Z2347⟩,⟨Z3357,Z7138,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4899 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R (R Z5864 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2738 113),(R Z6695 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R (R Z7496 u44 44) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3858,Z7648,(R (R u65 Z34 65) u81 81)⟩,⟨Z935,Z5126,Z935,Z935⟩,⟨(R Z1896 u38 38),Z6123,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6846 u118 118),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z247,(R (R (R Z4408 u48 48) u90 90) u112 112),(R Z7845 u44 44),Z247⟩,⟨(R Z1180 u88 88),(R Z5428 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2133 u106 106),(R Z6371 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3237 63),(R Z7068 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4777 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z5643 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6544,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z7172 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z691,(R Z4931 u76 76),Z691,Z691⟩,⟨Z1536,Z5966,Z1536,Z1536⟩,⟨(R u127 Z2840 127),Z6736,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,(R Z7516 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R (R Z7680 u44 44) u118 118),(R u65 Z70 65)⟩,⟨(R Z967 u81 81),(R (R Z5189 u48 48) u112 112),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1963 102),(R Z6152 u44 44),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3113,(R Z6883 u118 118),Z3113,Z3113⟩⟩,⟨⟨Z300,Z4512,Z300,Z300⟩,⟨Z1241,Z5463,Z1241,Z1241⟩,⟨(R Z2212 u44 44),Z6410,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3257 127),(R Z7094 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z484,(R Z4818 u90 90),Z484,Z484⟩,⟨Z1409,(R (R Z5704 u48 48) u112 112),Z1409,Z1409⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6584 u44 44),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3463,(R Z7360 u118 118),Z3463,Z3463⟩⟩,⟨⟨Z719,(R (R Z4973 u76 76) u90 90),Z719,Z719⟩,⟨Z1617,Z6004,Z1617,Z1617⟩,⟨(R u116 Z2891 116),(R Z6774 u44 44),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3661,(R Z7538 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4068 u76 76) u90 90),Z7734,(R u65 Z130 65)⟩,⟨(R u82 Z1010 82),(R Z5240 u106 106),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2010,Z6262,Z2010,Z2010⟩,⟨(R u127 Z3166 127),(R Z6949 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z353,(R (R Z4712 u48 48) u112 112),Z353,Z353⟩,⟨Z1292,(R Z5515 u90 90),Z1292,Z1292⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6472,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3297 127),Z7117,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4852 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,(R (R Z5824 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2636 113),Z6639,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z7445,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z743 79),(R Z5009 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2958 113),(R Z6799 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3718,(R (R Z7560 u44 44) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R Z7632 u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z5091,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z6098,Z1817,Z1817⟩,⟨(R u63 Z3025 63),Z6828,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4240 u48 48) u112 112),Z7781,(R u1 Z199 1)⟩,⟨Z1129,Z5302,Z1129,Z1129⟩,⟨Z2096,(R Z6342 u118 118),Z2096,Z2096⟩,⟨Z3219,Z6995,Z3219,Z3219⟩⟩,⟨⟨(R Z405 u88 88),(R Z4754 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1361,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1361,Z1361⟩,⟨Z2358,(R Z6516 u44 44),Z2358,Z2358⟩,⟨Z3375,(R Z7147 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),(R Z4904 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,(R (R Z5870 u48 48) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2745 113),Z6713,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3579,(R Z7501 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,Z7653,(R u1 Z39 1)⟩,⟨Z940,Z5137,Z940,Z940⟩,⟨(R u102 Z1901 102),Z6128,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z3096 u44 44) u52 52),Z6855,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4424,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1190,(R (R Z5439 u48 48) u112 112),Z1190,Z1190⟩,⟨Z2142,(R (R Z6383 u44 44) u88 88),Z2142,Z2142⟩,⟨(R u63 Z3242 63),Z7081,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z459,(R Z4799 u90 90),Z459,Z459⟩,⟨Z1397,Z5650,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6551 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,(R Z7309 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z697,(R Z4936 u76 76),Z697,Z697⟩,⟨(R u86 Z1546 86),Z5980,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 Z2849 127),Z6740,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,(R Z7521 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,Z7688,(R u1 Z91 1)⟩,⟨Z976,Z5210,Z976,Z976⟩,⟨(R u102 Z1972 102),Z6166,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z3120,Z6894,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4636 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1260,(R Z5491 u106 106),Z1260,Z1260⟩,⟨Z2219,(R Z6430 u44 44),Z2219,Z2219⟩,⟨(R u127 Z3261 127),Z7100,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4825 u90 90),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1413,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1413,Z1413⟩,⟨Z2594,Z6599,Z2594,Z2594⟩,⟨Z3500,(R Z7399 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z723,(R (R Z4977 u76 76) u90 90),Z723,Z723⟩,⟨Z1631,(R Z6012 u44 44),Z1631,Z1631⟩,⟨(R u49 Z2920 49),Z6782,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3680,(R Z7545 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4092 u76 76),Z7741,(R u36 Z150 36)⟩,⟨Z1023,Z5247,Z1023,Z1023⟩,⟨Z2024,Z6278,Z2024,Z2024⟩,⟨Z3188,(R Z6955 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z365,Z4732,Z365,Z365⟩,⟨Z1300,(R Z5520 u90 90),Z1300,Z1300⟩,⟨Z2312,(R Z6486 u118 118),Z2312,Z2312⟩,⟨Z3318,Z7121,Z3318,Z3318⟩⟩,⟨⟨Z586,Z4856,Z586,Z586⟩,⟨Z1469,(R (R Z5834 u48 48) u112 112),Z1469,Z1469⟩,⟨(R u116 Z2691 116),(R Z6655 u44 44),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3542,Z7453,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5037 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z6054,Z1712,Z1712⟩,⟨Z2978,(R (R Z6804 u88 88) u118 118),Z2978,Z2978⟩,⟨Z3735,Z7567,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z7638 u44 44),(R u65 Z21 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z5101,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z1831 36),Z6110,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z3050 127),Z6832,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4353 u48 48) u112 112),(R Z7790 u44 44),(R u1 Z212 1)⟩,⟨Z1153,(R (R Z5309 u48 48) u112 112),Z1153,Z1153⟩,⟨Z2108,(R Z6352 u88 88),Z2108,Z2108⟩,⟨Z3226,(R Z7004 u44 44),Z3226,Z3226⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4764 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5587,Z1369,Z1369⟩,⟨(R (R Z2374 u38 38) u48 48),Z6530,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3393,Z7157,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1513,Z5915,Z1513,Z1513⟩,⟨(R (R Z2778 u22 22) u38 38),Z6721,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3591,(R Z7505 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7661,(R u65 Z62 65)⟩,⟨Z950,(R (R Z5168 u48 48) u112 112),Z950,Z950⟩,⟨Z1923,Z6135,Z1923,Z1923⟩,⟨Z3101,(R Z6867 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4456 u48 48) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1200,(R (R Z5450 u48 48) u112 112),Z1200,Z1200⟩,⟨Z2146,(R (R Z6394 u88 88) u118 118),Z2146,Z2146⟩,⟨(R u127 Z3249 127),(R Z7085 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z471,(R Z4806 u106 106),Z471,Z471⟩,⟨Z1401,Z5662,Z1401,Z1401⟩,⟨(R u49 Z2518 49),(R Z6562 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3445,(R (R Z7318 u88 88) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z707,(R (R Z4959 u76 76) u106 106),Z707,Z707⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5985,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2859,Z6744,Z2859,Z2859⟩,⟨Z3637,(R Z7525 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R Z7695 u118 118),(R u65 Z115 65)⟩,⟨(R Z995 u52 52),Z5219,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6242,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u127 Z3151 127),Z6900,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,(R (R Z5504 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2236,Z6448,Z2236,Z2236⟩,⟨(R u63 Z3268 63),Z7108,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4835,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1425,(R (R Z5739 u48 48) u112 112),Z1425,Z1425⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6610 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3506,(R Z7405 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1655,(R Z6023 u118 118),Z1655,Z1655⟩,⟨(R u113 Z2940 113),(R Z6788 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3686,(R (R Z7550 u88 88) u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4120 u76 76),Z7753,(R u36 Z160 36)⟩,⟨(R Z1048 u22 22),Z5257,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,(R Z6294 u88 88),Z2029,Z2029⟩,⟨Z3196,Z6971,Z3196,Z3196⟩⟩,⟨⟨Z375,(R (R Z4737 u76 76) u90 90),Z375,Z375⟩,⟨(R Z1309 u18 18),(R (R Z5535 u90 90) u106 106),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2327,Z6492,Z2327,Z2327⟩,⟨Z3324,(R Z7126 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1480,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1480,Z1480⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),Z6672,(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,⟨Z3553,Z7467,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z6060,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2989,(R Z6813 u44 44),Z2989,Z2989⟩,⟨Z3742,Z7587,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,Z7644,(R u65 Z27 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u127 Z3061 127),(R Z6837 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4372 u90 90),(R Z7833 u44 44),(R u65 Z237 65)⟩,⟨Z1171,(R Z5419 u90 90),Z1171,Z1171⟩,⟨Z2125,(R Z6360 u88 88),Z2125,Z2125⟩,⟨(R u63 Z3232 63),(R (R Z7029 u44 44) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4770 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5606,Z1388,Z1388⟩,⟨(R u102 Z2394 102),Z6535,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3399,(R Z7163 u44 44),Z3399,Z3399⟩⟩,⟨⟨Z682,(R (R Z4923 u76 76) u90 90),Z682,Z682⟩,⟨(R u86 Z1528 86),Z5954,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 Z2815 63),Z6732,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3601,(R Z7511 u88 88),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R Z7668 u44 44),(R u65 Z66 65)⟩,⟨Z962,(R (R Z5179 u48 48) u112 112),Z962,Z962⟩,⟨(R u102 Z1955 102),Z6147,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3109,(R Z6874 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R u102 Z288 102),(R Z4488 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1205 u22 22),(R Z5457 u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2156,Z6402,Z2156,Z2156⟩,⟨(R u127 Z3253 127),(R Z7089 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z475,Z4812,Z475,Z475⟩,⟨Z1405,(R (R Z5694 u48 48) u112 112),Z1405,Z1405⟩,⟨(R u113 Z2532 113),Z6568,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R Z7338 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z713,(R (R Z4966 u76 76) u90 90),Z713,Z713⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5992,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2882 u52 52),Z6766,(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3644,(R Z7530 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4024 u106 106),(R (R Z7725 u44 44) u118 118),(R u65 Z126 65)⟩,⟨(R u116 (R u82 Z1000 82) 116),(R (R (R Z5231 u48 48) u90 90) u112 112),(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨Z2002,Z6250,Z2002,Z2002⟩,⟨(R u127 Z3162 127),Z6934,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4680 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5508,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2241,Z6455,Z2241,Z2241⟩,⟨(R u127 Z3291 127),Z7112,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4842 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5749 u48 48) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2632 113),Z6627,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,Z7424,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6031,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2952 113),(R Z6795 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3701,(R (R Z7555 u88 88) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4175 u48 48) u112 112),(R Z7759 u44 44),Z179⟩,⟨(R u86 Z1057 86),Z5265,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2040,Z6306,Z2040,Z2040⟩,⟨Z3201,Z6975,Z3201,Z3201⟩⟩,⟨⟨Z379,(R (R Z4744 u76 76) u106 106),Z379,Z379⟩,⟨Z1341,(R Z5540 u90 90),Z1341,Z1341⟩,⟨Z2342,Z6499,Z2342,Z2342⟩,⟨Z3328,(R Z7132 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4890 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1495,(R (R Z5857 u48 48) u112 112),Z1495,Z1495⟩,⟨(R u49 Z2705 49),(R (R Z6682 u44 44) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3563,(R Z7490 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z755 79),(R Z5054 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,Z6071,Z1783,Z1783⟩,⟨(R (R Z3013 u90 90) u114 114),Z6819,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,⟨Z3763,Z7596,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R (R Z7625 u44 44) u118 118),(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R (R Z5069 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),Z6087,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z3019 63),(R Z6824 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4204,(R Z7768 u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),(R Z5295 u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6330 u44 44),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3213,Z6985,Z3213,Z3213⟩⟩,⟨⟨Z401,(R Z4750 u76 76),Z401,Z401⟩,⟨Z1350,(R (R Z5571 u90 90) u106 106),Z1350,Z1350⟩,⟨Z2348,Z6510,Z2348,Z2348⟩,⟨Z3359,(R Z7140 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4900 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1501,(R (R Z5865 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u113 Z2739 113),Z6699,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3574,(R Z7497 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R Z7650 u118 118),Z35⟩,⟨Z936,(R Z5131 u106 106),Z936,Z936⟩,⟨Z1897,Z6124,Z1897,Z1897⟩,⟨(R Z3093 u52 52),Z6847,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z249,(R Z4412 u90 90),(R (R Z7848 u44 44) u118 118),Z249⟩,⟨Z1187,(R Z5430 u90 90),Z1187,Z1187⟩,⟨(R Z2134 u106 106),(R Z6375 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3238 63),Z7072,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4780 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5647 u48 48) u112 112),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6546,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,Z7295,Z3420,Z3420⟩⟩,⟨⟨Z692,(R (R (R Z4933 u48 48) u76 76) u112 112),Z692,Z692⟩,⟨(R u86 Z1540 86),Z5967,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 Z2841 127),Z6737,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,(R (R Z7517 u44 44) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3881,(R Z7681 u44 44),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z969 u81 81),Z5191,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1965 102),Z6155,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u116 Z3114 116),(R Z6887 u88 88),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4540 u48 48) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1242,(R (R Z5484 u48 48) u112 112),Z1242,Z1242⟩,⟨(R Z2214 u44 44),Z6412,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3258 127),Z7095,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4819 u90 90) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1410,Z5706,Z1410,Z1410⟩,⟨(R u49 Z2546 49),Z6587,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,(R Z7365 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z720,(R (R Z4974 u76 76) u90 90),Z720,Z720⟩,⟨Z1627,Z6007,Z1627,Z1627⟩,⟨(R u116 Z2902 116),(R Z6777 u118 118),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3665,(R Z7539 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,(R Z4072 u76 76),(R Z7736 u44 44),Z139⟩,⟨(R u116 (R u82 Z1011 82) 116),(R (R Z5243 u48 48) u112 112),(R u116 (R u82 Z1011 82) 116),(R u116 (R u82 Z1011 82) 116)⟩,⟨Z2015,Z6271,Z2015,Z2015⟩,⟨Z3175,(R Z6950 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z356,(R (R Z4716 u48 48) u112 112),Z356,Z356⟩,⟨Z1294,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1294,Z1294⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z6474 u44 44),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3299 127),Z7118,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z567,Z4853,Z567,Z567⟩,⟨Z1452,(R (R Z5828 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u116 Z2678 116),(R Z6647 u118 118),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3538,Z7446,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z744 79),(R Z5010 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6046 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2961,(R Z6800 u88 88),Z2961,Z2961⟩,⟨Z3719,(R (R Z7562 u88 88) u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,Z7633,(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R (R Z5098 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1819 36),Z6099,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z3037 63),Z6829,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4316 u90 90),(R Z7782 u44 44),(R u1 Z200 1)⟩,⟨Z1130,(R (R Z5303 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2104,(R Z6343 u118 118),Z2104,Z2104⟩,⟨Z3222,(R Z6996 u44 44),Z3222,Z3222⟩⟩,⟨⟨Z406,Z4756,Z406,Z406⟩,⟨Z1362,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1362,Z1362⟩,⟨Z2367,Z6519,Z2367,Z2367⟩,⟨Z3378,Z7151,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z657 79),(R Z4906 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1507,(R (R Z5871 u48 48) u112 112),Z1507,Z1507⟩,⟨(R Z2750 u118 118),(R Z6717 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3581,(R Z7502 u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R Z7655 u44 44),(R u1 Z40 1)⟩,⟨Z941,(R Z5141 u106 106),Z941,Z941⟩,⟨(R u102 Z1905 102),Z6130,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6858 u44 44),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4440,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1191,Z5440,Z1191,Z1191⟩,⟨Z2143,(R (R Z6384 u44 44) u88 88),Z2143,Z2143⟩,⟨(R u63 Z3244 63),(R Z7082 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z462,Z4800,Z462,Z462⟩,⟨Z1398,(R Z5656 u106 106),Z1398,Z1398⟩,⟨(R u49 Z2510 49),(R Z6552 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3436,(R Z7310 u88 88),Z3436,Z3436⟩⟩,⟨⟨Z702,(R (R Z4952 u76 76) u90 90),Z702,Z702⟩,⟨(R Z1549 u90 90),Z5982,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 Z2850 127),Z6741,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,(R Z7522 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,Z7690,(R u1 Z92 1)⟩,⟨Z978,Z5211,Z978,Z978⟩,⟨(R (R u102 Z1973 102) u118 118),Z6168,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u63 Z3127 63),Z6895,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4644,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z5499 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2223,(R Z6431 u44 44),Z2223,Z2223⟩,⟨(R u127 Z3263 127),(R Z7102 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4827,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1414,(R Z5735 u106 106),Z1414,Z1414⟩,⟨(R u49 Z2607 49),Z6600,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3501,(R Z7400 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4978 u76 76) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1644,Z6015,Z1644,Z1644⟩,⟨(R u49 Z2921 49),Z6783,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3682,(R Z7546 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z152,(R Z4100 u76 76),(R Z7743 u44 44),Z152⟩,⟨Z1037,(R Z5251 u106 106),Z1037,Z1037⟩,⟨Z2025,(R Z6286 u118 118),Z2025,Z2025⟩,⟨Z3191,(R Z6958 u88 88),Z3191,Z3191⟩⟩,⟨⟨Z366,(R Z4733 u76 76),Z366,Z366⟩,⟨Z1301,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1301,Z1301⟩,⟨Z2318,(R Z6487 u118 118),Z2318,Z2318⟩,⟨Z3320,Z7122,Z3320,Z3320⟩⟩,⟨⟨(R Z587 u44 44),Z4857,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1470,(R Z5838 u106 106),Z1470,Z1470⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z6656 u44 44),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,⟨Z3543,Z7454,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1726 36),Z6056,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2981,(R Z6805 u88 88),Z2981,Z2981⟩,⟨Z3738,Z7568,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7639,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5102 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6112,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u127 Z3051 127),Z6833,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4355 u48 48) u112 112),(R Z7818 u44 44),(R u1 Z213 1)⟩,⟨Z1154,Z5311,Z1154,Z1154⟩,⟨Z2109,(R Z6354 u88 88),Z2109,Z2109⟩,⟨(R Z3227 u118 118),(R Z7017 u44 44),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4765,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R Z5601 u106 106),Z1371,Z1371⟩,⟨(R u102 Z2382 102),Z6531,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3394,(R Z7158 u44 44),Z3394,Z3394⟩⟩,⟨⟨Z669,(R Z4918 u76 76),Z669,Z669⟩,⟨Z1516,Z5931,Z1516,Z1516⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6726 u44 44),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3593,(R (R Z7507 u44 44) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R Z7662 u44 44),(R u65 Z63 65)⟩,⟨Z951,(R (R (R Z5174 u48 48) u106 106) u112 112),Z951,Z951⟩,⟨(R u102 Z1951 102),Z6136,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 Z3105 116),Z6868,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u86 Z285 86),Z4460,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1201,Z5451,Z1201,Z1201⟩,⟨Z2153,(R (R Z6395 u88 88) u118 118),Z2153,Z2153⟩,⟨(R u127 Z3250 127),(R Z7086 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z472,(R (R Z4809 u48 48) u112 112),Z472,Z472⟩,⟨Z1402,(R (R Z5683 u48 48) u112 112),Z1402,Z1402⟩,⟨(R u49 Z2524 49),(R Z6563 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R Z7319 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z708,(R (R (R Z4962 u48 48) u76 76) u112 112),Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5988,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2873,(R Z6746 u118 118),Z2873,Z2873⟩,⟨Z3639,(R (R Z7526 u44 44) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3993 u90 90),Z7696,(R u65 Z116 65)⟩,⟨(R (R Z996 u18 18) u52 52),Z5221,(R (R Z996 u18 18) u52 52),(R (R Z996 u18 18) u52 52)⟩,⟨Z1977,Z6244,Z1977,Z1977⟩,⟨(R u127 Z3152 127),(R Z6918 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5505 u48 48) u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2237,Z6450,Z2237,Z2237⟩,⟨(R u63 Z3269 63),Z7109,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4836,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1427,(R (R Z5743 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6611 u44 44),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3510,(R Z7410 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z732 15),(R Z4988 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),Z6027,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2943 113),(R Z6791 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3688,(R Z7551 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4140,(R Z7754 u44 44),(R u36 Z161 36)⟩,⟨(R u86 Z1051 86),Z5260,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2030,Z6298,Z2030,Z2030⟩,⟨Z3197,Z6972,Z3197,Z3197⟩⟩,⟨⟨Z376,(R Z4738 u76 76),Z376,Z376⟩,⟨(R Z1310 u18 18),(R Z5536 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2328,Z6494,Z2328,Z2328⟩,⟨Z3325,Z7127,Z3325,Z3325⟩⟩,⟨⟨(R Z591 u44 44),(R Z4886 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1482,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1482,Z1482⟩,⟨(R u116 (R (R Z2699 u100 100) u114 114) 116),(R Z6674 u44 44),(R u116 (R (R Z2699 u100 100) u114 114) 116),(R u116 (R (R Z2699 u100 100) u114 114) 116)⟩,⟨Z3557,(R Z7469 u44 44),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨Z2990,(R Z6816 u118 118),Z2990,Z2990⟩,⟨Z3745,Z7590,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,Z7645,(R u65 Z28 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5112 u90 90),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z1892 u38 38),Z6119,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3062 127),Z6838,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4376 u90 90),(R Z7836 u44 44),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),(R Z5420 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2128,(R Z6362 u88 88),Z2128,Z2128⟩,⟨(R u63 Z3233 63),Z7033,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4771,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5628 u48 48) u112 112),Z1389,Z1389⟩,⟨(R (R Z2397 u106 106) u112 112),Z6538,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3412,(R (R Z7165 u44 44) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z688,(R Z4924 u76 76),Z688,Z688⟩,⟨Z1530,Z5955,Z1530,Z1530⟩,⟨(R u63 Z2826 63),Z6733,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z7512 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3877,(R Z7676 u118 118),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z964 u81 81),(R (R Z5183 u48 48) u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1957 102),Z6148,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3110,(R (R Z6876 u44 44) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4492,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1235,(R (R Z5460 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2189,Z6404,Z2189,Z2189⟩,⟨(R u127 Z3254 127),(R (R Z7090 u44 44) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z478,(R Z4813 u90 90),Z478,Z478⟩,⟨Z1406,(R (R Z5698 u48 48) u112 112),Z1406,Z1406⟩,⟨(R u113 Z2534 113),Z6575,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R Z7341 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z715,(R (R Z4967 u76 76) u90 90),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5995,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2883,Z6767,Z2883,Z2883⟩,⟨Z3645,(R Z7532 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R Z7726 u44 44),(R u65 Z127 65)⟩,⟨Z1004,(R Z5232 u90 90),Z1004,Z1004⟩,⟨Z2004,Z6252,Z2004,Z2004⟩,⟨(R u127 Z3163 127),(R Z6941 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4684,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1287 u81 81),(R Z5509 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6460,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7113 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4845 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5750,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2633 113),Z6631,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,Z7426,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z739 15),(R Z5001 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6032,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2953 113),(R Z6796 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3703,(R Z7556 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4176 u48 48) u112 112),(R (R Z7761 u44 44) u118 118),(R Z188 u76 76)⟩,⟨(R u86 Z1058 86),Z5266,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u36 Z2049 36),Z6310,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3202,(R Z6977 u44 44),Z3202,Z3202⟩⟩,⟨⟨Z383,(R Z4745 u76 76),Z383,Z383⟩,⟨Z1343,(R Z5541 u90 90),Z1343,Z1343⟩,⟨Z2343,Z6500,Z2343,Z2343⟩,⟨Z3351,Z7133,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4894 u48 48) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1496,(R (R Z5858 u48 48) u112 112),Z1496,Z1496⟩,⟨(R u49 Z2706 49),(R (R Z6683 u44 44) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3564,(R Z7491 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z757 79),Z5058,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1791,Z6075,Z1791,Z1791⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),Z6820,(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩,⟨Z3765,(R Z7600 u44 44),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R Z7626 u44 44),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z5070,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1814 u100 100),(R Z6094 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z3023 63),Z6825,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z194,Z4224,(R Z7771 u44 44),Z194⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5297 u106 106),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2083,(R Z6331 u44 44),Z2083,Z2083⟩,⟨Z3215,Z6991,Z3215,Z3215⟩⟩,⟨⟨(R Z402 u88 88),Z4751,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1351,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1351,Z1351⟩,⟨Z2354,(R Z6514 u44 44),Z2354,Z2354⟩,⟨Z3372,(R Z7143 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z647 79),Z4901,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,Z5867,Z1503,Z1503⟩,⟨(R u113 Z2743 113),(R Z6710 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,(R (R Z7499 u88 88) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,Z7651,(R u1 Z36 1)⟩,⟨Z937,(R (R Z5134 u48 48) u112 112),Z937,Z937⟩,⟨(R u102 Z1899 102),Z6126,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z3094 u44 44),Z6850,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z258,(R Z4419 u90 90),Z258,Z258⟩,⟨Z1188,Z5431,Z1188,Z1188⟩,⟨Z2135,(R Z6378 u88 88),Z2135,Z2135⟩,⟨(R u63 Z3239 63),Z7074,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4781,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R (R Z5648 u48 48) u112 112),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6547,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3432,Z7299,Z3432,Z3432⟩⟩,⟨⟨Z694,(R Z4934 u76 76),Z694,Z694⟩,⟨(R u86 Z1541 86),(R Z5974 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 Z2846 127),Z6738,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,(R Z7518 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z7684,Z88⟩,⟨Z970,(R Z5208 u90 90),Z970,Z970⟩,⟨(R u102 Z1968 102),(R Z6162 u118 118),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u116 Z3115 116),Z6889,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z305 15),Z4548,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1256,Z5486,Z1256,Z1256⟩,⟨Z2217,Z6416,Z2217,Z2217⟩,⟨(R u127 Z3259 127),Z7096,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4822 u48 48) u90 90) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1411,(R (R Z5728 u48 48) u112 112),Z1411,Z1411⟩,⟨(R u49 Z2547 49),Z6588,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,(R Z7378 u44 44),Z3467,Z3467⟩⟩,⟨⟨Z721,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),Z721,Z721⟩,⟨Z1629,(R Z6010 u44 44),Z1629,Z1629⟩,⟨(R (R Z2909 u88 88) u118 118),Z6778,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3666,(R (R Z7541 u44 44) u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,(R Z4076 u76 76),(R Z7739 u118 118),Z141⟩,⟨(R u116 (R u82 Z1012 82) 116),Z5245,(R u116 (R u82 Z1012 82) 116),(R u116 (R u82 Z1012 82) 116)⟩,⟨Z2016,(R Z6274 u44 44),Z2016,Z2016⟩,⟨Z3177,(R Z6952 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z359,(R (R Z4720 u48 48) u112 112),Z359,Z359⟩,⟨Z1295,(R Z5518 u90 90),Z1295,Z1295⟩,⟨Z2295,(R Z6476 u44 44),Z2295,Z2295⟩,⟨(R Z3316 u112 112),Z7119,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z577,Z4854,Z577,Z577⟩,⟨Z1465,(R (R Z5832 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u116 Z2680 116),Z6651,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3539,(R Z7448 u44 44),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z745 79),(R Z5011 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2965,(R (R Z6801 u44 44) u88 88),Z2965,Z2965⟩,⟨Z3722,(R Z7563 u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7634,(R u65 Z19 65)⟩,⟨(R u79 Z787 79),Z5099,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1822 36),Z6106,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z3045 127),Z6830,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4320,(R Z7787 u44 44),(R u1 Z201 1)⟩,⟨Z1133,(R (R Z5307 u48 48) u112 112),Z1133,Z1133⟩,⟨Z2105,Z6346,Z2105,Z2105⟩,⟨(R Z3224 u118 118),(R Z6999 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u1 Z411 1),Z4757,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1364,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1364,Z1364⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6526 u118 118),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3380,Z7152,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z658 79),(R Z4909 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,Z5883,Z1510,Z1510⟩,⟨(R (R Z2776 u22 22) u38 38),Z6719,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3585,(R Z7503 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7658 u118 118),(R u1 Z42 1)⟩,⟨Z948,(R (R Z5144 u48 48) u112 112),Z948,Z948⟩,⟨(R u102 Z1906 102),Z6131,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u116 Z3099 116),Z6863,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4444 u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1192,Z5441,Z1192,Z1192⟩,⟨Z2144,(R Z6386 u88 88),Z2144,Z2144⟩,⟨(R u63 Z3247 63),(R Z7083 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z463,Z4801,Z463,Z463⟩,⟨Z1399,(R (R Z5659 u48 48) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2511 49),Z6555,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,(R Z7313 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z703,(R Z4953 u76 76),Z703,Z703⟩,⟨Z1553,Z5983,Z1553,Z1553⟩,⟨(R u127 Z2852 127),Z6742,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3633,(R Z7523 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R Z7692 u44 44),(R u1 Z100 1)⟩,⟨Z987,(R Z5215 u106 106),Z987,Z987⟩,⟨(R (R u102 Z1974 102) u118 118),Z6234,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z3128 63),(R Z6896 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4648,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,Z5502,Z1274,Z1274⟩,⟨Z2224,(R Z6432 u44 44),Z2224,Z2224⟩,⟨(R u63 Z3265 63),Z7106,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4831 u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1416,(R Z5736 u106 106),Z1416,Z1416⟩,⟨(R u49 Z2609 49),Z6603,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3503,(R Z7401 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z728 15),(R Z4980 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1653 u88 88),Z6016,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2927 49),Z6785,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3683,(R (R Z7547 u44 44) u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7749 u44 44),Z158⟩,⟨(R Z1045 u22 22),Z5253,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2027,Z6290,Z2027,Z2027⟩,⟨Z3194,Z6959,Z3194,Z3194⟩⟩,⟨⟨Z369,(R Z4734 u76 76),Z369,Z369⟩,⟨Z1304,(R Z5531 u90 90),Z1304,Z1304⟩,⟨Z2319,(R Z6488 u118 118),Z2319,Z2319⟩,⟨Z3321,(R Z7123 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R Z588 u44 44),Z4858,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1471,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1471,Z1471⟩,⟨(R u116 (R Z2695 u114 114) 116),Z6659,(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,⟨Z3546,(R Z7456 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5040 u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1728 36),Z6058,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2984,Z6806,Z2984,Z2984⟩,⟨Z3739,Z7577,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R Z7641 u118 118),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5104 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z6114 u88 88),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u127 Z3056 127),(R Z6834 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4356 u48 48) u112 112),(R (R Z7825 u44 44) u118 118),(R u65 Z226 65)⟩,⟨Z1167,Z5312,Z1167,Z1167⟩,⟨Z2121,(R Z6356 u88 88),Z2121,Z2121⟩,⟨(R Z3228 u118 118),Z7021,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R (R Z5604 u48 48) u112 112),Z1375,Z1375⟩,⟨(R u102 Z2383 102),Z6532,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3395,Z7159,Z3395,Z3395⟩⟩,⟨⟨Z671,(R Z4920 u76 76),Z671,Z671⟩,⟨Z1519,(R Z5935 u44 44),Z1519,Z1519⟩,⟨Z2806,Z6727,Z2806,Z2806⟩,⟨Z3595,(R Z7508 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3874,(R Z7665 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z952,(R Z5175 u106 106),Z952,Z952⟩,⟨(R u102 Z1952 102),Z6139,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u116 Z3106 116),(R Z6869 u44 44),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u102 Z286 102),Z4464,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1202,Z5452,Z1202,Z1202⟩,⟨Z2154,(R Z6398 u88 88),Z2154,Z2154⟩,⟨(R u127 Z3251 127),(R Z7087 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z473,Z4810,Z473,Z473⟩,⟨Z1403,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1403,Z1403⟩,⟨(R u113 Z2530 113),Z6566,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,Z7331,Z3452,Z3452⟩⟩,⟨⟨Z709,(R Z4963 u76 76),Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5990,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2875,Z6747,Z2875,Z2875⟩,⟨Z3641,(R Z7527 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3996 u90 90),Z7698,(R u65 Z117 65)⟩,⟨(R u82 Z998 82),(R Z5222 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1990,Z6246,Z1990,Z1990⟩,⟨(R u127 Z3153 127),Z6920,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4668 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5506,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2238,Z6452,Z2238,Z2238⟩,⟨(R u63 Z3271 63),Z7110,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4837,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1429,(R (R Z5747 u48 48) u112 112),Z1429,Z1429⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6615,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3512,Z7411,Z3512,Z3512⟩⟩,⟨⟨(R u15 Z734 15),(R Z4989 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1657 u88 88),Z6028,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2946 113),(R Z6793 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3697,(R (R Z7552 u44 44) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z162,Z4144,Z7755,Z162⟩,⟨(R u86 Z1052 86),(R Z5261 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u36 Z2036 36),Z6302,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3199,Z6973,Z3199,Z3199⟩⟩,⟨⟨Z377,(R Z4739 u76 76),Z377,Z377⟩,⟨Z1311,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1311,Z1311⟩,⟨Z2338,Z6495,Z2338,Z2338⟩,⟨Z3326,Z7130,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),(R Z4887 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1491,Z1491⟩,⟨Z2700,(R Z6675 u44 44),Z2700,Z2700⟩,⟨Z3560,(R (R Z7481 u44 44) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1770 36),Z6063,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2992,Z6817,Z2992,Z2992⟩,⟨Z3746,(R Z7592 u44 44),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3849,Z7646,(R u65 Z30 65)⟩,⟨Z917,(R Z5114 u90 90),Z917,Z917⟩,⟨(R Z1893 u38 38),Z6120,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3063 127),Z6841,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4380 u90 90),Z7839,(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R (R Z5424 u90 90) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2130 u106 106),(R Z6363 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3234 63),(R Z7054 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4772,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1390,Z1390⟩,⟨Z2401,Z6539,Z2401,Z2401⟩,⟨Z3415,(R Z7166 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z689,(R Z4926 u76 76),Z689,Z689⟩,⟨(R u86 Z1534 86),Z5959,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 Z2834 127),(R Z6734 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,(R Z7514 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7677,(R u65 Z68 65)⟩,⟨(R Z965 u81 81),(R (R Z5187 u48 48) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1959 102),(R Z6150 u44 44),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u116 Z3111 116),(R Z6877 u44 44),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4500 u48 48) u112 112),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1236,Z5461,Z1236,Z1236⟩,⟨Z2205,Z6406,Z2205,Z2205⟩,⟨(R u127 Z3255 127),(R Z7091 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z481,(R Z4814 u90 90),Z481,Z481⟩,⟨Z1407,(R (R Z5702 u48 48) u112 112),Z1407,Z1407⟩,⟨(R u113 Z2535 113),(R Z6582 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z7355,Z3458,Z3458⟩⟩,⟨⟨Z716,(R (R Z4968 u76 76) u90 90),Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5999,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2884 u52 52),Z6768,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3654,(R (R Z7534 u44 44) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4036 u48 48) u112 112),Z7729,(R u65 Z128 65)⟩,⟨(R u116 Z1005 116),(R Z5234 u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2006,Z6254,Z2006,Z2006⟩,⟨(R u127 Z3164 127),(R Z6947 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4696 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1289,(R Z5510 u90 90),Z1289,Z1289⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z6464,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3294 127),Z7114,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4846,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5751,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2634 113),(R Z6635 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7429 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5005 u76 76) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6038,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2955 113),(R Z6797 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3706,(R (R Z7557 u44 44) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4184,(R Z7762 u44 44),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1075 u81 81),Z5267,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z2059 102),Z6311,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3203,Z6978,Z3203,Z3203⟩⟩,⟨⟨Z392,(R (R (R Z4747 u48 48) u76 76) u112 112),Z392,Z392⟩,⟨Z1344,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1344,Z1344⟩,⟨Z2344,Z6502,Z2344,Z2344⟩,⟨Z3352,(R Z7135 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),Z4897,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,(R (R Z5859 u48 48) u112 112),Z1497,Z1497⟩,⟨(R u49 Z2707 49),(R Z6686 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,(R Z7494 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z758,(R Z5059 u90 90),Z758,Z758⟩,⟨Z1808,Z6079,Z1808,Z1808⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),Z6821,(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,⟨Z3769,Z7604,Z3769,Z3769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28751 ok28751)
