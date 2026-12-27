import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36431 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3219847) (lf 8707908135768241799218) (lf 90119)) (node (lf 837769598262853778) (lf 123157785346106) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748119) (lf 882810541734133802) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 7748515293456293724172) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940491) (lf 16913031292) (lf 8560235109484052758588) (lf 9731940491)) (node (lf 67623924949035) (lf 864786797241565230) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095537232) (lf 891820491177246788) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 68726792364093) (lf 1098979471933243428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 1008913531800387648) (lf 8560280160873489334360) (lf 14698111123)) (node (lf 178127595151426) (lf 9150666037728258162766) (lf 178127595151426) (lf 178127595151426)) (node (lf 1908841) (lf 129755190755408) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 7969876236634862157862) (lf 3162371) (lf 3162371))) (node (node (lf 127004935774343) (lf 9150368766067990708240) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028331806795) (lf 1004418175020449804) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584210991) (lf 6936804508817045258248) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 1098981670956531760) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 119859854393379) (lf 8707746009480191049784) (lf 9463472261)) (node (lf 499769) (lf 138552290541646) (lf 499769) (lf 499769)) (node (lf 16711885015) (lf 111057050353712) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950943320) (lf 891803990382395428) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731956875) (lf 136350381867128) (lf 9002920942854914785348) (lf 9731956875)) (node (lf 4362575931) (lf 1080977171541786702) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 1062957277017636932) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 1044942872669356068) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 1008923975214694486) (lf 270363) (lf 270363)) (node (lf 13356277897) (lf 1004379691844468744) (lf 13356277897) (lf 13356277897)) (node (lf 16712016101) (lf 1044957723592818776) (lf 16712016101) (lf 16712016101)) (node (lf 3326221) (lf 1098971775351783466) (lf 3326221) (lf 3326221))) (node (node (lf 1400875) (lf 8265123208911926280208) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 105015306240036) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 7748515291257270468616) (lf 62129722695729) (lf 62129722695729)) (node (lf 3293521) (lf 115454224498736) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7305658333200028598407) (lf 1080953530431176720) (lf 1098979471933440056) (lf 7305658333200028598407)) (node (lf 93696104730989123407855638) (lf 119858042994778) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 891817741525762098) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 101158828245028) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 44533509529617) (lf 878301994572759086) (lf 9003002007648207601732) (lf 44533509529617)) (node (lf 516155) (lf 7896071250339426730030) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 1004423676470984774) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 134148203872292) (lf 2105535) (lf 2105535))) (node (node (lf 1826959) (lf 95667175669776) (lf 1826959) (lf 1826959)) (node (lf 50033081278475) (lf 105012487913480) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 1099008059235991647) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 8707836073776157229098) (lf 3309863) (lf 3309863))) (node (node (lf 12617859212) (lf 15033663584) (lf 12617859212) (lf 12617859212)) (node (lf 981902380672499858) (lf 14965932068) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 828739301008506892) (lf 7986896947) (lf 7986896947)) (node (lf 3473761) (lf 1099008059235991600) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597722763) (lf 12483584058) (lf 8117450201319434911804) (lf 9597722763)) (node (lf 66524816023607) (lf 1080969474155085888) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 882810542673657912) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599027) (lf 909824986230177828) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 1116999922186387510) (lf 990907372917112912) (lf 14161240211)) (node (lf 141300197695649) (lf 8855401031261475225664) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008067021611204) (lf 1044946171204460618) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034785) (lf 882796790993518630) (lf 8658034785) (lf 8658034785))) (node (node (lf 352291) (lf 927827294809604112) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 105012755988492) (lf 13624713357) (lf 13624713357)) (node (lf 139104396091627) (lf 846751500763168776) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 909828284765110320) (lf 3391803) (lf 3391803))) (node (node (lf 1071961176664260750) (lf 102266258800686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 761945) (lf 1004400584578973734) (lf 761945) (lf 761945)) (node (lf 991349) (lf 1098955282677366796) (lf 991349) (lf 991349)) (node (lf 3309933) (lf 8560172053591711318066) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 846777890384609336) (lf 1204357)) (node (lf 8929061901273685835922) (lf 113262583201856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 972882534281707562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 9002893890470824935436) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940485) (lf 102265521406010) (lf 8560262131081817030716) (lf 9731940485)) (node (lf 103916399648939) (lf 864791195288076342) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471083827036192) (lf 909834883244310596) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 114852675792889672121417788) (lf 103359462211620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 1135012670153392192) (lf 9003056064037875679324) (lf 8043618171440365453450)) (node (lf 12027736550504854511682) (lf 9150566962934502342742) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 972892974609006674) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293443) (lf 972868784883367974) (lf 3293443) (lf 3293443))) (node (node (lf 8486285992611741450374) (lf 7600923328666862616592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 990868890211549196) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 828737103596027912) (lf 16175194319) (lf 16175194319)) (node (lf 3162443) (lf 972885277557686320) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 107212853870608) (lf 8560181064089500958776) (lf 1105927)) (node (lf 958521) (lf 136353804124246) (lf 958521) (lf 958521)) (node (lf 51133398278219) (lf 127556167467056) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955257345633878072) (lf 1062940778772611108) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11745222795) (lf 95668787241006) (lf 1062957271447371844) (lf 11745222795)) (node (lf 12953559227) (lf 1008926174573494362) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 1098986069003329604) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345131196) (lf 972886377069330468) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319067) (lf 1008926176385433690) (lf 1319067) (lf 1319067)) (node (lf 15638143173) (lf 860280996443275272) (lf 15638143173) (lf 15638143173)) (node (lf 136905372803241) (lf 1098997064119550015) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522833) (lf 7231952432688632627242) (lf 3522833) (lf 3522833))) (node (node (lf 10994736881380117200906) (lf 9298167898639304491024) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396716473473078771728) (lf 105015977410596) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991999184976) (lf 990866690986868744) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3359063) (lf 129749620490288) (lf 3359063) (lf 3359063)))) (node (node (node (lf 17716871177) (lf 1134996725959720976) (lf 9002956965054864048184) (lf 17716871177)) (node (lf 101717107859607) (lf 864786796436258862) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 945860937054306354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 111055640854564) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 82209907429036952849072136) (lf 981891932828155950) (lf 972886377069412422) (lf 82209907429036952849072136)) (node (lf 1564859) (lf 8855401021365870575662) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1062958370959122502) (lf 7852630117) (lf 7852630117)) (node (lf 2056383) (lf 990910671452045348) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 113259361976336) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 1004418174752014344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 6936606350433440595976) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 882803388063301680) (lf 3309867) (lf 3309867))) (node (node (lf 15839232140) (lf 11678318638) (lf 15839232140) (lf 15839232140)) (node (lf 6241853523) (lf 120959097602084) (lf 6241853523) (lf 6241853523)) (node (lf 16443662547) (lf 972854491231846412) (lf 16443662547) (lf 16443662547)) (node (lf 3162467) (lf 7969822200036403380274) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11476787339) (lf 13825761358) (lf 7748524327043827548220) (lf 11476787339)) (node (lf 136902151184567) (lf 1080977170736480334) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 972882535221231672) (lf 16980353181) (lf 16980353181)) (node (lf 16846315739) (lf 1062947375842476068) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 927843788759089210) (lf 1062968266563715152) (lf 5838921751)) (node (lf 1153027620231151776) (lf 9150666030031676768320) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798631) (lf 1099000918181838922) (lf 7986798631) (lf 7986798631)) (node (lf 8657838145) (lf 6936777503711955402790) (lf 8657838145) (lf 8657838145))) (node (node (lf 1466531) (lf 1116978479159509008) (lf 1466531) (lf 1466531)) (node (lf 15906611397) (lf 105012756086796) (lf 15906611397) (lf 15906611397)) (node (lf 16980484331) (lf 1098953083654012936) (lf 16980484331) (lf 16980484331)) (node (lf 3375425) (lf 990893079265738800) (lf 3375425) (lf 3375425))) (node (node (lf 62126769446959) (lf 123156980039726) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852499013) (lf 1004411579695415334) (lf 7852499013) (lf 7852499013)) (node (lf 1135043461982863588) (lf 9002812825677532119052) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3408241) (lf 9002902918560800620594) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 9002857885863061717048) (lf 1204359)) (node (lf 7852204083) (lf 131954281152576) (lf 7852204083) (lf 7852204083)) (node (lf 9076798001593970114710) (lf 105015306240048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1062926485121794060) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187981) (lf 113262785167438) (lf 8707908141265799938108) (lf 1187981)) (node (lf 102816351084699) (lf 1008908582387449914) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714764448) (lf 1004418178778546244) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067245789) (lf 1062952873400696868) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719763613) (lf 981897981551394894) (lf 121508719763613) (lf 121508719763613)) (node (lf 14430101703) (lf 9298167937122211463254) (lf 14430101703) (lf 14430101703)) (node (lf 1621361844068098148) (lf 1044957723190165586) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3211529) (lf 8707836071577133973542) (lf 3211529) (lf 3211529))) (node (node (lf 128105521160359) (lf 9150449830861283524624) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998051014) (lf 1044957718492545036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 8707691939896383438856) (lf 16040911055) (lf 16040911055)) (node (lf 3342667) (lf 1098986069003108400) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9597689991) (lf 878304191582781456) (lf 8560199078488010473528) (lf 9597689991)) (node (lf 958501) (lf 131956428636256) (lf 958501) (lf 958501)) (node (lf 104576584825608357357961242) (lf 134153237332016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 828755793682972708) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892968591) (lf 105564391891008) (lf 8560235113882099269700) (lf 13892968591)) (node (lf 16980091067) (lf 1135030262674980960) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 1004413780866187334) (lf 1892515) (lf 1892515)) (node (lf 1056891) (lf 111056043720740) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 1117015863829921888) (lf 1826977) (lf 1826977)) (node (lf 127557845958852) (lf 882810539452432392) (lf 127557845958852) (lf 127557845958852)) (node (lf 1925227) (lf 1044957723861254236) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 882798990822244394) (lf 3178789) (lf 3178789))) (node (node (lf 12550758539) (lf 1376412) (lf 12550758539) (lf 12550758539)) (node (lf 7718232147) (lf 122608700391460) (lf 7718232147) (lf 7718232147)) (node (lf 141303419347177) (lf 8117513223126915891208) (lf 141303419347177) (lf 141303419347177)) (node (lf 3359067) (lf 990910671452045360) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11342520453) (lf 1597596) (lf 8560280143281303289912) (lf 11342520453)) (node (lf 7010591510958326464662) (lf 837769596718497846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 990896933328093234) (lf 8389369947) (lf 8389369947)) (node (lf 9445854496202495295672) (lf 120952453464100) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 720655664502898824) (lf 864791194952532022) (lf 9003002008747719229510) (lf 720655664502898824)) (node (lf 35738222010417) (lf 8855446061760190873654) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 111063492853834) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 1044956066809085988) (lf 1958079) (lf 1958079))) (node (node (lf 15100813469) (lf 131951059927056) (lf 15100813469) (lf 15100813469)) (node (lf 15772278987) (lf 1004423672310235144) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 7969624018563054534664) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211569) (lf 972875381952888880) (lf 3211569) (lf 3211569))) (node (node (lf 91277957943850287122169870) (lf 13825802318) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241804357) (lf 129755190755364) (lf 6241804357) (lf 6241804357)) (node (lf 16846315731) (lf 801717702841729036) (lf 16846315731) (lf 16846315731)) (node (lf 3178857) (lf 7231970451485188653106) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7453250302387237781643) (lf 14631067738) (lf 8117477222917199183932) (lf 7453250302387237781643)) (node (lf 1116998273120780456) (lf 1080983767806247002) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 882810542942093372) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 891813885987192868) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 1080971125435793466) (lf 1098999263142838352) (lf 14429642887)) (node (lf 581699) (lf 9150548944137946316878) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 118760074313808) (lf 15638257863) (lf 15638257863)) (node (lf 17249050817) (lf 7231952430489609371686) (lf 17249050817) (lf 17249050817))) (node (node (lf 10846928735012479320070) (lf 837761899331797008) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129757137682628) (lf 882782499154460684) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980517101) (lf 846751500763267080) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 882808885621522480) (lf 3506497) (lf 3506497))) (node (node (lf 1369155862660497424) (lf 102266795671606) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12544308438262711205956) (lf 1004421475300212774) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 138554908754148) (lf 7969822179145682452492) (lf 138554908754148) (lf 138554908754148)) (node (lf 3539313) (lf 990889780731052082) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 7748515317645549535288) (lf 1335435)) (node (lf 417829) (lf 119860592590926) (lf 417829) (lf 417829)) (node (lf 66526963769431) (lf 107758515421232) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 91262686642212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 119859854934106) (lf 8707755023276515573828) (lf 1171471)) (node (lf 9224227824150620029082) (lf 1080969474960392256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1004423676336767044) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 107757508788260) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990895282853224602) (lf 1080977173353726030) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14430036103) (lf 9150666047623862812768) (lf 14430036103) (lf 14430036103)) (node (lf 136904835915945) (lf 990910671653404760) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178765) (lf 846770192460939306) (lf 3178765) (lf 3178765))) (node (node (lf 127555698237606) (lf 9150512881256066826256) (lf 127555698237606) (lf 127555698237606)) (node (lf 8781650092016033906830) (lf 105014500835364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 846751502105542664) (lf 1974385) (lf 1974385)) (node (lf 3539279) (lf 1098987168514752560) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208351879) (lf 927848735286345744) (lf 972878680488017976) (lf 11208351879)) (node (lf 65424633258007) (lf 138554572243056) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439131) (lf 860290894866645042) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283577) (lf 972870983906312228) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 26939175837705) (lf 131952670957680) (lf 8560262135479863541828) (lf 26939175837705)) (node (lf 139101174472861) (lf 8855256906177794457646) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 972886383981690950) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 118753162035236) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 1135043456478969976) (lf 1826971) (lf 1826971)) (node (lf 127557845958792) (lf 1004411577682149384) (lf 127557845958792) (lf 127557845958792)) (node (lf 7181262891) (lf 1062977068226936936) (lf 7181262891) (lf 7181262891)) (node (lf 3309861) (lf 909820588586516522) (lf 3309861) (lf 3309861))) (node (node (lf 12684976269) (lf 12886179904) (lf 12684976269) (lf 12684976269)) (node (lf 120410953375891) (lf 111057050353700) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541484) (lf 8707908112678497615880) (lf 140753663541484) (lf 140753663541484)) (node (lf 3318163) (lf 1044956066809086000) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 13087653934) (lf 9003074058645175894072) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 1080966175620202554) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 1062954527366152242) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255332443) (lf 828760191729549348) (lf 8255332443) (lf 8255332443))) (node (node (lf 87970662154376) (lf 963877534855512118) (lf 1098989367538090058) (lf 87970662154376)) (node (lf 96718788228421268288176160) (lf 9150566947541339553850) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638241477) (lf 1004421477716131914) (lf 15638241477) (lf 15638241477)) (node (lf 8658067569) (lf 1099008059235991588) (lf 8658067569) (lf 8658067569))) (node (node (lf 1008911880453062800) (lf 783712106733486096) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15772246155) (lf 1062924286098661384) (lf 15772246155) (lf 15772246155)) (node (lf 1639371844329750628) (lf 9002641686692668473352) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424567) (lf 1098976173398310960) (lf 3424567) (lf 3424567))) (node (node (lf 131403384971407) (lf 16107503728) (lf 131403384971407) (lf 131403384971407)) (node (lf 680005) (lf 134148203995172) (lf 680005) (lf 680005)) (node (lf 2007157) (lf 972854491231944716) (lf 2007157) (lf 2007157)) (node (lf 3342697) (lf 8560136024794692288562) (lf 3342697) (lf 3342697)))) (node (node (node (lf 17985282058) (lf 16107724912) (lf 1044938474622943292) (lf 17985282058)) (node (lf 136352328261800) (lf 1135039057962696816) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827031) (lf 1004418178241675324) (lf 1827031) (lf 1827031)) (node (lf 68727732019293) (lf 972878680487821348) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537361547) (lf 927847087293972544) (lf 9002984000946279481426) (lf 10537361547)) (node (lf 1630403) (lf 9298140911126400680014) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 120952655151184) (lf 16577781959) (lf 16577781959)) (node (lf 17248952545) (lf 9002857875967457067046) (lf 17248952545) (lf 17248952545))) (node (node (lf 96218610196615) (lf 1080956279210246160) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062970471896088716) (lf 909832137485139980) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941733) (lf 1098953083654111240) (lf 1941733) (lf 1941733)) (node (lf 3195205) (lf 972880879511109680) (lf 3195205) (lf 3195205))) (node (node (lf 102816619585683) (lf 131953610063926) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106488855) (lf 105014769352746) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 846753701128798220) (lf 8121147479) (lf 8121147479)) (node (lf 3449251) (lf 8117540267814424346674) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 1161964990027087878) (lf 3375485) (lf 9003056040948131495986) (lf 1161964990027087878)) (node (lf 1089973376620322978) (lf 131953878499386) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804250415303) (lf 891817740988891178) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130803) (lf 7969876222341210996748) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537246859) (lf 11275624604) (lf 8707809062073997606972) (lf 10537246859)) (node (lf 94905178124558541550665770) (lf 1008901985317683246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106389051217826615441096736) (lf 891820484734795844) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 114852675792889672658419804) (lf 882808885621522468) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 1080969474624847936) (lf 9003002018643323879512) (lf 12550627467)) (node (lf 1876165) (lf 9298239990318203011150) (lf 1876165) (lf 1876165)) (node (lf 66528037642343) (lf 134153237332048) (lf 66528037642343) (lf 66528037642343)) (node (lf 3187075) (lf 8707745999584586399782) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 9297942718657935556624) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465358) (lf 972882532268441612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 7231952413996934955016) (lf 7449731119) (lf 7449731119)) (node (lf 3211591) (lf 891820483057057840) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 9002893914660080746552) (lf 13221568645)) (node (lf 7852236857) (lf 119861129461846) (lf 7852236857) (lf 7852236857)) (node (lf 16711950553) (lf 12818448432) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445950812216) (lf 91264834125860) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956871) (lf 136352529350776) (lf 945863679390908484) (lf 9731956871)) (node (lf 68723839311931) (lf 1117005968560816206) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 1062957271447494724) (lf 1925349) (lf 1925349)) (node (lf 139104664395965) (lf 1062957271447273508) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270359) (lf 1008923977362178134) (lf 270359) (lf 270359)) (node (lf 15638143175) (lf 105012487553032) (lf 15638143175) (lf 15638143175)) (node (lf 136904835899561) (lf 1062968272133914712) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375377) (lf 6936777505910978658346) (lf 3375377) (lf 3375377))) (node (node (lf 58827831894059) (lf 9298140877041540218896) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513271053890756686) (lf 122607492284452) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722499121) (lf 7969876220142187741192) (lf 62129722499121) (lf 62129722499121)) (node (lf 3342673) (lf 118753162035248) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 7969939296925250109496) (lf 1122313)) (node (lf 101717107957927) (lf 123156577878112) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1004411580500721714) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956054201) (lf 103358119936036) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 82208726765350394861289480) (lf 878307492130979886) (lf 8707908145663846449220) (lf 82208726765350394861289480)) (node (lf 516151) (lf 9150449847353957941294) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 1044943978019749958) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 972892974139195428) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 100065222246416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829174300683) (lf 74773166686216) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943819) (lf 1099008066416705644) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 8560280135584721895466) (lf 3326247) (lf 3326247))) (node (node (lf 15839232170) (lf 16107405424) (lf 15839232170) (lf 15839232170)) (node (lf 1089988771729391762) (lf 122609640030244) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 846753699786424332) (lf 7718199347) (lf 7718199347)) (node (lf 3490145) (lf 6936804531906789441586) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10403029131) (lf 13087752250) (lf 8560172059089269456956) (lf 10403029131)) (node (lf 8120705081) (lf 1135012669683630144) (lf 8120705081) (lf 8120705081)) (node (lf 16980386013) (lf 1004410481391730744) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 97861903990820) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 1135014320695902262) (lf 1098993765584617552) (lf 14161436819)) (node (lf 869299194305118368) (lf 8265123235300205346880) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 1044957722653294666) (lf 1892455) (lf 1892455)) (node (lf 8658034753) (lf 91264834207782) (lf 8658034753) (lf 8658034753))) (node (node (lf 417827) (lf 981870490338148368) (lf 417827) (lf 417827)) (node (lf 15906611403) (lf 122604942032908) (lf 15906611403) (lf 15906611403)) (node (lf 16175177963) (lf 74772159692808) (lf 16175177963) (lf 16175177963)) (node (lf 3440955) (lf 101160438923312) (lf 3440955) (lf 3440955))) (node (node (lf 1071961176664227982) (lf 105564793733166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852466245) (lf 1004403883113906214) (lf 7852466245) (lf 7852466245)) (node (lf 1024117) (lf 6789203536828359393292) (lf 1024117) (lf 1024117)) (node (lf 3342701) (lf 8707746006181656166450) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 7969840217733447778360) (lf 1335429)) (node (lf 4094107699) (lf 117660629778496) (lf 4094107699) (lf 4094107699)) (node (lf 8191327264458147414166) (lf 1004423674591936554) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 972854491232206860) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940485) (lf 105564056289344) (lf 8707836083671761879100) (lf 9731940485)) (node (lf 103916399648923) (lf 1008906383364194358) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345474265) (lf 107764957970500) (lf 141302345474265) (lf 141302345474265)) (node (lf 114852565098911132447113276) (lf 972880879511109668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572230797) (lf 1135014321366990912) (lf 9003074085033454960744) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 9298140915524447191126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621357445551800420) (lf 1004421478253002834) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3318163) (lf 1062940778772955174) (lf 3318163) (lf 3318163))) (node (node (lf 8486322021408760414342) (lf 7896071233846752313360) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 1004423672578670604) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 7969822176946659196936) (lf 16175194287) (lf 16175194287)) (node (lf 3195211) (lf 990899676335603760) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617319431) (lf 92369916657680) (lf 8707755016679445807160) (lf 2617319431)) (node (lf 499749) (lf 138552827412566) (lf 499749) (lf 499749)) (node (lf 67626206978123) (lf 127550328922160) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554793) (lf 1098969576328445988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892706443) (lf 107214062026798) (lf 1098986069003206724) (lf 13892706443)) (node (lf 106115557187741) (lf 1135026964140097626) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 1099000917779185732) (lf 1925351) (lf 1925351)) (node (lf 9445872513899808129212) (lf 1044943972181000228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319063) (lf 1080983770423492698) (lf 1319063) (lf 1319063)) (node (lf 14564237449) (lf 105012487651336) (lf 14564237449) (lf 14564237449)) (node (lf 16175145129) (lf 1098997069152944216) (lf 16175145129) (lf 16175145129)) (node (lf 3473695) (lf 9002857878166480322602) (lf 3473695) (lf 3473695))) (node (node (lf 12550791339) (lf 9150666003643397701648) (lf 12550791339) (lf 12550791339)) (node (lf 1513271053890756624) (lf 122608163455012) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111225898279995991998988336) (lf 1044909887320621064) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3408215) (lf 134148203872304) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9731907719) (lf 1277987) (lf 8560262128882793775160) (lf 9731907719)) (node (lf 135802102669479) (lf 981880386748104750) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1004418177570586674) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812229816) (lf 5369102372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 79724190736521) (lf 1080971124630487086) (lf 9002956972751445442630) (lf 79724190736521)) (node (lf 1564855) (lf 9298140893534214635566) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1098987173548294214) (lf 7315693637) (lf 7315693637)) (node (lf 2023663) (lf 1044953867785797668) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 117657408552976) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 972882532000006152) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 7231754255613330292744) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 891810587452260400) (lf 3359023) (lf 3359023))) (node (node (lf 1433647) (lf 12215189558) (lf 1433647) (lf 1433647)) (node (lf 5973368901) (lf 122610311200804) (lf 5973368901) (lf 5973368901)) (node (lf 16443662515) (lf 1044912086343516172) (lf 16443662515) (lf 16443662515)) (node (lf 3195235) (lf 8560118010396182773810) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11476885643) (lf 13826023502) (lf 7969885255928744820796) (lf 11476885643)) (node (lf 136901614297257) (lf 981902376980660310) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520860) (lf 1004421476508172344) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315707) (lf 1098976173398310948) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 927848738104918074) (lf 1098997064119550032) (lf 12282159251)) (node (lf 1153027620231119008) (lf 9298276011418640646208) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 115461539381328) (lf 6912794663) (lf 6912794663)) (node (lf 17249050873) (lf 7231925408891845099558) (lf 17249050873) (lf 17249050873))) (node (node (lf 160535408844834) (lf 1134992877669023760) (lf 160535408844834) (lf 160535408844834)) (node (lf 14832672909) (lf 76972189679628) (lf 14832672909) (lf 14832672909)) (node (lf 1941739) (lf 7231889363602151653384) (lf 1941739) (lf 1941739)) (node (lf 3408193) (lf 1044936275599491120) (lf 3408193) (lf 3408193))) (node (node (lf 62125695688721) (lf 131953073193006) (lf 62125695688721) (lf 62125695688721)) (node (lf 761925) (lf 1004413778718703654) (lf 761925) (lf 761925)) (node (lf 1135043461982863588) (lf 7231952416195958210572) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3457393) (lf 8560199075189475590194) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 7305793459875714990136) (lf 1335431)) (node (lf 4094058533) (lf 136352327729216) (lf 4094058533) (lf 4094058533)) (node (lf 1777753) (lf 105015708942384) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 1098955282677628940) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 117658684194902) (lf 891820483728162884) (lf 10537246853)) (node (lf 138001260109995) (lf 1080966176425508922) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397716005191840) (lf 972885278027612228) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139105067245757) (lf 1098981670956531748) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730829) (lf 1008919577168183374) (lf 121508719730829) (lf 121508719730829)) (node (lf 15503843527) (lf 8855446081551400173658) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 1062972121699680338) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227913) (lf 9003074048749571244070) (lf 3227913) (lf 3227913))) (node (node (lf 128104447402121) (lf 7896134284241535614992) (lf 128104447402121) (lf 128104447402121)) (node (lf 999912930287337614) (lf 1062926485121916940) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 9002839845076273135624) (lf 16040911023) (lf 16040911023)) (node (lf 3359055) (lf 108857020432432) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 8707773031077955321912) (lf 10134560903)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 134148203995184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775325369) (lf 882798990016725028) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7600842263877932630150) (lf 107215269986368) (lf 8707809066472044118084) (lf 7600842263877932630150)) (node (lf 139100906021021) (lf 1117024660258488432) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 108864469598278) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 972888576092618788) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 1117015865977405536) (lf 1269911) (lf 1269911)) (node (lf 118760544960648) (lf 882780300131205128) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449976939) (lf 1062970465587028060) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 7969876238833885413418) (lf 3195173) (lf 3195173))) (node (node (lf 15772115115) (lf 11678220334) (lf 15772115115) (lf 15772115115)) (node (lf 7718264915) (lf 108864469516324) (lf 7718264915) (lf 7718264915)) (node (lf 1153054011731837160) (lf 9002956938666584981512) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3391835) (lf 1044953867785797680) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11342585993) (lf 1376419) (lf 8707854095871248138296) (lf 11342585993)) (node (lf 9076653869361651925158) (lf 864793393506025530) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 1004423675128807474) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 127550328537124) (lf 2056315) (lf 2056315))) (node (node (lf 79724123619464) (lf 927841589735833654) (lf 9003074066341757288518) (lf 79724123619464)) (node (lf 96716463925156082222497824) (lf 8855301948771138011194) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778560549) (lf 1004418179181199434) (lf 6778560549) (lf 6778560549)) (node (lf 1827007) (lf 1098999263142838308) (lf 1827007) (lf 1827007))) (node (node (lf 12953329809) (lf 136349106503696) (lf 12953329809) (lf 12953329809)) (node (lf 13893197963) (lf 1044940126038065160) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930661) (lf 8117197971152999383048) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244337) (lf 990889780730806320) (lf 3244337) (lf 3244337))) (node (node (lf 91277957943850287122137102) (lf 14362673238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852499027) (lf 129749620613156) (lf 7852499027) (lf 7852499027)) (node (lf 16846315699) (lf 828739301008605196) (lf 16846315699) (lf 16846315699)) (node (lf 3211625) (lf 846774591849726002) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1155085) (lf 15033720928) (lf 8560199080687033729084) (lf 1155085)) (node (lf 136352328261814) (lf 1135026963334791258) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 1004411581171810364) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 909828284765110308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 1116994973108994106) (lf 1099005860212703312) (lf 14429905047)) (node (lf 614467) (lf 9298122896727891165262) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 118753631862864) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 7969822193439333613606) (lf 17249018097) (lf 17249018097))) (node (node (lf 10847144907794593103878) (lf 864783497096069136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120959836651660) (lf 891817738975625228) (lf 120959836651660) (lf 120959836651660)) (node (lf 1974509) (lf 882780298319101960) (lf 1974509) (lf 1974509)) (node (lf 3522881) (lf 891816085010481200) (lf 3522881) (lf 3522881))) (node (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1004423674323501094) (lf 1761367) (lf 1761367)) (node (lf 138555110105316) (lf 8117396131735627300876) (lf 138555110105316) (lf 138555110105316)) (node (lf 3252619) (lf 1044932977064804402) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 11275624515) (lf 7969876246530466807864) (lf 1597579)) (node (lf 7852154917) (lf 123159127523406) (lf 7852154917) (lf 7852154917)) (node (lf 8120967257) (lf 108864469516336) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077753) (lf 828753594659684388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 123156242333792) (lf 9002902928456405270596) (lf 3154255887)) (node (lf 9224227824150619963546) (lf 1116998271979421760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1044942878508122180) (lf 876645) (lf 876645)) (node (lf 141304224719037) (lf 945863679390810148) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939724) (lf 1117005970372755534) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 9298240000213807661152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 1004423677678944344) (lf 15638257833) (lf 15638257833)) (node (lf 3195149) (lf 882798990016774186) (lf 3195149) (lf 3195149))) (node (node (lf 127554691580040) (lf 9298086833846011674640) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192783) (lf 122606686879780) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 8707709954294892953608) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178833) (lf 972888576092618800) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355835527) (lf 963877532305375248) (lf 990893079265935416) (lf 13355835527)) (node (lf 65424633159703) (lf 138555109113976) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139083) (lf 1004406082942500914) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238745) (lf 1044928579017981988) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 44531361882121) (lf 131954482937968) (lf 9002983993249698086980) (lf 44531361882121)) (node (lf 16980091037) (lf 9297978763947629002798) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 972886377539240006) (lf 1990819) (lf 1990819)) (node (lf 2105591) (lf 120952453726244) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 1135043458626453624) (lf 1237135) (lf 1237135)) (node (lf 127557845942408) (lf 909832137216704520) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040960235) (lf 1062977062656868447) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 972870983906623530) (lf 3326245) (lf 3326245))) (node (node (lf 15906349227) (lf 13825704014) (lf 15906349227) (lf 15906349227)) (node (lf 133605092909203) (lf 122609103093796) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541480) (lf 9003074032256896827400) (lf 140753663541480) (lf 140753663541480)) (node (lf 3375457) (lf 1098999263142838320) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033271307) (lf 12214255651) (lf 882808886426894396) (lf 5033271307)) (node (lf 1515577) (lf 1116994972639232058) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 1098983324385181746) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255332411) (lf 846774590507466788) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 981891933365026870) (lf 9002956974950468698186) (lf 12013723795)) (node (lf 96718788228421268019740704) (lf 8855446063959214129210) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443613413) (lf 990902975072010314) (lf 16443613413) (lf 16443613413)) (node (lf 8658067553) (lf 801731996492890150) (lf 8658067553) (lf 8658067553))) (node (node (lf 1335331) (lf 819740903752515600) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 1062972116733624328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868458) (lf 74770012209160) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522871) (lf 846777889042399280) (lf 3522871) (lf 3522871))) (node (node (lf 131403384938639) (lf 16644374648) (lf 131403384938639) (lf 131403384938639)) (node (lf 958547) (lf 134155384815652) (lf 958547) (lf 958547)) (node (lf 8389566579) (lf 990868890009862156) (lf 8389566579) (lf 8389566579)) (node (lf 3178861) (lf 8707709977384637136946) (lf 3178861) (lf 3178861)))) (node (node (node (lf 17985306637) (lf 16644333688) (lf 1062952873400860732) (lf 17985306637)) (node (lf 1531963) (lf 1135043456009207928) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 972882535489667132) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 990893079265738788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 927848738507571264) (lf 9003002015344788996178) (lf 12550643867)) (node (lf 1663171) (lf 8855446074954330406990) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 122610311200848) (lf 16577781927) (lf 16577781927)) (node (lf 17248952513) (lf 7305793449980110340134) (lf 17248952513) (lf 17248952513))) (node (node (lf 127005338443943) (lf 1116985076229275664) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137633420) (lf 909804096918732812) (lf 129757137633420) (lf 129757137633420)) (node (lf 2072813) (lf 6789203534629336137736) (lf 2072813) (lf 2072813)) (node (lf 3227973) (lf 990895278289027120) (lf 3227973) (lf 3227973))) (node (node (lf 133603213631667) (lf 136351656640566) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 93464864096298) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 7748479264659274694668) (lf 8121147447) (lf 8121147447)) (node (lf 3506553) (lf 8560262125584258891826) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 1106053) (lf 3391869) (lf 9003074055346641010738) (lf 1106053)) (node (lf 1089971177395601554) (lf 136351925076026) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441649815) (lf 1004411579963850794) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 8117450174931155845132) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246859) (lf 100066498150454) (lf 9002956967253887303740) (lf 10537246859)) (node (lf 94905178124558541550665754) (lf 1080959579355742254) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537184) (lf 1004411581708681284) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658419772) (lf 891816085010481188) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 1080971125838446656) (lf 8707908156658962727000) (lf 14698111115)) (node (lf 1613957) (lf 9298276019115222040654) (lf 1613957) (lf 1613957)) (node (lf 66528037642341) (lf 134148203995216) (lf 66528037642341) (lf 66528037642341)) (node (lf 3219847) (lf 9002893904764476096550) (lf 3219847) (lf 3219847))) (node (node (lf 6715398561535624495238) (lf 8855256889685120040976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929432590) (lf 972854491702034444) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 7305739390291907379208) (lf 16175194347) (lf 16175194347)) (node (lf 3227975) (lf 107757508788272) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 13087408144) (lf 891813886658396216) (lf 13221601413)) (node (lf 466981) (lf 123159664394326) (lf 466981) (lf 466981)) (node (lf 136354476007638) (lf 118760074313776) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643491687329514818043960) (lf 972868784883023908) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11745239183) (lf 138549405122684) (lf 972885277557784644) (lf 11745239183)) (node (lf 8389107771) (lf 1135020367070330958) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 1062972120760156228) (lf 1990885) (lf 1990885)) (node (lf 139104127525053) (lf 1098986069003108388) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221207) (lf 1080981571400237142) (lf 221207) (lf 221207)) (node (lf 14564253833) (lf 122604673597448) (lf 14564253833) (lf 14564253833)) (node (lf 15638241449) (lf 1062968266563772504) (lf 15638241449) (lf 15638241449)) (node (lf 3457297) (lf 7231925411090868355114) (lf 3457297) (lf 3457297))) (node (node (lf 10994736881380318601250) (lf 8855446040869469945872) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1513262256791076880) (lf 105015708942372) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 70926084153393) (lf 9002893888271801679880) (lf 70926084153393) (lf 70926084153393)) (node (lf 3424597) (lf 120952453726256) (lf 3424597) (lf 3424597)))) (node (node (node (lf 145136608681990) (lf 1116982327450206224) (lf 8117513249515194957880) (lf 145136608681990)) (node (lf 101717107957911) (lf 131952670900336) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 909832140035276850) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136904835801273) (lf 107756703318052) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 82209907356971112272592904) (lf 927848737299611694) (lf 9003056050843736145988) (lf 82209907356971112272592904)) (node (lf 516143) (lf 9298023799943902789678) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1044957722384859206) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 990907372917112868) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 102264245534736) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 122604673957896) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 630578717038575624) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 828760191729549360) (lf 3162411) (lf 3162411))) (node (node (lf 15839084684) (lf 16644276344) (lf 15839084684) (lf 15839084684)) (node (lf 1089990970752647314) (lf 118760074313764) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 882782497342259212) (lf 16577896691) (lf 16577896691)) (node (lf 3514795) (lf 7231952437086679138354) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11476770955) (lf 12886237248) (lf 8707746011679214305340) (lf 11476770955)) (node (lf 1405189058732695606) (lf 981897978934149198) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101304989) (lf 1004411580903374904) (lf 15101304989) (lf 15101304989)) (node (lf 16980599003) (lf 972875381952888868) (lf 16980599003) (lf 16980599003))) (node (node (lf 945853788618670227) (lf 864793393975787578) (lf 990910671452045392) (lf 945853788618670227)) (node (lf 1153027620231151800) (lf 8855446067257749012544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 1062960569982378058) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 972868784883105830) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368227) (lf 1008892088102420496) (lf 1368227) (lf 1368227)) (node (lf 14832722061) (lf 1004393985764278284) (lf 14832722061) (lf 14832722061)) (node (lf 16175177963) (lf 972852292208590856) (lf 16175177963) (lf 16175177963)) (node (lf 3506491) (lf 945857082320945200) (lf 3506491) (lf 3506491))) (node (node (lf 8781505959233624260750) (lf 117659421818926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 729157) (lf 1004406082137194534) (lf 729157) (lf 729157)) (node (lf 139104933028083) (lf 801717704855011340) (lf 139104933028083) (lf 139104933028083)) (node (lf 3285391) (lf 9002893911361545863218) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 8117414170323392626744) (lf 1597573)) (node (lf 3825623077) (lf 119859653066816) (lf 3825623077) (lf 3825623077)) (node (lf 9076798002144061571222) (lf 1044940128319766570) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 990868890010124300) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537279629) (lf 107215269888064) (lf 9002983988851651575868) (lf 10537279629)) (node (lf 138001394393267) (lf 1080963977402253366) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890961569) (lf 107758515519556) (lf 123709890961569) (lf 123709890961569)) (node (lf 114852675792886373586534460) (lf 990895278289027108) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730843) (lf 963883583041880142) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736546106338197510) (lf 8855446079352376918102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311524) (lf 1004423677276291154) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3350935) (lf 9002956955159259398182) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707295297670) (lf 8265006115321614434320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 1044940126306500620) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 8117396129536604045320) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 1044942872669356080) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 878297594512916496) (lf 9002902921859335503928) (lf 4764803079)) (node (lf 7852236837) (lf 123159932829786) (lf 7852236837) (lf 7852236837)) (node (lf 51133398212635) (lf 129755190755376) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775554777) (lf 93461709930532) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222791) (lf 100066833752118) (lf 7969939303522319876164) (lf 11745222791)) (node (lf 139101174472891) (lf 1080987067146436704) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 909835989198389318) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 1062958370958917668) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319055) (lf 1117012567442522202) (lf 1319055) (lf 1319055)) (node (lf 15637979273) (lf 860285394489851912) (lf 15637979273) (lf 15637979273)) (node (lf 16712016041) (lf 1099000919121363032) (lf 16712016041) (lf 16712016041)) (node (lf 3490079) (lf 7305793452179133595690) (lf 3490079) (lf 3490079))) (node (node (lf 11745452171) (lf 9298239956233342550032) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 107764957872164) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 1062924286098538504) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490135) (lf 990907372917112880) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11342520455) (lf 1335452) (lf 8707836081472738623544) (lf 11342520455)) (node (lf 100617327796375) (lf 1080959578550435886) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 972882534818578482) (lf 6510321755) (lf 6510321755)) (node (lf 9187586568371679461560) (lf 115454224236580) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88520417976457) (lf 1116999921649516590) (lf 8117540278809540624454) (lf 88520417976457)) (node (lf 1564847) (lf 9298167915131978907694) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 1098987168514957382) (lf 7315693605) (lf 7315693605)) (node (lf 2023615) (lf 1062968266563715108) (lf 2023615) (lf 2023615))) (node (node (lf 10805813393) (lf 119856431841296) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 972852292678778888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 7305541231908302716936) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 909824986230177840) (lf 3506479) (lf 3506479))) (node (node (lf 26941189349415) (lf 12483625018) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852466259) (lf 127556167467044) (lf 7852466259) (lf 7852466259)) (node (lf 16577880275) (lf 1098955282677268492) (lf 16577880275) (lf 16577880275)) (node (lf 3309923) (lf 8707691962986127622194) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624369291) (lf 14362632278) (lf 7748542341442337062972) (lf 13624369291)) (node (lf 136902151184553) (lf 1008923974744932438) (lf 136902151184553) (lf 136902151184553)) (node (lf 794719) (lf 1044940129259290680) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 846777889042399268) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 1044956066809086032) (lf 14429642899)) (node (lf 1597507) (lf 8265105228598277226574) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 115455096930384) (lf 16040927463) (lf 16040927463)) (node (lf 17249050865) (lf 7305712385186817523750) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368103) (lf 783718703803252752) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 860285394758287372) (lf 15906414733) (lf 15906414733)) (node (lf 16175177957) (lf 801715503818473480) (lf 16175177957) (lf 16175177957)) (node (lf 3440961) (lf 1062950674377408560) (lf 3440961) (lf 3440961))) (node (node (lf 62126769446929) (lf 136351119769646) (lf 62126769446929) (lf 62126769446929)) (node (lf 958557) (lf 122606687223846) (lf 958557) (lf 958557)) (node (lf 138555110105330) (lf 7305739392490930634764) (lf 138555110105330) (lf 138555110105330)) (node (lf 3482023) (lf 9002920932959310135346) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 7453367412465659838520) (lf 1597575)) (node (lf 499763) (lf 138551351017536) (lf 499763) (lf 499763)) (node (lf 6510288983) (lf 103360468844592) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 9002956940865608237068) (lf 2039929) (lf 2039929))) (node (node (lf 1155205) (lf 117660831678550) (lf 7969885260326791331908) (lf 1155205)) (node (lf 7010609527555859234970) (lf 927847087629516864) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 1004421477313478724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067049149) (lf 891820483057057828) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 846764701413228684) (lf 1008919579315667022) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13893165191) (lf 9150593986731289870426) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 1098993770618060882) (lf 16175145191) (lf 16175145191)) (node (lf 3293449) (lf 801734195516145706) (lf 3293449) (lf 3293449))) (node (node (lf 128105521160329) (lf 8043708236831480463376) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071978770998050958) (lf 1098955282677751820) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 7231970428395444469768) (lf 16040714415) (lf 16040714415)) (node (lf 3457359) (lf 972886377069330480) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 878307490117713936) (lf 9002920936257845018680) (lf 11208302727)) (node (lf 30239992635415) (lf 138553498501216) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 860288695843356722) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 909820588183601188) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187857) (lf 119858043052122) (lf 9002956971651933814852) (lf 1187857)) (node (lf 12953559197) (lf 1135039058768003184) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 108858027147334) (lf 1925315) (lf 1925315)) (node (lf 1007735) (lf 1044946171204288548) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 1135030262339436640) (lf 1269903) (lf 1269903)) (node (lf 127556637982856) (lf 891817738707189768) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315742795) (lf 1062972122370768988) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 8560172049193664806954) (lf 3227941) (lf 3227941))) (node (node (lf 102816082649227) (lf 12215091254) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 122608834625572) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837160) (lf 9002983960264349253640) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3490139) (lf 1062968266563715120) (lf 3490139) (lf 3490139)))) (node (node (node (lf 756683911430455428) (lf 1597608) (lf 9003002001051137835064) (lf 756683911430455428)) (node (lf 9076653869361651925142) (lf 963872585308356666) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489067610) (lf 1044940128856637490) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8389615707) (lf 129749620228132) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970662170764) (lf 927848737836482614) (lf 972888576092667978) (lf 87970662170764)) (node (lf 96718788228421268288241712) (lf 8043708259921224646714) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906709733) (lf 972888583004946506) (lf 15906709733) (lf 15906709733)) (node (lf 9445859000902036996286) (lf 1062977062656868388) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813457) (lf 138548129792016) (lf 15100813457) (lf 15100813457)) (node (lf 15772377291) (lf 1044957718224109576) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 8559919828922833928200) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326257) (lf 1044932977064558640) (lf 3326257) (lf 3326257))) (node (node (lf 96218744414351) (lf 14631108698) (lf 96218744414351) (lf 96218744414351)) (node (lf 761939) (lf 129757338239012) (lf 761939) (lf 761939)) (node (lf 16309182643) (lf 846753699786522636) (lf 16309182643) (lf 16309182643)) (node (lf 3228009) (lf 7969840214434912895026) (lf 3228009) (lf 3228009)))) (node (node (node (lf 147335631970314) (lf 15033983072) (lf 945859281344397372) (lf 147335631970314)) (node (lf 136351858475176) (lf 1080987066341130336) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 909830485197799484) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 101160438923300) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 1116999922454822970) (lf 1099008059235991632) (lf 6107389979)) (node (lf 680003) (lf 8265123242996786741326) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 122610042732624) (lf 16040911047) (lf 16040911047)) (node (lf 17249018081) (lf 7231970444888118886438) (lf 17249018081) (lf 17249018081))) (node (node (lf 10847144912192639614982) (lf 927833891879370768) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129755929673868) (lf 891789698409218060) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484325) (lf 972852292208689160) (lf 16980484325) (lf 16980484325)) (node (lf 3547567) (lf 909830483788398640) (lf 3547567) (lf 3547567))) (node (node (lf 3959873587) (lf 113261912113206) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 1098983323579875366) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 8560117989505461846028) (lf 2023543) (lf 2023543)) (node (lf 3375481) (lf 1062947375842721842) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335443) (lf 107215269134371) (lf 8117450199120411656248) (lf 1335443)) (node (lf 958515) (lf 131955220676686) (lf 958515) (lf 958515)) (node (lf 15101272279) (lf 122608834625584) (lf 15101272279) (lf 15101272279)) (node (lf 66528305946681) (lf 846767993437601828) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301739535) (lf 123158389817440) (lf 7969903274725300846660) (lf 5301739535)) (node (lf 9224227823600260169882) (lf 1135012670488936512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1044942872669577284) (lf 876647) (lf 876647)) (node (lf 141304224522429) (lf 972885277557686308) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282651873420) (lf 1135020366734786638) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14564253893) (lf 9298276037806919712880) (lf 14564253893) (lf 14564253893)) (node (lf 136905372803301) (lf 1044953873624399960) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 93463857463338) (lf 3244301) (lf 3244301))) (node (node (lf 1044936279962468488) (lf 8265105194513416765456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412305) (lf 105014769303588) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913457) (lf 9002857859474782650376) (lf 62129856913457) (lf 62129856913457)) (node (lf 3211601) (lf 990902974870536240) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208417415) (lf 981891930814890000) (lf 1044936275599687736) (lf 11208417415)) (node (lf 93694038668630720082395158) (lf 95668787183662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855819) (lf 882810542271004722) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238713) (lf 1098971775351734308) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 44533509398541) (lf 136352529449080) (lf 8560280149878373056580) (lf 44533509398541)) (node (lf 1135012671898730652) (lf 7084387489496965791790) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 1004421477447696454) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105583) (lf 127550328799268) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 10470162448) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 909801897895477256) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1099005860212703327) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 1062942977796210730) (lf 3162407) (lf 3162407))) (node (node (lf 15906201741) (lf 14362574934) (lf 15906201741) (lf 15906201741)) (node (lf 133605361344659) (lf 12818448420) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663525096) (lf 76969035464716) (lf 140753663525096) (lf 140753663525096)) (node (lf 3408225) (lf 1062977062656868400) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2885902347) (lf 12214362166) (lf 7748515319844572790844) (lf 2885902347)) (node (lf 4362543159) (lf 1135009371148746810) (lf 4362543159) (lf 4362543159)) (node (lf 16980353243) (lf 1099000916571226162) (lf 16980353243) (lf 16980353243)) (node (lf 8255266875) (lf 882803388063301668) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161207443) (lf 1008913531129298998) (lf 8117540281008563880010) (lf 14161207443)) (node (lf 106115557171361) (lf 8265069192104676802624) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676933) (lf 1004423676739420234) (lf 15906676933) (lf 15906676933)) (node (lf 8658067521) (lf 828753594659766310) (lf 8658067521) (lf 8658067521))) (node (node (lf 303139) (lf 837755302262030352) (lf 303139) (lf 303139)) (node (lf 14832722117) (lf 1098953083654496264) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441399517284) (lf 801715503818375176) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277113) (lf 882806686598234160) (lf 3277113) (lf 3277113))) (node (node (lf 855780147877691534) (lf 16912810108) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241853509) (lf 122606686961702) (lf 6241853509) (lf 6241853509)) (node (lf 8389599349) (lf 1044912086343614476) (lf 8389599349) (lf 8389599349)) (node (lf 3195245) (lf 9002857882564526833714) (lf 3195245) (lf 3195245)))) (node (node (node (lf 86321394720907) (lf 16644595832) (lf 1098981670956695612) (lf 86321394720907)) (node (lf 33539064487979) (lf 819750800967778350) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 1004421476776607804) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 1044936275599491108) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 963877535526600768) (lf 9003056058540317540434) (lf 14698127515)) (node (lf 1728707) (lf 9150593980134220103758) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 127556167467088) (lf 15503777959) (lf 15503777959)) (node (lf 17248821441) (lf 882796791798988838) (lf 17248821441) (lf 17248821441))) (node (node (lf 100616656707719) (lf 1134999474738790416) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 105012756348940) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8560090965708674318344) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 1044938474622779440) (lf 3293509) (lf 3293509))) (node (node (lf 133602945163411) (lf 138550679928886) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215052822) (lf 860285396771553322) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896983) (lf 8117414146134136815628) (lf 7986896983) (lf 7986896983)) (node (lf 3539321) (lf 9002983983354093436978) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 1138821) (lf 3416479) (lf 7231970454783723536440) (lf 1138821)) (node (lf 1089973376418857106) (lf 138550948364346) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211661586583) (lf 105014769614890) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 8560172032700990390284) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155211) (lf 107214598799414) (lf 8117540273311982485564) (lf 1155211)) (node (lf 94905178124558541550600218) (lf 1135002774884286510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 909834889686761540) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672658288700) (lf 909830483788398628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1116998271643877440) (lf 9003074076237361938520) (lf 14698373275)) (node (lf 1630279) (lf 8265123247394833252438) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 134155384815696) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3252619) (lf 8707755006783841157158) (lf 3252619) (lf 3252619))) (node (node (lf 8486322024707362447522) (lf 9150404794865009737744) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644899552838074382) (lf 1004421473555382284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 7453313342881852227592) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 945863679390810160) (lf 3293511) (lf 3293511)))) (node (node (node (lf 107761535877253) (lf 89620667826192) (lf 7969885253729721565240) (lf 107761535877253)) (node (lf 7852204069) (lf 131955757547606) (lf 7852204069) (lf 7852204069)) (node (lf 1794139) (lf 122610311200816) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445145505848) (lf 1044926379994693668) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892722831) (lf 138551552606332) (lf 1044942872669454404) (lf 13892722831)) (node (lf 8389140541) (lf 1008923975550238806) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 1098986074036666436) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131228) (lf 108857020432420) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572614215221262) (lf 1008926174237950042) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15637995657) (lf 1004393985495842824) (lf 15637995657) (lf 15637995657)) (node (lf 16712081641) (lf 1062972122102333528) (lf 16712081641) (lf 16712081641)) (node (lf 3490065) (lf 9002812842170206535722) (lf 3490065) (lf 3490065))) (node (node (lf 10994736874783047434250) (lf 9150593946049359642640) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1513271052884099088) (lf 122607894986788) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129454063665) (lf 972852292208951304) (lf 62129454063665) (lf 62129454063665)) (node (lf 3490133) (lf 127550328799280) (lf 3490133) (lf 3490133)))) (node (node (node (lf 17716813830) (lf 1116999919636250640) (lf 8707809059874974351416) (lf 17716813830)) (node (lf 135802102669491) (lf 138549740667004) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 105015306485810) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360920) (lf 108856349163556) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 82209907429036952849072140) (lf 963877534318641198) (lf 9003074065242245660740) (lf 82209907429036952849072140)) (node (lf 1581247) (lf 8855364992568851546158) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 1062958376529264710) (lf 7047258149) (lf 7047258149)) (node (lf 2056415) (lf 1098993765584617508) (lf 2056415) (lf 2056415))) (node (node (lf 4362346513) (lf 105562780467216) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 945830694914506760) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 6789032397843495747592) (lf 16846250187) (lf 16846250187)) (node (lf 3195179) (lf 846774590507466800) (lf 3195179) (lf 3195179))) (node (node (lf 129754989936780) (lf 16912711804) (lf 129754989936780) (lf 129754989936780)) (node (lf 8929206034056095482002) (lf 122610042732580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 76971182948364) (lf 16846332147) (lf 16846332147)) (node (lf 3539297) (lf 828760193340211250) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13624254603) (lf 13087801408) (lf 9002893916859104002108) (lf 13624254603)) (node (lf 106115288719529) (lf 1008919576698421326) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103322218653) (lf 1004418177973239864) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980598971) (lf 1044932977064558628) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 878307492936286266) (lf 1044953867785797712) (lf 1237015)) (node (lf 9445602264933595545760) (lf 9298167925027583557696) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274535) (lf 1098989367538212938) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 1098969576328527910) (lf 8657969217) (lf 8657969217))) (node (node (lf 1400995) (lf 1080949682140479504) (lf 1400995) (lf 1400995)) (node (lf 15906463885) (lf 860280996711710732) (lf 15906463885) (lf 15906463885)) (node (lf 16980484331) (lf 1062924286098178056) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 972878680487821360) (lf 3350935) (lf 3350935))) (node (node (lf 35737416622097) (lf 119858445107246) (lf 35737416622097) (lf 35737416622097)) (node (lf 958553) (lf 1004410480183771174) (lf 958553) (lf 958553)) (node (lf 139104933028069) (lf 8560090967907697573900) (lf 139104933028069) (lf 139104933028069)) (node (lf 3375473) (lf 8707755013380910923826) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 8707709980683172020280) (lf 1138823)) (node (lf 466995) (lf 123158187999296) (lf 466995) (lf 466995)) (node (lf 9076798002144061472918) (lf 1062954526829281322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 1044912086343876620) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537279629) (lf 113260637683790) (lf 9003002003250161090620) (lf 10537279629)) (node (lf 138001394393259) (lf 1116992774421282870) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564942040) (lf 945863680263340100) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 139105067245805) (lf 1044938474622779428) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506840682637) (lf 981897979403911246) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 9150593984532266614870) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361844068098150) (lf 1044950569250971730) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178761) (lf 8117540261217354580006) (lf 3178761) (lf 3178761))) (node (node (lf 101716168335497) (lf 8855301925681393827856) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532684431) (lf 1044912086343999500) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 8560117987306438590472) (lf 16040943791) (lf 16040943791)) (node (lf 3293515) (lf 1062957271447273520) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4765048839) (lf 837759150552727568) (lf 7969903268128231079992) (lf 4765048839)) (node (lf 958525) (lf 131956025983066) (lf 958525) (lf 958525)) (node (lf 104576584825608357357961290) (lf 129749620613168) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554745) (lf 801734195516096548) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706439) (lf 102265857007674) (lf 8117513256112264724548) (lf 13892706439)) (node (lf 12685107357) (lf 1117015864165466208) (lf 12685107357) (lf 12685107357)) (node (lf 1892547) (lf 909835982755938374) (lf 1892547) (lf 1892547)) (node (lf 9445872510601273245884) (lf 1098987168514752548) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564833) (lf 1080987068958376032) (lf 1564833) (lf 1564833)) (node (lf 15638143113) (lf 1004400582565707784) (lf 15638143113) (lf 15638143113)) (node (lf 9150666052579048063144) (lf 1044956066809110620) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522847) (lf 7453367404769078444074) (lf 3522847) (lf 3522847))) (node (node (lf 15772016811) (lf 9298275985030361579536) (lf 15772016811) (lf 15772016811)) (node (lf 6107619411) (lf 107758515421220) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107241) (lf 1098953083654373384) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539287) (lf 1098993765584617520) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9731907717) (lf 1278019) (lf 9002983986652628320312) (lf 9731907717)) (node (lf 135801968418983) (lf 1135002774078980142) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1004421476105519154) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302006923448) (lf 118753161773092) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 720655664502898824) (lf 878304194132918326) (lf 9002983994349209714758) (lf 720655664502898824)) (node (lf 1581121) (lf 9150666020136072118318) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1099000917913403462) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 1098997064119549988) (lf 1958111) (lf 1958111))) (node (node (lf 12953329821) (lf 123154966773776) (lf 12953329821) (lf 12953329821)) (node (lf 14698537163) (lf 990866691188293640) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 7453115184498247565320) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 97861903990832) (lf 3522863) (lf 3522863))) (node (node (lf 61026049810471) (lf 12886278208) (lf 61026049810471) (lf 61026049810471)) (node (lf 729171) (lf 127558314950692) (lf 729171) (lf 729171)) (node (lf 16577880243) (lf 765688905688498188) (lf 16577880243) (lf 16577880243)) (node (lf 3342691) (lf 9002839868166017318962) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13624500363) (lf 14362894422) (lf 7969903270327254335548) (lf 13624500363)) (node (lf 105565532897448) (lf 1008926173768187994) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 1099000916973879352) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 882806686598234148) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 1080966176089964602) (lf 1062970465587003472) (lf 12282159239)) (node (lf 565315) (lf 8855401038958056620110) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 122609640030288) (lf 16577798375) (lf 16577798375)) (node (lf 17249050849) (lf 9002812839971183280166) (lf 17249050849) (lf 17249050849))) (node (node (lf 56628003266567) (lf 819747500822282256) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906611341) (lf 882810539720867852) (lf 15906611341) (lf 15906611341)) (node (lf 16980517101) (lf 828737101985349640) (lf 16980517101) (lf 16980517101)) (node (lf 3473729) (lf 1098979471933243440) (lf 3473729) (lf 3473729))) (node (node (lf 1369155863667154990) (lf 138550143057966) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 958533) (lf 1004418176765280294) (lf 958533) (lf 958533)) (node (lf 136355885498596) (lf 828739302619283468) (lf 136355885498596) (lf 136355885498596)) (node (lf 3506545) (lf 972875381953134642) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 882806687403638840) (lf 1204363)) (node (lf 7852236851) (lf 117661569302606) (lf 7852236851) (lf 7852236851)) (node (lf 8120901719) (lf 107764957872176) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 8560280119092047478796) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1286285) (lf 119857707450458) (lf 8117459212916736180292) (lf 1286285)) (node (lf 9224227824150620029098) (lf 1008911880922333248) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909216) (lf 990899676537126980) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304224719085) (lf 909834881834975268) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489084556) (lf 1080977171206242382) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503909063) (lf 9298239996915272777818) (lf 15503909063) (lf 15503909063)) (node (lf 16712016103) (lf 1099000918718709842) (lf 16712016103) (lf 16712016103)) (node (lf 3326217) (lf 828755793683021866) (lf 3326217) (lf 3326217))) (node (node (lf 101166412513416) (lf 8855364976076177129488) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998018190) (lf 1099000914021089292) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 7453331357280361742344) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490127) (lf 990900775847247920) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355786375) (lf 927831143100301328) (lf 945857082321141816) (lf 13355786375)) (node (lf 65424633258023) (lf 136355548954736) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 1004403883919212594) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283609) (lf 93463857414180) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 44533509398543) (lf 123156577935456) (lf 8117540277710028996676) (lf 44533509398543)) (node (lf 16980123837) (lf 1135043456814514296) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 1004418178912763974) (lf 1925283) (lf 1925283)) (node (lf 115457138689183988937637950) (lf 1098989367538040868) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 1117024662070427760) (lf 1564827) (lf 1564827)) (node (lf 1044953874094915720) (lf 891787499385962504) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7315742763) (lf 1099000919389798492) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 9002893906963499352106) (lf 3260709) (lf 3260709))) (node (node (lf 8633913991695749628042) (lf 12483526714) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 111063492804644) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990184) (lf 9003001974662858768392) (lf 132507124990184) (lf 132507124990184)) (node (lf 3178845) (lf 1098997064119550000) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1138699) (lf 11678277678) (lf 8707908139066776682552) (lf 1138699)) (node (lf 9076653869361651826838) (lf 1008908581582143546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1044957721042681906) (lf 15101305051) (lf 15101305051)) (node (lf 8389615675) (lf 134148203610148) (lf 8389615675) (lf 8389615675))) (node (node (lf 87970662170760) (lf 963870386754863158) (lf 1062960569982255178) (lf 87970662170760)) (node (lf 96718788228421268288241696) (lf 8265123232001670463546) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 972888576562495562) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 1099005860212703268) (lf 8658067577) (lf 8658067577))) (node (node (lf 15101075617) (lf 92369446895632) (lf 15101075617) (lf 15101075617)) (node (lf 14698504331) (lf 1062954524547579912) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 8707493781512778776584) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 1062947375842476080) (lf 3359031) (lf 3359031))) (node (node (lf 131403384971431) (lf 15033761888) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852417093) (lf 134153237332004) (lf 7852417093) (lf 7852417093)) (node (lf 9224480056519836713138) (lf 882782497342357516) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309929) (lf 8117414167024857743410) (lf 3309929) (lf 3309929)))) (node (node (node (lf 147335631970314) (lf 16107462768) (lf 972880879511273532) (lf 147335631970314)) (node (lf 1116998273120780456) (lf 1135030261869674592) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827035) (lf 1004413780195098684) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 945857082320945188) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361555) (lf 1135014320964337722) (lf 8117540285406610391122) (lf 10537361555)) (node (lf 1614019) (lf 9150566958536455831630) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 120959097602128) (lf 16040911015) (lf 16040911015)) (node (lf 17249018049) (lf 7969840207837843128358) (lf 17249018049) (lf 17249018049))) (node (node (lf 100617059377319) (lf 1008898685172187152) (lf 100617059377319) (lf 100617059377319)) (node (lf 129757137682572) (lf 1004411577950584844) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980484325) (lf 990866690986606600) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 103359462211632) (lf 3178821) (lf 3178821))) (node (node (lf 7718002739) (lf 123157516910646) (lf 7718002739) (lf 7718002739)) (node (lf 65426915254343) (lf 1099000915765919782) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147495) (lf 9002839847275296391180) (lf 8121147495) (lf 8121147495)) (node (lf 3424633) (lf 1098976173398556722) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 7158066364012550996100) (lf 117660831105059) (lf 8560172056890246201400) (lf 7158066364012550996100)) (node (lf 4094107685) (lf 136353267253326) (lf 4094107685) (lf 4094107685)) (node (lf 136904298930391) (lf 111063492804656) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 882796790993436708) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301985295) (lf 131952335356016) (lf 8560199085085080240196) (lf 5301985295)) (node (lf 1548349) (lf 1008919577503727694) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1044957722250641476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527069) (lf 990899676335603748) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990895282853224588) (lf 981902379597906006) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 15637995717) (lf 630578720997998600) (lf 15637995717) (lf 15637995717)) (node (lf 16175145189) (lf 1044953867785855064) (lf 16175145189) (lf 16175145189)) (node (lf 3293453) (lf 972870983906361386) (lf 3293453) (lf 3293453))) (node (node (lf 127555698237576) (lf 8855401004873196158992) (lf 127555698237576) (lf 127555698237576)) (node (lf 62127843434513) (lf 12818186276) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 882780299124572168) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244369) (lf 1098989367538040880) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13356032135) (lf 1008895936393117712) (lf 1062950674377605176) (lf 13356032135)) (node (lf 93696104730989123407855654) (lf 105564391833664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 1004410480989077554) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641107641) (lf 97859890708516) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 44533509398537) (lf 138549740724348) (lf 8707854102468317904964) (lf 44533509398537)) (node (lf 532543) (lf 8855274920576303972398) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 990900776048754758) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 129749620490276) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 11275468816) (lf 1564815) (lf 1564815)) (node (lf 58829979639883) (lf 1004413776705437704) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 1099005867393450088) (lf 15906726091) (lf 15906726091)) (node (lf 3211559) (lf 8117540263416377835562) (lf 3211559) (lf 3211559))) (node (node (lf 15906349197) (lf 14631010394) (lf 15906349197) (lf 15906349197)) (node (lf 1089990970954113218) (lf 6375997476) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 801717702841630732) (lf 1990771) (lf 1990771)) (node (lf 3440993) (lf 1099005860212703280) (lf 3440993) (lf 3440993)))) (node (node (node (lf 5033517067) (lf 13087719478) (lf 7969876248729490063420) (lf 5033517067)) (node (lf 8120639543) (lf 1008911880117026880) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 1004406083345154104) (lf 14832853149) (lf 14832853149)) (node (lf 8255135803) (lf 891810587452260388) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 1080971125167358006) (lf 972892974139195472) (lf 12013756563)) (node (lf 141300197728441) (lf 8855365002464456196160) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 1044946177043005514) (lf 16443547845) (lf 16443547845)) (node (lf 8658034801) (lf 846767993437683750) (lf 8658034801) (lf 8658034801))) (node (node (lf 319523) (lf 864776900026302480) (lf 319523) (lf 319523)) (node (lf 15906463941) (lf 1099000913752653832) (lf 15906463941) (lf 15906463941)) (node (lf 1639378441600868452) (lf 828737101985251336) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359035) (lf 891813885987192880) (lf 3359035) (lf 3359035))) (node (node (lf 1071961176664260774) (lf 100067235512366) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852499033) (lf 860285396503117862) (lf 7852499033) (lf 7852499033)) (node (lf 8389599349) (lf 1062926485121531916) (lf 8389599349) (lf 8389599349)) (node (lf 3244397) (lf 882803388868755506) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9731940491) (lf 16912769148) (lf 7969939299124273365052) (lf 9731940491)) (node (lf 32439015923739) (lf 837765199477293102) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555800657) (lf 1099000917242314812) (lf 53332555800657) (lf 53332555800657)) (node (lf 68727329235005) (lf 1062950674377408548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 981891934036115520) (lf 9003074072938827055186) (lf 12550627475)) (node (lf 1613893) (lf 9298167932724164952142) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 127558314950736) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482761497348356702400) (lf 7748515307749944885286) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 127005875314855) (lf 7895990169053459496976) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523139655) (lf 945832893937762316) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 9002812823478508863496) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 1062952873400696880) (lf 3342661) (lf 3342661))) (node (node (lf 133603213598867) (lf 105565599039546) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748167) (lf 860288695306485802) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896951) (lf 882782498147827724) (lf 7986896951) (lf 7986896951)) (node (lf 3187075) (lf 8560280139982768406578) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p36431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e626b852f246f12b42f547ad8f8a1eb23acc7f90eb13c362c585b49dff3bfc7865235829e0ba2328c0350ca148ce01f84fd063548c605680a9003d48be23686e9090948b62c385b2a4570f9c1ed83ef21590f0e17e83c29dff0f6c1f78efea4530b34052914ea44f0f6c85750b187de0f6c85852258dc211c491183af0f621ecc40988070f761eac8e3812307f5481e0a59206a44703d432f83af086148868fa8e9b07aa3a7a244c46d0911487e20d84171449440685c83eb2201161e2c38585097948763df87f78ff21fda90dc4f30a5d486685d83cf2169485e86083d921f5485635d86c30d4d0f0e2ea83c2a42703e40418114a4231bb42b886a8a41f11e43078317081d3c3678683d91e09483668b83d91955482e84283d920cd48267c883d91f5d0f0e07183c2a40f11b4374848523160b6214cc2fb0a9612f200ac2c905310036006801500a948160088054a4070f3c1ec8bc706562ec2900c47908ea10928ffc035031547f623b8479077d47ee27d84f70da947e60d58296958707ac56151f78cce0a628fac3eb07b23b128c2c6ed230947ce37882e6a3e30bf41e151ef89ca00b4286804723db1f5c38ac7b90e2947ae7cc8f9f06fe3eaa8f4d09b21420dfc85551e782ca13cc0c351418b5a1d2e8a0874a8f9f026c0e945c189d2170411b849f02ea1c343e7429b85920a6a8f2c0fb0235478e36b85df0d0d47860a6808d01a9078e16681e2a3bf0b1c0a782e2a3b347640d451dd898a14328edc1df0b1f164c2c784bc8353058402c81a8892f1be424b42eb8dfa0baa8ecd13d0e31475e8eb8d6f0176374a8ebc0bd017e351a8eac6c30d72193a8e9c6d90d0d474616485c70b960a728e7c16100be06a23bec7b90ef9473626d86a10bd5472e35185ec9b6336c41f683d51b6536c66d883db1b6d472625584ad0ce5449e27e9126a38f106c24251c58dfa12528e1c6f10d551c961d081490dca1604162809b04f61eec3e088130fda1d2c39287eb237e074c06380c90b5600ac02c853703521d24384c7b90e12000a8e0c6fd02ae0ba28dfc581058a07ac04d81d0a37b029406a51bb857246e637882e8a36f1b7416b51b588da1b941d08486a367054c17451b185de132c18051afa27a1cc28d6d1990dd61b528d5c2f908f611e418d51a78dfa469a8d4c6310c821b5206cc05f034d034e06c812d01a5469e23a8157092d46968d284d1099a431a8d2cea309923a928d1d1a32152133c87a51a38992132c85543c781c60f1a120c2c304814636388877880770be401d80b106352fb617c847b231a2fb28d0c243224d467e00f912f03fa09528cec7692337204c3a551998cc6198425e5197814a035a8cac5430b2d06260b28188a24f05948935193858e1bdc13482eaa3230b1c175518f89ae18f4297514588f602c48a2439585f2078c1ca918d807e0c6a8c4c46d02964624243918b8ee21f0e3e287c2a313052c16d51878cbe03d414251858b0a1b528c1c477059219c436a51818baa038c102411f8b8a12f430285ee823b0474094811ea2e3127c8b8855ca2ff13ac017830ea2fb05ac8bdc04522f31ccc388c8010e2145de2c585b88ca300fc19b464d8ca21aec32651758dda1a9a3efc0bb00ed1c1e38387df0ab145ce3818776a2e31f6c3ff87c8a2df16842ac516d8b3e45ae29a8558a2d314dc2ac51678b42142a8b2c77b22c71fcc3ef51618c2603cc12a47898f121ffc3bb515f9b1602e47b3515d8ba619c4103515b8c2603cc206515980f2455e3c487ff0e31455631586350da9454e2c485b8a2a304b409581e30d96095a8a7c58b03c5453633284448b7b11d424b455f89e60644124803d0315156e2af849b0ab516de2db86bd0b79452e29a855ca29312f42cb85c70da9451e24e850aa28b16541ca4787859a0782357c47b0b2a0e62356c6ad0d721aba3a1c47b07291c3638687428e8f1ee43c347458e8e1d128a1c6b70b5a20448a0c8130fcd1e063ff87888e071c0c3c0513f8f021ffc3e84e358a6e14d471a513d8ffe1d1289dc7830f151e3e29b878e9e5f14dc29a8f2ea273139418647d38a1a1c1638287d28f071c143c1478f8fb615723a3c7ff0fb5077616681dc8e171c2c3c7473f8e7e20043a3473d8ffe1cf289bc4e70a1944d63e091338fda1c92898c0ed01e2007a897c0ef01d6007a174c2c705d144b633280fd088944ae04d81e7019144a62dc84d50b75449e01f818aa24b11dc1a78394951f0aac0a782e885b30afc16c45f38d821af40d681e08bdb17cc25285ec95132a24131825d151d2a2654d825f1511448e890912304be27ca891ca132243098c12e89fa9453106c20a8a28a23b169c2d19056a23304ac099811aa227090c139416b82ba05aa421c165095a07ec0c642238446210c88c420ba2264474105821f1cc544767e9820d1d11210e4218e93041a3f72111d11d0446082c10f8e6aa237446c111821f1cad447e36086b901f60a62421c211044e396a416c82d120a20d40f588c2905b20b446581e71085446688c911da23a085c1168e58a23b3a041098fcea23739041168f6ea23339b47e1821b2021445e88b85a30b3e3df288bcf7f0b4e424288ad1151eae169c80051158b46167c7aa51139f8e39d41099008905b07a40f6882ca22300e401e8142930307a40f68980a21f12ec25c804d00a2007a886c14b05ad) (ReplayFast.packedGroup 6 0x17ba945c66525154c262b885b8a60f03f422d811aa4d7052c9355305894612cc2f752fb83624bea981c7b30f794c0604e80c6a43315fc04e9218a5ff1be489c52fd8dda15c48bb52cfa5a606ac1748129025a4b3a97dc1f9003d03e607b80f9003d4be62a781c8a5ef054c8dc52f581fa046a979c431079a1a0a978c24d04091cae899872aa5df1f9c2d552ed89be17ba975c6bb0d861aaa974c7210fc54b9e30586d4a5cb160c1c152e38cd60054970c5cf0da94b7e37d82e883a3160c0e852dd8a1a4b6e3828732a5a31af40f1472d81f64b42385c70b0e594b662a481b6a5af199422c86aaa5ab1b6c24352d383561ae435e829b026a4aa2392c1eb0e494b460d592cfa5521b1414d52cd8df24922965c7e50ed5119e3778466a59311940a88800a58f01e428687050e35498e93185aaa58b1c143ee52c3867a0e0a960c6ef08c64992944c4630dde4a2295fd19b0e454af68978256a577027c1c252b98ce2112295bc56d09790226044807f003d4ad6897825087fb03a41fe52b38ae616da958c3a103da49aa933c57f24cd4abe16c9271018d4ab633580ff03fe0a72955c0a5255306ac3c352a78ae64a9629585b6a5470d6c1ba52a180a6034a8c4c52b23114a7e0db81c4a53b02948f0529b806a062294cc0d506ce1d0a929d253090d4a5e279818888cf05442338494a52b118c24a529381fa111a948c57f0705428e1ed90a2a51f1954219528d8ece2032945c34f088d4a260ab8494a50f023c0a69274a50b0d4c0385283869e4512924c15124914a063f785aca4ff041c3388446a4fb0c441c9527b86220e5c365840ea4f3024406a52778dce0b6293ac0a701a949ce166847b228a1b541a885c5097949c63938770a4df02943c3526d8dd20b62935c6e905b249a68c58486a4cf02741c147f18ee61fc2932c1550929498e92f8488a4c3121c92fc7c30fdd497605281ab24b7162c3c352598b2a1e1a92bcd751ae60f8c6bc52558caa10c2929c68924a31f943de524fa36a493689a80c885d70b1c175524b811e045a924c4650929491e018803302854916384872ca44b13542975223824e1f3290cc0c70b561ca43f851f98b120e5a8edc00f00a9471e26a921aa38b16242d951b78622103a8cfc09d019146262c485baa30b39142678e56a2a3078c8a785930a5d44e62b99176a257162c0ef510d81c617541034395859a0e525f6c2cb233d07860b281e0903317e491245c182be170240bc2cd23b52056915921890271b848e34811857e4622403c46f2445198e33191848f9f0b143e74805859a47e2400c47523891ffe15f91b68ff311e45f640d98a7203623f9c6fb0b711fb609791508f8b0bc489c47b9898e05aa16dc2bf05b5074616281d0834b05840d241a782c2069a1a6c2f306991ed60a3912a890f11b4243430985e20c22187c2f1061d05d60af817482e7057c0b9417182be05c20e9c2c503a50d261798348847f0b0c11f423d858608f2141c2c105051dd615f910c85af0afc16b42d5857e0b52169c2bf05a50c06177830086170bc4185430d85e20c32219c46f08650e0e2398382885f11bc21747018eea1c023b9c7750ee51d6e3ba875a8e9f1dd43a747298eea1ca2093c7c5024d1e9e3e287a68f2f1f143cb47678f8a1ed2393c7c50e4d1d563b387548e771d9c39d47218ece1c8238bc7670e2d1e863dc87a08e3f1ee438f47eb8fda1faa3cac7ed0f291e963fc87a48fcb201c40247b3900e1eca3b0c8070ec11f2640987c88f63204c3d847a990261ea23c9c8130f251d7e409875e8eaf204c3ab475d8fca1d723cfc7f30f3d1e363f9878c8ea71fcc3a9471d8fe61c723cec8010f391d4640087508e5f1ffc39740038ffe000a35bc8150d6d1f3640c86b68f97205c35b47c990221ada24fc7cb093d1cbe3e4849e8e5b1f3424f41278e5a049a395c72b024d1c06397812680071c04001428585820a12143c2c1050d10c6237843087f711c41fd43fd88e20ff21c3c473070d0e162398384868f0bcc1a3434b85e60d2a1a2c2f3068912162368484890311b4240448388da120a917c14b245d453623b914c892f11d424b51f3858e47ca175c15705d547fe0b291fe8533059c14c51f7859247da8d0c4fd234146d60a491b4a39f14e48e7524382a646f21e3c5d5078d45760b4915ca30f0b048c3517f85e245fa8a7c2cd229d44b6230912c83bf0b340ef41e5859a07921ccc47b0731110623b844086b70bec1ad439388f60e4a1c8c47b07210e5e23d839684a70b2c12942578596095a12cc2cb04b10efe17e83be853b0b2414e429785920a5a14ac2c90529062e0b2818a830f05940c3418d82ca0632100c169040108160b4820487830bf41e0418582ca0612208c4790821103e23c840e881b11e420642518596094212ac2cb04a917ce05485f2951f0b24547420982d20822101c1690405081e0b48206836f059c0db431b85f20c6a1e2c2fd0789102623c8408881711e420542e5858e0b92173c2c705cd0b8e16382e2892711d4249444988ee1122222c4770889110e23b8442888f11dc223449188ea1242247c475091d125623a8494a4670be491951fd85fa47f28ddc14f2375456e23c915aa30305a48c05161859645822afc1650abd490626b85eaa47f162c2dd523d9cde0fbc74041e1830a062c27b81e0a477077405680a500a9)) (q (ReplayFast.packedGroup 6 0x16c8a087390e3e1f7c67e514197662f46266816a979b2e945e68bb3171a13345a993ed181a05ac02c87310e721cd489e871f22c6069c03b87df0ab215742c080b90db245043e74bcd8a6e14d460693ed19bd2ef6a0e8c2897674ffc9628bb3175a0db45e84bb7982e0db46164bb3974a4b149ff8b9927b22f345d98bad06c22ef45db8535283150765d28c9b283a0d8466f541d8da22e649ec813f067a0e643608ba50a9e16d46618b5319fa168c1bf80bf132d1c6e38d87110089261616582c70a1e263c1308984a82f2e649ec8b35180602e49f6807700b632b29fdc4e50a154b16a0b8bd1038a2e945e693fb2589506e03c92e922954b165d28bcd17324f645d993ed176e14d426084e52589506626084e50b3e4b1628592c50ab12cee38c878106912cae09f86d1072e2cd45958b411676169c05e837f132d505e9ff8ba517324f64368813f0d8204bc5e68bb3175a2d841af8397177a2edc1bf8b9f0b7603542d380bd132d505689d83488e931d24a09c71f17e94ffe17f8ba51732500c5e683010ef21c149ff540d83d607b44f14ba597320b2c16691e70322504ca068ba4a8272e6416582cd23ce06449fc8225043230d2a08c5c923e1503e2e484bca81b083c9fc8ba0a817016402d8c0127da321aa04c1c90382501e2a081b6a80b4f040b54c55a7f23152a01d403098e13145d654039936134c5e645098e0a14223a5c1eb26aa1d2c3e753ffa7b22ecc2728b9f0a16169c5de4c4989b61a7c2f44b9d886a0efa591c4b30bd501d69fc8075175a058e10c8c3c80eb4f646248bb327f22e841078ba528022c8c016816305de08545d481bb037e2e7c5ce8b6100b202e4001871900e931269ff8219189150060c793ac99971a842f84c49a7f24f6462d8ccb18aa05ac26d87330e0a4ecc30a85ef0bda172434f8c4907a231429ffd3f927b2086c6208c5502d61ccc38285e127654ff60168046a7f716845cf53f985920b2c16693f78406080425693f580220632653c2c90596329c9e38c3c99970b241658c41278e332a9f9c065036d4fc602c8076a7df4f6416582cd09c613940c6803516694fb616482cd27d7152c03781b6893f127c28653e9a5b6142a9f3c53906914f9605c80bb18454f8e0c684ad041145e68bc816aa7c311cc04f8126a7bf250c1308946a7bb1c0c3e253db8da21b042dd813f072e2e345b98b7916d20dfc2d38996a7b30b2c16693d789fa00fc0c653d58e621ce439a87810e3e458c1a48077073e15629e9c4e506114f4602f853906954f3e02d8078a79b17242f453cb85920b2c9e4c0e30baa08222abd1630aad2f7e9e2807697332f7c5cc516f898245ba9e3c5cb04052fd602c807897bf2fd410c8bdea78b1c7439a53c38c7e09ca9e0c739277f1df418053bd8d3e17b29ddc5c90d3e17c29dbc7330e0a1cd48b184c70b424eda9dcc61504e54ede2ac849d0a114ed6272802d061d4ece27291dca7630cb49d7c32b0c9d2fd616482cb0406172c1188bf4a75b0b2c16693ab806a06129aac58126a94ea615387fea74f0b0432b87c8a69704b409a934aa74b0a8c074860103ea097412087ff0eae1da2957c6e7028e07b495753a382ce05940ef53a1877610429cfc14b02922622970c5d325c14e7682082311ce94c9e00f9231264d4e6e37c9264a7331e1c0f181af02f612f29cbc6bb081d4e5635e85bca5cb027c97253938d761b2c2da4383829202741c18488a723023c0a6811aa71f041c3388444a68b1b6c9a2538d8dea192a051c0a10146007a9c5c6f527014a563779294a4e349c416d538788c64e1a9c4c15710014e1e377857b05621aaa9c2c61104b14e0e36d844f090d4e060a88492a6ff05542de537d856a0ba2980c149073a4c029bdc26d26f11d8e3ac8762a6f31bdc8c853778afe16aa9bac5f926da1fec3e187ad09124dce09183fa95ab195c32a8ad4a6e303cc208536f889e271a929c65524a54db62fc8622a5e303dc08a40e181c203740a14b198df645da580c65508a2474a4d3c0fd06aa111a421c84325e126664cc8b1913560e74580499993320e841cf8afc9333269c1cd8998a6d716540588396a50b02ac942536986420c7c0cd533981d24ce29b3c321063e067a3b0c7610ed54c5e98b8300a4db052c9365365857615ec04b81c8a6c703ec8fb498784ba261a9b0c5cb25d94d7e2e585eea5df1f249775135a26a031a90cc6e502924862395c72b018d4d469a8810104014d7626d85eaa6b700ac0ba533b8b2a4cea9acc1dd027609629a8d18126a2080a9abc6550d114d560f585aaa6a7086c6bc53518ba611121c1c3830f2b1e543e0534f812e0abc8f2534d8c1a081a9a5c09702294d260fa9186a68f03cc2075345890a4d0e9288686a4a71b6c9295341a462078a99fc2fd05f6110a99ec1f51e8d4cee05881e2a6731804120533786ae04142235333869e4cca99ac10102854cce35c86bd088e4cc609a874295b3195c32a8ad8a65f099c8c8932d8d761af4990532b85524702994c18904ad4c9e0d68786a64b04d4223449f8e0a127a991c17703be0774365931e8e170e141c184e50e160d2a990c17703c64c7e09d8256a59f0aa496752598162496298ec07726371c843bf53198efe0c0298bc50d262b1c143bc531386220e5a971c2c925c54c461888390a61f42341f7905ea61b491c02a530b89ae) (q (ReplayFast.packedGroup 6 0x338e01784eb0619265623c847708f6264c1d78994998b00dc8d54c9fa2b20d2a62bc47708f62f3e037854b06b52e462e5820696ab34046908ceb028204c423b8c571a22327c5c88bcf19c634fc662832519fe03445aa80bb075e25325e7cceb18ae34446988bcf0d9e1afc23a847706c633fc2d983af228228b269fcceb18ae3444698837f19fd34c623b847b075e286264fcc571a222f3c1b583d9193d315e8fe84790b9234fc1e1821d18ad34066988d0119d60ebc23a8477082a28b2698c4131a6145061cd8a2e9abb1fdc3134d319a7e0f9c6904bcf979e34c410c8c571aba0f546884d5d88f211dc5bb4d398af61a9a0e8c5cb0be1027e04f81d09a2b095c1014ceb99d633fc23a847908f6285c512839b144d340e36786bf0b6934066568d1099fb1b941d091b519ef497c2d64ceb8d9e1afc2dd4cdfa5961a1a668c0b9198f45e40244cc3846609d2659d3bf0fad32b62e491fc96ef0bf41e34b6596ee48cc5b24ca78ce2041c14d4c8b82ca0662636c46d08a617744098c5ba43a188a62cc9bf18ab4dbc4e04c518de6193a623d3150a15311630f850c988303848f84c398dea499261ac02f02e530b610e82311ab9303e02d853527a930363328440980f13045948c03a5b605aa5ffc0bb00f52ff602d807697bf03f42244bd78512081a5dec05b17792f26272802d06192ef629a834896a713945a941a98a6e06a25dbc24303152ece33386a89753139c9ad4ba589ca14325d0c24304092db6309937096d30c6c01b833a965b06c4081829482c7134c0b54113965a0b440b18b69165a0b44089821916d92e6631f91ca822708641f583ef18a2044c62d4b8d89ae172431d85ee82270b2416381130d460af25b4cb2d05a22da410c8c3896fb1a7c5b9c4db0be12da61158b2c96cf0b441098c3c96c3134c1804b5789b64eea5a0c63f0bd91ff63b987fc965b0b445d08b2d042a2ea2596cbad16c20b2416383eb1792044c15e86a316592c8e2518b22966b0cbc0cc42d185a22eb416482cb0406172c596c3ef17ad261639e81728d930b2416593c68b87005c10042d185a24f2c16482cb0462080c2e583d91a290b460f98231194d01d62e18b990d9201d44c282d1171a2ecc263816b0e621ce439987810e3e1df43828301158e305c616836d06be2da45b393f085a326145d98075098e2e649ec82d1008605ac39887390e661c0c38a871f0efa1c141808b2d166a331c640836d1836505c5b94b3589ca00b42858045073e0c32596c98517324f646598d01191600b41b68045184602e45be42d18b862e6416482cb059a2cb459a82d1188e2d045db8c06966b2cb42e18b9927b20b2416582cd18822cd45db8c02965b170c5cc82c905960b3425584b3031a004401a820916590b464c28b9927b204fc36883970b8601d45d286c1058e2d5c5de8b2d17fa50049f681bb0b76304461a8c451872169c1bf82d115bd2ef69fc8b9896af170c5cc82c905960b3462c8c0f16ae2ede0db8035002e4f8a4c2c5c317322edc9f68985177a14dc5ef4bbd80ea170c5cc93d928322ef25efd3f917f92ede2e18b9927b22edc5ded3f918812ede2e1807517322614a0c853527f231125a9c02d16a526165cc85c30d934fe462345c3976601d4263815d17324f6409e86c9026e1b345de898506c20dac2238b8d05e213940b587310e6a1ccc8b18705176e2ca46688cf70a6a452c39786750cf616fc2e18d0319d6137c1df85e90842103a5dbcbb300ea131c0b587330e0a2e345de898506da0bfc6808ac7176d2e365de898506c20db45d98075098e2e649ec8cc7196632b45bcc59f0a6a2cae2ac87e38fc61cec0b54985976601d42638b9927b226140b58b2b0e6a306c8b1916f0a6e14d460193ed19592cae03a84e5130a2ecc263816b0e661c14594916718452ca6272859f0a1526164c28b9927b2331c5d98075098e30b40b587330e0a3404563c4e5179926165de8075174a2e649ec86d1027e1b0409782cd058e0d7c1cb80d50b7626145b98b7d16f24f6c5b485a706fe2b7c0f38ac6930b04fc09780d5176601d42638b9905960b345948043006a50049f7818d02d612ac39c87330e3e1c145958bf513092d9e02c8b9927b202f460d8b8d183d26163688ba50d8216ec03a8bf9180e2ffc05e85a713092cae16482cd036e015c03c4b298da22e943608bbd0b7604fc09780d506be2ecc03a84c717324f6416482cd16564f940b587390e3e4fc403b8b2900ae501a594cbb300ea131c5cc93d916ce300c5948c07005a02ec8be4bbd976601d42638b9927b22ef464084e5182e05ac399870519162f362d3850a977b2ecc03a84c702d62ecc03a84c727812e3629c837f06912d4e1bf830c80eb2e945cc8075280231b45d9820d18a901d65d28b9927b201d45a98d3906da0cd25a9cba500ea2d4c5c68c9b06021dfc39d816b17652e3617f8075174a02445de4b5397662e94a0184cd06da34e203acba516a62e345e68d3900ea126c6614075974a2e345e68d3916a62e648a0853117be303429c8cdf06be01d25efcbb3174a0b2416681b700ae30a405c8bdf02d5330e5d28b9927b2330c016849928060d7c67e8cdf06fe016ca0a830ca2832e945e68d39171a2ecc0b58ba517324f6466187310e721e043be830119360d7c67e8cdf06fe016c1a44bcd974a2e345a98bcd19be) (ReplayFast.packedGroup 6 0x12841218bb7002208221cac03b07294c5e2629316a64f4e8c99353478b1e4e6299ac41926e92fb625c8bec9aa3182c6a84483889a120a636c6d718d9459e2609166a4a7113c9294383873a0e0a3a5c5810e95210e01e8842a4330e7c90c481988322062633c4ed18cd2fae06f8bea9453487c5144bbb82922eea594c4c116514c1e265914aa2db13048b652dd858a4f82396c2af0e594ac60a492b0902711b4409528b8df6464262ec0ef18b949e630593a0a407199c9c349a788be269a8e7c151260d200622e928a82c3054c40040d982c203623bac6e90ee944b623b912ca35f04a409a80d4a26b222c45282a31111369e26283009aeb016429b81a69aa312ec25c9131003e0c642074d4386a602ac1c94d318c264d1a693c4ed09de1b52690c14f26f931b620d8c6c9a2717ec1204d038356329a67ac06500c21e1a3cac4870f2a0e1266cc0fd088933460a88490997b08941148d6899630d6c1b84c778cd231da655c1330256045a63bc0fd076e117c2224c738a860d6a633c53b09aa12f262ec17d04ad314e6298c5d017602fc6ec4c5d9aa202f46ba4c539f46369c05c8e0a987708ac10a8e64983b139c0b94c05843208c47fb4bf7843208c47f44bf1843208c48014beb827204dc5f4d2e1040d2f9e23d80a702852f960b282f909fa4662437c86d10de12f259cc41916712f860a58a32945328a45194bdd9d7608c48784bd5856e4bda2c6c58d09792f2622b834f26661254094812d088e1b143a14bbb83d6026c1d09135236920463748810976302741cf857f07092e1e375864696cb11dc99a4b6382aa03525afc0a702a649e25adc57f19f92c861e783e707ca2c84655499393260e6c4cf4483882a201c9818482968b09845194b398dc24db2593c231043a2e8a592cc4f04322f1a590ccad19212c362e585ea932f08845d547a7800e01521e3c3c7174608ac61d43c7843208545d5434386861e9c1e38995995a08ac11289951922318c1e792011929265665683e507d60f646858d0d18f22e6463343c78f4e0d0c1e3823119550f1e3d3834308f211dc1f7920d05fa0f1c5f047a786861e9c5d883ef17b51e9e3d38cad17851e9e1a183b187b22ec21a1c3b506860cac5b2836906d60d741d8899507ce0f3c3d38cad19d22e5c6988d42932b131c66c8b8719ea2d1469347a7898e2e046698cef168a344a1d8d203178e2f0c1f38cad17b50d0e17f83b5028204c423d8501164e0dac1ae83b1195a0da468180d10f4e0d0c5b18bbb17aa265c5e047a7964a16ce1188b5e87630d7436786bf0a020ec459083690b662c345ad43b186ba0bfc0a0813106862d8c5dd8bc301a226545e04343805a112c1788bef02ba131c9fe91ef0e1e1c5c30a87030fb22f24187850b082e17e436f82310456089431180030ff61e9c1f883b10e5e0d0c67491cb18ed2c9e5ee8b2707aa2f0c5a48cef098e00b4023870f0e2e1c0c3ec8bc916520dfc689835f19a52c9e5e58cfb098e2ce438b87d916522c9a5eec2f708f211dc1e38cad17ba0fb45f1cbdb17c3086462e4bdd979634dc10d8c52976b1d1c39c4b6596ca32b45da8d3707ce346a5dac3ed07c234b25b2cb6517370f841ea8d0a96cb34341e78d1a96734ff45a8499781760dfc2cf8996964f05040988b511a1a34d41b6835f1716337467d86d381a226521dac3b508f211ec5cd43b5876a4dba298c7d90e761ee21dac22517c648043698b27044a2f8c5f38b3905ea131c0ae8bef08ea11e423b847b0a022fc410c8be10456172c5da923317ba066c66889d513a2275c4e98b6508320ed428687d10e5e14c419f8be4976b2ed43698b27098e2fa460e8d2104863344255820316ca4b7413d8289196230143dc91af239d2f9e5f38cad17ed2f9e23c847705fa0f1c10d8be097cb4b745f54bb588f211ec5f246d397ce1b4c639822b17691b4e5f38be9176a00d465e84ad0da6050410c822517c22f8c121818f04060a240f04be788f611e4919832117ce0c941f28bf0a6df08c45fb4cbd998a2ed46628be9043208945f0936f17c52fbe5f78cbca77700441024d218d9e05045f48c7304860814101801105121e1c0c64cbd89ca139c65e93bb17ed2f8623c847b17c132f627284e717e2348465e8cad07b22ce2690c4e509ce4efc5f182251a414efe18e84e509ce4eec5fb863f09be17bc2e58c43043234829ddc2311a414dc631f8424a6df063c01a8bb697cb31cc9198be498cb155c3bd4bef89ca139c1f38bf709ca139c65683cf16712f86621923317c12ce623c847b17de48cc65b4b2788f211ec59c9233164d2f8e23c847b18ca48cc5f14b6588f211ec5b2535b831e47fa690c47908f6348298cc4db1995480631f9200a62b090c1014bcd898e2f3296ec47708f6019c1ad52c5898e5012932cb690661497e015917ca3fb4fa40b55159a5ba05aa8a0c32b06e934fe1bf8ce28a1314243bc4d318982341c5fb8b45a2da2cfe1bf87db0f022ef2586c4c108ea11e459f8b49168a016c29a859f22da1f6c3f087810e3e2ef41a58bfd073a0ebc5864d2189ce13945cdcb9b24662ed2688c14b0dd20b6c8c5922e997b11e423d84e709ca2f9c9198c8497e311e423d8bf1246632f25fbc47908f62fdc9198cce97e72fcc9198cc09a031c8498c4cffa4be16aa5ebc5cb17ad33ae05d871b17fd265605d837f1329)))) (q (q (ReplayFast.packedGroup 6 0x4941425523838a0a240e455218a5606629a2c5dd0836114c9a25251a4a2478a6f7cdef01723622a8fc167038154768868b6c82eb00bc0ba551ba7d60712569c2a715a5546615d86c50d7a11a4a845515aa2a257a907d20f0979545e188841094c70a9453154878bbe521ca0e551585462572a89c5a70b46442aa88d03d0c324102562d03921d6186c8734abd958a0a9455e55039f860864736540d82961222564d50329ea1af4a068d21159224f2569c2a515a5543e2bb84bcaa1b1f9434155098af61aaaa81d2b30a56542435e95031a422b22a85c41322b628a2a84d50329ea1af4690893caa0f07a44ac550581c60f1233bc94704c6254a310c7c90cee1882a7fca61149307ac5245457a8ae16f2371c5fb04c21b8a9efc4d3280926460e6947a930f4f7c4c3899095d30adc8e14ae1854e25aa567c12909292b264e18ac383d626ca560c84103d220ca4c5c1510b7925fe560898b12fd2b0656081eb03ce2b82560cac103da2b224c5c98b03d2267a4c0d4ff13022ba40f38ace9303260456154ffa9fe26aaa81c52b281b53d44a05179a2f2011a4a0d503281a251c0f48940aa0728444a881e713d554064f48a3103d6253aa7fc981132153f60e182e900ca04a4a7454fb862a0102a7cd1910256095aa7bceb9046243aaa44c6c50d965222433c86704c2217aa7ac05329a553ce36886cf01b651a2a78ced104323ffaa77c1b100e149d60aa9274a9db09540c78258a9b301aca7049e593ca536ca6c8419144d2796a6d94d90832282c0f489e4a0f70ffc19a507989ea0c6a6dcd07b0b4241e26d5cdab0b4e16846d64dab9b56168c6dc54eb8b96081252cc0a707251ff652c8a608dc71b8c3fe54e98d8a06e4a73c01529c1459e2729166a9cb1334016917ca9c727e41308a10a83f38e40e68e24a20b507c2d385a322093d060a589b89e233c440e68f409ff73fec76554e18a8a06daa6fc017040d536ea6d8a36a9bb004c007800502fa44bc02054db942607a44f654d99462283c0f489e898bb31745f6548da92e523252ec2a1054e2972a6bc167038953562668cc6a9a70244069518d899646329dfc2a7277d296e1508a5a94b30a8452c54d1a9a207a41538a4ea9a30a9c53c54cb8da21b1436786bd2995018603180610285533e06f828b040153360fa9338a99747ec0c654c981e64cbc12c54c7826a0a72a57c12b295d4ffe2b793fea98b1af492454c386560dc2a60c2430e8d4d660b3816502d24d62a5fc7970ee152f61db85d6a97705241ce8488a527114c94954b986de16daa5bc4ad0966165aa5ac12b081952ce2f58222a963095412980ef031152be09d80d4a94f1b1436581fb294e0962a56c12905d152ae2b785b6a953108c9bf54a782660a72a52c3110811528e0b2816904a51ade3d986b6a94313b4297458d8b221632a4fc0f316da175412c549d82f20102a4dc17704d6065aa4cc17704d65172a4bc2fd05f21022997c16905fa175425e47ed84ce4cbc0bb87eca92b14b43275493845e3b3aa48c21d1cc9523e0b3816527955236898840e8d6717242f746298846469a312c6290d661892a45c0b3028551c62079471081152262248133082152063fb87e50bbe5202949c2a727d111862309292a90f1ad4341548581e60962a41c0e907f551d635e86cb28e951f60bb81989ad31d1c602c5a717e32fc4a3e8ed68e8f30143a38ec0985b30b46b454818d0a1ad4311547f806e0e4aa3ec21d0462399aa3dc741186951e636d8453090951de22b848ea8eb108c3235473883a34c2a38c0ed078949a637492690ee951be37284889cbf1b942404bf797ee397aa36c459088d5186a3093faa8d70c442cb546981be050a33ec6810cfa4152a33c1cd01b1519608380ff078945ee3dc802d22f5518e9c491cb238151863e8945f8e7a30d2a2ec0f304ad26164c28730a8b7155c39a54598a6e2caa61ac4eb1869515e095840e9ff708647fd542581be50923a8c7510e6605aaa2ad45127e1514e03d9451a78a05aaa27c219200130b661682191afd35f610c8d7ca89b48cc01d81dca89711242354eafa37a3abaa24c06f06e9511e10e8e58a88b254c12f8942a88728dc12f89f8a88308a4760543f92f225d4a1ec39b12ed50ee88e903f0b4240f29f7c03d031538be717821d1c793abe9f780d49cbf3abc10e8e5ea873443412c543788ba1a9aa1ac107053950ce01f8188a86318fc13c4249807a0922a17c17704e535a66168d68a85b108c1394adf95be0e7457247fd85ae1ff4313542b946e50a620d8a3098b7177c62d8488a84f17ec63654258516081aa11d0f30b4243d2a10c5a121514ffe36286bd27fd507e87385a121d1507636b85df0c45505e05e8dc8a80f00d40198258a807371c05c8d62a80303ac1034747843a398a39fc21d1cd113862f684e082e71cfc0b947418e821d1c8bf42498492062a9ddd3bb0b4650029ddd3bb1da950062d08ebc861f1c0c18753ff88c61a9a9f7c0a70b2d4fa6917918b0ee94f968f68044a7c7054c8c8531789ce4c5a9f0c71f17f94f6e13685ec9abb17ec6ae518d808a463418053d5a43a12229e5c0a503b916a63e087eb0b514f061318a36a77f177c1319010a777169c75f53a183ae165a9ccc14d02294e1e24e916ea6fb139c623cc4706014dd630a85eca6df139c2854bb784864eec5db4209894a) (ReplayFast.packedGroup 6 0xe9465f80bb06422d3a63ac6f5091d2fee1f38d18977314fc25e4b7b81760e921a6c4c308e611b45bd81bd06021ddc3bc87810f3a0d341d185a717f52dee2618789060211cc23687790f3a0e8c2d38b6a8f1332a43c483008753130c5dc8b7b07523086ae9830087530ea46104bb9837e2ee41168c74875311cc23685a7017a0ea21a6c47308de017c29c834cabdb11cc237847108da2c1c1888af49a831bbc2474d3d8f3a1e2a673c6f30c0e191a65dd3d3197530be2d38c2e97ff11cc236859f07461e743d087dd0fae15642ad849d0bbe141a5d7c30317fe2d741188bae98332ebc6448ce71831320e9e98c8299cf11cc237846d0b4e0e8c3cd87a10f021f5c1a28ce1893a2f32666c3ed192d32a6239846f2bed30ce05f8c2e971f11cc237843519c20c043bb87811a7a0d1c69d805b06de2e3a5ffc3ef16b92f660668be6972b019400f4b5d97b232a46668b5d18661e6c3d187810e42339c5ff8b9499cf0db46a08d3d06c2339a69ec47308de14d41a24c33abda30cc69e55ed999a2d74239846d2be61e143cf95ed074957ce6668b5d17b232a423984712be533365ec8ca92bf257ec3cd870317b232a49e9832119994f4e239847127a557ee5ec8ca9186657e61968d3cabef016c1a355f3863e57ca619c47308da0e8c2d38c32a41f0bdc181920eabeb1be424755f3999a0c2e016830a97b34f7c5ec55f18f3e1cd2aebc47308da575aaf7c7130f3e0e92af6c0bf1865017602e8002abd71bc4172434b8a6a0d2aac1c31f2b0549a60a59268abd317942f3858ca56f0b2c30486d48a3b159495b45138a3a144c25e55e78d7a0e5a888d111031939761188e5cabcb183c2074e5d843a3972af1d2e1040557862f185e11275577e2e885cd0da957761e98e9a9d8b0f5c76241ef8f721cd43a981eeabb7162c37d95d98ae616e2aebcb612ba60e8a3a8c75103dd5756279818aaba71e7c3bd55d18b8e171436a55cf8c7a472aae6c66705394d0e32a84510d051d8612e81f50eea1d841414c6b8db6114c2f1865726861202634cc6b18d2050aae5c6050c0612f2a87c5692a1d57262bf839f0b5549c60a39270ab8f181cae2c311236e570e09d8396a2af2ff48ab8bbca4e349c406442db83da0b6aae0c6f727c556f628b95bcab7f199433086c308422e1c2f39471062e4662244c6e5091156f62909198ab771bac35355b986224daa244c149074212226dfc21d1b7d56de2f28b86ab6b181c20755b3877a112288cc6f50846123a542c40f291a021488c496d92da2a144bc81e7153156c67db8fbb07ba3e42ad7c53f06b52ade27c86d49503178455b496d950207b40f4896c95032a040f58972a1fb4e8c00f9231006a078a858d0b121f92ade2f18ab695372a6c4bd81ed156507960b281e4ab5b051c93b55ab85f60bdc1bc55a9828e0b629e2d3c517e956062e483bea1fb43f4862555188ca3342aa7d5812aa2553aab8d5711f160fbc7dd55a787d63e1aad2cf8b07b23eb2356c57b0d59568e15a91b2ab431b1435c85b4ab3f145428f9198a87303cc698915b26c650e2acec0970239566e03981c6ab33445c7bb55978d8a1ae42dc55958a3a144c8cc559384f2094a1a1c34316a9564637a85bcab1f14a4ac6c6f30b75562e26a84ab0a7a46a42975589947a29140f48a3eab0f0be4ac3555b83ae55d2421c0db108520662268818a74315149d0554b89a6556aa54c54f2a9551b6332946ca9331824a4c549f8c26527a95dc5832575517637a94a888c3199423054338c2651729b1c4fd286549e60769278934f19b44d342b385664d8a939c59524e5561e27a84bcab0b54f430e861f1f7d560e1ae8a58ab030f94aa7557f86d60722492c925075e24aaa64d4c922b555f62768596aaf70c44698557987ca2052abbce4f04623edaabac0352aad55ce1ed8e00a1fb0f6487e51bda37a555aaa9c3ef2aa555c61f683eb1f2133fe3728cff1cbd55be05280ceaadb13dc0c3556b882a289a930c6e524c216aa459c8b3152d55a64ec9567939e07a44e447f18fe20b6a2d4c6e50b52121a9d0c4f7274149de93b87f18fe254fa9f3c05f27cd55961e783e121f5310636886cf188129062268a40a48b00bc9224e3d9d6e036471e5563899e3b5aab0c36b0d4d557e2688fc0aabb131c885555b8996131476a5559898e133426990c2aaaf13dc0c45185a30a13442698f90aaab101c2244db39b660fbc1ec90489b67408c1ed90189b4336841f783d91b6536866d283db1b41554e1ec8ec6aaa30fbc7db554f9f220f9c7c45209a4120f6c1f78f86aa9b1e241a448bb9d360f6c75248b3955a07a454148ab917622ac0f488b293eb09844fa519587124652783c02d00563c1aa82c5d52a09552e26591a4aa9341ac83b90892116301c7455541aa82284aaa3c14b10e52d165a289f690cf219c43e4dd99bb23ecc7278f1f098e515216dc6e705b555167c49543a7be393aaa0c41b141d54fe37385aaaa7b3d9c7d9861b1f6d498e3729262aa77052c3748489231649b2a9cc34f072554dea358424aa6b02441ba5533835603ec157829aaa6306ac15881c2aa5f080c111552d81222d8aa95c4db161951ae27a946a98b71b8462d55298bbe4f56370841927aa2ce2a93c52b0339549673c82191f9153fe15e81c8a9a35344a7f54d98da21b3c2a281b729b201a40a14d139a26)) (q (ReplayFast.packedGroup 6 0xe362c385ba810b2454042838d08e611c420e8a16922b2454239838d08de286248ac38d08e602144dd845b19a1200622e85ec88c304145b5408588da0e34239808514cd0d3615a92de810b0e34239846f08da2bd422f834d071a11cc237846d15ea11c4576880115f2244c48a80851612269c25e860f060a0c5c230948d150a0d5c4ce837688c32c2421085ee810b269c5848361004a021423091310bd210849074af9812e0d341c6847308de11b457a880106f62c242bd85f0933b2c246654801869a137c26d84d7100234ec6518bd3185e575a400c34d09ae26741c6834d09b6135c239846d0b6e2bea1c6cb3d071a24844004a238de61bb42f44801944620041c6847108da2be49994b3d90020e341a6863726662c4634c85ec94472f24400c801162210745114b11871a24845114b0f82a60b8a585c15509212a9e96582d8924f0d3c1888b4e871b0e34553892708ce2c2a493c34d26ea249a585c46f08e22f245354b098b8e172466c4af988be29b257bc1070ce20052493c927154f0e34238846d144926762d1859f1855249e1c6892717922be2493c46f08e2108c5e48b08874b181c21091b6871b0e341d2880188de11b451643a5874a04b420e85bc871b0e341a79310871b0e9409d86cb071e103c21086cb074a04ec1c7841107720d342e482fd071a2d3c05780ab026a312440089270bd2007c26f84d706ea008419a43a5874a0c44a9c4927895212ec2f443a5874a11bc236841d14590e961a683a52626249c2e48935862224c2493c6cb062251c222cc2fb09b62ee21d2d1250d8a0e94099834f2aaa0e4a1d2c6cb236d0d3622c83a5069a51dc1a683a508b22d7435c8927092204a42238b110889249e1d284570699248635e86bb2b891e6e29385ba869b11641a68b5d08e211b457b879b124e248418889350bc22c3a49ac31108e211b42968aa692432bdc5ae8459074a1e6c585847108da0e441c986cb027646dc5ac89348f3711641a68b5d0f3626741968b708f372d7422c83a515ee0d3c1a6879b063e0e441c986cb027602ac05791b715ee0bdc1d28baf08e211b4490858d077a0c1400f499d96ba11641d28af7069e0d34238846d167a0dac5ba8b4d079a343c4ce8b46969b2bdc22c834d08e211b468f8b4d133b0c7cac180bb126226725bacb7f079a2e125b8cd1f079a343a5b5c101003d2c4621a83ed17f52c2e58583e307be0f3464b8435191d2c2e64983d707d2342421a8d18924f249c68f4af788e611b450d479b87ce347a1d2c45908e611bc238846d0f360e945838af52bda24c6205840902761b2c1cb43a588b211bc2388af7074a2c4458543a595ee1e6c22c8b5d12622c5418883a4962b564430394b495ef1164554479b88b211bc238879b15ee2c545548b0a962b11643cd847108de2bdc588cb5d15f21bd42ee8b0895f311c4237898b14d52bde22c879b16ba11cc237893106222bdc2f18af895ef11643cd8aa98dde118c247493188e611bc498812b025a103c3658397143124c6ac885bd0d761af4377840f2b860e92493c3e319391e6e22c8baf08da11bc2398af52bda11c4583892705fa350c3cd80dd22620f141828333221e2aa23cdd5e5236e1b2c305839106a212f222ccb5d08de11c4236845912621e6c5834af187220e4c365813b082124c657b834d16ba2bc44988b1507220e4c3628135089124c65788af716220e4457b8af116222d3c22e893096230d345ae8323063a327426783e9171e34ba498caf108b22ebc5ae847108da24c449ac5e3162124c617e83b70842163449885dd12692d6622e8b4f87220e4c3629324967b110422186c526612cde047837295fb041c95c4af188b22d74238846d08e62bb421085e115f92b3e22e844088b3108c20e8b5d08de11c422c85e11611116620e8af716ba11645e4847308e22bc222cc6ef08b10e96239846f0749116622c8acf28d92cce334866d09792c7e0c980d695ef2bdc1a78471163e11cc50b4b1f963e2bdc1a7847308da10742108afc95ef2bdc5114b1f8bc22d72579c0a7072d288e237847114452bc657885dd15e52c5618e8323193a0f5c6874af796ba11bc236841d0f3710842f08b148f1313bc30584bc87531bb42dc43a595ee177457c434d96ba130c5ff8b5d074a0d341f78ca2869b0e941d4834d06ce30621a6c36706990ea63c483a50f362c7c1a6cb5d069a0ea45ae4b1f96e23224654878b0f061e745bd8b33064a320a3cdc789074a2d741b18ccd09860fa418087770ef21c0c3ce93d3169e0c9465f4789874a2d743cd878906c62c7c64983e91a311e2626183e70f111e6e1b783670f362c7e1f183df192d1e6e649834d19ad1e266498b850f12335a1d2cb9316b20db41af83a5170a335c654878b0f061e745bd8b4d064232ea1d2c3a50f361c0c3c08b3719522c7a59bc32b08e230cc59e43a586560e943c58783163e2dec18e93d3166d2c7e1958471163e4ed418e8b74874b0cac1d24b4f97122dec5a743a5874a2dec6548b3c874b11cc2368b1f074a02fc5b54c33a76a0c746574b7b88e611b45bd4b5997263494239846d06562d6418e8cc927a61e143cf8c3307492e4e5ae847308da336c1ef8d3306d60d745c98ce519521e2c3c1879d27a60e9466480bb06422d6266dc36d06d20d7c5ae847308da0f7c5c48cdb19521e2c3c1879d27a6) (q (ReplayFast.packedGroup 6 0x4f3c66a4137978a04dc0b9816f18f601d40df8b8305de00bc0158cb906422d2a3b6c1cd1ae905be0b782150d923132397ca5d14c6294a330c09702350bbe03a81bb18122dc4612416f845e34aa09bc1371a4605bc17781bf17050bbe09b8d2302de06ec6048bc5278a058a0b7cbc502de31341098c7a83ef17242f8416f8d9208c4695413785920b2c3308d2b026e4f1c6264137826e01cc17f8112826f04dc604853709960bbc03a8b8300b22fd438c913d035235d40af81f70e5e05bc0014137826e31ec1098bc4826f0b3416493eb0cc234ac2a782ff037204dc3b686a306f104de3308d2b0372132c09e813f025e04dc08b89fb041e31a24fdc6a32b9e34742f68615178a05ac9db8c248edb0b2416382bc8ec312cc1e2466184622f1211fc2b705d108f63b88797073e15fc04e92c3013a0e7c3b8876f0e4e1fac06395c900e6153c1bb41a1834215ec11e41a1984e28dc11e81a112a607b461e8a128343068411e876d014a078c11f92f71426276c0bb92ab13f628140e482732246080c0468a5b050707d47e1423f8ec208f20d0cc27146e08f43b682830de21bbc50981ed12a6276c05292ab03c61e1c50281a1047d0a0e11e8661184e28dc3b682cd163e254c0f68a13056e0ba414186a8963f0b343b6823d0cc2309c05281e30f0e068458f86a913b6312450992ab0372281406a8155047d2c7e0b684a52ba230cc0988b1f2435312611e8c3da3762712619c3432ba130be23c92e6984f4bf411e42838262574211ec23d14260a0c4a981ed17c328dc95389da847b08f44a98283814a47844e2423d947608f44e292cf140a195c3b682b523be096c15289db0fda27ec092c1f5024908f651d8be1146627141a68a3708a646d2092c7bf0f761d643af8285050604940d0823d02da077a5f0cbe112a61db46138a3718571be4aec4c2783da284c8e082b51389305e0f6839f24ed2f86052952c8edb27143b694c514651db63b68c2714751db64e2858b146e165450f839b0dca11f436286bd1a4254cc5098a0517c21db41518657090e276c93487bb0f7a1f1c12d875f0fca1dcc8e98c1704224c8c0d08282984f54644e2476d94661db42298a3a8edb15ec36286bd08961aac3b0c2bb138908fe519816d02ee27ec0fa82a117c21ba4890876105ae1ad43b68759047d30669538a36869b053c1a64c17859e448c9d44c0b81e6184c8b0825902ee09e2600c2b3002a19ac2f84bff97fe0fb41f08ece97ff3b4c1f38ec897f718345f9c27904ad10ce243930308652f4e21185bc97971bec1724bb9856e57aa5d7c21d1cad2eb637d93e297271bdc6904b8f894212b42f84a19854a28625c5c269171318243274b8583d616043728489074233da5bfc437077d2deea828b6c96eb1b2caba825696df0dccad7837a96cf397410c8fe496bb134c263901e96b31314ab14b518b4645aa59ecd0100f52cc680d83d9208528ae20b8a2a95f712ac251852e957f0dfc5ae4ab9896212a429741e582ce079253fd15b224d29f66989363286516d616580eb28d20b463048254834b03e408a4173982e01d42da8a7d166200ac1688c3d02e6328459e8c010a6e2bec5d684cd02d61cc489e873d034a07d40b845b585a230f460b8b3d15f605cc65082c90da21b0416582cd193616d42d08abf03ea2ae253ecc17167a2bec16482cd16a2065453e8a7e96a32eb41688c3d041a318253ecb3d05a230f460b8afb05960b340fa8a7c967b2eb460b8b3d16de2d6405c8b3116ce0b3416493eb190e05cc650853500ea2f4459587310b421cf464d8c3516a12d9e16682c927d6321c0b98ca10a6a305c5ac81eb175a2cae2668b2a96b32cf45b782cd05924fac643817319422eb45e893e10e712cf65d681b916ce31c20b9c17316ce2eb20b9cc1700ea31c40dd8c0115f605cc598802b037e2dbc59e8bac82e7305c6388b59037601d40df8b6f175a502c0b94b5998e2326c0df8bad0f721ce438f8b6f281601e20b9c173005e2d461938c8082e7300403a817315f701d40e68c0095df1bcc2dc4aed828e253a4c9d50f0d511c6e039837a8e13057c922415d979633ec3848b5527be32643dc873522c605741b08cdd22da2d62384d3df19320c7c66093df1932057467d836119ba1c6c23a847908f60dfc3848aed15de0e8404889928e1305749ef8c9906c2337467d837f0e3611d423d870915f60ca420a8d1a8e1333ec5a887091a692d469ef8c9906da057238dd3df193205741b686cf0d7e16e20aecb751932057466e835f1a6a2f4439a916318ae302c29b84cd0ab233ec384c5a3184d057638d8b5116ea32640ae84c716f505765c5805b0e362d445ba8c9902ba1c240b54b7b865a2d52384c739064233041788709005e0cb41a14b7587de34dc65683d91a192dae98e83008e372e2c61380b916ea337402d807716d61c6a5bacc571816515426984cd19320d7c69a4b71839a2cf25b5c47908f600ac0168bf296bb55345b04b5986da34d25a6c6dd04c61ffc3b694810ed52d1e4a181f512892cf602c817295f30404072417395f2126c24c8173034d2be60b589850e62127489e81a6950b131c3dc92db174926164c2816a9433097c0fa85fb0cae1b5c2ef8a190fea200ca0e83e10d0d28663ab875f1a25285e244918b05b526762288806922b04ac8c847b38c0e10223d5c7b30f55) (ReplayFast.packedGroup 6 0x193c37589fb2545280e9eb864d02da0d0c27e93d9196216dc17c923300760e5492c81430a96054420381ab140534ce57285b7128234dc326816d068613f49ec8cb123aa0be40bb803b072a1e1c2a584071a66574437a8e2a9a6732c43c38d3723aa34cc09595911c5716dca998a029b733a741ec8ec29407280c5134d35864e0c9432685b5189a05b41a184fd27b232c48ea80632b221bd4094812b025a193cae892b7091e181c9eb83950f0e2e74699c0e50356080a2dac327192616d402785b7172b24fc4e781ed13b116d6626912726c60c9c192816d068632c401b8055014a49bc699814d0b6a2e52699cc4d26c60c9c1928cb1006e0154052816d068634ca626c037064e06645e28009189a34d402a91e1064e324c0cc8bc5001200dc02a85b71b7134d65e28009064e066464985b7006e34d402a8db9814a55a26bac165003a2f1269ac0631aea13f469a4d75864a0c9c6588063192616dc0f195689a7744144ec4d3781da32e269ac03723560c9c1928cb11a6747549b19127256e1bac9548c93064e0af42db872f19e22912697c64f0dd617c2695c5c9078932c636586bd0c9d018e19383250c9a06640b6834309fa4f64649805302b2322c8ea832105f232c403186eb080e193c1ac86cb0c12181c1ca93d699630c9c0cc84fd19160c948ea864d05f232c425189fb0dd6193c304860727ae49cc9194cb1864e0c846588d1baab2552c75184c11d41101e2f285e70979018e00b8d1b00ce0184031837108d6112420394109a370dec1ba835708d532c6193819909fa322c0298051064a19346498321006e0be400f8d2b097a572cadb85cb0c9e317465886bd27ae346c0588787250611ac1bd81b9041534ae17c803700a20c9c645801f064a19340cc816d0686324c02981590b6e0c8425285e71962346c695838907160d3c2da846b27ae0dec3c381b90356080c1054d2ba28a2502658c2f92466181c898840d077211ac6584d1ba3aa0be41888d1b06e2451423593d7020244bc22483c305a1346e0b6834302b216dc1c4838b069e16d423593d706f61e1c95481b91a3611ac3fe8d2b280a31647464d2ba0c2417c23f8a3099270c94193803705f234240288c8b033213f48d58c9326f61bdc09682e51716193c9eb86cb0c0e180c1ca8787246601bc00f812b02520aa410180e5069e0efa68dcd1b2775349615a91de99270c9c1928321234e347c2db942b19260c9c19283211a26089474e4d2389824edc0b54c93864e0c941908d1f2a96348c6499405064a46c47664c93aa961dfc39d816b2a963b2c6498ecc9a470c9c1928321234e347c2db942a9a3f4eec68ed5591a37501468ccd190b4e508268cd0a70b46430a30dcecb0c363b3a689d01b1cf2552ca024d0f80120152686c6f71715342619385b713b20c9c5724cfb806e0152572d3bb044a50ea56dca15054a27fa568c9f904ba2842501cad112a2284450189f9147205249d24ad195ca2bb45688b1b274a2b6a67bd30f07ca0f9c83340a9859a02a40368142984341dc82f9089074e13146104b95972a0352678d1171b712ece3788bb299cb007400b80092569337680c83cd2045300e1908325180533361f28eb8980733346018300999b3a8c74c8e9d1c3e139c28587d70faa1c7c8b18cdb1b8a33341f08e9e99b702f403d4ccda2da0d9474b4c038ef21dec38291630a16144424e84e70c2a389471486190aaa38ac33a85ec978b300c1f28327064a44145e28ccd1805335e27391fc999b1314192940526fa3892665c5a1098a324c1804bcd89f2181c18d45318a622f32601cbc50642332c78184e721520c9c751955918062f325cac167006e0be40108b949997332c5e285a109820c9c2db8321199a139c28587d522c6336c0b38e9919ae45b474b4cdb978a16846658ccd0982139c28587d1227a1cf460e83211c6530760e68537183a00040d34cd7864200dc17c91691c6601bc00f805113b133361908e1e99972f142d084c1191f05ac39a8c8f0e652f161908327199655646669405214e2f147034ccd86420c9c665803705f2008466b801f02ce333266bc065199b33348538cd5a1861db479a4ccdaab25012665c321064a0c9c664cea107ca3b2a660c31b09560d6a65fc67526e932ee30482589973181c2064ca986024c6c6544caf95fa11aa654c0bd27e130262598c08994704b40f14ca185f20c5c076840d077612f264ec4c526f9326e73e86191d0132662e48458992f072403281c299271de43bd8c8f8e0a458c9c3850a9913131405e8b3c990f1aec36585ba990702f4640c05900ee1c64390913d0efe069c24d830098f74d8c893925922c248ca638d0390b4e412a634ceb90b4e3b2a630c39d1439315e8869160989b517402a4c49814a078a622c6f30a4e48fa61ec56f0dda3c32613c6132909309610c8f588e932d9c75241a98e9206a2604c1af102d1d8e15281f526921d8c99c4bc5817a514a5c1c4e718892d2e015804685eb00b417a800294ff29fc9194b1fa3da1432531c18b23ce00e43c34a5b89be17c2529c5c9086a0f12509c21904563f72502d51d22c127ee25184b30be10bbe0038021253d05be4be81ed153904de09b8d23178a05bc63d82ef170606e46048cf1184a1db626685a328b10bbe61281371a462f1403a82c9059a2f443988739227a1c7c3b68c0927d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc2b9806282df05bc0318325064e29fc12484fd02ca0be44ec8d690baa2ab2124c4db03ed05be031936324b206ec05885952552451401b853300aa008400484fd27b205b40b2832705f24a0c1b18aad023a09245c885ed1866446437b863913b205bc10585a729e2290c22783a112c5092601b853300aa00249b192830f4e0084031914506c604740848311064a02c4893832704921ea43268269223205623d4c0370a66015419283210042047419387fd234e1ea44ec921f15ca31c48d08d6895cb31a4113821f21191ff613c8a9b0ffa05bc9df89b8849300dc27e91ab224e4f640a18249049a088a556c5790ad612f2550c46b16dd1ff63fe8cf6949b4fa44bb4a1da82e3ae23d3c0370a661e9a501c2bd03811fe62c784bd0a821e1a3d4c1a126c51d6e9978c0a8e37018c2b989d88c4f10e421f83728a6700dc27e91ab27b205940318321064a0c9c17c80b5009e014c9b19127014a01f404891af295e03540aa8627003e4c9c0d686cb0d8a162c2ca80710af6276453f853302ca13f464c91270e36096c12a93372a091c6e53f9363039614cc38d875b207643c48d0821d1fe11d6e2d38f431c2e320485e471b94fe14cc38d85a707c2440238dc3eb202e42ac8d0821d1fbd189e0299363012252bc921803702ca4f6427e91ab224e018c192871b0c4e29fc8a2875b08b218342e595d104aa18e413c475b80a60c943138a7f06fa449c8ad806326c61c6c93781bb014a024406a8155295e46bc92180b506420c9c3ad87a90ff209e45148c711d16089c84647f98c9a468407247a9aaf230823d0c1fd0bad1d6e02991270c4e018c9b1871b009e02949548091295e46bc92182f9006e05949ec84fd235601f4270816501ca07f425e85770e5d189e031805326c61c6c93781bb009e0294954809124860be401b816527b213f48d5912700fa0c84192832701c6189c8a28c990ae633dc6b487fc8c4f0594031805326c6449c27083252466184c313471b80a64d8c0b2806309c20c9436585952466189e2bc8ca080fb03e40a6814301aa01f489745b58dd6193a299c43508d5138629d854124dd0e1e6228278818b451453f40c183ae0712031c0c100c6014c50140c186420c9c192862680c70c841938d1f00c502de2a5843506b5018e03180b7064e16dc0c789d8816f1384062806304b60c9c1908d1b064a0c1c05b8c03199102de0e594050b6a430c85c875102d61ce439a87a10ea6458c0f885590ab6030405e80b70a6a14cc36e8e07213e0d9485e847f0d020e8c16b94bf070d16d6a028c8f19ae3c0a270c063064e0c84270818f1a3e0c9c1908d1b0b6a501477e8cd7214d16d619383211a36300c75e44e1806e343c2da80c500c635d41938321064a00dc17c8bc502da13f48d087f900aa001c270871b0c2a1d6c3d487af9d7a08647f947a98c2a1ea41f28e988f53346c313816b25b614423add0e91d72348c873471b83920b7413c44e1a6b6092c124816d059a07240e281af03560754aad81430e3609a415a82b705be042436a84e116651c6e0e482790e362e1c15e810d06f51c6e31c8407256e30cc15e80fd0ce516d601b85b48c4f44141f28d188b6b008402a438595420e7455640c5864e03149dd83211a39031619385b7018a2762074c61504e9031603183270b6e0c8419283070086014c0748a2713d625044a883110136469c1368a1d2a0228dc2c1839d02921b841c287950f32112c394871b01890ff63338ae88483259c0f38a4c81d3014c03183270b6e03a4136894081d30fcc0298ae500c616d412d83270642346c2db8325060e28dc4a089f90bf2469c0748a292a020ff437087af0f521d6c3fa82410c46189c10d8c0295cb018c19385b71406014c133894094070c9c2db89d88e8b309c071915a8b6b063c9b14063864e16dc6498d0900a625041938d09033205dc0318ae52875018e6848327033205dc0318c9322461d142da8bd901da3424193819927b2014c1888c930642280c1bd8017038a07540d7835b16ca117c22b815894071d146848327033205dc50180630b6e0c941b2809719ca06e4a158b798922123c09686bd0f0d1d16190837503960c9c68d809719ca06e43a29405202a408480b8b79203d1d1673f8e311ce645a43a280d899cb324c19383211a3616dc0e181ab0ffa39b4a02900697b30be401b8d0900a235d400f81ad010e07122dac063192635d4193803705f216d436590790b2a2b249b18bc50012005c69b45b580c6324c6ba8327006e0be42da8bc50332002400b8d1319f634d416592bd19ca03ac27c81f901be0c6c99d8bd92a3533ee2da8bc500120c9c0cc8cfa9a2716d45e2801700120c9c0cc8063192635d42db803705f2344c18d84f91a6f4af469ac5b71a672a24a1d89d89a274cec3a180a712d916d62da8d08989b1a8c1bd45b580c60c9c2db85b502ee280c572943b0342105c5134ae580c6324c8914a0380c6324c1938321064a448c68945b580a6324c19385b712810e564fd835a81bb1bd44c5406381ba16d40298327064a31340b6834309fa32c464985b71282018c37a864f091e181c1b2839480c716d406e809700c503762da832100a2037417c80371aea007ca2481c481bb0c9c19283210c9a16d4028805315ca31346498d75006e0be400b8d3501f234cc07180dd05a2280c18886070772) (ReplayFast.packedGroup 6 0x176c48086db11ce112c47d88fd8bc61a0a47dc44b0fd22b642ed89010db611b4473812511860b1440688030f861f2424085f511eb104c20a949711f91fa63f489050bb6240444682f705f6238c47d839d106a22ae047857306e91fa62ed8901166e112c41688f5024a230c2c086db111a239c22f88ff115616ac9308cff0fde1fa409087670fca4bca455c5990bb6240459b844b105a0494a7a88aa966f176c480888d1a6a23fc227882d111a0bdc17d8b3691eb0be417d839b11e920b609288c30b02166441a882d02920e849304fdd85ee0bec2328d13812e0dca5efc2f705f60dc2473c2fb05fa195c4734ad9824a230c17c82fb0afa160c1c888fa91eb296447d48e385f20bec69b48cf81220702092c12510a1127e0298334824b4a7424f8ff1119e576c428882508960bec17e8465259e34948dd8d2104b61ae435e86f717be22044718937126623d456c91b5054a0492471ca1910c523861558d1291bf08c450948cf893e3fc4412844b216e214469282b5029e0e6496782e90dee4b241a6887502923f7446790b911bd233e2cc81491fba46d43de87e52172238c46788e10cae0a948f150b984b612e425384b5095e0be417e8b6d10de2204a94887ca16f46ec428509f8d96077a830c6bb0821410e17b82fb06e9405646e8b6d12453fc624f8ff110a124be49789330dca24da497c6df0dc224ba7f9ca1911b90ae60a782b923e53fc604b82b502393f761ce83a11231221e4438b6d11293f0e36287869e8737846e8821b1b79303617d82fd18193cd637882ad295a47da786c57b06e13c0e3039496893f127c732c5731cc93b2e03983749ccb223417b82fb103b025c1ba449f893e176e2ed80971119176e17b82fb06e616a6232888c893f20d4480888d073223ec48280970dca05242bf839f013a207417682f705f60dd41b9854f0af6112c22f890b090e1e542d488ff0f761ef427286550f261f9434192910bb61774261833f093d39762118aa8959f0bec17e8665159d38ae22f8d34873316541cc48e791ce195457e88fe87330be417d80b10731385e099812b023135d687b90b707ae440a6b4c09706f134de2c483909a6b03f499f4d2383da54fa68ed301257e027a357c0b10d5d344e88f92349a1f0bdc17d83729a1308b47324cfb9722443406f914c99cf09a41724ce584d2182412a812b2325335e2e883be9993149c2108ce69947449c99d4c9385464d12647cea5044a408a640cc81045a284a640c215045e39aa520ca41148531c636a843d171531a61b18742987b054c8c94c21aba60e9a5c5d5df07892d9608a80fb28112d7e08194ee915342941f790ea8f4f0f64871474980da0d6a367c3ef1dad14ce72e8748871f0554ac8416f917222a40f488b080c7018c2b980630af605bc1c785330d9e2e540318325064e029427081e30f4e1b2c35e84db0c8d1b3eab4838f8a6605bc1928327006e1bdc5c58b5f00aa001c0048021071e0ba4094812d0d9e1b0c365860303c6081400a94088d9f018c193832502de14cc16386f716be1b3c01b805500420e3c0e0854105d204b409581290016001c32384db09f22d9427a81e317b12f164bb81eb15052d9617c84bd0636172cae885c72676539a27cc2f9062e503c65c438f8d9e00dc2998b5f00aa002c37b8325058e05bc031832705f20aa427c8c21025a46441c78bc50c8d0e3e09d82f90c5e2d941c78249197241e2610c1bb180707745ecc57713b12f163018aac96cb191c38d86d509b65744599867289f31bdc25084ad09f217c432346cf8a662d7c37b816f02821b3c0f18d210f531ea44ec4b5f8a661bdc031815305d22d7c0a081bf01a92d7e01b806302a62d945af86cb09f20c6c053929896bf2d940318533058e0c9437b8327006e191c26d8b5f20f257442f84b6580c605bc29982c7064a1bdc19382f908f20c5c18886070c8e136c38d95a30f4e220c8a4471b8a7614f436a45338a661c6a574c8b11056079c454406180c2522a2b4c09100a914ce0b780630a6615a457493cb037a490a574c5330ad2054c57482e90d722c3c027806301220be40e08167037a46bc06a80690146502400a81f904e92ba629987fd856a26c23d4c95703d628f22b4c5690aef24fc0f589c88ad314cc0b78063064a1ea4378933b006e2ee42bb8569056e0ba409681e30d9613d483c94c904e91ea6192853302de1ea43fe874522b6309c2ea92cf040d2b9665182e88ffb00dc193853300aa002496782010bda35a23d4c16f2676018c193803720f20c6c0f181df095a13e409d81ab0f524d741018d688f53096468782068a6705bcab3853304e21ff419083270f52169c5448a9ba03e4f7c73e47fd82de559c03184e10af21e9a3d4c5991536018c1908325064e2a246389017207a0f7430c903b277a41023d3d33b064a00dc17c804f291e4f2c05281ad03c6007c3658ca120f114ce01b82790a651d6e18b8613299114ce99d943320f20c6c0f184f9263d05be0318325064e00dc17c816527b213f42999363224e46ac0b78c3d0f4e15dc2b4950f17ca1834adb827915361d6c919859524b21b540dd86ef0d2e487c4ec8ae518e11d6e3ad915a8f4f0c9c9b1816f187a00dc29980550042018c27e91ab224e4f643d387a91ad227623d4c6f10d421a3caf5824b0daa075c0e047a78de2090c15b82e482df)) (q (ReplayFast.packedGroup 6 0xbec17e8af11121098625c84a70bd20bdc17d82612bc24282130c3ef0972129c2f482fb05fa0f6486d41258cce0ac490840f581ea3f7442840f590a2176c07a801b093e12e425382610bd20bdc17e85dd08a6485a07ac44b08be140c00d849f0bb6217c32d812508be112c1c080f51192160c2c0891111c624aa1c0c46d0bba1b5c32b82c105ee0bec3e488030d06153c40e40f58cb6049417c82fb05fa03d457888a31232231207ac0f50cb616a40a7844b0cae238c1c0829f25bd0e0637d85dd0dae00349a286870292202440687f70f861d9ca0e8481251e096c1c093e31071196e32b814b1925176e24f801b0bb63fca281c5db093e006c006850312463c0c49488dd0bef0ecc3d5899c8a07127c00d85db0a06286446c45db85f20bf45b68505801a109447a4503923e127c00d82a5103217e42ee86d70cae4d1434381490296200c41e8125274e20b446485831221127e4408261959e0982219c5f90d6e201a1ccc2f705f615ec6b4426184c20bb617b82fb08c63c32130c2610ade0bdc17d85db10a1098643c892f0cea0b0400d800d05da0984410892910fa11b42198911073220b4464883d0b0205241d0848903d62e143dd92630a0614143e4865b0cba45c2219c46d10fa0b042bf84330f92196c32e8899073615fc410867508d2430c24f81ed217220f224fc00d281a1f043f5814b05da498c2d68503115510ce1cd800d0f765034861889884c3098443a43b3875e520a130c92f003600341d98825105a10cc2bf8581118a2064226812511aa09849178d110f7e16746ae4433925e0ecc4128433073620b432f846f0582006c006844d09021eec3e48835110d120e17b82f9093d10ce416883511210ece07a865f058205241d084830036003424487bb0f620e840a4846f0cea1134219843107661c04837881f0bee17ec3e4857f0b0224341cc88c68bef003424487c10fd61eec1d082ed11821f242d58cfd0bee14d4455c50522e11c0600684890f8e1eec0a482f905fa22ac46087c90bea104407387010136027445e48c18afe160445ec8d507322302455c00d09121eec0a485fb0f9215fc2c088ab024a098450b48ab85f20bec17e8af11189228e2bf8583119521f617c82fd0bf217ec43e4847a27e2e9200dd0b712660bdc17d801b126e24bc451892d089a23f43e087eb11ce23ec46688bd108e2eec455935491f742dc49988fd0f76006c49b88fb11ce1f043f591330f26228c4968399024a246c6918847117b53d445e4d23829611340f68d23013a2ec467e80c9127713048f748e7803624dc85b89330742239a47ed0b71266228c496844d003624bc49b800d09121204473c847073620b448d48a39c56228a455c54f1d95006e00d88ab08be228a455c01b1a6a228a00dc8e3123642dc499800d00360bdc17d892d089a22ac473893b0db619545b783710a9e23f440687c32976228c047884691fb42dc49986db11f9239e47388ab915611a445148aba16e12e425385e9127611ac88782f705f622aa887c2fd216e24cc471891b108e0e7488785e321c5443e471891b05ee0be417d83db07b247a285bd0b705ee0bec1b98097114542e617b82fb012242e2880cac9072143a637893e2a17315ec1bc5015855633fa3bac2a704c61dd242fc4b9094e12d425782f905fa17e42fd886f16da217a781c2f905fa17e42fd9014923f11c4237891e91b71be42dc48d585f20bf446a8b6d1219230617c82fd11822db4463488785f20bf42fc85fb110d21f648f8b6d11b5124ea8687bc801b0034209887d1e0642e2006c41305f20bf443e840b02560034a4b86bb092621d2861d1bb0b5108fe378823ea0870f3c8574c178afe305a43ec4b9094e12d4257886f001a104c43e8c75208521f620b887ca09339049ef8f5c99bb33741f183cb20913fc60e481c5055206da689c6e703d216b242cc1ed03d6049442c400d9a26410c689841710fa104c0064d1388263fc47818d1310fa106c43a50b9883621f2006d45d001941be0f681eb20dd42de23288a2a0df04944635043882a21d27f8c4b9094e12d4257886e9ccb02641c9400d85ee0be419983310a5a0032689c46510a124662c089189a1f195436e86869a0318241294cff81f60a525efc6f723652b66094844891eb12e42538ad90be223d256cc2f715b20bec47a86a10d460dc256ccad905ee2f7c82f8b610ef6458c60682fb20de0bdc82f84b9094e17c433a93070af6422a606c23121192f7e1158ad8966f0bdc17d8d1295b30bf417b8db89217132c29a8558920b132c68049018dee0b9247fc21b1f6d23ee2c0857f12360e6446645598ab24594180417589d605d247ac2f705fa48ac85d88c387b243e2446c6490d861aa22edc46906e116a62d485db121620b44468835959e006c17b8469011e2dba416c2f905f629622d4c5db12160bdc17d8f0d105a01cc7328905106a0494461844b0b522eec480482d8bb6242c416890108c6343a416c8f51cca24142ed890b181a56ac47f854f089a20b247ac5db121611a444648e78ade2f7a3f4c4132af1176e44680970bb6153c82145db8bb6240444688fb1a6a23fc22787e915b21b6c23688e7024a230c16288f50f9a1f243e187671006121c240868302420f3421848f58bb6240444688fb1a6a23fc22787e90db6239c2fa88f509021ef43f288fc91f7) (q (ReplayFast.packedGroup 6 0x26411c81e703d6240a11ccac1013107d60538742839f1bbc96b41a3a4da46740e940198e120062046c2a10119049e14281a3050d023612e828280330064093808d04fe1982046c08d103a2292046d51f012e0a9c14086dd04b6059c0e1854f2a3e08e41358885011a07d43ff88890ed6041c3f2889726ae112c22781ce8473026425d84a902ca059c2f582e71141073e0b48167052e0a5440a86b90252125444d408d828e208c046884c8033049c00c82390566073c47242b3803205a40b282b311a20bec1358d0085f700644848099097612a40b28167120e17ac173c5df1f023be40e68f2a856707d4140c09902d205940b38f231e8e0734774427f8a5a322a11cc0190566073e00c88151115049e09380191161049e140801901320b140e5816902ca059c45f88af05ce1b743468ae910563b7c60a8f191e8e026c0a38829039e09fc3b88769024e4e9c07382390bea096445642edaa8e2192173c8bf054622ba159c81d22690a060b48167052a03ec44140198d1a05a40b38281202a02640e5801905650a0614082ed05ce2212140c281097605a42548223120217aa140c2ed04da12a425d85eb02d2320414042b3812e5022140c2ed10fe09b425484bb0bd60a0404c82b303d605a40b382fb202a1eac2ef8f808f5705a499e88f285f70bec2ef88a085670acc42285df05f50a0614088768cc312ec0b484a929650b9e0b4816504ce094c12886bb02560b9a2fbc0970b83053c97a42ed8502470445b809902ce20ac45c88bf03d605242c083a11106053c2e08bbb05da49822e0c44b089e22d407e866085db153cacd42c388ae4e220d1c1a30b810ace0b48167054a20bc80a88268503059c176427d80e6208211ec6bd025a464211bc20f1cd108d604b94d68133215c11b8099291e20dc140839d10a2210204cc8570132523c41141e588a649a204cc09910ae4e8c35e81e51162348444141e590ae026443293a302ce05940ee812d0d7a0ba49bd84bb02d212a415b85eb0e8d026611b8149016a11b442b87ab02ca059c37481e5056607b413e883b24da08f49d181dd0d9615f404c9359046a234a13ec85703ca0acc0f6816902ce3d3c13e8f1c8567214443b41e590ae08dc0f2816902ca059c9d1912b03ba1b14a6388ee85031eac0b281672256245a0f2c6e902921eac0b481ed03ca49ac936823d11d2041c487844f111e0acc48e423d889607b411e41e58f56059c14f81e511d2547c0e180730a9e486211bc5f710e508d6161816902ca059c0f686e7028e3d3c78e8ee304fe0a0411a8237244521460b28167225520fe20d9478906f17dc42b87ab10a220dc41f48518bee215c3d583a1073e244a41ece63041e39d241dd2b124d620de1cd88369073226c226889683cb05a40b38295052e04d436281e4906b115c1ad483188464e2a416c147182d20a615195a88f5702c42ca81e48bef215c9d186bd2492215c9d1816502ce077409686bd0bee1252300c7ab100d17de42b93a302ca059c0ee812d0d964d640b481350d8a0a7435e85bd08264a5422b841d112622144448897114a18042fb48259caa08647ab48218a9e535a40fc5272389207604b951e903312ec25485f0902b05a40b382af19fd1fa615d87088f370adc384c1670af6070a358c25304a21aec48a468d82ce233a17dc16914263a4a083c10705f51a2e34686b10d151c060fc829c8d6f13cc0c991fe8cbb18b431b86d48cb7127463245db87d60f6482245a99c9e0f3c726458389ce131c286450589a6131472945038d961af432344b99f5612d61188e4a895f181427f44a7a45620543f488c285ab1b7466f82d4893f13ac384448387c60f34857442987be0f741e490b487671624ac642fb82d2059c338829c85f3162417bc6f30f350bb62b981c2803718041d9400d801a0bb442a400d90aa006c29682f705f20cd42148875003614b40218825001a4acc43c400d8292003417c82fb0dca122442c83a10f820274899886b1cca0322214c01b0a5a0bdc17c84230661027604e839d249a52ea1ccc78127cd0bb6176801a87031bd4211949485fb108c9c642ed8a5a120a130c60904ad03d636d84848037006c130882d106a214200dc261003611a41cc401b84c22b3c176801b113a113444c401b85da006c07a88751026052441440f581ea218c3df87f705da098400d800d0972129c25a84af05f20bf41c088750dc221bc42f8b6d0852188c12d8867055a57aa214c5e100350e061f9850505db0bb4130c01b04c21774440426184c212e425385e905ee0bf43d390aa84c3214459b95e108ca098425c84a70bd2003417c82fb05fa0e0487c90cb06fe1094578886a87030f641c0842908be578425c84a70bd20bdc17e90b5070210a417d82f923d2140c1d78465093e238c435449f90d60be417d82fd105a2bc441d849f1245140e17c82fb05fa2444232882d11c62bc4494883d093f0e844924429966e0e0613084b9094e17a400d83810a06127c17b82fd218242d421488988a0712e425385e901ea006c17b82f905f60bf457e8b4f11ee23ac2ee91e8870312e425385e900360bdc17e8381216a127e2ee88a6870312e425385e901ea0bdc17c82fb05fa0f6c8f4838108d62bf447588ed105a238c41883a111e10e0617b84b9094e17a41ed82fb05f247a422b8381112a0ebc44c438185f2) (ReplayFast.packedGroup 6 0x1e6c40c423b897612a42f887e900321a8c02e84bb095205942f791190a5a08ec0cd883905020d3c1908b4e8503006435086a300ba0d3c1b8423b82d20a0472842358dca16b20d1c4bb0952068c2f784bb095239742f841d38dea1d0c0968bd2834701740d181d30b12563c09341d390ee208c0d4c3a110e5068e0ad88b910560e8445b415b80ba162417b8127803212ec25491cd075217aa073cd5b26a635b2064cedb11223862063c5e30bc224e202ec05d10ee027e11a890e813b14ac645405d80ba208c1cf886880bb006414f8099113e1604445809f0aa207ac04d80c700ba56b493681a30ee21da43b7872723361fac3da91bf013a21e2063c149013607ac37285810f321e4c3a787290fce46fc0e980c926aa16b404ec02b0a6e13042ae87e10e2a011a02ec89f013e15441a5888b029202640f586e508da16049338bb1018e01749309263085610b4274405d8132144419f834105e6026c0f5815b013a46d44778b5b0f7600b426084e50f6215748b887db0cb2017417a8430813b0264288814903d610ac216809d26020fe489987c128dd027617981490132026c0f586e508da160400c829f058a039c5c2946f013a13043dd802d23361d7c3e481a9024e074a073c3070dca11b404c8581058a05a40b284130aa616b48a187ef0fce17d41fb92dd2336039c11d81d28aa713048a594130fc114461a081eb0dca16048df8d1d23361f9c9aa85ad0982506a274c413060e02640f58581058a05a40b2874b0b564bbc3f785f507ee4b74073823b8476096420788d687f3052404c809b03d61b942368581058a4c04395872307f2466c3e481d304761442063c551113e027c1a59267111602640f586e50b02031c3a687ef237e4d542d684c109d10d2e1a58018818f026400c80c70697247415b88f8818f052404d81eb0e4e031c06486e50f8612249338bb100b6105404d81eb0b020d2c3f3919b237e074c9e8913b22fd0d2e0f5858126aa16b41a5913b2769154604f88490fd2209a274d3d10f021e3a04fc89f1116026400c829f013e13a40f48453107513a64198909104d027e445889f09d2052437280990aa2026c0f585810b561fbc39380c90fce466c3cb8019053e494c04f86168aa302640f5858101361b9430b888f250202640f5809b0b020524447874d03a646fc2a986e508da059428085510f321ca406480c7008600ac38c819b1035154604c81eb01361604447874d03a646fc2a885530dca11b4162815b24ce2ec4179805f005e1c649808bbb0e46113c33c87c90e1617fc2fe85108e331d9400c829f01320b140ad81a917ea195c38c87cd00ba049a447c55102921f0c39387972706031c933805b193d185e00c888f056a23e2274c099113e07ac2c0888b01361b942368019053e0b14ad692af107654ec93681a30aa619e43b4876f0f92466c3f584e9237e21e402c8617258d222e4838019056e006448a888b0576223a48ac0190576226a445c0991046026c44f81eb0b02006414f846711161b9cad692af2b52153c03987710f2e499c19e846306ed244e9dc850c84fb026404d81eb0b02006414f95ad04fa4aba3c8d5cd02524a5204fd2e52576027c9e887910e2e4ff211ac5730469242615a8018913f244c484889e9227242448749119e9e0864725490fa54e220a486c09903962ba2484c0190576241e40c81690e8d23ee22f80fd11f5240e26b85f091fb148428b84bc81f303e408b48fb829a492a47bce93043a396a47ac0af003d23ce0a49344811f023c9cc48f18d461724a3291f691df0e840a4924e91db0e7ca1e4741898e00b405f93e5158d182e2048d310c160812294c6cb0d7a1922040c08101a10ece29483b28a231d040ba450f8a22126428748eb89ea2ada474c4170bf211341d7937310251806300801a8ff3172c072400d801a1fe203ec00d00f9101e006840691cf003455648e5801a4d02471c00d18112376006899291b300345994789801a1e2246ac00d245911860068460834b00340d2438d801a0e32469c00d21f903e600680f891a30034ade48cf801a56fa466c00d2b29232e00695ca9193003495e48c7801a57a2462c00d2b3d144e00685128a3b003428e48c3801a4bea460c00d29b91636006858c917b003463348ab801a4c9a051c00d0145229e00693468b1f00342c74089801a02222c3c00d0b0d205e0068816914b00348d6411f801a047a451c00d233122860069148913b00348974899801a44c200fc00d003d12f600684bc912f46bc03848959b7e3732449c67b0ab5224610d8ee691132ebc71f488784323d520b0c45702c1207e379881e8d0f178c229868685070a0c1ba4885888a2dba440c5270c0e1084628487d82d2059465d448387be120a43cc5811a2521d60538c6890df0a7c640486b80ea30ca433c14b142d218e21095c690bf0194a74468d89761a32173c4bb05cd1c0607f870090b31bdc67348578ba22dfa42ac4d316b121460a58aec85b7051c16d4845883e2c52080c1012b65210630195b6810b02146464837810a2d0a417c08519f120a60428bbe90430214676481d810a341240ac08519691ffe0428cf28f5700340e5809924611c2612d95848d1b183462e4661899a1f8a17dc6e126690b9e3068bec85670f9cab24287815e53ea142d25928990a0e1bd845f06b50a0610c8f528473)))) (q (q (ReplayFast.packedGroup 6 0x1e3e2299102820b005c082915d08911d9646f88f68e9f0a642a083748e970a24886473f807a00e40a1472b8736253a394c0e30baa2e82261c4c3226d1c8e2738530816302c48fc471b829e03ec15581148e33075ca7047178c0e1084327470b8c2603cca1c8745003e028c081814281a30344986423981a208e236ac0d111d51976068865c8da70344af140a981a202a2030c0d100c11b1e068871a8d7f0344638468581a22e2a03ec0d100f919e60688be88cc70344aef465981a2574230bc0d12221182e068958a8bff034495b45fd81a2349a2fac0d125c1038606880e08b9b034497145bb81a2491a2d9c0d10cc516ae06891fa8abb03448d4455381a222922a8c0d122a9144606888a089d3034436a414381a2050a254ca0f082a282a23cc9d3082a275a23ac5a3165510ae06881650d1e1a5c2b391fb09790fe625685cd04b253b494d43c7a2e634fa1dac59f22d10ece01a8193252d0ec61d08a9e868718ec2f642f38e661c149fd42ed866613c429742d3894a14ba0aec4ad0bdd0506158846a82630ad413c40d185a60bcc1da823105a603440ae83c706860d74674836b172e0ecc179814102620cac1d886d305d90f1e16983f924190ece1a183f905a60f1c1d98231063a48321e3c2d305e60ed61ed8bda87670b4c1188cce86870b4c1a182f287630b4c2d94343879e0d0a176c2d305d90d0e1698d2d04622f1a176cd0704622f02169ccad05a60bb41d88bc285db0b4c21580d102ba1a8c17684df0be2172c5d142d3932a0d0c23a8b55098e10ac068815d0d460f1c5cc82ed09be17c42e58c4f05a62cba1a1c475068610ac1e380d102ba2e646568479076a324464a84a90942136c6628ca5190a2f445da83b2895311e417683b5187e10ac068815d08ea2d542638bef0d462c3430a9158876b10ac1e380d102ba2e6423a8b550686131c5f786a3195a0bb48e584df064218542f8850d0b961f446258c4f076a1c0c1d94479885603440ae83c7173232b423c83d91a1511e617f8b2088eb10ac068815d2b9e0f1a215c475045610ac1e3920107f231e41e78c7c88eb0f1c21583f9178648041e78bc685a72d541698bef08ea11e4023921f163d10ae2158bdb045631fa215c22f04622eaa1fcc3ad195a0bca1e3c42b078e31bc1188ba6878f10ac1768c3701a205741fc8ba70d46074426f93df18c50bb60f983c7043210ac5d3821903e603440ae82ed173232b459283cf178511ee4a7894b0832254a23bc63d145110c64a1825d128d10b62968b0c8857096c1fc80d102ba10ac3518cad044a083c5e18ba30b9617c426f83b0885708941148bda87f30fe4112822b18bd0fe64cb8ba6863713c418d43f789564a6a1dac21918850ece1fa917e869702ec5b542f388ee11e41768b7705e504e628d84bc81a30f541d98cad01a20fac64840d1876604e41a58cad17360cac5a48cef01a22e041b08cd306fe0c7465b40d1828211d4098847700e602ec0688965089a258a1d9c6bf0d8e112c69c813908ea315423b847514e6114c53743a9889a114453b856f14e90d2e23a847708f6299c2268a64868314b42f64139889604c409c8097022d0cfe31e85ec85f3191413c42f788a6268a17ac63b08490bce68b823117850bb65938be285a700ac01683b4858b2ac42ef8aae85031bb4984427d84621cfa11dc00723b508e6010930c8353106c4f641a393ae106c4ed410783ce2a0a073d3631a61031e42393b4813b182c076840a80bb135c31e8b0c801706a404e805d018e162408380190026002c2dc805503460a04073882b017606fc13e41a38026002c04e8055020e05a40d18747017e20aa0d4c1a9013a031c083816902ca1aec37d890d2b2608e20d4c05d05f2031a0d1c10702d230b204ec0c700ba0ecc0d4805d018e02740d18272813b027406341a980ba031c0b48165184e06a429591890b6e1bb437c854f05da28a443d886500320a7c5a6887e8353031c02e81a38df64622093c665286d03263dc87310e661cf43828ba90466244a063c823024e21ec1798127020e05a40b280c7034603240a3cc2704e5032608382f3018e068c12d88530132026c02e8019053e0b140b4816502ce21dc432886d0b021b7c0a382d308e217e43b487c90192066c021927103522f2443886550cbe21fc3c888608193041c064819501ce00ac11d41a38346098c43240c785e6049c0838019056e031c0b48c251cad0bce04c81eb10ed06a60d48876850305a47a78fab0436392a13ec1691e8508ee08380c900ba0df40b48889008e1c3c38b87030efe338c5b0823b04363d2c18f8f4884773e6418f8f90847309c454481a2819305a40b280c8824f049c11c80990136004c0b2800b0476010c02a852d0332096c13e887710ca1b9c938427f8dea492213ec877074221cc37a9249109908ee0b288530a5a066a073c16901cd049e0938852834705a40adcf6f1c82086c7a241078032026425d84a9020e056c11c823b03d6068c45c423b8472006425d84a91056068e15b85eb024f09b413f410780ba068c2c48107024e0ecc02e41078346041c37d805d0b1216ec2c48527024d041e02e81a3105622c42ec8019053e12ec254823b0bd622fc37986dd2b521dac3f291530a9e1a1432a8657116a041c457423b80321a8434d91528347068c11d8281117220ac13e88b08503) (q (ReplayFast.packedGroup 6 0x3852456c8ad04ba22c2548c0630661295e52f82a114ad2a2e5458ab1155e28645484edb84da0af2754cedb1d513c0e61d8e8b04323f52774d4e1001e532a48fc1b3123e00522a6c5870a993b6e9598ecb832a534a759c019119a18f4908406b80d606da650c01d19412e6e90b8b9b244d2cce45291af1665297652e8a3e9d5339a413a4e7b91320ffc02044878db6124c2434e698a4e4aca732c6070b6938ae0bb92289c4b034ca5783b304ae094435d86cb09de223c0b491290ac5385680d8df9a7be39e25cbcb9709d137dea79820082c74b6c0b14dbf8dda1aaa2b1c2cb0b62158c28e8b210bea09626b4c5c901c935762c5956c9a7b232c612868f09d134d614682029a5b147c25e4d27884a11ac1dc8b6c923b2474744408fa35e023a691d11b117e3d6a68ec6592615345e36286aa9a2754141fc83c49a17172c12c4d0787de0f6c82e4c338d8630ca385c2cb0e1519c69c783c30ce134160b681870b5701d42d54cff984e4d8c5b640e781ce309a67ecf191eee3b7c7b9805f1ee933e60fd826e99e70c9427e923314fe12f45c0c3b708d52aae0c281f9003d0c6618b8319163d0ea65c083a908a62aaa677c13300e22272324c60916e61922676c3c3094d33a614d80ff109a0a5a673c2cb113a007c0a180df04b1337e1188fbe99a7114c5234b81875229ba307c60f1701333e2c59574998b0b240a14cbb9e2e3d8c76e8f6100be3d7a539c44d14e5142618084e50a1132de2509236996b01b4230835a996752345144cad9c4a3aa4759805f8a72017c1bf94151a7d2ef616584bd164217d4a58449f85e2127a1d3c37f177a34f41d34ca5939e327e13189da992b1bb43544c939c8608c47c04c919c861fa47ad4abf8a722afa646ca1913ed322e12a8c810d761b2c8944c85899a557a640cb2104a931fe85190aa98fb04b407c4b338bea2cca63cc13b0abe078a638c0631a621ada637c457254531a61db8c7298cf0dd41bd8c6588ae2f3a631cb2104b1317e0a7928a984330844f6454d8a9a12f230bc617032d31766988a2898af354465092788cdf19bc33588fc98ab17f48c74c518fe609e2627c4cf09a652a476c4b77853a19ac5bb45eb8cb217aa625c25f136906a60d489e88c2f13cc30b4c47865a0dd253cc1d7032d29c653c844f14e1310e36586bd0c9530fe27895e4986f1b3409e840e986715343c44c2f8cd60a7260bc6c3182d309646586469843097c4ef4c178a9a2c82338c6712869305637b8716981f19649ae4c0984da067a5facc5722b52fbe1368a3697db4f5c0cd4be9884a0ce25f1c267033d2f6e0a6811697a71b0c1468258978f16ac30b469da7ea081234ac6950d392f0e59084e897830b340ef878700722ea25dfc039031524de00789369777511c7404bb58b4e02fc4bc4baf84de32c2576caed1cfd2eae37585fe975316ac0c54ba79cea39c41bf8e729747460404e4ba197423a7c1f68ea497430fac1f78ed297370fbc90b453d8a7a19ac25e4937800a24da5cbcc2f0c1e12f25c5c2191fc5209e41394911d9d2e0618b84fe91e7052447986b518d92b8e2288ae285ef113417b4b7fa55a0a745bbc66f09792d6e956829d0ce20efa5acccb30a1d2d5605c8048969b2364a5e4b4986ea117c5e74b43886a2f3a59dc3d907de3852070c0e123e11a7634e84e8966f0a641b84b338cc60392597cb2f07d60fb48114b2fa03a0fbc82a4b278b4e50aa592d05507b64112590c6110c1a12f258fc8d908c2111a58ac54709d12bb610c8fcc95d318bc31c84e88117022c00f4acf9cde0fac73d4ac181ca1eaa55bc0b91b912ab605c8894953f09cc09fc6330c8613a206bc12f027e035a059c06901652a0e1f283eb210d155e2ab87d4946f232c3244a1785c60b9409692d0942702fc8c64405866a101419d499d933a37e24d1c0190dda2314354499d817a02e46cc499788420a124cac16d00ea17d412786c70979264e363932e92c705b403a8143113a185a49cc6eb0d5124de00888d29267132c6108300821f1b0c35c86488217043c0858142925f0fcc212492d8322486a495c22f1d0124a62d38ad0924b08c480849238b4e327248fc1ff09792476118907c9237232c2a949198d2e196248bc4e5121d245632c84bc92273a1c1bf8e84921f1314623490d82a60352484c24327ad241ea5b88bc91f308a474948898dda17b21ccc4c5158e0dfc1cc87d090f321e444448f7806251fa0fbc4df03ed23ae8ec93f091af43bc2d08fa4917f08941148e569173236442448b7844a392a45ac4b3040522be2308444914b04bc09f80d49143021c1bb806f0389227e46c8440912308941148ece911f1aec36585b8911704240a1487f844a510243dd4e3146d21e61188c2490ef303c5e8449ba05a3a046fb837f093521ce8b1878490db168c05e8bd12be20eaa24dc871093621b2438c0bd28a22ff2436c0bd00b62cec5fe48699132102a432c359003d21862cb85f490a714d4595484d8bea0812424c54706b5211e340855a90770d542a6483991b2111a419ce4f04323d42415d10d24fe2dda081c103003d209e11882191ff9208e11282191f8d206e1108e4090331fa41158f5a8fd3087c1068f468fcf08641128fc88f9b3ae410c8fee8f9303548d780e501451ed608187b181fe007a3cdc7050a1d1e66248848f02564e5a3c8c0eb01c9) (ReplayFast.packedGroup 6 0x182436350c39f0a4f7c7254bfb8956138494d427780aa00d4019800b04ee2fec861515587de0fac8844bc385962f0a8a6c6cb2171452e3038435081145261e78f869947328c9b55143a6c60cc2816c1af205914267b68f5d1ec63dac7af84cb0b3e14223a7c4ab09461d3a89dcc6503892196628879110c944de14189c2a26b3db47b18f6b1ebe301c720513186f62d8c0508c6ea25f3db47b1859f1ed544a6ab58a30a24b181cada948d295e08ea890c6c30d72191a887d10f27d503b6207840901da294a88fd4af272e46ca88dc0a31219445e7da8fb31f2a3e8c6038e4ea22345cc671510f95ee2f3a5a1c37516860dea169c4ad05a543f61e890f8a1df273415189dca1cb175c47350dd898e514a86dcf5d07b23d92726ce4507b239320b7cf4902dd433637a83310b7a18ac47e812f0d8d074e37a8037064e32c4327848f179a0d8c0e950cb862e11e21efd5b107be3e241f48fb0a18725b42c790b984763fcc469896ca16f11ac1b18101112d34f63758d3ca16b059c07193c9215f06c400f43df87c60f7c7c54c1f870a3e8a60dc3e107ce3eea5fccbf91836017c60f50a388f23762534c1a31bb11c26384953d1ed618647b748eda3e2129a1d8ca6912ce0e7453a4385a87e0e14a1f88ed076142762c68396a12b163c0f14437887a10dc1b950878d96556ca578256a0fb43141f690bca0ef309c212506f876e2a8282ac321034638ae825902709ca38aa822d3ad006a4eac05281e0a05b060c25e501584a618342f44ff3801248127f7d08d07da421a7f5c4bd0b2613fa7f1d3631fbb13f41424c5d864231727eccf79045e3eda7e6c22b04323f62443c8871ca53f2675a82191fd5184646d800b11921834308851d27253f1e1128231157e18fc6574f7584d253e27b9d49f08493d5e0958114885715d421546878db61a1a006cf490019069600c81a49eab065417c4c71832631c2483c5af120d0fe62ea83f88103028404048e5a7462392471c4a311c5233e46888ce914f3d2445348179e92205a69ac5d31a69040633481009e93523c0054f4380a20134029800b003d16ae0b685aa89f313e4ada4c0181f63002757c8db1d5d3cfe0f695ac8eb71d6c6984f35898a2cf2635c2a518d53cce30994388c1714ec30548c382d2230a78fce4104623dba716d14526c532be7cf91eb27ce3c82547ca8f195d24de71693df126d3c461b18f0f91722212058c57301613c0679f90cd1e1e439402f90dc999f3e5478f8fa31f36017c7724abf9c82374c7ae8f5f1ec63c5c7b08059157d247e7ad822b1c8122c600f82ef81fe247a058c5b711b6002c0588281199e161497e832d064e0cbc293888f05de008402a800f0066523478081c3056e2fcc13c8a89155222c2780c8db001616dc28f82810b0e161497e8527111e565c0dc93f32422172c12c885f1e6a09dc54481291c2a3bae24b8a2885df07140e482b105de476ca704e2d9e664274780909500be4292712c3e5079e4062656c2191dd524de71c8cad1d711db67238e491c32392c02f8e2c8a9b391410c8f48816f236c005854c816316dc293893704ea02dc3f985850df616dc19791a7126e02c41d9832d064e149c44788db17964644154812b05de103c02a800f036e33745148e1518423c443b693df283d1db674e90a50eda3cca66eca292a8920d672082191e8902de49b85b7065a0c9c1978527111e236c0058277151202dc0108055001e0044a468e15106a57d422b83c10bda337241ac5b7065e0c9c19689370a4e09dc5448e1511b6002c05b8021111e01540078cb2827b28a47b340b78b6e24dc196832f038a02dc37c95f522a616e42c2837500de20d205bc5b7065e0cb429382771512385451485b7065a0c9c197888f11b6103c2048133025604ec09e80d123f2001c1ba80b706f524de2db80b107660cb4197851f0a2a223c46d800b126e1bec3f985850b0e53e471281c5294e008402a8011280e2e4499784a69c4b161416588db1c4a4b7c0e4812910be07ec9f94e2585520b74177806b01a124de2db80b10a4e09e42db82cb07660cb428f8515111e236c1298257026604ac11c80d1038a548c177874f89661d3a058c5b7065a0c9c46d858b163202c449b8055004207240e281ab035e001c14182bc9ad33e441188e44955f21fc9ce4a778b9635a246dd2b30ae6534c196809114ee4e6c37c915311b62d8c050953508ae31ca53bc573155d297e53b82a714bd2abe2db8527155d320612a94a311392abe0488aae98a332040b28250975b3a2c84490770a623de244bc01f0146225a557d4d30ae6389455794af175a223c12c8ccf18a20952795c1c52a4606da5d6ce6917593c361ea83eb21692eb60488bac9d970c8c53f4bad9d962eb42b98e25155e52bc069888f0b6e095c66783b30502497494e94fe9d9715cc55782432452389413c86fb02a646cc1548f0d03892ef62d785b109e62ef2715d03920963d9c2988e789c4b15cc2db8ecb0ae63892464d4a3119138960488aaf0b6e38ac7124aafa54e2aba501d3eb14053236331840c946b28cc5008c8d14692d165a28a0e9e47283c12e89f69e3b0ac40db491f8032247c14d4f1981be050a557c091155e534a754cbfd25d245aa557cea9175a2abc7348a889e1b52bca6c85b8955f15cc9598ea90a4e0cbc1968327111e52bc20788b19452))) (q (ReplayFast.packedGroup 6 0x29640dd887509c20da47808453154a0e6c55a44e19e123ae470590c91e7600bc5b841f5814a13846249095119607d2223c0b100060f1c0068321065a0174a5795b5004646bc01a83690eb21c0494d84ad16e64484326844704860efc3c88bafa72256223c8c16f235e06ec3c888968e030f1c0068321065a008c05884dd00061d6402e94af2b6a11e40b7929d0ca60704aad87008eb347fc13784ad16e61932380c035115607040d694af205a2ccc0fe82e70c72209a329c0a5006a06ec15e8787208a225c362870080bb0f1c30a800d06420cb4001805d248634349d5865280bb0174006832d078e1d645d4c6eb039223fc1bb86a30c9a140c8bf4907806a556c40448ff8d264482404c5ff17511d6600194af078e003419095b5065a18542c1805d000600340e281c90d1252bc1e383212b6a0cb49d5929b060612b42f8864d04864492344d29d03560af202ec003295e0f1c00683212b6a0cb430a805d248634349d5858388f2160a02ec57b001a000c1e38321065a185402e865390ea160e7d18f9b1dca3ecc7278f951a7e44fc2c1405d80ba003400194af078e0c84ada832d25364eac2568b730c9a090c23c8e4f11fe3d4202ec00d09ba0cb41e38003295e3d2405284e111960174624909503eb140c6858bae80bb003426e800309c222941e3832d1e9201741b480a501aa053401191af006a07d4aad8503175e163c44b81f70b961e420fad26f255606ec3978f7907c23dea02ec8410b1e34f2006c3750162000c02e81f5114a0f1cae0860b06e6112c37b815305d20adc1549243053e18c412d8c3d0a9e52bc00680632b6a296428b859709d2194c4ee89d90db21a24404875913a62734a6689ca83eb07d4058800d02de0174001806314b2012c027890717f73124ab44907920e22f494e93cb06e615ec85741f5816200340b7805d09aa000c01a8bfb076613cc05284bd01aa013c0a681f52ab6070444b92ad19e715ec15e41f5800601741d984d5016213cc0278bfb001a05bc25e86b7006a1e3c1e3405d9522003600681f519e60172857c1ad003e04042354cf3878e000c0fa8875a95e1f36ada847883eb0c9c00683c70c2a07d47c48ee5262e3eca0fac33106ea0dcc1e38003235e07d443a92870d8a140c34f8b57289507d600183c7006e003402781f50f9a432c5b44ab395a227441cd89d6926f06ec46194df28111f361b994af19722d5c32685030c8e312437b826f10fa1d1479990af112d07d636581f517991c2e98e8b60801b000c38583b3014a1adc27983c7006a013c290837506e600342bd878f0766029406a814d006a0594aad90b68f1f52bc93788ab035a2ccc32082e68e170cc41e3800302ca229401a804f224e4d8c052807d295e0c9c8a284fd24ca1824206837506e62fec5ab8b870af233ca1e3c3c70e16068c058832d13ae2764882857b06d217b44ee85e30f1d1c2e0588003078e018c3e683310e160b4ca578375244a13bc2bd935d1566467413a893703762c3a8ced5e5219b33b49c24ab3a95e09e470a825715111c2e19894af0e160dd2551d3df21491f3605887cd243613541ba47cd95220f1e00183c7064229640d18f9b1f463e541bf89d08e174894af28a28878f068caa242f18e16057e0b48c2680bb3e8c7278f891f2a3e6c77283c716c1000e058805d15461f34011805511ee00d4014805d00c60cb400580b1219a0e148738f091d72382c86490d502be1ee4178805b00061cc23e6c05d01621f34551d1a717291f3602e80630662002c0588aa30a42145c1ba83730af615ac47388cb156618f431a8b570b8e172c2048ad912da11e43e68b81a28a0e1256ccd2123222b642354ab380162a8c02e8063066214841ba80b10a2e4674473857b06e63fcc8d486f7156634845c091ad072604b417481bb08f224da8d6c00b06ea15ac46583730af646a437b864b1a420b1c473846b11b21574a5b92cf04020e143a3472b92a21cac4a451aba59e52da5c0cb810f6546a64b691991a6256d4137813b1886078a8cec37500ba018c1988aa3001602c435b8ab317294666676912588f2209a7bac39307224dac096813b29b1339637b86091ee92ace30486f704d233948ac864b0b9623f2551c05d00c60cc47f9800b01620b4c1ba84d5244a486c277857b1546103c09d909517b12a8e169935d11d9017600580b100ba0cb4011805511ee44948d387092b221bd4097918b09be2aa44fd85f11196172c32c9407175d1c268d38279155217b4384897b15662a8c1cf8aaea24b0174011805511ee0c8400580b1183e43360d1912508f138b623c8c1e80bb01741ba48458a92151457447e9aa462e420e9d02d26c5017600580b100ba074c19884d5108a564428b86f5025604b4097848f0726553c866862b0c7a2d5c25985cb0a22314435b81dd0376436c3f485a8908b135416985ef2a9d074e02e91a7064e553c8cc95910dea04ac2478b570d3e21140e9862f04de2dcc25685cb16d238b412c5199a77a0dca8c5d4750dea1934890917f8bfe09ba02ed17f0662462c725857b0462089410c8fab1ec601747a7518b86e645fc19884d5001602c42b5918b119623f4aa7863d16ae172c20484790fce393a8c7cabf0376247a8c5c4d5294246261c88384a2ff430c058838522e70c448b8c4792a8945960588384a2bb28a4abb51598596) (q (ReplayFast.packedGroup 6 0x276416286f70c7e09a42bd81050e8d0b162a7857b0bda1a141628689a1564f7c76046858896104c3728e5f0f7e1ef43fb87e50896104c4ed948713b916ee001832b06ea000c195800d065e028c2dd8423271247048e586a508ca2a0449e80bd1c124f7c6e645bb8162000c006832f0146018c2dd83848ca7301452245bb87221af4690936b0f51028e05188b7001a028c12d8003065616ecae08b0f06e6472c45f45bb801a028c12d8003064a08f41759164847b0e4c11e83908147028c7b1800306563e147d384c506021ddc39e83251f2616ec13a863f097116ee72582330b7605d477145bb8486159e10c8f4e8147000c19583750ace0034001832b064a028c2dd46498462391a2ddcb0f03762afa051c567001a054c9218003064a0cac05186f7187a18fc17493ab03761db46b48b610eee1e047e340a384ea00342b3890d2486013c001832506560dcc9de8373230a35a418087770f02028c0dd86a5150232ba051c0a1003221e405181f92811023e192890d009e006404792f71a4e028a2b3c00306560dd400183250656463c00680030ace4e248e084230d4a000c1958325277a16ec1c8936b2aea14122ddca8123d627422b3c00306560c9400680b1070a0e4c1c8936b06e604b435e957505d22e64282c1bb088f46143b68d6906021ddc3c08231195d05561178e56820b4604547820081ab213443c400d80060cbc001832b06ea0414652800304b602c4006816f01aa2e52082c15500060cac2238105078f405c81e92c51ce9041622380b1001a05bc001850508460f1c06ac3730af615e4ab4804f0096108c05280d5253a0774857909481ab013c02594af235e108c05280d5029a11ac329810523fe411425681ab16fa54ba082c42308420b441e181050892040435c86488a0b111c058800d02de018c0018505083a2e54a57804f14b22d8c05280a30af60dcc22b85ed091636cc1df94b71665141622380b1001a018c1e3857b0bda14142b391811b65159e5fb853317e213942d3890e8a0b000c212804f009602c4006816f00c6184c5b69161140a15eca8280e30dfe460c8438896888f09e4001864304de456421184210c6602c4006816f00c6111c5ca94af0096013c1b98505000609e431f94c104dd111e13c80030c8609bc8ac8423084218cc058800d02de018c1e394af0096013c1b984470a0b09641e1857b0af204140fe84bd095e164cab441058596007c051810500fa11aa223c0b1000600341e382790c7e0dcc321826f22b20b2c12184470a66215c9ef9552888f018c52c864302de04fc48385ab0b2e070494e857b0ca50f1e5c0896c801b000c197800d02ab4504001400d80060cac00681550dd6111c12d83c70a52043c5d585670aea22b451b44e199be394a223c003064a463c001800d084218fc1a3d209078621e20aac347235e229400680030162108c1928a5906e6055431b862d09b609244fd8b73095a12ec2e3851108924a742354155868e000c1928a59001a108c210815504b652bc05884b924120f0c213c2d1156505561a3804f001a000c210804b114a02d40aa86430c7e52bc137887d0c6646bcab8920910ae0f0c09f8259237a241c0a681c1112e2d6c15e43478af60d1a1e3c69f06e50d1e001800d08460d1c12d83c716e6172c21388231c95109e12d8003064a02c41c2839307224dac09d8b7515a2275c1d0893e878f02c4006800308460c941a3825b0a52462425c43478006003419284211fe60f1c7ae8f631ba63d847af85050602016c1bf87770f020d1c21383c121b50f1e001800d064a108c21080b10c6618fc13784b9070a0e4c1c8936b027655d412c83c32411003613c8ca51eba39046e98f6100b62d843bf8721001a0f1c05a8076878f09e46528e411eba3d8c5b087770f021c0c6e98f6100b6304c0018ff3064a3d7c55f837f1a7e0d1c76e84272ab60f1c377868521b50f1e13c8ca51ec63d747b58e4116c21ddc3818f5f09ca3d841bf892f061100366528279001a02d40aacf5d1c82374c7b0805b0e15003613c8003064a0554006839307224dac09d8b751512463a0aac0031fe610742f6837308ae01761e09208801b09e405885ed070a392c7d582271ec5000e00188a5235e52bc006815516c64dfcaa8838f234e16ec05080a50d761bbc02e83c7188e018c05882790662008c0e482bd088e095c69943c7800600349bf86bb295e0174031840f0dde2c2c1c780b1078e0cb4169935d08ae0efc25343c78006003402e806316160da4198405d80ba311c02e8003001a0e3c8d3827926fe1bbc35d8b63014a02848d788a502aa16ecaa894af078e0c8401194ff088e095c5449134888f05949d58aab04a90f1e1ba805d801a000c9bf86ef071e02c402e832d05a64d74aa7405d800600345858369001a000c1c7937f234e09e435d94af00ba095c544904880bb000c0068b63014a450a006c3c700062294006844706420cb4a5795b500ba490c68681c52b8224340508ff1108a1bdc0a982e905525364369912480bb111c1e3800d065a2ea4223805d000602c40e281c90d1255a2223c003078e0034011832d088e2f5437b815305d20ad42b588830dee1374a5791af223630940fb87f916e5111e2bd80b100060f1c0068321065a017426e816f295e46bc22381f509c20da45d744e1a95e13740b781f51166) (ReplayFast.packedGroup 6 0x3fcc03e800322ca041431f832b08420d3c02e410580fa041402b807d04d24594651823b00060d6419083f886b345943d08330820b18f4380407d80ae0b1c001827500fa018c1ac91af295e013c0a9890d17ce0284082843727121bf40b0884906b631cc27484b3096e091c5ce87c8886f000c031804f058e52bc8d7815317ce04140588437065e0cb41698a2926161a1667688268ce70fbc76744378006018c02782c7295e46bc0a98be7020a1094031800301620cc462e835f1a750d6603e8359065a10da2e0c3c1094d10de031827501620cbc6988ff3086d12fe15a85c0886f0b4c8f8930b094d0d6603e806300ae000c1fb936b086e4e248e082a927d60d6221bc07d07ee015c13a800300c64dac1a783511fe608ec00584371fe215e459084b1884a03cc342443780c64dac11d800306620fe6011805500620e5c2a1835f1fe10fde02b83b5800645949c48c6506b30d8c0e242f18ec20d6a03ec07d064e0cbc13a8d3100ae02c419791a705a6055e514930b2aed01f602b815700fa057e053890c80fb01f4192815726d6015c001823b02be4e241a883631fe1057e7f9815700fa0c9413a8003069e109407986130d09055e03e8325065609d402b82c70006057c9c491c10dfa055ca398b9905e252bc027890d01420d8c22b8c6f109231cc25984b709d20efc12387c885e3015c9c480031fe60b14904415f80fa0c9413a8057000602c41c2804f084a041648680a1248652bc3098411020a446c0b2815e820b0ee4071835b07ee309a03ec27500ae000c8d3807d020a09ee8d383210622337203ed1a7000602c41c2924302a62434050807d020b068c1988fb31f2a0d7c13d8e4e80fb013c02594af016a000c190936305e22da42589385003e07e49f58a6880af09e41378609000602c402b83270a4201f4a57804b009e21f43ac407d80ae09bc7aa832d04f218f400180b1020a553a02bc27904de000c058805700c6041403e936b2ad101f613c945d009e012ca5791af016205bc031826f0596096c0018359082618fc1958421076a005c050835700de0f0403e83a906f6071c225829f147e4fa44eb43a986c615ec8588b9b0b4e0ea21dac27904de0b2c2a3832b28ba013c025806306b6007c13c863f0c86104c137825b11f610dc12181fd03f20ed41bd81270896275c15e8a5d27d233c454c43b591ce56242c984ae86b334c4198835f03eb11e469d410580c608ec4b6936b0f21015e13c826f0c12000c33994af0096013c43e805706a6007c082863f06560c94579936b2aea09640719208820b19cca57827900ae0e94001945d0f421ea202bc27904de000c02b863f06561084082801706ae0172082c32b0c7e190c36a83b52ae1015e13c867328ba09bca5780b50006015c31c8105002e0d5c0378dd908f234ac65c4105a95e21f4a2e804f0096000c00f86d503ea0414198835f08f23ecc7278f9504f7301c7da4105a95e21f4027804b003e000c36a81f5235e0b2c19080a3020a0dea0fac3b91971015e13782790ce652bc43e945d009e012c05a80030a06215c00f806f24de428c037835900ae21f405a95b519720c5c79980e706420fe4997827b097e239c0fa485784de09e433994af28ba000c42b87a9064248cc5b4938510c3038c2534857ab6a0c84aa7467384f209bc00180b104763fcc3c8834f0ce618fc195842100b919ce13c826f000602c411d8791069e0d447f986090596215cac8918b0dea123c554812b025a0d8c1ae833107122ba432c867290af000c13c826f016208ec3c887a11a621ea6198835f08f2445a3d0c32122e51e461c284230dea123c22b86d48eb31e44385c04f009652bc8d785170c7a190430482cb0e1602841ac806f00fa23f43ac83b3048649bc36280c1053a33cc0e0479195e64dac6a1858d0766007c3c0c1fd04b11d6616593cb10c20962385c5170a42182400f86d511720d5447e83bd0f411c06196954e886f190c304825901ca10d421b83bd06f616ac47346d5909231cc2ff4685a6d6344c20846738ce61fa412c92a926c516ee5e781c48a8f150c2a3813e876b10d490442c5886a0f020fac1f50602375c7c78f1b0a6e23aa0fac77f0ef61c848b180771bba377c1da8dce820b21f430482cb0a7e0d8c26d84f917b6041412c81f50b961164ac386d51a7a24dc5018bd30381041627e923308b20e2432c40a386623304932843b0da9023e5a181c4801b196422c4003811e000c00681050656028cae08b0f06e6472c55740a3811e0034001832b0146108c9c491c123961a12051c08f001a0414001832b01620dd41b989d90ffa096c5ef82c4811f02c4001800d065e028c031810514b2023c12d82eb1a4a16ea047c0b10006003419780a30656023c6928a450b4e2a6a047c003065602c4006832f0146023c21193892382472c2318a8113b2169c86293df1dad023e0588003001a0cbc0518105009e0cac1b98bd5011e1bdc61e8bdf2b4611ac1548883148a446c2d38101040618fc5f8408f8162000c006832f0146018c0828a5906560dcc13a808f056a16ee5228a4307362742082c003065616ec082800d04b60bac1ba837310fe1a7c2f68b5716e61bdc2e38ad8820b16ec001832b065e0f1c2dd8003065600340828423271247045cc93890d0b118c5408688820b16ec7f98003065602c4006837506e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17405180b1194a108c21094af00ae22fc3168ab304aa0f0c14140a589b607fc05280171566060c173845882af170465240a59e92029400f835700de0f0493793cb0b1e07842e588648147017402b80b5014504f61628dd281473d747b58f351ba501760068ff300ae0c94051837d016201749b5815708421854001813d0a120d3c1c5c3c105070894726413d9fe60c941be81570842002c29f813d069e0d8c1e088bf03fe09ec2c884ae84f722fc26d84bd0b9615349ef91f483ff4eb494d84ad08562dca09ec13d253612b448f93191e3d055e6528f5d1ba63dac7af84c506021ddc3bf87030e421f140008078814702c45ca800d0162028c211838480970d8c0258f5c8147015c6528f5d1fe6000c1ef836300970fac7b4400d801a018c02591a70162028c0af936b13b2035649f83a11789028e06a800d0096015c05880a32b8243a491c94af00c6015c9f186bb081e57048d38a290d09050614c81c481ab2a44006c04b234e015c06a800d0dee464409583a522e1003602b804b01aa057c006832726d608ec001807d01620b4c0af83270016469c91288bd072e04b409d82e3187e47348ae400d81aa012c00183310716243411d800d02823434651807c82830cc4025827b01a90036025800301aa0cc41c5890d00160c4c1c482c700ae050437b800d0c990506198804b0006035418891a706c628a47d883eb1f11035602591a700ae02c405194af2b824f8c35d80d5064e0b4c207815681ab012c05180570006490c58783f72b8202d48d38a688147012c8d39164811f0b4c985404b81462294a5791af011e2f9c0a692750006012c06a806326d60d3c1bd81c5039205049f54153880e11aa025c0a3009e012ca5791af011e015c00180b101aa018c0b78af3066222f436586bd0b220b4c1a9864b19321fe400f40d58146023ca579275014e49ec8b8408f81aa028c001808f02a610d40a9837b00c60cc465294af009e012c058816f000623f40e2806f179e2d0c00f828308ba2be40ff94fe82a7018c1988ca528ba013c02580b102de52bc02b80030a7e23f40a985cb084d054e0588c4317f60ecc3c786b6811f028c06a80630662054c047945d295e56d402b8394811f028c02b80b115f6385489880d5014652bc5148063011e102a0a9c0d500c60cc405880a300ae000c0a994af00c656d4a2e839588f238520a9c4d5295e489490d94a1187e312470a89e506c62c2a06ac0a3295e02d402b80030162012c25b945d01aa054c1bd8395064e56d48b844358a9607121cac3310c9a2f342da839514fe17021caca53086a005c1ca41539eba3db4482807b1ba5035605184b728ba012ca578057000602c406a8547064e56d40a94547866219345e685b50a8e48cc2e0c2611565151e1248cb881ab3d9c06a8f5c896f028c02b8003194a3d9c7ae80d51eda46c43bf87211eba374c05a93f11e2e2d0c1e58f64858b4fc478b40d586c612da051c057000602c40058ff301aa0df402e82c5064e4dac1d9813d194a14840519591223204b41cb8c430b1a172c52985a901db4f7c2a640a380ae02c406a805d01460b14193936b076655141be813d194a1484005800306a20dec465843b01da11e2162c0a30162035402e8ff300ae000c198838906220b141ef91d50c9a564437a9119025e17fc529884d106a2b4488a820d0b510f7e6528f1f0fd220d2162c37b058a436c0a9c479044a393a051c0b101aa01741be805700060d8c051832726d60ecc09e8ca52232000c005837d01620174193936b076604f4652851702a63264498917082a70df4058805d064e4dac1d988bf027b3d747208f5f1dba44445b040a38006015c06a83630162017419883130622028c005813d0c9a11642e584792a86153209ecca50279035611d80030162054c06a896d07be0dec0e2854b179e06ac141845d29fd0f7e058896d000613541b19165091e124435e86f5025a486c0f140d582a63fcc11d8057000602c41ef91651552151c1bd95910dea31bc22b812f0a8627ec36a80d48a8f3294169930b1e3d0f7e0a9800304760d8cad7853f0016015c1ef85470a2e23f464c84070b962c249c782bd103216a22a3cca51ece3d7425bc3dd1ed1054e11d8057000602c4198806302a60e141bd8aa918de27ecaa7443b917e3c7a0a9c363070a028e2478aa90dea32942f68f1e80fb07142a58ff080bb018c9b5896c80af015c1638003016201f437b826900ba028c21d86450c7e10842a3890d01420b1ca5791af02a62f9c1ad924305d20fdc0e283630ce24d4447d86528877000c02b807d0dee18a402e81530146018c92182e907ee52bcada843b0c7a0cb48cc443b886e0cc2051c05d00ae243405082c7295e46bc0a98be7000601f437b924304d20ba41fb80a30a8e0d6c210863f038a0d8c338935110f1028e050804b000602c4051843786be07121fbc2a927d5028ea5791af17ce028c31e86310a2e0d64757835b0aba10ec1ef40a386622f34323835906b60ea498c837b014610d465c43a9a96e19621acc5431629017602b807d0c5209a437b82c7000608ec7f9805d06b2191431f832b0842151c1fb8ca31a420d3c1e083a91fe10fe6163884d040246ac102435980ae01f4314805d00c63fcc11d826900060fdc6518351069e3fc41af83310c7a17044989505020b209c1f2853280bb) (ReplayFast.packedGroup 6 0xb7c11c804f016200d401881dd006e0e540188035006e501c3658397078e0d949c4838512210f1e3b685ed076b4f7c5b34395840e2fac25684b32a72165a1c7c0030042015401a8037046609e46528f6b1eba3b747af84c506021ddc39e8174871728a4212883287072264206832508210d5e06d8f1885a3167c7b642c59f323b9c790805f1f3d0a0e1b883970e9109ee001802100aa00d4019823b04ae18448a641e197360fb478641838dea2e220b7c27904de1bd4304864682c35004358415fa0263ca44c88ef082af272c12e89ce827b39f410c8fca81d33adc10e8e6081bf1a4c2f840d5a4fe4432050c6491f3101f6a7585cb01be036c662820280f308c4727405d84560032027c2c705ba0aa4445404b99b20af2006c2191e8d000e025832b0162012c006805d295e000c1ae8b0b009e0c841968d3b0f9a068a02ec00d009e012c011832d000602c4005823b1fe60154195803500620c0c02e91a700fa42544ec8d5108f2441202ec00d00af02c45ca400d801a0cac025400d8096000c1ae800d009e3ea402b8e4b06420cb47d384c71f2613947d18b0b17a2068c39986150fa5015e7258321065a3e9c2638f9309ca008c02a832b006a3e8c7718bd10e621ccc39e870502ea2e0c286823301d23d8a027c04b06be000a025c04b009e2434050924300f2015a025c003009e012c03c823b027a01f419791a700c6003402e80d502ae057c25184b30a96205a0afc37b06b611e48a581a282af469c6388478827b012c03c800d016204f40a6cd1913b104f603193df1d7a4eec05ac9171d4d01e603c800d00060d8c09e80a3844a3a6203cc003001a01e41b180a3202e0f1c19780b48147013c001890d0142057cad7816106c6028c027924307660cbc0258063001a000c05a90931d32429477e8183039a3cc41fb911f17be28a205ad3df1d760f7475c40a3816a003405190a71d3243746ff40a3816a4f7c75e8f351b8d01e6001853f009e003400580791cea0f1c11890411046053405188fd2a5501e603c816f0162013c26a8157065e469c0258063001a000c85290931d323bf40c181cb039a3cc41fb822b20b5060e01784eb130a51ec26883f308ee42aa0b7c32f001a4f7c66641578d6e09a490d40798096018c027800d000601e40ab90a721263a6426387b909ca1ccc38285770a15055e001800d06c604f203cc0630662104c167833d03960d8c9c4813d214e424c74c8dff098e07bc3dc94530b4a167439887390e061c7c03c80010f8a0e0c4eb413da7be0fac75d405780fa000a027c04f065e015c65280b1001a012c5ca94af00c656d41c7847901ab2a8c75c404f80ae012c0068063194a185406a8e991d7a3a9c262804e80af003402b813c829b2abc2e5882280af015c006814d000602c4025816f172a09bc031870b26d64a1cac4414d84f204f680b93df1ce9015e0258063001a0f1c13c861500ae18fc09e8e991d7a3a9c42a804f809e0c0209ec063001a03569ef90a7150a424a02bca910095013e3bc84e50e0a4772025d0c3001b003402b8003009e012c09e8057001a012c4528157295e0c84196818301a9012e006832100ae000c058823b00960bac1c2835f00bb4dac03e404f801a000c027805d24ea0d7c89d832b1615017602794af001a0174195800d06420cb402b95b508f238aa02ec00d06560034196805720a9013e027800d06420cb402b800301620cac715835f223a25e405e835d07c237ca027c00d06420cb402b804f00ba055c0a6815f03072bcc65286cb0d7a4eba0abc2eb28ba32920a6c05d009e52bc452800d00ae000c06a813da4862c3c1fb843681ab0cb40588ca502ae00d41958303196219348ea88090dd617c425685cb05a247fa02ec00d06420cb402b800306be44d2027c00d00460c841968057000602c402a832b00620d7c89a911700960bac0d1838519620e5a025c00d00ae0c84196802300aa00c419580b1194a2764658839713a20e7c49f400d801a0cbc027804b121a0284921800300fa46bc001836317b626c2025c04b009e018c02b82eb01620e149b58d2501aa2912025c057009e012c006815f064a01749b5823b00060d3c03e8ff3027a1bdc38b838a827b22fc2f680a38d4257aa02ed36b06fa3d747b58f5f098a0c043bb870319c63b7494d93ab2aea12842558397025a04ec8c8919318a21bc45868f1e8097013c02583b500ae43a4ae085ed117d012e027805700063d747b584c506021dfc390804b016a490c58783f70279012e02b8f5d1ed61314180877b22c6000c058823b00963db42cf91691e2e152c89b404f8162017445291af295e028c031804f17ce4dac0a69588814b15ec0e281c905624faa027c0a300ba52bc0068057000602c40c180a506f644ec0ab804f06f652bc452800303c209ec11293ba84f700d465280b115a207140e4860905a2556c46186950579078647d85ba814b3294a578057000602c41b18c3902ae329421080b1194a000c1b18c39009e00d40b794af235e229402b8bdb1386169c052915520f9060e02b80a300ba02c405a818316ba07842d389d883c3407c59e8df4830739f46e08c891cdd028e02e8183001a015c0f080a283ff08941078e3e83c3329445294af235e2f9c0a6927500060c94210936b15e6150c2c8852916ea22b41a7958102a609ec1bd4183801a)) (q (ReplayFast.packedGroup 6 0x38942e485a48e2f30fc25e878919191c2e1188d928e13198c1df4701985e06e400a46b19ece362c779802b0d611bc60d984bc8ca7149c32946b1a036413450990388d2b273c0f389c88ca7068c3298ca50d0b34944d84679a9f214fa329d04d1b163d9c81c80bf1c2a0c7c81394e51cf1192604a80268c8f005c455462ba8b605aa313d1d71ec5042600881088c23059c27d45c189d217f42cb45bb872e02bc94b45b5a3ae37bc7b145a587ca0f9c811459d8b3e143a2c1c5fd097915de26c921a8ad32c8412b455389e6298a084c00f02121cfa129cb2104a5152ea5891e68a93135c297454791fa14262a285490aa109ee13d85088187030c19c4543a6c60cca29fc9db04be272a286c52109f5142689393ef2b6913ee31a862b0aa6196448144b7a2b6449c204840b09f64fba0c2ca7d030a4d8c0c380f12bc908461088e3e8963249473644ab86ae081a23bc58d072106d614b8015036a1ec222cc45314e510de717821904623c9a21acff904323b22215c3e107ca410a213ca8320bd012e9c7804a878b03cc5b681430c4e0f12207d36b16dd0f7e10c8de6872b0fbc760438faaa622ea1c5c1af16410b4679b90a11e0a017c84d429187be0a444d4839f15fd0a461cd83a1133509ee2108d3084ef2d7c00f42519d860f6c76741f5884256d2088d0ab021b086c7ef40d18e06338a066c3e3079a4172065c86f0ec902c67e68e8e80ff08c483340578b2a41e202ac1331ead013e8a2926480670444086814280630b447b54003809e00c40018073065a044a018c0030062024400540318006024403f8003009e02c40108055006a00c406686350c7a015c17281b924762f62018c00300420154018803500663fcc027807f09ae02c4193832f065a033428b86350c7a18acada826129d603448b8862902a231d4231836513f60e4c28881dd019606e452e8c9081a3013c066800300420154196832f00660c9cada959122e1033603f804f0162023a03fc1f50006008406880cd00aa3fcc027832700fe0cbc09595b5065a129c67691f10c06501c13b86f70c960b741284277809e000c058832f004242e41378c4281a3000c048804f064e01fc19780030042015401995b501a23fcc19684a719da0f0421f843906e206fc128c86f19ed032e0018021035648ea03fc003019603347f9804f01620b4c197832d11da07d40018021019a3fcc02780b100fe0c9c197948d0d96234c5ec40cb80060244001802103ea032c02780b105a601fc193832f065a094407084a684a334c4a4686bb04ea46445ca407f80fe08ea11cc461089107d6027832f0e0103fe39583a118c1032e09a80cb0471013e0018091009d031607f8b7e809f0314027800300423fcc02a8029006e00c40fa832b08461084058827704f61bdc148825105c90a4637b8ce50c2a18fc148874707f24dac5ec429185220fe41e1839306ca0782148c53317e22fdc9d983850fa20df49ee427b9fe6339413d834684ef07d40588277018a000c01080550066013c1308b9508420cac7f9843b04f753aca08854d27be393213bc1f5009e108419580c50006008402a8633006609bc12c83c30c7e02c45ca920883eb000c010805504ee013c05891a7006e00ccada827b06c20db447b81f51c5909de062800300420154019804f04ee32c401b95b50c2a02c485c827b06d60d8463a858284f7000c0108055006e0cc213bc26f0006008402a80370662013c01995b500623fcc11d80c50596182412c809706c20db41b5882b18ea05640a1827703860a445c881092242110213bc28b284a210415e40c58006008401a8568818703149b1404f809e0244001404f809e0cac06191a7000609dc058836d034634ea13bc04f0656030c8d3800300420154058836111ee068c60f40c38006008402a8031006a030c058896d03ba06f413b827b1a6509de00180210186013c058830304ed030e001802100aa013c1958279016232947b38361034623dc384408d8d96305a027c0030122030c001802100aa02340278275016200c401a8251142e2f62128c1b91805030e0018021009e09d404680b11a4a0bac02a8031006a00dc03980430662104c12882e305ca285c0a286bd072e0e2ca2294431842026c06191330f821224521438b870a3d8a128c27517720bac82482a9288a510c54583a1116d02360278275194a0944001802100aa00d40188ff3016225b40ee81ab037a06e4100943b151a2a640468a9284a3329402782752091013e0018091000609440318ff3004201541c5804f066202c48e08035072a0e3c9678bd8880f2dec21243958716000c010839500a90e3e7b98206809f000c010823b1fe6015401a825107160aa41c780b100c6013c198438f8d624d34464404f8006008402a838b056a00d401881b903ba0aa411d800b113a3fcc03182cb05be013ca9c83f705860e3a1fbc207296e19e21c7c0030042015401a9076871709e413d42518006024416580030042002c11d8ff300aa227401a838f0716094446486bb0d960b94154867887bf26b458d839d16050e5601a91c120ed0e2e1c783950006008402a91c11fe602c4018803706620e2c12383c7070a0e4c1a784b0878f3ddc1158e4a87170e3c001802100aa470401a8c2707150e561c7800300420154018800b047622747f982cb03720b7415b82b50552) (q (ReplayFast.packedGroup 6 0x15e405681bb03364f6448485eb0195074e13593d681930cec19a80ad03760b3410d857906c60a6413c863f027e032499d8bcf087a0782064c26f0c8618fc0b391a103a6198c0644299859a0cec0cd817702f60a6413986430cc617d431f80c8843702b42bd821b037a0dcc8a281ab059a0cec19a81bb07a2078c1c282790c2a108409f892f0076472422f8a5d0b4a255a1e8c335067648cc21082788437451419a833b033648cc210942e8193086c1e8409384de1d6c23c40838106024c00f40ad8192025c056497b84864fda02ec21500ba38fa056c0c9037e15ec1b7809112f6066c19d80ad04f218fc14a40ad83360cec13c86150c7e02b448f497b867603242bd81bf12f60cd49b1890927ae09ac4c4c5ed019525ee4bd898892cb0ea42f740c981a603243e4c33b0c7e1f22057c393072202bcaab40c986762594056819b12f62502056c96d24b20cd44c480c903ba077c1ff80ad20f1262619a9259234213f4919912712de302a4bdc17702f60cd44cb827292df265c19a4965867621e419a920907fe0f0a4b0d3df1f0524de72b93df1f210a56397829503c124c61378fe304b124be7c28fa7262e3b8a0a3c147084924965968856923f3df47b893171dbd244613c890d82ee066a483d52b1646318c13948eb83ba04d409d8ac0822b04d409681148f03427c3c046518ca206321eed26908a624121e4d54511d60f741e48f86920b28844aa8a15105a28e20f4c94110f106a6aa0942b03d206a247dc17b02f2239c95688aa82fb066c13c41038af20af4139911302fa05fc4738b77255a040a47bc13305160962426c459109a259479f8a7491eb534c00548ed8f561e1a475ce5127be3e2a3c0c81703ba04ec3c087aa91a72b6c15082a7140d230e137825919f21cba45fc39b0742262245dc39f15b922ce3958a1b073e28c2456c3a114e101662678058912f0a442ef89988fd327744ea844f13ad02ae05588f484371fa49ef821a884f10ac213488b9c0a0f547004883873625821e5d0ab0796438a43fc6cd08190f5e76183d71d9d0d2e080820081933bfc8588da1071e139c1a580c88ff3109461387f916d921f603888988f2310943c8846a8bfb17f4912421b9d063f4410d906690af227412c485587fe1c22332c66519ad206642b884c8697215426884c72189016602c834a8f2315e42018317169a239a2e8ce9327be419a214c287003d0f4621483d10ba10fa691284f106650a5e1f482968ba3577475244299da63b1474f43e9885217441f487908ba310a487e90ba89071aec40c4295994e541414a42979aea120c86083cb21f50a5614b82950ba25192300c9f313fe28343008a0a90eb27dc5168a010c022892432c3a1162d215e228885713422bd44168b12888703f422148578546114456b484d95c62b9a419c6670da5206636186cb172d1fe63fc950490133b3c9ef90ba8ff3329c88647e9842608b43e9d3df1fc90f461f483d11d8d1f36a828d0322191f262bd85ec8f83460406547b18f62085e3e082171a111f067fe82131d9d1ec68468fd504363a2a3d4c3b112ca0e7c53346cd8d861b2c3668b968f230f4c856474999da032a358c3a1082a252a117c91d045608bc760444991b21122340cb3b2ae6382233fc9a718ee12f2338c0b922ad189e45186a88b4b267405e80bf1a9111d66ea8f77017635c20afd15f1be1017e2b985b70ae6149c02f815f0df2454c0a2cc670389017e3588197194a057c31386b10a020c8c20e815f0df216e446d858522a6223c3138413010e19fc340829f0372017c1b2835b092a2b3c3389351028a4f7c41a84750b491a060af86f922ee236c2cc86950d011b8e3d485b88db7161c2dc46b185d6057e2b9815f0b6d19fe0438095119119f654b82a7156119e633e90590cfe414a249c6db092603d20afc52702bd158e6d180b91c05057e2b1815f0cf2067465246798ac61bec0ce815f190e19e22b1c52b0d62057c65285150b6213542d788db0016464409585630a7d1ac6295862702be14fca19842482bf15cc0af85b68b4b25cc4bd86e312dd11d680b80bf1b05057e29586b1053e16943a488db02be16d41bd844b07e729344b9415f8a56189c191888f0a3e1ac446d800b0372021c04a805f06ca109444c815f08221bb414091530f21057e1f9889908224f345678f1f27be057a02fccbb00be4f7c80b90211e5e11d2358c6b103911ea68a98c728eef2b844af46b18e921ac4191851f0a2a109404a8087111e565c46d800b113210443bb83651b7e4f34597479191b6002c63485868eef025cacb88db00160dc43bb8587097a02dc2dc81b31446443411147778b920edc64a846a8d033d7476e8f6d1eb63d8c7af91b10eee1dec38191631a7e156c7b0868106ca3da22d2c5b7179614ac2d282a90df6147c46d800b0b72161c8c8812b025a0c8c020914f0f221e86a8d83748f23236c0058087012a007c93c84248f1f04ec67747618ec2283a3b2cb4906f51d861318a328cb70c0432d890e8eb3052449e405f9ce238c473a8e1b00be39ca3a4c5730826549c313c6270b6d1c8687789ce8c4f149c31346539a02055a313c65305d6329439086530df2123c8bb82eb06d6236c49f86270d2b1a5449f47218ca64bfc2d2865305d6125c095888f1512150c12b45a58a3e194c61592ff0a861ac446d800b0b0e) (ReplayFast.packedGroup 6 0x135437f827304f20b2c0c8851b0ad6021c04a88e716421e04337889d04b207f421483f685c31e2462b40c9a9a6032214bc94b12aa250c4a28763129908b605f80bd1a8a4f7c6a540ef8b4a11d2066c7f904e9032603480cd0c8a15ec0649225196e13bc16984d52942471c19180ef058e09d42128b6d184e54141dc910d0552460c17083c50016009c0558385045d033603480ef01920b1c30580cd0c7a19043188269004e002c47e84d5045a11e462b801706660c441c283f90e8d08b6203893e819b01a41f480c9801603bc163857b00d21354133826d0322146c2f680c90646109406681bb05520b7c15a8027132e15ac473878924f20c6c10088790bda2b2433181e0819b1094191800b09aa07042a084bd0f1249e4066871b1a421ae40a784250bda002c10085d7004e04549098e7b0349033600581c10a8212f493c8027019a06c444c801f08220a1c83740cd8bda1ff2064c0ef04da15ec2f680690a36099c00584d50ad6239c064954514521e2406682a9004e315c2e18878819b01a42bd80ef04ce09b42b5800b09aa0324aa28a290f12146c47385ed0382046c514802718ae005c0d8820110dd032600580690a3615ec077826704da239c2f68191019206ec15482df056a033414b85ed0a6630b41a587c8819b009c163836308d604044c08ac90cc6129a064c5ed10b234840a786bd116223848c08333019228a418880cd0796266420d88b2819b03341f183cd045a3a6a064c3d70192417a1ebd3df07ad22c608a921303c6502242cc1c10016239c26a802710b214f40d882ef1aa228a4203893c90b3002c47385ed10b2262414bd181052d21662f6836308d604043fec20101951ec629e88f703f60a72337c1fb124919a69f58f7489db13b42124633917e26320a3c5e30bc218ca077c06901de0c8c2bd86450dfe135421282790322146c13981470596184c4c98b6c89db527c139431b86c611ac33483b7291213a2077d4d300d203bc2bd831b09da06ec33784d504de19048ac87b10c7a553a3d8c96d03be205c3ad94a70e2d19be03480ef04de0c6c31e824310f203bc5ca44ed89da03bc034831b0f6209bc32091590ff9005633780148ffb135404995448f630704276806901de15ec137831b0c82456426a896d03561d6c38bc96d267611e42038385125d13b618d80690c8203bc137915909aa090c2af863d0382553c00582cb12da075c3d8871708f10c6e13c80ef8af601a419f94d300d214b4034857b032203bc0dd856b09da1bfc26a82730ffa0abc13986ff001607a4886824510fe0c6a3fec00b09aa2c8415e88f70ffa0a340fd88bd17851ff6005851b16ed13b626a81df09da09cc3ad8285066503bea6980690a5a15ec2f680ef00d2064413981c10a8213543ad831b94522504aa240ef80d2064413980190382150426a8b2126761d6c199831b01de33b412c46b58356158e3978cf6880b00649f5806f1161100e347869718a9032685d822d1d3902a61998c57050901a603480a9259247040dd80c913610ffe9fb86d303b637da1a5d3df155903260cd91a7066a10747ee891a815302a403487fd019102a603480c911ea0ad416e82df037606fc163826704da066c19a833b123600fc27e828524b2101420183ff0d8e009c2bc834b06e632d40548f0e880f55142b193df156e3592064d4d301920dbc034833b080e216431f80cb23020782203c097080e096c4d3893f13b6025c2bd854f12e6275c2ef833b0826052462d86b519a6121a4b9c57b13b9101e19d833504ce09b420340c980d2032437b826d1a4226c2064c0c912e6269e19d833513431094188838492e70cec19a801900d2099c4b98d212b3a053c38d86bb0d724ef4978842504020c5c1ff90e492e701a4133833b066a101e2bd80190bda10941ff81e10697109418b88e707fe15ec1b1846b15fa0d2a064c97301920cea06acb6d01aa101a4ced061172d266e98a92790401265e40b927913012646311893c93031eac0ee497f83ae22aa4b9c57b0bda08ba3c8c14f03490d2e2f68791069611aa4b8c179003d24be4b8897d18d625da48fc9a908a2268248dc26717d91f264a18953128a28644aa46239f4a383405c8da882df1b8431141039302105c4bf403b8076078a034c16f0af623d4034833b084609e419a833b084606ec0df819b007e009c081874382a2119407c4681837606fc2328363057a4ab43d582768cfb368405c86808c672c7457581ed135d05be3e4816e87a3108c2f6416f87a205bc03445eb82a211949a7416f84f2108c0b743d187a2066a2cbd4d10eed0f463e483d080d70544035443d88ca04721e8c33b00d2108c88980ca80d71194035411b9ee23e041f18f7880d7046c8f2806a871349e44734299ab4a0f54ad3421b80022daa034d4d300d102b60b3817b03ae246a034c0ad0a8206f40dd825b0af601a410d833b08260a6430a833509ea074c2cb896d26c60e241b9892f123e112c33e8d1115320e844b9429980d2086c19d80ad0a8254dc19a421b80d202b40dd81d70b2a066c1c2833b02fa032631f822e80d30cd419d857b015a059c064806927da4fac2bc821b0c8618cc09f91830a7a0c4c5e7406981920cd419d857b015a06f40dd81670436185432181d312da4d8c497838506261d0c473813500d21734a0441d383a6066a10dc2790dfe)))) (q (q (ReplayFast.packedGroup 6 0x1342bc807100a6002c2c785950b2614ec01b857b00fe0d9c65a8c73077a3c4203fc373037a06fc04b8447255a1cbc48e81a500fe2e820d2d3df1d1e248c70e40c9806e0cc40d2848d08460054001818f042e15e403880530016163c1b78051009a15ec34080c8834b00dc19880150af201c4029800b0b1e000c0c7817326e200dc1988413002a000c0c782170af201c4029800b0b1e0d8c080836f0896005c0b985950b2614ec362857b04b61094550826b2a66069425c89370537178c14841a58a9e069414f81bb05360a441eb85e3265e0b445fb843717e20b2e9ef839901d10a6e43a83dd0c01069611780cb027f46041eb40c9802e1b2c0e081d919ce09ca038c01500a6002c01b81110006063c038826d01924e2409f8087034904fe00a811100e20324001826d031e014c01b857b06e60a6c16f82c7181e4e242b585790016109409f86cd0d7e078214dc05300160dcc9c481c100de06967a18425027f183c1c440c980e200540018051009a0dbc06482b50f21032600a81110af6000c038826d058e0144026818f00a6032416f85ed00160edc20e84570e120e3c1eb93df18fd032600591c1076d01c600a811100060144026818f0ad615e4029800b006e0b2c31f84af11ce01c421480c903760a6a064c37307f2190c2e681c127d601bc9f6933b117204fa038c01500a6002c01b81110006063c16584af11ce18fc321842300a201342bc857b06c60dbc064846b00e206ec207407180e206944a0812f0cc64822064c63f0c2a002c46c8101027e22ac4a080c885970054029800b006e0444001818f0af215ac1398b2109fe239c2bd85ed00a2013427682cb012e1d0a165c0530016239c2bc856b1642014402682cb0d72122c2038405085306f41b3840f83be25042234405880a0dca203c1bb0f620af2202c1c1080a01bc472889d03fa53b2165c05300160b2c5e185f50a7a0af406543f9826a0e5c65a43d7a4120e3c77f872321610ede1b18579084a11ac30788e7076e0fe2088c037066101c60ef81e3037a045202bc0ab072d00de00a8325006d00ee0888e98806f0054029803b0a761b2c00a8003031e15e401b946b1942085a01bc03b09ea005401b805707ae15ec2f68015000609b400588e70b9201c21fcc46108910f5e01d8015006e015c00a80030a062b24aa28a29234e0f5a10bc0511e8607a60d6898080770054029857b042e07a401d8015000609b41248071928201c201dc015000615ac31784db00a2063c5c7803a87ef18cc4c741e9802a000c10b826b04da063c2bd83f7094e46040f443f783be078c0d581bb2696158a10bc57b0bda085a01dc8e5194200ea10bc0150006085c13391a72a9e129c8c0874717e22c9c413421787ae0054001818f03be06ec00588e30356014447283f7234e2b9413386bb0af2328401d8a29095a138c5d68203042d0fde00a8003031e078c09d805111ca09cc3a290cd00750f367c683c5a7be394a1a5c2191fc10a562ca80190d8a16440e0840507263dd417780aa82e701444cb9279035a3d0a0b1c12d0b79032603a817318522e7c61881630985014e029800280d704240c44069902e4ab44c04015a9a601a40648015052a01ac964857b0c8a09e40c88465249217b435e829b83be2504ab8406b88ca025c2b581bb00d6473c0d68323081d0a5614a81bb037e15ac0058069002a19142bd80c909aa0c8c14d86fd05524e241b18457069609d491294a123922f0a1a5c5ed0016064428d844711ce17b449e822d0e8e175433e429b837615ac32284d5285a09e459081910a360fdc473429580d200542bd80c9053607041b3809506de470432284d5064650b42f68279052a064467e833f8f02250214dc1bd019247042b5800b00d20054322857b09aa50b413c8b21004e064428d88e70cde1cbc077c0ef1279046e58e839f1609005600a955101910056a69857b00d20cfc00a4071aa8a16a49ef9148802b002c2bd80c900d2046c2968517002a01c48d388e712da21e467c82bc80e306ec0df80690a2e14b406484d5059a182c47383332b2231d41428129025a0d8c013807105c1005603480c90af6046c00a91c10a2e14b4318800b0536239cac8812b06950a6e03480c90af6046c00a91c12b2204b435a81dc802b4704296800b066656448d08129002a158a08dc57b019201a426a83e90322146c1e281bd037e47042b5836f012a0ccc2478491079a1ae4094894105361cbc08d43e3817e497a1e2c0c9234e0f12187c499061e1c3a1e2c069078a06ec2b583e287ef0af43d8827287c70ccc1f4851b0322135401383cd07af2504aa743cd83be260414286cb19410f2eaf78048878b15ec0e083cb03560f14aa2811b2186495c3bb80bb1bc20f8c6eb43c58b2e0f121e5c72f02360f160a385d0877304b424a431b817e02f46a540cd882e252a064c0c90122032404b80c9037e006403484d506360b1c06686450c7a190431885170d8e239c043809505c21d22066c0c9037e06f403483b9238e489427880cd06650ee606480690af60c6c04a80870ad606fc00c84d504ce146c47383b9064610943c48899082217b43e043b980320b842f68748863703240df8019037a15ec03484d50636191431e86410c6214b428b826f22b212f4043809505c202a4199889d1fc60d2e4b688c302350c6e0df8019037a) (q (ReplayFast.packedGroup 6 0x15ac18284dd0916069406582671452460404e831f06420c5c48d88e7035a173c62b45bd89aa04e217bc2f7091516963c78568862b0c5402b4595826604ec43e43b187621ea41d083b111061ea22c9cb35032d060629d8369063a06042c99389006e122a2c9c35f06d2122c13a80cb01ab035421244b1994a16420c0c53b06560db41b48181238200dc005959d0961060629d842506be0c14194831d06560db42c981810b290a4e05f80bd1aa506062bc856b0016099c16381c10336032c0c0899b15e24b3c1498843274226722cac4050a75164e29d832b006e0da4ace836d001612c625884470b2316d449e4563864a0c8c0cf453d9842510c0f5944480b33d746e98f171ade3dbc02c8f628a77005424545058f1e0952276c191031e0cea1eec3dd1dcd12e6256860d296112c64a08d22895f3a049ef9022891b484c5b2448b8916089411088f8891712c4115892a888f32941eb912288871aec366440f958a103ca884429a4360b4c40b440f8c3a187c87942ed85da0cea1ebc3d7264651f499686c30d9615042928bc2880b0ca4195819e87af4c8c0bb81ad032e095c028889c87130d5c10040e78eb634c448480e6834b06941159492858b276c20b89d2851b54544b5428787ce0f3c76341db862616441c841a5981a3a2a077c2311ab500de20781a5002a15ec1af80ef037606fc207854f06d20c141eb8389006e076c157828d070a002c057827719560cac18e828718fa0e4a146c28b10f225ec3b6823105890a2e296832103a5076e01b8389081e03bc2bd801506be0da415e82c924fe21e4146828b2a0a076c520839883b7056413b852d04d60cac3218bc7033500de1c4854f081e03bc0dd857b002a0d7c1b483d7037e49640ed82af070a496443c910d04d614b4a678117025a07740c7803683b703bc1c481bb0af600541af836910f20c1426e82bd085201a4137800b02b2076a1c4c54f081e03bc0dd857b002a0d7c1b483d7060a25040e59259052210141578389221a0e1430a852d17e2169c28785e30fa21f6489e873b0f7238f21c4c57b002a0c142a7840f01de06ec1af836907ae10144a0925909ba002c2b588cb037e110c223838512824964148826b0a5a533c08b812d0f0e0774281818f063a0e2414a8475817e02f46a282311ab10e262f18388888f06ec92c800b070a06ec475817b03b6239c0968fc30bad101607781bb1282496400a836906be002c26e82bd070a05640ed806887af12e44a08bdd07ae0abc3a3910d06cf0fb41b343d7853e0af493f925917ba11644268a750afe299a077c40f01de069623a911881df005423a959d0af60d7c207861501de101413b8645063a324c0d2872f0eee297c93f88ac81df00541b681c108ea56742bd807107ae0cac07743d78af600541b681c108ea5674038856b081e002c26e84470a5a0f5c612444792da111c3e680ca87af15ec00a836d038211d4ace807106be103c135894125a6451411780cb07ae4d4414a88ad0f5111d61b4801488c307b4524444785663fba21bcc2d17e22ed43a34429848607ec40b427798363edc1f68fb083b715ec0dd81bf02f605e447380f9057a23ec95681db04ed103e17b8278880b3eac1f68fa4815f45149b180ae87af3a346fe908f20e21344438433f87220e4c01c94ca85ef101400a83050af60da41b6835f001613749b482f703760cfc0ca83290a36239c1eb8941081d0f5e4c0899703be040435e848f14520f5a19fd369060a066c195833f081f306c667433f867e09ca17bc015080a0da417b84290652103a214c19b0656103e60d8fd885ef00541b683692b3a10149b483050ad615ec00584dd0a9e103c28d88e704e62504590866f26d61cbc17b440f83824da4005819b04e6250459081ad042e2274a7681fd1fd510162028273080f05dc4a04405a22621e21ebcc53052a0f5a1fcc3cf07ce42121eec2311c31060685a8181265d0f5e88182311d910f4e1b383db21c10ede6bb80bb1bb50e667d683db1f750e266db90d11da61d048844367a1c60f5487842f7937224f44dd882d13850b4688183db21ed06960d28fb88597314c4ab413fa55a0af201bc0370522178c09f429b82f225fa14bc17911550a5617b891e834b39445428f9682e722ac0c6413f9af23efc6f08e570176437201bcfab1f4a0f4c7d04015802a00dc088c195000500360068e4280ff205c0ee8135185d01c639781ab0b2d00de00a80030af600dc9ed807e806f0054001811100e22b24ab88015022201c403f826d159224dc2bc857b006e014c14b804d00a212e41b1836f0a0a0a548e088968223005400180710b260054029800b11ce00dc0c7857902e601fc1368267066210948e0938903760d8c2238111027e2fc45fb8533059610da088c6890e8e08c48c0838e80ff00540018015034a01c403f82970af2014c00580370af60144088863f04e6241c9ae889d1a8652da0d2c015000601c403f81a5159255c214bc18f2ae9069603f857900e2005402980370af60d8c1b78003031e013402881a528ea250449b90c30a0a0a5414d41a5802a00dc198800300fe01c456490c3126e0144026818f06de0d8c2bc80530af6141414a81c1296e02cc44b841d091a3104904407f806e15ec03f85ed0c7e0cc2064d129095221443f881ed052d01fe06480150006063c10b801700a2) (ReplayFast.packedGroup 6 0x15a2061c32f065213542b285150b6216bc02f8553177a0bdc92d813b1915009e00180d5009e15cc0df81bb0016009c15a82bb026215ac2bc827f062e0a5419d8cb103ee0d7c1b483050186077c2d2896d02ae10f42da8976852b0c5c0058579026215ac465802704fe013c15d82b501aa15cc0df81bb053e104c5c79319052a172c0ab94b1172a49641c288b6862f009c02782b501aa15cc5ca843a852b16d44be897708a60fca146c29f0896273c49f89d92562275a098c04f004e0ad406a81bf194a16d449f40278af6035402781bf001604c414a82bd0ad615e44658689004e193419d81f706d24e3c146402781aa04c400585790ad6232c3448295009e06fc0dd842112ae16d40ab89d719a60edc1b18369066a009c7f18260852b04c406a804f037e002c17586f7232204a42b58579146e2e3c124844912ae1a041db413181aa013c0df84b101aa0bac09885ed052904c6098804e852b013c0df80d505520bac4ab85b50a7e0a5418e8a0517d10a5602781bf01aa0bac4ab85b50ae60cd44d081732186089ca0141b5a3a20af206ac04f0ae606d406a8317006e0ad414a43178c7a48e214ac0b101aa0ca418f8573009e0d7c00181bf0376002c01b91a7060a0a544ab8c5308f21654ada42ef87621d1a14ac04f0162035419491a7000604c60df831681ab15cc058804f036a0d7c00181bf0376002c06a82b5026200dc13794310c5e07dc8ad830506724c643c785cb126103562b980b1009e06d41af84dd000606fc005836901aa17b40fb8639171e18fc44f848f051b255c52083b681ab013c058857306d2000c0df803705524e2406a826912ae0edc146935114810356058804f0ae60da401b9389000606fc13a831727120d7c001831d01aa0a3621b8878836b0adc350803682e736bc70980b91f5502c62b9801481531be42b6851d0a2a0e32027c57b009d01c62d5818c809f02a40388573051a136c005843507ae1234480852d009e0d7c20280af033e06648ea8cb1228a0134028817306d20bbc63a8b7306da172c08e872f0762190a027c0a9091a14b40388901001610d41eb82cd0ae60a3426d80af033e066402680510ad6239c46585c90b8e172c1c081b5016207040d681d70706197402788af11a6190489484a90cfa0a540f683c88163025c397800d0c86540c49480b087370e6c791448d8bda0a3221ecf691ece11fc7b14435815201c42b9828d09b6002c21e835f03ee27ec2f68b73171e047c1b68369120214b42e385cb113e0e040e0819f08b23d0c5968941086910f605480710ae60a3426d89fb0bda2dcc5c789010a5a172c21e819f033201443288c510d1a04ac0438b2d091a1cbc4a0800c887b02a414685ed0a5a27ec00584db023e2e3c5b9857300e218dc0cf81990ac60134028816d031a01d43468d430a21084e0cb93d70665057e3048504809f0d8c02740a9842601c414684db0016000c4fd85ed16e6047c48085cb01520da41b68305038206b464081572b3a1642054c28d13f6002c26d811f171e2dcc00182130c9213f40af81bd010e02a20afc4fd000615cc146864916e6171c10985cb100a01c42f6890113f6002c26d811f049207040d68c810c02055c0af8ca306760ccc765843d00061c5c41a415f8e5e057a27ec003051a2e3c2f682130c7613f40de896e89fb01c414685ed04260b345b985c70cba172c40289010382075c3374459802e0bbc0db421380e215cc14685ed16e624042e584b912da055c7ad8e4104263d120afc15f07ca401a057c51b02f60662049c5bd033213f419840718ae60a3426d800b04b600541af81f706da27ec2f68b73171e047c1b4863f0c7a172c44f8c75012609b40e086bf26d210240e0959d0c4644a403886430162169c0574071a25212a40388a5f08b21ac440846239876188a35fc6390c7a18fc0b6818f10d60ce40eb81d28a83314c14a8fb0886b567439780af98b23dea049c28d09b615cc005801506da0da42f6863f0c7a18e45b985cb06be2e3c0fb889f038202bc21a8c7513f656740018093059510d62f68c7513f6002c5c982e902560bb45208434815f05b405793a110d50a362b9854082bf402c0af828c8c472eb484484e71ded0ede311829385260eda2a0c0e70af615cc366848b0016005401b84dd06da0d7c5c991c10dee0da400182e9038204a409685410dae145c18f883907260ec435f46d78016309418e8393076208ba366c48b04da15cc01b46bf98b22642059c1d5016510d623c84348d6b42341ed907e8d5f1b7c36c8a7a8d131bd4211864e8d03334c4eb444986c61124235467d9d1a3f5c106900c8cdf2dcc2e58d0102ae234ca8146439d1208647e946419c2a3f541068e8a84c31e3c13046338a5a1932318c45310311886226845310c90e6e310839b073a2542310cad5273e124a19fc6af067d03163358700803b007406242ad855a2eca307cf4911c5183602994d28c171b5c3104601894a315a2ebc6cb1865174637b8bee89f305944b142f782d22652176c42109f1060600c88dc81cf0bdc00181810af2039c1b682ec81cf0bdc2bc85d10302469c245856b04ea069451480cb01ce1f348ad45d18ba20bdc0018037096117460c082f7000655442e7c1a30b9b314c49f453b86d20bb218bc1a305950bde0c08317234e0bda18bc53b0302002c17b836d0382))) (q (ReplayFast.packedGroup 6 0x4e02123c4e9048e1b4a125c24b030d0b8650c89b484f71bac13d883312710b2e1b6956085771284252869c852b13d48ca429186ce0f4a09fc1b9027d0a3683d842481c31004070428b899213047df427d8c76023a13dc6bd0d8a1aa2130ce2516610926aa7823986d609da116ccf12b31084e697864c839b137c31c8845122906fe2bd80a506f106ee5bd9160836b185c0cf417f8982167c2ab8b2882c310e41b8415f84fa401410c8ed882bb313c8d2415382ca00fc00f41478bb64072098c4a102b9046e2218410821f38dc71181cd1c950406411883c81f313448be40efaa4622d479540c98366070a061c3b30a8502be46295a0809721440258a0e80ff34c45d1406d82ee4cea02dc0ef1af101461888476809f0fdc56f83a11175012e0a48946806f496c5df81de804f35cc05d8dd6802b15ec013804f037e06ec005804b0a5a005401b819f03321014026805119620da402d8787025a4dec47d80f90579016e0278027002a00dc025852d080a0d7c005864d033e01440268199037e06ec0a34037802a1374013804b0a5a013c0df81bb053e153c005825b04da09ac2b9835f006e176431c81f70c7e15ac98c8b8f0b7e171c2e5806d06d20c1422082cd24b2123c32c857d015e0a1419c818f00fe016c14886311e021a2c254880f10a21dcc9d4405b8192439c7058f3b1d72432486a8f09098e016c29c849e815f1654176406d804e012c136800b009e00542b980372632172c31f81f70c720d7c29681bb05160ce4028894100da0ea41c98093815604d409d80e480db01d45fc8c22802b009c025852d009e06fc0dd800b0ae615ac2bc80151196067c344804d00a201b492c80af097a030c0498363196a043c12485cb020248849ef854d111602f4395410fa4b228dc08785290be6221447683bd06b5030e92c8cb10662499465088ec8127013c0df8373089615ac2bc800b0ae60054013806d015e12f41eb81bb24b2072c025852d033e014402688cb0d120a7c2a784130126176431b8b570b8e172c11c8ad902a60abc08082910d16203c3b9839b21b604f406185a7098e1d4442893a88203027408d4093837e0dcc22581bb24b215cc00a81990af215ac2a7800b0ba214a447d88ed02022abc14885e3073612ba036c027009e012c2968573002a067c028804d033206fc0dd800b02be04c4049864d066212b42e493d722b60b9c5b4806d250904c62b9857902be009c027804b0a5a00540cc816d00ea067c028804d0ad604c431b9319171e0ea40c6835305cd057e02781bf004e012c2968573002a067c028804d001615e42b58199037604c40a3d319171e172c0af818c8263002c2e8894108750276411809c823740dc1ec901681ab27d450440c39cde38c46418dc081530f5480c404b8bda012a04ec20f1cc5012e025843b009e009c025809d26ce15cc1af81bf0152035406182b505d608f41d840d581aa126c81a40d5828e0bac11e8896813b0274025843a812715ac04988e6813b02740258573009e06fc0dd80a901aa030c15a82eb023620241d892590a7a55ec514411b912e089c92c853d2af628a46e48e9d1c72133c65440d5815202740258573095e051c025804f004e38542b981bb00160bac2b58579112e4964514957b0622110c1098d4300a25232054c04b155d027602780270096101406a9049126e430c04e85930ac615cc14f854f0016448c33b817f11ce178c0548d430d1a014432440a98152046a06ac09d004e012c2028573028e12bc061c00b088e2502054c5dd12090276025804f05d60aa415a80270ac610142b981bb084a281404e9259047a0d8c21d853d165d02761d88aae809717b40258573002a0d7c26e804f004e06ec0058037056a0aa48d380a926d2030c514942b013a1d1c43c83b10b4e15ac1828d4308ee0b845f8409da21a0272061cccf29ee0ec492c91008153012c2b98037234e013c15a802705be0b7413382a9058e06ec0c7819107fe0ce448d925905dd012e2f68573002a0ca402780270656066c0b68075063a0d7c01b82b50552099c16e82df067e0ffc17783692711009e2bd80030186009c26a80d5009e06ec00580a90a2e012c175959101ba04a42b588e7119606d417e404b804e02a428b80c301aa013c0df800b11ce08b40258c430b9624fc2da8c5302ae458423c404b845a013c0dd81bf004e030c054800b0a2e239c2938131070a4964431896d02c2171c2e4828d009611e42a04161804e02a4293804f03764964116896d01aa10ea098c22d009e06ec0df80d5004e030c054856b0016149c26a813103be25b47b190c302ae0d7c18282608263145c005816d0aa601d4098827b08f213ec0b0422d809e06fc06a8027018602a42b5800b09aa232c15a86f726f2192c09582ed08f20b2a0b0d0eb1d72089c81c413198f63f8c126932f197102a6061802709aa035402781bb001604c417580a9085248948e383e90a7625b4278835f0f320b1466740a9837616c42d780a9092e262c094812f057a17d461741318186013c0df85ce8187009c06a804f037e06ec0058329065e030c098863b084605844eb893f172a430c49b83a10bc62ad20b0c2b512ae2abc116843a8263009c005804f0376035406184d5065e0b4c8e384290ad60ca40df81bb026225b465291cd00b104c600582b50552255c2da853f02c2) (q (ReplayFast.packedGroup 6 0x4bac27f8074827b118c2bd83990dde0c0c24785ef092a04ac0948a77025a4b0494494ab00160c741828435065604f40a188a1003d04f62f785cb04aa448c2f785cb15da040409e84050b3e27621ccc4630dde123c20e83990cca34e21ccc6ef08c6123c1958467258236c4148893d017e0e621dcc3b9213917465dd85cf8462086402445c18652123a2dfc0b900f516f637793ff26110fde1218d3487330e641ea83ed1f5d01d603a83f6886b01d421a43d980ea0f621b3c07506cd102603a840886a701d41a9427b80ea09ea123c075048d16ee03a8964836b01d40da41cd80ea07321c4c075071116ce03a85fc880701d4201406b80ea01aa2d8c07510a916be03a8d1c821701d4085450d80ea1432255c0750955042603a81088a8301d42a0450980ea14221abc07506ad00ce03a8032875301d41d445ab80ea2a7a2d2c07515d1165603a873e8b2701d432e458380ea1b4a030c07500c115b603a86628abb01d432c455180ea16ca2a3c0750ab9146603a855089d301d4274444183da0e84a9d40e180ea03821a0c19f068206e42a385190ada240c2e584b902ae1104a81456d80ea135c0dc85470a3217b428493f30ada240a2a3c9010bd9146604b81ab037201942f68a5d00ea18d40f486590b961c6419f950283d301d40b38546800f001c0f444db8356070a24bc177264606b446441e9802e07a214bc29711c9116655793c702010fa61b081c4873716249b585ba859b02ec24b87de858f146496d8bd0826f44f439e8c1c825f006425e81b70cd61162034c1ab00d1044e1cd861b1cf1035e0d581b32af9035606a8a1e80eb136c06b858300ea05b416682c70226066c02989408227136c2c182cd058e55a206bc58301ae236c295812e81af044c1968583059a0b1c06b8940825f0b34163896d022604bc18f83290a4e04da0dec1bd07d116462fd816e816302c40e242c981620722089c11300e6229400a811300e60b2416687a08b07160c3648c3104622e7a2c1cc1104322e7a2bcc53708f1152e279854a815702ac1c9456d8b9630022b5c5cb14b512de25b8fe28ad30c7440a456582e602ec05f8de08ac7341c90542d18c8a0cca159c2d105660fb41ea90f88833130420c4561a42a2e1a0bfc53502fd0fde25e88a30d8e1aaa18ac16707ed004e00983148ab309ac00140b383ae3ba201cc039016502060298080850704d414145578982196a056c2cd0159074e0e9819e8aa70b246744315800a0c521ffd3f907fd017614f805c8a83135c308442f8caa113c21744bf88be025c25f453d9b824f7c6f541c188c61ab205bc4bd06aa02da0dec1c9037a070209cc52502710dbe4888272837b014c0de435986de0d62220c441148d06f60de80d28a77215c13945298b3e2caa262c5291d7a131474c4529898e134c85345238462431228ec1c91e3a0712168c2b305a103460b5925f0e620e7c06844198b3e0dfc8b687dd061313943c187050f3a0c24283841907451466263859f0a23451c5954505841a012227ec13b04aa2efa27dc899023513d65388a7484a7486c57d825289bb2984230895e886b1aec36186cb0869136e21b86d10d8216e2267c6792022403433d900e895f183400a44a980fe0f0a24fc2191ba112361f583e51f610e0e1c18db8890708941c14433a1660f6c86342c19cfa167c73a41a7858210ca0c4c0010052069c0e5818884971b0c35d85ab049504de1638137186e3bac4b644338cbe11bc21944498a4e09e2204c483081101260248eef0892400c2738e6b1fee14c47ac4449889212a47f4444980923bbc2248d7f005639ac7fb849f1fca1234022870f0e221c0c3998d3f1fda0d7c5e89004891b11246bf8ff7017e3d62224c49f065a3f9203bc0bf22f9012673580772006131c24684af200a01247ac8ff7017a1122257ce6b00ee400c2578fe9180e3fda257c4af1fee01247ac80bf064235fa257ce6b00ee400c263848da80a3f92024ce6b0fa639ac03b9003091a35fc3dc87390e2a0122246c48d095e01dc8018f5900a60cac0c78ff71ffa3f3c31985a70c3e26aa246c4af1eb201dc80184cf1afe014c2468978899f39ac7ac807720061ee48bd87351fd21d4c9b18ff70396169c0f844af91b601dc00a85b680ef3d642578de9096201dc6bf44af895e35fc258c193000512be7ac8e6b09523fa401684af200a0db43e944af9cd613348be80bf1fed12a6735831f0fa50fd60dc8786861f0fd4016917d061e011224fd3df1cd50bce26382f302d5126e38f87de80ef39ac3e98077200a02e45aa87130e3a2ff41af8fec80ef02e473584cd17a21ce438f8077092f00048be448d8b4e3fda23cc4cb0ab111261b68de8888f14dc8b74441854e28fa21ec6fb04f10556649822b02a910de46d8014886b13a432e9305023d10064f1826313d90fde2c794e087e7006437585190a46189a1f4c01503910f6634c86910cb2160a1ebc02b22f10f4e266862a828709cc460827881c303840a143c98332000a1dbc63f26bd0e6e64d861f0c3a3b5a1c6c4a509422eda1c1c3e5079e3a6a1b3c6ed09ae1a3c2b085af1232160a0b1c367083a0c444908163072d0de66cf83ef1b5d0d9e18883638d7a1b2c20e945686b34a8400180d286a70d642e0433f8ca6329218bc4d109a6408a17ecac920910bde35e8d1685df063c00142ed88b6) (ReplayFast.packedGroup 6 0x10d40228499099a1c3c82687030619023601f929681131334810408381fe22ca03ec083011201f404680e31b660dac592408d81061742044c0112baa149404180112baa14ac35b808900fa086c2e880e31b660da45924089802214b4aea408381060044aea86b70286135c04180112baa14ac279818d0d6e059404681d514f20d049b281af114e2ee41ec85c9047e436c1948088811b0044aea808d09e600440c695d50106059401e84d70a5612cc2e585c914ee04a409a80f705c61e1c35e80cf06520dac5bc852d10fe28a4a9240cf847e436a054c1470bb602a2044cf6707c23da2041c6b729a501f622584fd06522cba01ec165025600f407581930276020c1ab855f026609340da8089040208142e99533259e01f4295823f08750226044956e810703ac09581930276020c067855f028714ac292852d002a086a041c55f0ba2157c041800909e604ac09d8133002e13e40a182e3a3220b8c35e83f4828703ac296813301060024279812b0276005c27c855f106a17b40c9852b02564d944dc89c303da465c49e408381d614ac01e855f02ca02240418835028608fe49e89b903da270a0a1c0eb0a5a04ac11f85ec81d71414279803d0316093407580f3252e157c2e89411028639dc2c5827d079e39e20a1c4f302ca14340a1450589e600f40c5824d01d6157c09d812b02ca20d410c8505010626c2282c0031af6033c6f180b9127d060e2968182896f079cad4447b844e14121acc01506b22c2a1d1c5d729190d169b5866880d7056403542e7a1e61ee4399870521ea16842668510835b14ac001403f807e14ac89c86fb188a329470a803f2272311429586fb035a329481c8003063e4dac81382e706c240ba173cd8b1ece02fc29588db06fe25d20d6c03f0a56000c46d85cc807f14ac89c86fb0df21aec622858b11b600fc18f81ad060a0b9c007864685cf000c005948d08f506b689c8c45007e0c7c37c86bb0b16236c0058cf5004a32ca01fc52b000644e437d86f90d76236c02f8333224e00fc1a281ad035607541d18097012a056464082e709550e8e295800300be0d1462291390df20ccc89386fb11b60e8c23dc47b194a16d21d1c1ab17e90d1629591390006017c279833311b61ae421b800b096e31ec28f85d5016e5412084c1090315053e29a879f0f1a458c1d18345089e155207dc14f01f5163e29c85288adf02fc66345698c5e115c2f285e70b1d11a623481548a9710dc8a9453d8a7a0894385453d997a357a06ac39d01a90f6e86f83db21d50c36186837f06be40ba083c10712ed13fe59f916c89fb0f841f6904e86cf490426b86ed06ce1b6a265c049041e174224dc0c1159110fe24683e11f11058621f8160892b179c2f2858f175511c6a8288f088c31184a83417da22605f20fcc01703f206da18ac2251d71093e2e5828917ae005c18a41698c1a1a840b48061189905a603086a30b9605a426f82b1040e080c67d80170bde12541bb424786a211da0efcaef0bdd013e4cc8263009d0236296930a80c30ac49b285cb040e0adc0dc820301d60044a12816903be137c1b0813d011a115c2c6809902b201820efc5cb040e0adc0dc80170d4633ec101910d0d361a4c0b483710dc612542388457048e093c0ef849b12da0a62238c5cb040e06e415b86a306e233ec00b8169040612540758011221a1b2c639925908e22b2414c44b9a7be395224dd30b0331125634d86930bfe231c36a447391b6002c2c34099839602642c7447184f204c4994446f8d1e1a5c1b385b280e306640cf803500e111b62e5800c88d34f1c0064085810a182a232c0850f95115e34d869309d1017628c85ae801b0174006445590f2090c21d44398b2a062a1ead03b20a6167c82843198b1612e4ab6805e8617383c2d08e1082c7000c02f41518486341208bc4fd0f0e152a07ec4d70aba12f2042c08527be20a2053c45b01fa054408b4085810a0c2c053843909be11cc237847108da0c140b18a67113629bc536834f06322d3a0b1c82f0872137c88c813d279a0f5441040a788e611b40b18a6706ba10e426f845524fa0c44053839115e2002c2e4858c88ab11c42368a6c82c711bc238845708aa058c535445588e611bc532430b89361ffc232882f065620dc22a87b70e060c2c2b44455887211bc23684550cea0f5424a446588720d7422f8469063a07dc232847308de11c42368af515e22c1a24dc43907c220bc1e7882108d207da24ac1f7104110e640e82311051038621c80e0820f041c54b430b88e611c4185448389ae18ec297421b81a616d410d8f6d1ade390482484cd063e45f40168f5e8437086c18f8329090639d473c8d5f1ce239fc2d1802d1356011420d87130f3e0eaa241c4831b22362c6c48d4710da168c20d89aa8907120c826902b005a0c3c07c90470d664162241c4cd22fa05ac000802d0e72409424d8dec843714f4201821b27be5354810421b9cde39fc265821b231910d601680768807360c1fcd3df1abd050e0a185ec82330fe435a40fb81f60aac08c426184c20e0c24187e687330c8c194839b065e017a12ac0af1b7d023e2bd832d011e034c00581910c7a13649af830503920adc982811f0d46228429d408f84aa023c35181c884ab15bc201408f8c7a0ddc04781430b1602920a1c08f0dda16ba09ec6ef08c6170472e813c80eb))))) (q (q (q (ReplayFast.packedGroup 6 0x7ea07bc4d708e6077a052c081001618ec26b8323068611bc05292890dde118c1b8837b00ce046c24194a105a62bec277845701ed046e040800b0c7611bc197888f0aa20d042dc85cb28620c62052c081001618ec23780a509de223c24140a58102002c31d846f065e09f43768551068245dc2e485cb014a09d467f8424822f25b410240f7839e1bbc1dc835a814b12b402f8319111e045a044c51b166d02061a192c1064618ec26b85ef260a109425d85c924f2046c095808080ef017c89581b9034901ae586901480af015c18f840280af0fe46c180571b1a0ca41f080ce80af0fe46c18d85095e36446c4835d06d6361c6a3837f0b6a455a014c4d3011100463a781c4800b001410880110052183402b40298af64d9437685bd024e029407b40118af6001494b80110052479c9b182110766024402b86ed024a049c50283c102ba10ec29e8aaf00ee0e3a02bc57b02ca13cc0c088a326ca486c37589391cba049c158806a800b4a5c00291e726c608440b284f30302228c11d82cb01221bb44b68056847715ec94b800f23ce14740e2854517560a042bb421182ca13cc0c088a3095e064494b824b001e08ec108921b0dd624e42a382b10e320b2c0e24211801e1bb416582108477064422481910302486c32280c2830306040c882f9056e059425284a311fa09e20c0c38d0302136411d910d1b650e3617c82b7094a128c0b288fd0272329217cc52509160e3406541818c1a136426a95310766059425184a502724d8c1999297056200148f381c909e60604156812512da0be402b41818cce0ac40c044cb91b6002c4668518896b02e410244ab87420812246c52d04da305223dc3e5115110fe102805b017615941188dbc87e71bac1f9888c83f3123421f8f8a80af1af4043857b0d763204005847b07224dac02b835103f2070c0b4843a88f71bb4377936507620812230d0f51d82214c86c443d873a274221bcd6d0432356a1ccc7bd0fca1a1a185cdab01720c2a120c4dd08c209021c5d36b22010d9e990838b26450ba653c932284ab149c2958399087a454a0fdc4370386325c0e4838711b6002c295827904ea1bec17487f30252538423d885e836f12cc0fd81b6834b054462285ec82a3236c00585710dda14544d181c302a2162c0d780fc82a312ac2b889a30a02236c9b2800b04aa07241b58367089617644628eb30dda096c295824b26c60ecc0a884e90666069420981071e82276c312921d102512ae2b881c91346147c28a8eb30dda14ac255828126be069413c44ab91b6002c307858b01f911b6295844884e32fcc13843878a56576c1c3436791b6002c31e846d06cd128676c84a1044a4162250cfc100060bbc0ca8f132216139c29890f481e31334aae408b9452033a040c0f1295e020404544998c0e529211dc5d10452132a10bc2ef042d00d67f9823b004600d400f41378a6e45bc09b87da88f707ec064834088cb1fdc232447783221494631446b8322191429d441f856a0f721cdc01f02f2239219fc52b07350c6e2669168816f05a458640138022004a04fc09f016d094e55c8252839b096c19f416782ce073201bc58b006d027612d809c804f0c6c01340d5930e03545a242c1858239fa204c12b027612aa1fac6fb0a950f7604b81bc87b3181c66486f3119e21042f3858709d10f3e26884cd21e90ede26f83b6878f3c2c79e946721ad0dce1f280ce86d31c948da435fa7822842108c5510a39056e0ad847b0422395a1acc41f17e90d5e18183308683145469640ab94b2002c05540f786e60dd407b846a861b1284256860504250b8e26f85cb08e509ee13d80ca83eb1b745538d0e834b1af4a7e411d88aa0f7208cc12d2bcd01563cd87dc802b005402a848b09be4d7c00a824c822b11dc1c985c90b96024a02ac01506420cac1968cb100aa31d40d2811906da0d7c1c88437022904661968321002a0694195805518ea008c32684df1962014c577811906c20e44041411999622bbc63a864d00320ddc0d28115072e015c1a881350276232c53b8212822b047402983b080ab0cac19680150c9a0c841b4836b06ba045422f805503ea560408c82e2834b3a24112900882330f3caa44115865a0da408c4015865a04540298015023308b42db89c2822b0bbc1968115034a16dc08c41a586da047208cc115065a046419580dd064208b470b81f5225241ac84482f31d150456196936502320cac06e832100a60da411685b7000609b408a81f70f6644a4aa441158b6e0554281894103c60dac08a411986420cac1968119061a01fc514936103490c36196832b0642046400c80cb09be4c14359840914523c0a08cc359045a16dc4e193650bda032c254811885c737ec841908120d241d427f906c849b540c112820f1cb508161e38e4b096a3eac86184df0ace06d62e581690be10636177833a829f137c3594147871a486a0a1c5cb261503fe5dc85ec81ef1a9434f848a81d71c9424440e3829e1e12067c0cf1bf2406c1b680ea819f39e4067901b01c64b1482540cfa09a033c6c5903901c6412c0758361205e14d4a0c8321204d03ae7b38df1207202f4071904b019e362c2578321209a409c59487d70e3e01ea071c0cf1b1637e4196901a819f033c8258043008a3852067c4af209a40e41638e78808b40e46c5831f204e00b473c8f67017e) (ReplayFast.packedGroup 6 0x87c2b98599046e06e41b5836500c608ec75f8e3508f108ee9ef8062846f4acc2b98211046e3afc11890f4846f4acc10885730b3208dc031835d08c208c426481a10b32358c75884b51d5108de959821127be0e52113d16b06363ce2110c4df016d087e0d692b28423135c46d800b0ae607140e4820d0b9602dc2848512841b00640804207895e0dea0d0cdc727be081c70982311b8d034e10280d30342254c4f681eb1831081e25782068413137c0da42079b8e07246ff84df036a08646f241ef89ca139c77d41c7849a088411582151cb1014e0d8820500a6020a0d8c33500064a9c1988335095e00ec9ef93bb038e06c431f86ce836312bc9dd805300060f240d88e7c838f12bc68d861516b100ee0e38f8d1f0600ec72284af180e3e3a0e3c33500064a9c19a80530662108c01d8083066a000c02984af1a324dac4a0826d1a4a270a0d8c9c31726101c56840f189a203c2077c0ef038a06c42e141bfa6961cb20dbc28704a1049e09386731d3906ae2ee8b00832b12b42798d1482af055c36594b109ee07320a6c4c1228e0f4a046c4f3011a14ba086c8d9115d03f63998705174a0c8481240a3836e1bc410340638076028c191814d00c600fc00c90ab25fa31140ca8a8080c700ec0518323214a12bc102819500c6367c0a681cb09e203f42a48e992156468c0b589db0e62187439e9017021a3bf40158cc302e1043601d80a3064642940ca84f101fa15248558e9913b6187480b91a1021903f630a803b01460c8c25790a9040a06540318d9f1d3213340b594d513b20f5c39b81ed1dfa1d74893823301fa099400c9016832b028c01d83271b3e06540d59016832b3a64108803a829b3a641129017007605340ca8d9f03573a642578019234605ac39c871503222d2c77e414da02e3a6410284af007600648d180a300c6367c9b183d71df900ee9598205038e05346ff803b214e13144ec82051d32072c3dc81ef0e6a1ccc16787530e0a07c49b7850b0a1e02e477e84e30c2a367c0bb935b10f6405a0a6c14d0372416c74c803b0356429c10284af1a3242a426081cb02d61d4439987050a160b3c24e8ad307a5053610284af1a3242a47988e990cc20c6a01dc03b20b608ac74c403b9d3212bc051814d06f60dd40e2829527d6548c1478fdf041a00ec80b85a52395053674c84af2152028c0a681bf121208647ef41bf83723cc48538205026e3bf20a6ce99044a405a051c205014612bc0df92b3029906fe102860d037e028c5ec82090146000c199420984120d3405189b08413082432280a304f1082610480a300050826199901700ca08248554211843e089c106905b21563f7c26b81690859077e30689408147077c84982050146405c25781951a323a6417990a683bf12bc8548e99099a367c0b587390e2a4ff484941bf837e3a640e59093040a12bc85484cd0146405c0ef82ef032a3bf48538d1928c1077e849833502d60644398945f1df900be275802f130906fe74c81df202e000c19a81bf066508261138e9883bf000c25790a92126081474c84cd02d61ccc3829167214e077c168827883bf072c84982051d32000c25790a9099a05ac398873d186a1ccc3829167214e4b3c58c82d1214e006477e921b041200ea0e3c4af1a3106fe032822721550696a1d912e83031cbc03485968233123c08c849082cb098c50f4133854e2772093c3e507ce3a92092c09b03d623ba08fd28d1a1d046e11b8e7e81fb22a423d83e7215503de48080f701fa191413480cb2302129a07ec019120103de07b89010c7a191413480cb23020aca07bc4af2afd033605b95eb1619029617185188123317c4d84081819a254a00cc0650032020431e84d726be3c0a047c4b306a2014200cc081003218f403284d7261617b4982811f0b922aa4a858a2904e6103409591b8810318f40408089856e17b2040c63d09ae02dc1398279032202040438091012a002c42b86bb0d861b2c02e40818c7a09e40c8811104e6135c05b91cb095e535c31e84d70bda023c0df86490c1e001c590885680ef5114a2183a11469019605280f709ae020400580770646019404485cb096618eca31942d0bda11dc095929481ef01dc26b808100160c8c03280890966350c1978b8d065203da052c4d70102002c03b832300ca02242598d43065e2e34194863b014a518c07bc64909f60bd2052c4d70102002c03b832300ca02242e58d4326d60cbc5c683290c761924049868d072e448c17e4089848e04e2032c63b2616029404a8087011201945c6832900ee14ac040800b0c76172c2e2846b0d1a448c07b88eb00fa25c207bc3a9162202a2052c065065212bc31d837b2396071a044c065095e0d0c15b81c280cb18ec2f68065011201dc295863b09ae1a642dd406581122e341948323095e0204005863b09ae02941ba8065012a06bc27d85ed08c60bd2052c0890c7620045e74089865e2e341948077064612bc040800b09ae02241bd83710966171c2e580650372443c1ad8445012a04cc09a949d196901de13e84af0a2a0ca41978081001618ec07b84b30b9601dc18c888901f901de31d811b064601dc19f80f70b960ca4052837106f606e41c3910e80ef03dc25985cb06460ca4052832f024a0dc41bd812700ee0d3c1a285890506031203bc1b900ee443a093d3892861049631d811bab9e)) (q (ReplayFast.packedGroup 6 0x42c4e4818503d627645e58573008a032464b81c302c2056404f85150a3e04bc083822301462a248f38003099e55fc02f4107961a071a022c10b139206140f589d90ae6070c64b94e1139206140f3810b03d627645e58013152a0114615839d020d06160c2847a82c315cc0858160830b34941e04161800a0722085c1612ad2276415a810a82c30d3423d4159953a2a1c0f382f4821728f40f583c0813f39a404f810b04d21122085c10b02872e4c4d8410b84de027a084ccb10c9e2f040d78406811f023c4ec40e1a6d60e1206ac38903b2160a04fc6851cd21122047c3c103da28fa046d365075101160239568807300e4001852d0032050c080403982222aba01bd2b3001f0114194832f00be14ac28a808d0072062c0078573030e2c646ae8bbf00fa00f420e83230a3e004c44780370822023c24182f106e2042c5a1408f830e2efc0ac843902c24aa4084403986520cbc02f841d064615cc28f8515002645840dd8b6d265e175422285850b721bec1aa809f09060dc401c815901c102360228329065e017c20e83230ae6147c28a852b1102004c046916116da4cbc2c285b90df63292046c0470ae6061c58c80d4808b14ac2b9803f030a06b402f831f008a1be41b185b8808b14ac01f8a7d110214fc0d6852b007e061402f80451102068a009d2b30ae6207c295801307ea09e2009c5730b121fcc12a80132bea147c2b9881f0b1202345148935124215b40478340811b09542958573103e3294067401380260c7c1ae8d368027147c29582550ae6207c2c48013000614ac046805e84ab15cc12a92b289a719142958279069b0d344d8414d8f724b6c0a644d183aa229a03ac2f700e912e625c8f8e8993544ca114163a566235c4ec400b8016058a08bc60d022d0436005810c8147002c05144318c1a10c2047c00b011d0606306818080ef183403b40d58c1a03521cdc00b07350d9e0058366806b18340058034809f183402743d980160f6208ac00b02290d060058340848f002c123423f8c1a08fa1d1c00b074513160058568892b002c24a41078c1a041a03ac00b00e9014600580508273002c09c44bd80161ed2120c60d048112ee00584fa8097183402540938016024a01cc60d0071039e30680e6896b18345ec40838c1a020a256c60d0d61110e005844282071834081448f8c1a1d62241c00b0cfd11ee30686948103183404044778c1a24fa237c00b10d10ec630683b088d7002c58f446180162c821c2c60d070911263068b94888b002c46c442f8c1a2d1a216c00b11a1103600588ce880f002c46544038c1a19da1fcc00b29190f4e005858c879f1834a2243cb8016228a0acc60d02b10f1e3068950803f002c00f43c18c1a255a1dcc60d12890ece00584bc875318344ac438d8c1a260a1c3c60d12910d6e306895486a318344cf43438c1a269219fc60d131d0cce306894e863318344a542fd8c1a250a17cc60d12a50bd6306897c85c718344d742d18c1a259a165c60d12b90a56306893c851f18344ad42878c1a25a2141c60d13550a0630689ac84fb18344a342658c1a2532005c60d001509465f284e8849b4b640e1424b867a10ba11dd0310b3e40ca045c425011508de4d885eb0e41089e5158a3a82372bb4112811a82c71bcc46a40af8122005425783e520c902466b080910462367400c82251b0102466cc80af095e366c0de83611b2e14d40484151a5662762057cd95258a030a048c5290185018604892b2800b02bc030800501230adc5dc91c102a10186057852b000602bc0308091003201941b5852b0a86017a002c0af0a5601841b592fd000a11b42958162815f52e4030409180ca006401f40618dda15cc8bb92a70ae61bb446d800b015e1aac8ba822700c24acc28a852700ca223c55494b10346033c0488a88844f00649594211a4a24b52106cfbd1f7e19ec7dc418986ba3942087ce531c32395472280d98b3e3272039c0d925f20dac0398e8b021e030c744859f1d1a062423f83ab0f3a1f741b08e870a6a45bc7214189802a358474480bf1c85043e18f810f1d1a0dac74480151ac2370c1ae8e87122619c4721410f8a9e07240398e8b1d1211fc18f80151ac20d844898e43017e0f2a039c0151ac201cc6e18e8906da0dac1b08e911d1a0c7419480c30b3e13047438e851226038e0718b5280e701cc06cc4af1d2101ce03992f88187030c25790908187030c2a78e8f045a2cac0e4853506c241ca061ce8f27be418a052c3ef0f4d01ee01f80c2808f029403d8047045d01ee9598573254a011c46d801900f5029603193df00c64acc0528065199902961ca806280f72f2c1948205007e1a52023d2b30ae6166411b80470342087c108807b1d7e3aec6b18ec111261f8438f85bf040901ee95980470422087c0d08573079e05ac39c871f00f608c40b94047808e4f7c11d8047840a06e411b92b30ae64a9446d859900c60cb412580a51d7e358c75d83611d62011c4498ec100320834171803f0fe61a52023c5731d7e38dc29b92a525661f6c3f0913d0e2a036408784f30312011a052d2b30ae6018c19684d92b2e08140dc8361044e36b410c8ff5049a0f3c05280b6849b15cc1138f3d21ae14e495992a502d61cc489e83c709e606248bc42278b3213343f182268497018c19492b2847715cc75f81b91c6e14dc2cc8478846f) (q (ReplayFast.packedGroup 6 0x51e2cf800e828335e433d8d76814b3e6433d8f9680f701ec49b408f800a051a03dc07b065a08140478de106d60ca413b408f895e395c6428d790176514a03dcfbf1cae01862578037001d017e002835e80b3018c14680a4808f0014047403fa12e130459487d90e7605ac74f4037858e0812009c59f0409003e72a800f27be3e3a007ce5504623f041158f7f04122092002d2b30a4e003c03085ed001e4a9c00195db0a4e00fc002801304ea134c0fd91a705523ccc5148c530529004e00792a72bb6011421d400f8a4e4a9c13c800f008e149c01b8573000a004c95392ff043e319c022805f00f6019402c40478a4e4a9c652400f8a4e4a9c194800f194a4a9c16280ce807f011c00992a7259a00fa092c22504523b62084c00b0ac10406415882680f74a9c03d833a81bf0dcc000400581be4acc00284d3254e576c02280190491037e959846d000903162f08215009100167348004807f11dc21e89d6806f003c0454005800a17b421d92a7008a4acc01f8037254e4bfc0224037806e109202ec00b00b900be163909880530594504400180ae0004028802f095e40840148f5d0962000ca9080c500ca033c001852d285500a681184af20423d7401480c58b46018a014ce6f005205ac39a91632042178c2ad402f8002015c0288063043e3d7401784af00ca4084aa885a3138500be811800305d63d7410f802f0a5a1784a6d402f9cde0c5c0c98ef103960c9c017901280a300047ae901f1cde12bc810806316ba014204dc7350e66458c3828ce122dd01462d0816b0a621cd424e87068063110c1fc400180ae026c19580df000201441b08051019e0cb4190835d028239f47388b290fae1c7c0184051865a01440678321018a054473940c5821203f473e84ff1ce1014619692b3018a0dac30a80cf00460cb42578321060628a4a14859f04760f54814847f06fe286c0558051077624d2062c61506d6087c8d380cf065a12bc6688d4109220c8409487990606089c08081b9002a133c39785e9161a0312080c799234e033c5bc810302023d82000c0570136000419681250296054616390308297015c04d8361024a033c1ae8141858e0cb46fa905108fe21b47b54125800239cc1968e7d0b3a1f5c38f83610063370466d8e408003033c19684af0a6a00c41608e7d09820c8419e8ba71ce2139418485070f161f441a4870300021f12084cdf5083237b2080cf6b08323d7a018c32d099a12bc330916b0b4600c207ec4cd10ed01562cf805522d9037e19580de81ef137c9af820a81bf037c73a832d207a130407b816a81bf39d41968615081e137c06f40f7865a03f481e40df820208ac05b80148137015c257903f065a415c73f8321205613942988f6c80af36242578d910a7a015c6c7859f0133067c0a840758016193202ec4af004256ec21688fe806b09ac0bb83c9293500860058035095e0084135827a806b008400584af07e5008604f815500174d944d8852d001600849b28c091361002e010800b0c7e067c029400b829600842f3803500160f2c02e809f06720c4c1c2820480bb179c005802103362f9419c400b8042002c02981d30671014e9b289b08017002c01084af0dd61aac2f38495098a067c08440358296008400585e50bce1bac09e81f9013e077c19b819f0336026431782508043008401a859306560194005840d064a19940d88298806b179c2f283d308e60084195863f00ca18b4344832500a5008600585e50bce1bac25780210d961b141e9809908e600d465893b106a60dc201ac00b004217942f38473013200d402e81df03f101762f285e7013211cc1e9813d03be020c102403584da000a010c4af001617942f386eb00ba00842d2869301360c8403a818f0069026e375805d004215642d286670b061a4c005840d0cca109c2158c3a80bb1bac216805c8043000c00584af0bca179c10992eb0c1239948ea86eb01360084038819919ea0e6c15880de8137002c2f285e7061a12bc0a08376801717942f3800b0135031e04f82048137026c04f93651386031c102409b81361a7c35193650a5a08b44e140c7852a0e8423189c081374d9414a8463018e17942f3816108e602641e9857d08964d9430a80831382270c4d989bb02921b940928b85013607ac931893b0f29031e07b93650bca179c0b0847301320f4c348844b0482118c1d889c31372212c4278295138226cc1b480c681ef104c2f285e702c21b2c351936501ee084c13689b082c31a8c34885a502c21bac17241618bce1a4437584e90c0e164c2d285ff0d464d940c382a102c22954528825d0309061e9b289b8830b033c20a846314ad05862ff84e90aa606cc203414b8bca179c005c4730996002a063d3650dd2052c3758615030a104c20a818305b249ac3b8876f0896113439387970fd60a544de89bf0c0e058449384e9138626ec2be823524ee467c5d884c1018d06169b2953b03070a844db400b8ae6002a0b1c26b0305058629383d8822f011c08b40578032015a0acc45b0bed04d62518134825f12846dd4017802e04ba09ac4b3048d03560e280d501dd039e2b980e6821708a4647410780e63a0a06fc17b04060ecc45384d1026a04ec07283bf0cda20ea064c5c701bd011602292b30969011625a80450216027c0fd40a382c643b2022c9c9030a07ac4ec85730b6e) (ReplayFast.packedGroup 6 0x509c24083b90096020c07d871b06220d94578410f88360524244883f0281038620d82fd030e216c42e89fd0742038c63589f301c227c202ccb6d22b60044188831d0646020c02c410781c62852070c0eb01c1038e131886681c34b3c4ef40df84be164206cc5f9082e5072061c1eb0b021d343f787cf0b5a05b42808198817700fc02b40b585562bda054c421074a24d4188813b075a092c1c940858b3e166c04240a3847e019e0048629030a470415489c501c226c44db89c70fda0b82004caa9083a04f423184af06f6002455492890dde06e4033800b00ca04c40088335050a077c05d40678d4e19940f040098382480c377813d08c600841038aa908ce4a2411f89b9052a061494a812d0256028c2ba8371039e1aac17b92eb00ce21241cb85b1016a4f1c5c880090186095c0b680d91366125c65280a881b31b9c2c087cf23361da40c184b6818750c4036824c816b01940e39431278653b402d40a3804204c41e5950880c317840bf405580220144089803f095e049c44883e107ce3b6476b8ec11da601541ae8eb680a3089401fc0430022037a01dc4bd053900be061806280230c94195832f095e00bc00893df014600ec01f8d1f035900fe197832b064a12bc017801127be00ec01f83eb1da20d944858eb4807f0cbc1958325095e0044030803ba7be12e476a8ead1a3e245a008c4af06560cbc03180c300220cbc02180510656018c0178097095e0c9401d80b52986017c1758bb901060d3c12490bd007e42fa05ac36500a2017c175823d010500be19780d9016a0cac2578325005e030e68f80c31f1900be071802f1b8a0624722402f9a3605ac399870527f600ba071ce0703123e3206cc0b5095e0c9419793df01b2038c6e581891ca5038e9ef891700c23ab206cc4af016a030c197832b095e347c1e240c38b4e051a05ac4af06560c94197820500c64f7c68f80b51d79004600184af06560cbc0c7801100c608149ef8d1f1d7a32747114011831e12bc192832b065e038c197832b064a00440c784af1a3e036406181b9020e3a8c70f8ea1026e38ca083c10f1daa15e471d40c39a36041c0f78ed501860c0423c877b0a6a458c75a884706ca3b420f7c107021f018464e8e2880c3018423c41079a363a8c70f8e951d42041ca0c936f0a6a1f5474b916306ca211c74f40d9895e4f7c08781b901b2073611580c2821f335406cc1ef0a6100460c784af06f60dd408784af1a3600449ef816b1a321ce4399871f0e0a036466d8e0681b307bc2854011895e346c9dd80b1059200440378b9901b21dfc3ec83011c3e4dbc75040d98e1a03647138eab1dae30d410e81cb1e56399a06cc1cd1d5a388406c8e94839b245c6e28189817a079a087c18f095e038e00780e3079a2ca43ec873b1a3605ac08740a38312011c03183251d4e028c0328ebd040a245c25793ba83133ae40e683210311073675c803906620dac1f08eba83130f9403140a39d820e54031804707ce3ae204cd43b0131011e0e68205008e025c4d84047808e0094181831d014618fc0438b41260a053c09e84bb0849028e194832b0336011c0e6836b0e8e1ca41484047865207341b0836b004a0db41958303080a028c04b81892712011a0c4c04503122ee402341cd865209041b081cd228a025c11341cd863a0d840e680a50482025c113838b00890906195836b271207340528097048209bc1b58097039a02949c48269121a0dac9c4942c84df0db40e680a50452544c11893ba84d3067c02341cd839a04f41e841cd804a0c7426f809706c204541134157839a075c0ab425d86fa24ca12ac05b0671094e02d85ed087506b62cf8e5283131a0462c819b02f605e423540e195860a5205dc0bb095e003c10282290b3e0f3205dc05b033d018624e890e80b7081402d80611ca60384722406180c202ea070c4af001e167c8d885570ef219d4382850f0bbe2d0403d40bb8456030c44384e1015705a45a0405b895e003c102805b0c7e0edc21b80ab01c202ec2f69365035903862cf88868157016c055820500b60c1426f831d06c2045431f85ed26ca04f4113405b80b612bc18e80a501c236f41188de081c3003c10280bb01c2394c72b8e4702960e9c72483ed03110386102800f058e1382002c00501c10946002892c830300140c04077800a01da027c005009d08fe002823e8437001410d40d7800a035a120c0050481092600284f4848f0014129423b800a10a211ac0050c4106a600281a8810700140414103800a040a116c005247108a600289d8844f00141d84223800a0b4a10fc00515a10856002844884270014a15420d800a44a20efc00503bd082e00294a084070014a2141fb800a486a0fcc0050a5d079e00283c683b700144f541d9800a28c20dac00506a106ce00283428363001419f41ad800a0b420c5c005144d061e00289f8830b00144e1417f800a0a0a0b2c005050105860028a2e8283001451c40e392c2391a055c4df095e07246de81b5093d029605584e106d602946bc83ed1aed029611c8205095e003c052836b06c20a2c18e80e302c205041f68f9682c30fb47ce41418b3e14d45a988730aa9038e7cf817f1f31029611c836b06c20814257800f051608342cf8141063a02942f191eb1f3e038c7dd40ab865608e200bc0ab026a4dac0ed801682a308c403d414b895e)))) (q (q (ReplayFast.packedGroup 6 0x53dc8d3874700fe28a2024c25122a100b626c831f0652006405a802d004a12bc196836b06c2021c024807f074606e4065404985660f0c080808510f202fc040402d865a0c7c194801909b202d412880c1095e01e40168c2d00ce01fc2d1817f036a018420b8db4805b12bc0e281c9005a057c3a58049220e434c87f830f1db1012678380f907ce3b32016c5a301862fdc030802d0092086467588948187168c0bf84af038a072403f874b036a01840db8417099a10d4867407980320ca403d83e700f1030623a843e816b0064194852d013e55dc296809f00320f9c03d40a982320d741c98391025a4e52049c5b50069022e2778409032901a6049839680cf04bc1188d66804f02d403380110116030c05480690846030402d80bd017e355401392c51a8902d603380110116030c05480690846030402d80bd095e02fc6ab8d55063a4dac6a694190a6a353c1ae80b4811701a406184af084600440e5800908fa17b404580c5099217842f182e2818b0eac0f887550f45030617580c10b69030e05484af00ce108c0088009040a068401a80d30172030c18581410bba17b40b940c38022019419483788183448c0bb819c816b12bc0e2819b179e0754060817902f60c0c18288a7052e0ef408640a980d2108c00880090146085412940a3a59226c2045c05b087501a6257806706520c8c9b5814480cf108c00485ed00d2004403391c108460dbc245406980ce47040238423083a004403280e7045e122c13c815d0916064403483c3019501a6904838f1b420f8c77f4067884600242f68069008e107437e924900ce0d1a034c4230022002404b80a3057a17b421d887904f20dbc88980950a4a01a2042c82b185901660928e7f04624162025c38f0456158a01ac29501160ccc061804b26ca0d6c06f827d054e01649418083010a0854296803508620792042c0590116037c9b2835b04fa0a9c05a4059a6ca0d6c06f808b0109012e06282650152036432a808b0666037c025805907324e0a06fcb93018503660f380c30b462e4c2f1808b0666113c13e804b00b207d2054c26501b2022c0418333089e195406181e70dca178c9a1880d0ece02a418c84ad075e124c090925481b309942f1808b0666113c32a80c303ce1b943418487101a202c090804b0f861d9c3f5848124aa104c1d680d90632123424c809f26ee0e1a06cc08b082a0cca061c2f90116006c199408ba592037c004835b04fa0a9c06c808b0186178c053826508a20b5412d840306b210c206fc00906b609f415381df042a029c132808b018611442f183b91a1e200c3af9349230e0bf40f9949918150366004835b0cae0ee432a826501160aac0ac40c5a6ca0d6a053c097014d030e04583b90cae016413e82bf03ce1b6418c827f05f217742fc80c304ca2f241c384030afe119406c40c388a2047c40340b583ce0ccc22980b481170abc0df808a816b49ac90380832b7212b2045c5eb010b079c0ef805904fa0ccc229926b24da481c0418771083612b4089876705f202a41324059854e09f200dc5e10c2a11f420d80590186006c04283ad0786031404580b501be062c0718a0b04ce274a06fc5e100b2030c04283ad0c2a0f0c06280b5029217e417d8c6d07424d940a040b5816a0c62062c20f26ca17b402440b58bf2106c0b787fb0f5a0fec9b2812318da0d6a00dc0c300b2106c370847d0bc21854062831905fa0f3c9b6808b0ff61fd413987ad0eae006c99c826503e602d421740c588361784062810f01c21efc12f87f70b2103169b280c2810b030c20d86e1010a03140a4810f09121214896844d02c1031602c8319010a030c30a847d084a106c37085e1018a4db43fd87ad11d209949b285ed08be0aca062c61501d50216061861508fa016421284af083617843df87bb0fee03cc06283190bf22ce412d9365080617b41ad80df220e34a404240f38186185423e8059084a106c2f0818b167203ae9b285ed11210316061861508fa0164212841b07424d9406240df884a0ae4062c5ed07b5030e02c841b0dc2178414a848f030a26f407183a1091226e49ea87c304b6312c4d887ed018626ca02cc41b0bc2031402c8295030a12243df87bb0fee1e4c06f89b50c2603cc5b683071762545c4dd4059a6ca0162062c05926ca016420d85e1052a061424480e30f7e26e43fb80df136a0314886916104ce26c2062c4af07fa0ab422e847080b3106c02c80f5021e1f1c3b980c5221a03ec4e381851096213c3ba89b9259e03ac4d940fb80b20314a82910d020e117c07d4107826e18542f0841b0bda016407a810f0f7e0314a8287a5075a04f41f88453020e050209ec47d01060fac22f90f0826f0c44089813c818b178420d80f5021e1efc3fb80df01c21f1c3b981490c2a17b43708049018a45841078136827b178420d80f5021e1efc3fb80df01c21f1c3b9814900b218542f686e12a0a06ec062825b026f23cc16b8a1504ce277207ac0590c2a17b420d835b052a03d43de87c70fca1dcc3ba827d026e04f423e808318d60ee4155822e827b044c14a413783ce541413280c5035503d61ad8453052a079c02c83ad0c2a17b420d86e108fa03d424081210106044ca828265018a495494681aa8227117c49340598c2a17b420d86e108fa178402c80e104be16443fd87c3021e0d6c14a84531432) (q (ReplayFast.packedGroup 6 0xf61188f04806f00041188da4805f4f7c00ac231191d0006000802f04560052017c001044a00bc02180bb0032073403c8225008602ec00884af005e006468d8001008608ac0b587330e0a00dc2d0822926de063c77b83e51de900de057908a805f00041158015002233da000c02f000e00f41958209006e0dac0008ffb07c253c2000c02f007a0004104803700ce0c84257805080d7053c00581f680cf001c44382050296025c0c24037805e000401e820906560c8401b84af000e08640288ffb1bce1ebc80080fd10da3f2423f835d1ffd014610c84c70f721ccc38280510b4208a4179936f031e3bb2028cff5158e3f9a01bc4af000e003c01b8886807b173c017800700220c84028803d09520aca028c321095e548c0e28345000e12bc0a880510022001c118818505ce5544041405184621322000c02f05fe0002017c011095e014401781050032346c033816b0e661c149ef8d1b17160d2c2d0822926de063c656406781da00be9ef807900d6014403381690bda01ac03c805100ce15649e382af030a0064257802e80cf12bc040811100cd02060088229010e21847a1407f802e4902035c05100d605a425785ed0ab2548c9e3406b802212bc0354079a7be0044257800f099a05acaa7805100321ccc3828f8d095e0bbc770802f26dd01aea91910d094d019e29185a104621282030c5a306350006021822500010176004806a80a74b3c02440299362014c027936513ba4b3c4e6865700ba276c114803500c2275c1d08029097e1fa4152821080bb050c029c05d139e014c099405d842a273c114803500c2275c1d0953b24d6104c225806700ba068a033c06113ae085411480350742273c935845313b9018603086291362273c01a8215045200244ee86d900f256a43b587e504fe029c03389da80f3002411b406783562752030c0a300c2276c00489dd045212bc65285df04f200247b7822d03490186051821480af0d6c143828f14320b2a027c04f0092018402b81bd0092013c030803503d60ad425589c080af025c01a81eb040a015c01a4061809e01845c9818480c3076400d8be080af0e844e0404f80921bf48d382c32712492420e844b0c5200240c289c50d5e26fc4de932b0b02069c4db404980ce012499580568093278c4d9804f03b60b3c200803505b61dac3f2804913d200244f782a7009e01244f4800913de27b40ed80a70356279a027c1db006a01840278453054e4ac2027c04f004227ba030c9e900c203744d94061806a013c0108413084627a40ed8441054e27ba027c035009e01e414f81db0dce07b4ad4876b0fca018404082af13c2195c2f191d3089620c403f4081809e01e4030829f03b61b9c0f695a90ed61f9403f84230bc62c0437a9477149501fe02789e880f300244f4406183b61b9c14f81ed2b521da43af804f13922b3437a842302c62aec527829f055e0bb44f093491595013e14f89c90a5a12bc0ed804f256211042258453082604244f7404f809e19d403082af075101864f7803503b62784229806105464ac2030c453236a1ef43f289e10cae015c55e868680af278402b89c913de01e402489ed13d20bac133806080f32e4c4d94067809227a2030ca1913bd015e9b289b2809f02341c64049806a012425581da809326cc20f81de80630c44198813506ae0c14018403d86d60cc2016c0cb2302012a014c1490069005e296809f0876002c0328521000e07442f885c904c1001e016852d002e001c194831f0052469c154803d009228a4698845880930c54067403d863e0ca400380170052349415491a7095e089c11e834507d100a6016852d06520c7c024803d00be100c0ef8205073e0e8401480a90ec100f6024802d0a5a005c0038329063e0cb40678057032e018401e814f0442102c0818834809300b4296800709b20cb4024912300ae013c030c43b155e02fc01a404f800e0ca4016852d065a13640249123019e005c18f814f2396024c0dc819716f200f42058a2880930ba41b3402d800e12bc18f84d9065a00b402481fb04760114102800f009e273c64f80571c823d7c76e84cd01a208a2027c4d9005a012411d8045044607e400b800717720aa465b808b02b50126003802d065212bc18f84d9009231d41b581c48093027c1828205095e020c21d81c506c20452016c007005a012404f843a809313641968007002e07e40dc84af0436088c29f82470512022a016c01709b200b410581f909de115c116402d802e001c194831f09b2145c04f8541040a093c41a8157234e0aa41a28082802f001c2578017005a070c0f485cb038d00b6003848a802f12bc0e4800706520c7c26c848b01fe12bc64b8025029e11bc2f684af005a070c012800906c2005c514804f019d00b607b8aae800f00640168007045d010604b8180800f00b405a806100320ca418f800726d60102003c02d016a018400c8329063e001c020c20529ee1d1c03f8102800f136405a8251005a00642578007025604ec63c81dd0d7a035c0dc8747048a0352003c04909b202d4128860f0272001c030831f065a019c0f180410d9609cc12c81fd060a007a033c4d9016a0944024860f0272019c230825903fa0c143d54067816a0184139404989b202d41288061005a045c0fc84ef009204ec1384061805a018429680c680c300b400c8329063e) (ReplayFast.packedGroup 6 0x2e010800b00c200a40cf801107ca012a010c02100da0024011863f001612bc058837b06ea01bc04785c9168600c45ce4023804601b401040238012008404f80230022066c00584af059201440524023801602ba010c00b0012185400a863f00c201e40c69317005d005603083ef00f50036027807d043d002e0048015001a12bc0058405013d002e023831d08460044209843b040a002c26f862d03a20c1404c80831a860454640835d069e3c8c218823505250056004800d0c9a137c0358cb100ea12bc00a809f03a217c43018381009e4d9c0cf809d004601a404140158012003432684df00ea12bc0e8801383fe013a006c009005209ac2578013004207240398047004a00541778321001a021c26f8040802b12bc00981c9008e002401081c30052066c00a84df0d7e17c200ac0a90195003602382390ad60032009c0130022016c02380330069004e004802904d612bc009832100460134043800b00d6137c0e887b30192024403e8015012e06e401d82bc802b12bc0e2823f04fe0abc106834501060052043c0ab2302209c5f8815f17ee1d1c20c809306ba0222009c0090052066c009800b09be17c40468097004a0ce4043813f02a50236004800b09be17c4014819b095e1afc0e24013802601b4014819b00260234054c72901550236616808d017200d2009c239087e00d2007c081016900260548081095e003c00480790026017a054c00904b60284053cca5003a448a050c1990051002600484af009d01b604b823e801300240368011010202a2036c27904e6002411f93652aa217b4050808105de02cc0368745010628a4a7b40a597e214cc665815e814305f405480a7104d0026004803c803717844e2400984f209cc05085ed00124d944e0801b1389028603c823308aa047403d819b0022012c30c84c30fa21cf40ba954f0642028204cc1a50b6a05940d892930365013e01f8099007900ce05280bf017a00ca024c1cb009d009e01380488003000440d40458396011205ac4d1009102ce10b8048800b00140244073800201ca057c001024d02b6000923c815700040db4071839601c2054c36f009101b60368048814f072c0d440a58002500a051c9970091026e14d8048812700040744091800216a2047c0010705023600088948117000450e408980022ffa042d33b009102060e581de80ff1fb4024407d80024eea03cc0011ca5019e0008e6680c70004737406180023912025c0011c9d010e0008e42807b0004720403380023512017c0011c3100ae0008e80803f1e1c024401d82ee012200aceb9000300a4000801d033e001c9ef8219002a08947e2401d803e0054015801d002a4f7c1a5402b80320ed200fc007003a12bc00a8887005e133400f816b0e6a0d848b187af16a23f2200fc4af003a001c017802b003d00be00a944e8057001c0178015099a2f4439c871f059a1eba00fc01507bd007600f801d0a02000460480890065007600e801f895e086400f801504563f6a00fc7b90e661c1400a800d11be16842878cbf02990076000850100560cec01984df000214040cd8015007a00941b081b9012e021c021890d02f605e400f801d057a002c1394043895e08640ef8015001e3c547a6858f040900f601980010a02066c25781c5007a24340bd81d702ce09ca01ec02b006612bc10c80010f721ccc3828501002a00f48e5861503a62a142878f4b0b423f9a01ec01503be3d441f08f52805700ac01e8b990f721cd48b187390efa12bc10381b90432369c00a854d1716111c792403d802a0ed2015c0010a02066c257804700662d04015869b0aba0c7424d8254806700542e7402f802a00046be4015805200bc00a80070002067c0cd8be3095e00cc01e8067008500f60de802f002a001c000819f17c6019c0cd403389be0824031402f805200cc00a84af007a00bc021c015000e03c40528001045602442b7822e807b12bc0e48033802a001c000819f03361ca41048033008e0dac1594033807a00540038001033e066c3948243095e03bc0e29523035e075498a8201094a036c88980ad1db600cc159403d802a001c000819f0336090c1fb84af01de07140eb85aa805f137c031402b94b6002c976401580520054021803d095e00ac00c8001121a136c9e3402b805200bc01e84af0086072c00a819102ba0004115816b01221cc4118873d1df200ac0b88233005900f60148015007a010c000819702ee122ca75822500f9010e0148043002a012c000819b003200b4030815480971ca412182bb0096018e9af802103a1018613381de808700a400a8001033e010c480848b09ae0332021c0150002067c021822506e6018a021c0650915005600a806100860064000833a80c300542e5816900020184014406383be08947ae406180fe067a021c01501560054032803d800200de0cf8028802b4f7c00a8d69008600a401b84af02ba13b403183e300790056021822506e60052021c079037212bc0ae816b27be1cd401b8d6922c600bc1918063010210d40309098805f00bc9ef8d69095e148c021872927be05740b58063013610ca040c0011ad610d47964079a7be00bc257815d006e35a403c83d7007a064404f808e80f300bc0218729094e014612183f700a2019e16e82df05520ffa028c243095e02c4a9180b30b55010e000819b0051))) (q (ReplayFast.packedGroup 4 0x10ea005c009000a005c652803c800b002408880090032001c00286450a5a027caa740058026002400c8007001647040aa8011064608bc00282670059001602280048017004c004800705520ad415b8011064600a413381910a4a015c0058033003a06e4013864901461092009c01507ba004a00ac013055e025c0048007095e071400a8323068a1d9200ac4af0026025c0e28009000e006401481912a9e020404287648027002400c8007047e0052008c0090032003600380ae8013003400480210022004c001801f0dee34348ea8070803f00340108009177217b402a4013801a008402a803f00220024257805305d6000c03f93c70026046c0e380230406079c9bd848d196204b400f81b9041a022a011c5a1041e019a010c037001b002420f800c803b0114136826705520adc02b81eb03090036006804900110036006800900a612bc014826704da00848e0801d278e008c0088f0300fa084a011c00900a600a4133801d278e12bc006826d004206f409885ed004646e409581292382070c0cd8025012a026c14680e4804b13b40cd402386d6137c1e591c2803b0024257800d005209b400e4021856e17b400ec18500361322006c00900a626c4133826d001711a415b85ed003601ea004c00b01020084004800b013e12bc050801d0019) (q (ReplayFast.packedGroup 3 0x2ee42f680010092000400280070006122c154800917720cbc8d3803f002e01fc03b8aae800f001c0048005002e03fc000400780160014004800108760bac6928007095e14f402c810b155e089c05f85a304b9002e00280090002349400b801b00550006004800b09ae0014000803f002e00e4652819300be100c89183a100ba1d82005c00100120cbc0064001895e002c0e18009000a122c26b8029032e003c0008042801f071c2e5800e8017002c0048005002e001c0088065042a02040cb80a706e6018a008c009000e002c00280170a7a2abc05f84030159002e0048005002e002c2928011016e07fc01e4011800a) (ReplayFast.packedGroup 0 0x2400280170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36431 : (runProg 6 (evenMask 217) (s36431,get4 s36431 0) p36431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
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
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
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
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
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
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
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
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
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
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h42 h76 h82 h86 h88 h90 h100 h102 h104 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u42 (R u26 (R u10 Z469 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z475 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z478 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z479 10) 26) 42)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36431 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,Z7630,(R u1 Z8 1)⟩,⟨(R Z1282 u90 90),(R (R Z4998 u12 12) u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2219,Z6310,Z2219,Z2219⟩,⟨(R u63 Z3037 63),Z6995,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4120 u12 12) u76 76),Z7720,(R u102 Z277 102)⟩,⟨Z1465,(R Z5211 u20 20),Z1465,Z1465⟩,⟨Z2475,Z6534,Z2475,Z2475⟩,⟨Z3197,(R Z7237 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),Z4540,Z7843,(R u79 Z657 79)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z5835,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2647,(R Z6646 u104 104),Z2647,Z2647⟩,⟨Z3317,Z7357,Z3317,Z3317⟩⟩,⟨⟨Z953,Z4811,Z953,Z953⟩,⟨Z1980,Z6080,Z1980,Z1980⟩,⟨(R u63 Z2815 63),Z6818,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,(R Z7521 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3954,Z7650,(R u65 Z62 65)⟩,⟨(R u26 (R u10 Z1300 10) 26),(R (R Z5035 u12 12) u76 76),(R u26 (R u10 Z1300 10) 26),(R u26 (R u10 Z1300 10) 26)⟩,⟨(R u100 Z2276 100),(R Z6371 u88 88),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3092,(R Z7179 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z328 79),(R Z4182 u14 14),Z7747,(R u79 Z328 79)⟩,⟨(R u26 Z1501 26),(R Z5289 u20 20),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2525 113),Z6562,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3221,(R Z7254 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),Z4678,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1848 100),Z5956,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2687 100),Z6680,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3380,(R Z7410 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z1023,Z4894,Z1023,Z1023⟩,⟨Z2050,(R Z6182 u82 82),Z2050,Z2050⟩,⟨Z2872,Z6842,Z2872,Z2872⟩,⟨Z3694,(R (R Z7546 u88 88) u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z139,Z4038,(R Z7672 u104 104),Z139⟩,⟨Z1364,(R (R Z5068 u14 14) u20 20),Z1364,Z1364⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨Z3115,(R (R Z7203 u82 82) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z373,Z4320,Z7765,Z373⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5458,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6588,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4736 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1886,(R Z6002 u104 104),Z1886,Z1886⟩,⟨(R u113 Z2733 113),Z6711,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,Z7481,Z3505,Z3505⟩⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R (R Z4917 u12 12) u14 14) u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2131 u106 106),(R (R Z6208 u82 82) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),(R Z6905 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3761,(R Z7566 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4074 u12 12) u76 76),Z7693,(R u65 Z221 65)⟩,⟨Z1401,(R Z5145 u14 14),Z1401,Z1401⟩,⟨Z2384,Z6454,Z2384,Z2384⟩,⟨(R u127 Z3151 127),(R Z7219 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4464,(R Z7819 u104 104),(R u65 Z450 65)⟩,⟨Z1651,Z5740,Z1651,Z1651⟩,⟨(R Z2593 u82 82),Z6619,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3270 63),(R Z7310 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4760 u14 14),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1957 102),(R Z6034 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2781,(R Z6753 u82 82),Z2781,Z2781⟩,⟨Z3591,(R Z7504 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R Z1179 u88 88),(R (R Z4954 u12 12) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 (R u10 Z2149 10) 42),Z6244,(R u42 (R u10 Z2149 10) 42),(R u42 (R u10 Z2149 10) 42)⟩,⟨(R u42 (R u26 Z2981 26) 42),(R Z6958 u88 88),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,⟨Z3816,Z7594,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R Z7636 u104 104),(R u65 Z21 65)⟩,⟨Z1287,(R (R Z5004 u12 12) u76 76),Z1287,Z1287⟩,⟨Z2236,Z6330,Z2236,Z2236⟩,⟨(R u127 Z3051 127),Z7000,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4142 u14 14),Z7724,(R u86 Z285 86)⟩,⟨Z1478,(R Z5236 u20 20),Z1478,Z1478⟩,⟨Z2479,Z6539,Z2479,Z2479⟩,⟨Z3201,(R (R Z7241 u82 82) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z669,Z4550,Z7850,Z669⟩,⟨(R Z1786 u36 36),Z5855,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2669 u20 20),Z6655,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3325,(R Z7378 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z966,Z4851,Z966,Z966⟩,⟨Z2015,Z6087,Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R Z6822 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3661,(R Z7526 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z3980 u14 14),Z7657,Z88⟩,⟨(R u26 (R u10 Z1304 10) 26),(R (R Z5045 u12 12) u76 76),(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨Z2300,(R Z6390 u88 88),Z2300,Z2300⟩,⟨Z3097,(R Z7186 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z340 79),(R Z4194 u20 20),(R Z7752 u104 104),(R u79 Z340 79)⟩,⟨(R u86 Z1528 86),(R Z5303 u20 20),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2529 113),Z6567,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3225,(R Z7260 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z742 79),Z4696,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1858 100),Z5970,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2691,Z6685,Z2691,Z2691⟩,⟨Z3399,Z7424,Z3399,Z3399⟩⟩,⟨⟨(R Z1048 u22 22),Z4900,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2055 u36 36),(R Z6190 u82 82),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2880,(R Z6865 u104 104),Z2880,Z2880⟩,⟨Z3716,(R (R Z7550 u88 88) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u12 12) u20 20) u36 36),Z4046,Z7677,(R (R (R (R Z167 u2 2) u12 12) u20 20) u36 36)⟩,⟨Z1375,(R Z5091 u14 14),Z1375,Z1375⟩,⟨Z2347,Z6426,Z2347,Z2347⟩,⟨Z3119,(R (R Z7207 u82 82) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z378,Z4352,(R Z7777 u104 104),Z378⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5496,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6595,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3256 127),(R Z7283 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4743 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z6008,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z6720,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,(R Z7491 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R (R Z4922 u12 12) u20 20) u76 76),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u42 Z2137 42),(R Z6218 u82 82),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2946 113),(R Z6912 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3765,Z7573,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4090 u12 12) u76 76),Z7699,(R u65 Z232 65)⟩,⟨Z1427,(R Z5169 u14 14),Z1427,Z1427⟩,⟨(R u102 Z2394 102),Z6474,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3162 127),(R Z7225 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4482,(R Z7825 u104 104),(R u15 Z531 15)⟩,⟨(R Z1656 u88 88),Z5750,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2609 49),Z6628,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3274 63),Z7321,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4766 u14 14),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1967 102),(R Z6046 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u86 Z2788 86),(R Z6763 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3614,(R Z7508 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z1191,(R (R Z4962 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u42 Z2153 42),Z6260,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3012 u106 106),Z6970,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3827,Z7604,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,Z7642,(R u65 Z25 65)⟩,⟨(R u26 Z1292 26),(R (R Z5009 u12 12) u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2241,(R Z6350 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z7020 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4160 u14 14),Z7730,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1490,(R Z5254 u20 20),Z1490,Z1490⟩,⟨(R Z2502 u104 104),Z6548,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3209,(R Z7246 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z713,Z4632,Z713,Z713⟩,⟨(R u100 Z1796 100),Z5859,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6664,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3352,Z7390,Z3352,Z3352⟩⟩,⟨⟨Z1005,Z4857,Z1005,Z1005⟩,⟨(R Z2024 u104 104),Z6092,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),Z6827,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3670,(R Z7530 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,Z7664,(R u65 Z115 65)⟩,⟨(R u26 (R u10 Z1308 10) 26),(R (R Z5051 u12 12) u76 76),(R u26 (R u10 Z1308 10) 26),(R u26 (R u10 Z1308 10) 26)⟩,⟨Z2318,(R Z6398 u88 88),Z2318,Z2318⟩,⟨Z3106,(R Z7190 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z346 79),(R Z4210 u20 20),Z7756,(R u79 Z346 79)⟩,⟨(R u86 Z1535 86),(R Z5309 u20 20),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2533 113),Z6572,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3232 63),(R (R Z7265 u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4714,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5990,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2700,Z6692,Z2700,Z2700⟩,⟨Z3488,(R Z7446 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u86 Z1057 86),(R (R (R (R Z4904 u12 12) u14 14) u20 20) u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2086 42),(R Z6196 u82 82),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2896,Z6870,Z2896,Z2896⟩,⟨Z3733,(R Z7557 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R (R Z4052 u12 12) u14 14) u76 76),Z7682,(R u100 Z183 100)⟩,⟨Z1388,(R Z5115 u14 14),Z1388,Z1388⟩,⟨(R u42 Z2354 42),Z6434,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3123,(R (R Z7211 u82 82) u88 88),Z3123,Z3123⟩⟩,⟨⟨(R Z401 u104 104),Z4426,Z7793,(R Z401 u104 104)⟩,⟨Z1617,Z5647,Z1617,Z1617⟩,⟨(R u49 Z2550 49),(R Z6602 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),(R Z7287 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4748 u12 12) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1900 102),Z6016,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,Z6726,Z2755,Z2755⟩,⟨Z3546,(R Z7496 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z1153,(R (R (R Z4929 u12 12) u20 20) u76 76),Z1153,Z1153⟩,⟨(R u42 Z2141 42),(R Z6226 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2955 113),(R Z6946 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3793,Z7578,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4102 u12 12) u76 76),Z7708,Z244⟩,⟨(R Z1442 u90 90),(R Z5184 u14 14),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6494,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),(R Z7229 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4504,(R Z7829 u104 104),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5826,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6634 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3294 127),Z7333,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z938 u20 20),(R Z4772 u20 20),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6063,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u86 Z2794 86),(R Z6795 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3618,(R Z7512 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1205 u20 20) u22 22),(R (R Z4979 u12 12) u76 76),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u42 Z2157 42),Z6276,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6977,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3832,(R Z7614 u104 104),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,Z7646,(R u65 Z29 65)⟩,⟨(R u26 (R u10 Z1296 10) 26),(R (R Z5031 u12 12) u76 76),(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨Z2248,(R Z6363 u88 88),Z2248,Z2248⟩,⟨Z3085,(R (R Z7174 u82 82) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z300,(R Z4172 u14 14),Z7739,Z300⟩,⟨Z1496,(R Z5265 u20 20),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6556,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3215,(R (R Z7250 u82 82) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R Z720 u74 74),Z4640,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u100 Z1800 100),Z5869,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2682,Z6675,Z2682,Z2682⟩,⟨Z3372,(R Z7400 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z4881,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2029,(R Z6170 u82 82),Z2029,Z2029⟩,⟨Z2859,(R Z6832 u104 104),Z2859,Z2859⟩,⟨Z3688,(R Z7538 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R Z7668 u104 104),(R u65 Z126 65)⟩,⟨Z1357,(R (R Z5055 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2328,Z6406,Z2328,Z2328⟩,⟨Z3110,(R Z7197 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z365,(R Z4242 u20 20),Z7760,Z365⟩,⟨Z1542,Z5440,Z1542,Z1542⟩,⟨(R u113 Z2537 113),Z6582,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),(R (R Z7273 u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4730,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5996,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u49 Z2719 49),Z6702,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3495,(R Z7461 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u86 Z1110 86),(R (R (R Z4910 u12 12) u14 14) u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2122,(R Z6203 u82 82),Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u104 104),Z6881,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3756,(R Z7561 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4064 u12 12) u76 76),Z7687,(R u1 Z200 1)⟩,⟨Z1393,(R Z5135 u14 14),Z1393,Z1393⟩,⟨Z2377,Z6442,Z2377,Z2377⟩,⟨(R u63 Z3136 63),(R Z7215 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4448,(R Z7802 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1630,Z5700,Z1630,Z1630⟩,⟨(R u113 Z2570 113),Z6612,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3266 63),(R Z7292 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4753 u14 14),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1907 102),Z6023,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6730,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3575,(R Z7500 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z1171,(R (R (R Z4934 u12 12) u20 20) u76 76),Z1171,Z1171⟩,⟨(R u42 (R u10 Z2145 10) 42),(R Z6231 u82 82),(R u42 (R u10 Z2145 10) 42),(R u42 (R u10 Z2145 10) 42)⟩,⟨Z2965,(R Z6954 u88 88),Z2965,Z2965⟩,⟨Z3800,Z7585,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u14 14) u22 22) u38 38),(R (R Z4112 u12 12) u76 76),(R Z7715 u104 104),(R (R (R (R Z272 u2 2) u14 14) u22 22) u38 38)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5191 u14 14),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6512,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3185,(R Z7233 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z646 79),Z4522,Z7836,(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5831,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6639 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3298 127),Z7352,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z949,(R Z4781 u20 20),Z949,Z949⟩,⟨(R u102 Z1975 102),Z6070,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6805 u88 88),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3633,(R Z7517 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z1273,(R (R Z4988 u12 12) u76 76),Z1273,Z1273⟩,⟨Z2198,(R Z6294 u88 88),Z2198,Z2198⟩,⟨(R u63 Z3024 63),(R Z6985 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3861,Z7623,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3873,Z7631,(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R Z1283 u90 90),(R (R Z4999 u12 12) u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2223,Z6314,Z2223,Z2223⟩,⟨(R u127 Z3045 127),Z6996,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4122 u14 14) u20 20),Z7721,(R u86 Z281 86)⟩,⟨Z1469,(R Z5218 u20 20),Z1469,Z1469⟩,⟨Z2476,Z6535,Z2476,Z2476⟩,⟨Z3198,(R Z7238 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),Z4542,Z7845,(R u79 Z658 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5836,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2652,(R Z6650 u104 104),Z2652,Z2652⟩,⟨Z3318,Z7360,Z3318,Z3318⟩⟩,⟨⟨Z961,Z4812,Z961,Z961⟩,⟨Z2001,Z6082,Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z6819,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3644,(R Z7522 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3974 u12 12) u76 76),Z7651,(R u65 Z65 65)⟩,⟨(R u26 Z1301 26),(R (R Z5042 u12 12) u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u100 Z2285 100),(R (R Z6374 u88 88) u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3094,(R (R Z7181 u82 82) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z331 79),(R Z4184 u14 14),(R Z7748 u104 104),(R u79 Z331 79)⟩,⟨Z1504,(R Z5290 u20 20),Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z6563,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3222,(R Z7255 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z727 15),Z4680,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1852 100),(R Z5962 u82 82),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2688,Z6682,Z2688,Z2688⟩,⟨Z3392,Z7412,Z3392,Z3392⟩⟩,⟨⟨Z1038,Z4897,Z1038,Z1038⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6184 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2875,Z6843,Z2875,Z2875⟩,⟨Z3696,(R (R Z7547 u88 88) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,Z4040,Z7673,Z141⟩,⟨Z1369,(R (R Z5069 u14 14) u20 20),Z1369,Z1369⟩,⟨Z2343,Z6416,Z2343,Z2343⟩,⟨Z3116,(R (R Z7204 u82 82) u88 88),Z3116,Z3116⟩⟩,⟨⟨Z374,Z4328,Z7766,Z374⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5462,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6590,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R Z7278 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4738 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1887,(R Z6003 u104 104),Z1887,Z1887⟩,⟨(R u113 Z2738 113),Z6712,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,Z7483,Z3506,Z3506⟩⟩,⟨⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R (R Z4918 u12 12) u14 14) u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R Z2133 u106 106),(R Z6212 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6906 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3762,Z7567,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4076 u12 12) u76 76),Z7694,(R u65 Z225 65)⟩,⟨(R u26 Z1407 26),(R Z5147 u14 14),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2388 102),Z6456,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3152 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4468,(R Z7822 u104 104),(R u65 Z452 65)⟩,⟨(R Z1653 u88 88),Z5743,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6620,Z2594,Z2594⟩,⟨(R u63 Z3271 63),(R (R Z7313 u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4763 u14 14),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1958 102),(R Z6036 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2782 102),(R (R Z6757 u82 82) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3593,(R (R Z7505 u88 88) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R Z1180 u88 88),(R (R Z4955 u12 12) u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2150 42),Z6248,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u42 (R u26 Z2984 26) 42),Z6959,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,⟨Z3817,Z7595,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,Z7638,(R u65 Z22 65)⟩,⟨(R u26 Z1289 26),(R (R Z5006 u12 12) u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2237,Z6336,Z2237,Z2237⟩,⟨(R u127 Z3056 127),(R Z7017 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4146 u14 14),Z7725,(R u102 Z286 102)⟩,⟨Z1479,(R Z5243 u20 20),Z1479,Z1479⟩,⟨Z2492,(R Z6542 u104 104),Z2492,Z2492⟩,⟨Z3202,(R Z7243 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z706,Z4552,Z7852,Z706⟩,⟨(R Z1787 u36 36),Z5856,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6656,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3326,(R Z7381 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z967,Z4853,Z967,Z967⟩,⟨Z2016,Z6088,Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z6824,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3663,(R Z7527 u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3982 u20 20),Z7658,(R u1 Z91 1)⟩,⟨(R u26 (R u10 Z1305 10) 26),(R (R Z5046 u12 12) u76 76),(R u26 (R u10 Z1305 10) 26),(R u26 (R u10 Z1305 10) 26)⟩,⟨Z2303,(R Z6391 u88 88),Z2303,Z2303⟩,⟨Z3099,(R Z7187 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z341 79),(R Z4196 u20 20),(R Z7753 u104 104),(R u79 Z341 79)⟩,⟨Z1529,(R Z5306 u20 20),Z1529,Z1529⟩,⟨(R u113 Z2530 113),Z6568,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3227,(R Z7262 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z743 79),Z4700,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1859 100),(R Z5974 u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2692 100),Z6686,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3464,Z7443,Z3464,Z3464⟩⟩,⟨⟨(R u86 Z1051 86),Z4901,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6192 u82 82),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2883,(R Z6866 u104 104),Z2883,Z2883⟩,⟨Z3718,(R (R Z7551 u88 88) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z4049 u12 12) u14 14) u76 76),Z7679,(R u100 Z174 100)⟩,⟨Z1376,(R Z5097 u14 14),Z1376,Z1376⟩,⟨Z2348,Z6428,Z2348,Z2348⟩,⟨Z3120,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3120,Z3120⟩⟩,⟨⟨Z380,Z4360,Z7786,Z380⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5502,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6598,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3257 127),(R Z7284 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4745 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),Z6010,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z6721,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,(R Z7492 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1129,(R (R (R Z4924 u12 12) u20 20) u76 76),Z1129,Z1129⟩,⟨(R u42 Z2138 42),(R Z6220 u82 82),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2947 113),(R Z6914 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3767,Z7575,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4092 u12 12) u76 76),Z7700,(R u65 Z237 65)⟩,⟨Z1429,(R Z5178 u14 14),Z1429,Z1429⟩,⟨(R Z2397 u106 106),Z6476,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7226 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4484,(R Z7826 u104 104),(R u79 Z550 79)⟩,⟨(R Z1657 u88 88),Z5752,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6630 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3291 127),Z7322,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R (R Z887 u2 2) u20 20) u22 22),(R Z4767 u14 14),(R (R (R Z887 u2 2) u20 20) u22 22),(R (R (R Z887 u2 2) u20 20) u22 22)⟩,⟨(R u102 Z1968 102),(R Z6047 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6783,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3615,(R Z7509 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z1192,(R (R Z4963 u12 12) u76 76),Z1192,Z1192⟩,⟨(R u42 (R u10 Z2154 10) 42),Z6264,(R u42 (R u10 Z2154 10) 42),(R u42 (R u10 Z2154 10) 42)⟩,⟨(R Z3013 u90 90),Z6972,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3829,Z7609,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,Z7643,(R u65 Z26 65)⟩,⟨(R u26 Z1293 26),(R (R Z5010 u12 12) u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2242,(R Z6354 u88 88),Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R Z7021 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4166 u14 14),(R Z7734 u104 104),(R u86 Z290 86)⟩,⟨Z1491,(R Z5255 u20 20),Z1491,Z1491⟩,⟨Z2503,Z6551,Z2503,Z2503⟩,⟨Z3210,(R Z7247 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z717,Z4634,Z717,Z717⟩,⟨(R u100 Z1797 100),Z5863,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2678,Z6668,Z2678,Z2678⟩,⟨Z3353,Z7397,Z3353,Z3353⟩⟩,⟨⟨Z1006,Z4877,Z1006,Z1006⟩,⟨(R Z2025 u104 104),Z6095,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),Z6828,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3680,(R (R Z7532 u88 88) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,Z7665,(R u65 Z116 65)⟩,⟨Z1341,(R (R Z5052 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2319,(R Z6399 u88 88),Z2319,Z2319⟩,⟨Z3107,(R Z7192 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z349,(R Z4212 u20 20),Z7757,Z349⟩,⟨Z1536,(R Z5310 u20 20),Z1536,Z1536⟩,⟨(R u113 Z2534 113),(R Z6574 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),(R Z7267 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4716,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5991,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2701 49),Z6695,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3489,Z7448,Z3489,Z3489⟩⟩,⟨⟨(R u86 Z1058 86),(R (R (R Z4906 u12 12) u14 14) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2089 42),(R Z6198 u82 82),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z2906 u104 104),Z6873,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3735,(R Z7558 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R (R Z4054 u12 12) u20 20) u76 76),Z7683,(R u100 Z186 100)⟩,⟨Z1389,(R Z5127 u14 14),Z1389,Z1389⟩,⟨(R u42 Z2360 42),Z6436,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3124,(R (R Z7212 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4438,Z7796,(R (R Z402 u88 88) u104 104)⟩,⟨Z1627,Z5660,Z1627,Z1627⟩,⟨(R u49 Z2551 49),Z6608,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3262 127),(R Z7289 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4749 u12 12) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1901 102),Z6018,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2764,Z6727,Z2764,Z2764⟩,⟨Z3547,(R Z7497 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z1154,(R (R (R Z4931 u12 12) u20 20) u76 76),Z1154,Z1154⟩,⟨(R u42 Z2142 42),(R Z6227 u82 82),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2956 113),(R Z6947 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3794,(R Z7581 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4106 u12 12) u76 76),Z7709,Z247⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5186 u14 14),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6500,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,(R Z7230 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),Z4506,(R Z7831 u104 104),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5827,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6635 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),Z7338,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z940 u20 20),(R Z4773 u20 20),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6066,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6796 u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3619,(R Z7513 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z1235,(R (R Z4980 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2189,Z6280,Z2189,Z2189⟩,⟨(R (R Z3017 u90 90) u106 106),Z6978,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3854,(R Z7615 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3907 u20 20),Z7647,(R u65 Z30 65)⟩,⟨(R u26 Z1297 26),(R (R Z5032 u12 12) u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u42 Z2254 42),(R Z6366 u88 88),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3086,(R Z7176 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),(R Z4174 u14 14),Z7740,(R u15 Z308 15)⟩,⟨Z1497,(R Z5266 u20 20),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6558,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3216,(R Z7251 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z721,Z4644,Z721,Z721⟩,⟨Z1817,Z5870,Z1817,Z1817⟩,⟨(R u100 Z2683 100),Z6676,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3373,(R Z7401 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z4882,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2038,(R Z6172 u82 82),Z2038,Z2038⟩,⟨Z2862,Z6837,Z2862,Z2862⟩,⟨Z3689,(R Z7541 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R Z7669 u104 104),(R u65 Z127 65)⟩,⟨Z1361,(R (R Z5056 u12 12) u76 76),Z1361,Z1361⟩,⟨Z2329,Z6408,Z2329,Z2329⟩,⟨Z3111,(R Z7199 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z366,(R Z4244 u20 20),Z7762,Z366⟩,⟨(R u86 Z1546 86),Z5442,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2538 113),Z6583,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3249 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4732,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5998,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2727 113),Z6703,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3496,(R Z7469 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u86 Z1111 86),(R (R (R Z4913 u12 12) u14 14) u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2125,(R Z6204 u82 82),Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u104 104),Z6883,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3758,(R Z7563 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4069 u12 12) u76 76),(R Z7690 u104 104),(R u1 Z201 1)⟩,⟨Z1394,(R Z5136 u14 14),Z1394,Z1394⟩,⟨Z2378,Z6446,Z2378,Z2378⟩,⟨(R u63 Z3137 63),(R Z7216 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4452,Z7807,(R u65 Z446 65)⟩,⟨Z1631,Z5702,Z1631,Z1631⟩,⟨(R u113 Z2572 113),Z6615,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3267 63),(R Z7307 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z811,(R Z4755 u14 14),Z811,Z811⟩,⟨Z1923,Z6024,Z1923,Z1923⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6750 u82 82) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3579,(R Z7501 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z1174,(R (R (R Z4935 u12 12) u20 20) u76 76),Z1174,Z1174⟩,⟨(R u42 (R u10 Z2146 10) 42),(R Z6232 u82 82),(R u42 (R u10 Z2146 10) 42),(R u42 (R u10 Z2146 10) 42)⟩,⟨(R u42 Z2971 42),(R Z6955 u88 88),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3810,Z7586,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R (R (R Z273 u2 2) u14 14) u22 22) u38 38),(R (R Z4114 u12 12) u76 76),(R Z7716 u104 104),(R (R (R (R Z273 u2 2) u14 14) u22 22) u38 38)⟩,⟨Z1447,(R Z5192 u14 14),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6514,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,(R Z7234 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),Z4524,Z7839,(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5832,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6640 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3299 127),Z7353,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z950,(R Z4782 u20 20),Z950,Z950⟩,⟨(R (R u102 Z1976 102) u104 104),Z6071,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6806,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3635,(R Z7518 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z1274,(R (R Z4989 u12 12) u76 76),Z1274,Z1274⟩,⟨Z2212,(R Z6295 u88 88),Z2212,Z2212⟩,⟨(R u63 Z3025 63),Z6986,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3863,Z7624,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3874,Z7632,(R u65 Z19 65)⟩,⟨(R Z1285 u90 90),(R (R Z5000 u12 12) u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2224,Z6316,Z2224,Z2224⟩,⟨(R u127 Z3049 127),Z6997,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4138 u14 14),Z7722,(R u102 Z282 102)⟩,⟨Z1470,(R Z5219 u20 20),Z1470,Z1470⟩,⟨Z2477,Z6536,Z2477,Z2477⟩,⟨Z3199,(R Z7239 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4544,Z7846,(R u79 Z659 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5837,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2658,(R Z6651 u104 104),Z2658,Z2658⟩,⟨Z3320,Z7361,Z3320,Z3320⟩⟩,⟨⟨Z964,Z4835,Z964,Z964⟩,⟨Z2002,Z6083,Z2002,Z2002⟩,⟨(R u127 Z2834 127),Z6820,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3645,(R (R Z7524 u88 88) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3976 u12 12) u76 76),(R Z7653 u104 104),(R u65 Z68 65)⟩,⟨(R u26 (R u10 Z1302 10) 26),(R (R Z5043 u12 12) u76 76),(R u26 (R u10 Z1302 10) 26),(R u26 (R u10 Z1302 10) 26)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6382 u88 88),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3095,(R Z7183 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z334 79),(R Z4186 u14 14),(R Z7749 u104 104),(R u79 Z334 79)⟩,⟨(R u26 Z1507 26),(R Z5291 u20 20),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2527 113),Z6564,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3223,(R Z7256 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z731 15),Z4684,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1853 100),(R Z5964 u82 82),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2689 100),Z6683,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3395,Z7413,Z3395,Z3395⟩⟩,⟨⟨(R Z1045 u22 22),Z4898,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6186 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2877,Z6847,Z2877,Z2877⟩,⟨Z3710,(R (R Z7548 u88 88) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),Z4042,Z7674,(R (R (R Z164 u2 2) u20 20) u36 36)⟩,⟨Z1370,(R (R Z5070 u14 14) u20 20),Z1370,Z1370⟩,⟨Z2344,Z6418,Z2344,Z2344⟩,⟨Z3117,(R (R Z7205 u82 82) u88 88),Z3117,Z3117⟩⟩,⟨⟨Z375,Z4340,Z7767,Z375⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5463,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6592,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),(R Z7279 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,(R (R Z4739 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1892 u38 38),(R Z6004 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6714 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R Z7489 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z4919 u12 12) u14 14) u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2134 u106 106),(R Z6214 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6907 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3763,Z7568,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4078 u12 12) u76 76),Z7695,(R u65 Z226 65)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5167 u14 14),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u102 Z2389 102),Z6460,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3153 127),(R Z7222 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4470,(R Z7823 u104 104),(R Z455 u74 74)⟩,⟨(R Z1654 u88 88),Z5747,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2597 49),Z6623,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z7315 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4764 u14 14),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1959 102),Z6040,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u86 Z2783 86),(R Z6759 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3595,(R Z7506 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z1181,(R (R Z4960 u12 12) u76 76),Z1181,Z1181⟩,⟨(R u42 (R u10 Z2151 10) 42),Z6252,(R u42 (R u10 Z2151 10) 42),(R u42 (R u10 Z2151 10) 42)⟩,⟨Z2992,(R Z6964 u104 104),Z2992,Z2992⟩,⟨Z3823,Z7596,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,Z7639,(R u65 Z23 65)⟩,⟨(R u26 Z1290 26),(R (R Z5007 u12 12) u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2238,Z6338,Z2238,Z2238⟩,⟨(R u127 Z3057 127),(R Z7018 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4148 u14 14),Z7726,(R u86 Z287 86)⟩,⟨Z1480,(R Z5244 u20 20),Z1480,Z1480⟩,⟨Z2493,(R Z6543 u104 104),Z2493,Z2493⟩,⟨Z3203,(R Z7244 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z707,Z4628,Z707,Z707⟩,⟨(R Z1788 u36 36),Z5857,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6660,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3328,Z7387,Z3328,Z3328⟩⟩,⟨⟨Z969,Z4855,Z969,Z969⟩,⟨Z2019,Z6090,Z2019,Z2019⟩,⟨(R u127 Z2846 127),Z6825,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R Z7528 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,Z7659,(R u1 Z92 1)⟩,⟨(R u26 Z1306 26),(R (R Z5047 u12 12) u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2304,(R Z6394 u88 88),Z2304,Z2304⟩,⟨Z3100,(R (R Z7188 u82 82) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z343 79),(R Z4202 u20 20),Z7754,(R u79 Z343 79)⟩,⟨Z1530,(R Z5307 u20 20),Z1530,Z1530⟩,⟨(R u113 Z2531 113),Z6570,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3228,(R Z7263 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z744 79),Z4704,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1860 100),Z5978,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2693 100),Z6688,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3465,Z7444,Z3465,Z3465⟩⟩,⟨⟨(R u86 Z1052 86),Z4902,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2083,(R Z6194 u82 82),Z2083,Z2083⟩,⟨Z2884,(R Z6867 u104 104),Z2884,Z2884⟩,⟨Z3722,(R Z7553 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R (R Z4050 u12 12) u14 14) u76 76),Z7680,(R u100 Z177 100)⟩,⟨Z1381,(R Z5099 u14 14),Z1381,Z1381⟩,⟨(R u42 Z2349 42),Z6430,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3121,(R (R Z7209 u82 82) u88 88),Z3121,Z3121⟩⟩,⟨⟨Z390,Z4364,Z7787,Z390⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5505,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6599,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3259 127),(R Z7285 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4746 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,Z6011,Z1897,Z1897⟩,⟨Z2750,Z6722,Z2750,Z2750⟩,⟨Z3542,(R Z7493 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z1130,(R (R (R Z4925 u12 12) u20 20) u76 76),Z1130,Z1130⟩,⟨(R u42 Z2139 42),(R Z6222 u82 82),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2952 113),(R Z6916 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3773,Z7576,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4098 u12 12) u76 76),Z7706,(R u65 Z238 65)⟩,⟨Z1438,(R Z5179 u14 14),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6482,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),(R Z7227 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R Z7827 u104 104),(R u79 Z551 79)⟩,⟨Z1659,Z5824,Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z6631 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3292 127),Z7323,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z917,(R Z4769 u20 20),Z917,Z917⟩,⟨(R u102 Z1969 102),Z6050,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u86 Z2792 86),(R Z6793 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3616,(R Z7510 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z1202,(R (R Z4964 u12 12) u76 76),Z1202,Z1202⟩,⟨(R u42 (R u10 Z2155 10) 42),(R Z6268 u104 104),(R u42 (R u10 Z2155 10) 42),(R u42 (R u10 Z2155 10) 42)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6973,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3830,Z7611,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,Z7644,(R u65 Z27 65)⟩,⟨(R u26 (R u10 Z1294 10) 26),(R (R Z5011 u12 12) u76 76),(R u26 (R u10 Z1294 10) 26),(R u26 (R u10 Z1294 10) 26)⟩,⟨(R u42 Z2243 42),(R Z6359 u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3071,Z7026,Z3071,Z3071⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4168 u14 14),Z7736,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1494,(R Z5260 u20 20),Z1494,Z1494⟩,⟨(R Z2504 u104 104),Z6552,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3213,(R Z7248 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R Z718 u74 74),Z4636,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u100 Z1798 100),Z5864,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2679 100),Z6670,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3357,(R Z7398 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z1016,Z4878,Z1016,Z1016⟩,⟨(R Z2027 u104 104),Z6099,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),Z6829,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3684,(R Z7534 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,Z7666,(R u65 Z117 65)⟩,⟨Z1355,(R (R Z5053 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2326,Z6402,Z2326,Z2326⟩,⟨Z3108,(R Z7194 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z353,(R Z4234 u20 20),Z7758,Z353⟩,⟨(R u86 Z1540 86),(R Z5311 u20 20),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2535 113),(R Z6575 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3237 63),(R Z7269 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4718,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5994,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2706 49),Z6696,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,Z7450,Z3491,Z3491⟩⟩,⟨⟨Z1063,(R (R (R Z4908 u12 12) u14 14) u76 76),Z1063,Z1063⟩,⟨Z2095,(R Z6200 u82 82),Z2095,Z2095⟩,⟨(R Z2907 u88 88),Z6877,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3739,(R Z7559 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4056 u12 12) u20 20) u76 76),Z7684,(R Z188 u76 76)⟩,⟨Z1390,(R Z5132 u14 14),Z1390,Z1390⟩,⟨(R (R Z2372 u14 14) u38 38),Z6438,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨(R u63 Z3127 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4440,(R Z7798 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1628,Z5682,Z1628,Z1628⟩,⟨(R u113 Z2568 113),Z6610,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3263 127),(R Z7290 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4750 u12 12) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1905 102),Z6020,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2774 u38 38),Z6728,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3551,(R Z7498 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z1167,(R (R (R Z4932 u12 12) u20 20) u76 76),Z1167,Z1167⟩,⟨(R u42 (R u10 Z2143 10) 42),(R Z6228 u82 82),(R u42 (R u10 Z2143 10) 42),(R u42 (R u10 Z2143 10) 42)⟩,⟨(R u113 Z2958 113),(R Z6948 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3795,Z7583,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u14 14) u22 22),(R (R Z4108 u12 12) u76 76),(R Z7712 u104 104),(R (R (R Z268 u2 2) u14 14) u22 22)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5187 u14 14),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6503,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3177,(R (R Z7231 u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),Z4508,(R Z7832 u104 104),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5828,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6636 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3296 127),Z7343,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z941 u20 20),(R Z4776 u20 20),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6067,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2796 102),(R Z6801 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3620,(R Z7514 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u26 Z1236 26),(R (R Z4983 u12 12) u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2191,Z6290,Z2191,Z2191⟩,⟨Z3018,Z6979,Z3018,Z3018⟩,⟨Z3858,(R Z7616 u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,Z7648,(R u65 Z31 65)⟩,⟨(R u26 (R u10 Z1298 10) 26),(R (R Z5033 u12 12) u76 76),(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨(R u100 Z2273 100),(R Z6368 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3087,(R Z7177 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z309 15),(R Z4176 u14 14),Z7743,(R u15 Z309 15)⟩,⟨Z1499,(R Z5267 u20 20),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6559,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3219,(R Z7252 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R Z722 u74 74),Z4646,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u100 Z1846 100),Z5872,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2684,Z6678,Z2684,Z2684⟩,⟨Z3375,(R (R Z7404 u88 88) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z1021 u88 88),Z4890,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2039,(R Z6174 u82 82),Z2039,Z2039⟩,⟨Z2866,Z6838,Z2866,Z2866⟩,⟨Z3690,(R Z7542 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R Z7670 u104 104),(R u65 Z128 65)⟩,⟨Z1362,(R (R Z5058 u14 14) u20 20),Z1362,Z1362⟩,⟨Z2338,Z6410,Z2338,Z2338⟩,⟨Z3112,(R Z7201 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z369,(R Z4248 u20 20),Z7763,Z369⟩,⟨(R Z1549 u90 90),Z5443,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2540 113),Z6584,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3250 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4733 u12 12) u14 14) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z5999,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6707,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,(R Z7472 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u86 Z1112 86),(R (R (R Z4915 u12 12) u14 14) u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2128,(R (R Z6206 u82 82) u104 104),Z2128,Z2128⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6903 u82 82) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3759,(R Z7564 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4071 u12 12) u76 76),Z7691,(R u1 Z211 1)⟩,⟨(R u26 Z1395 26),(R Z5137 u14 14),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u102 Z2382 102),Z6448,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3139 63),(R Z7217 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4456,Z7808,(R u65 Z447 65)⟩,⟨Z1644,Z5728,Z1644,Z1644⟩,⟨(R u113 Z2573 113),Z6616,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3268 63),(R Z7308 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4756 u14 14),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1955 102),Z6027,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6751 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3585,(R Z7502 u88 88),Z3585,Z3585⟩⟩,⟨⟨(R Z1176 u88 88),(R (R (R Z4936 u12 12) u20 20) u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2147 42),(R Z6240 u88 88),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u42 Z2977 42),(R Z6956 u88 88),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3811,Z7587,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z275,(R (R Z4116 u12 12) u76 76),(R Z7717 u104 104),Z275⟩,⟨Z1452,(R Z5209 u20 20),Z1452,Z1452⟩,⟨Z2454,Z6516,Z2454,Z2454⟩,⟨Z3195,(R Z7235 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),Z4532,Z7841,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5833,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6642 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3300 127),(R Z7355 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z951,(R Z4783 u20 20),Z951,Z951⟩,⟨Z1977,(R Z6074 u104 104),Z1977,Z1977⟩,⟨Z2806,Z6815,Z2806,Z2806⟩,⟨Z3639,(R Z7519 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z1277,(R (R Z4990 u12 12) u76 76),Z1277,Z1277⟩,⟨Z2214,Z6298,Z2214,Z2214⟩,⟨(R u63 Z3030 63),Z6988,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3864,Z7626,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3875,Z7633,(R u65 Z20 65)⟩,⟨(R Z1286 u90 90),(R (R Z5001 u12 12) u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2230,(R Z6322 u104 104),Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z6998,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4140 u14 14),Z7723,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1471,(R Z5221 u20 20),Z1471,Z1471⟩,⟨Z2478,Z6538,Z2478,Z2478⟩,⟨Z3200,(R Z7240 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4546,Z7848,(R u79 Z660 79)⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨(R Z2668 u36 36),(R Z6652 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3322,Z7368,Z3322,Z3322⟩⟩,⟨⟨Z965,Z4836,Z965,Z965⟩,⟨Z2003,Z6084,Z2003,Z2003⟩,⟨(R u127 Z2837 127),Z6821,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,(R Z7525 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z3978 u14 14),Z7655,(R (R Z87 u74 74) u82 82)⟩,⟨(R u26 Z1303 26),(R (R Z5044 u12 12) u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2295,(R Z6388 u88 88),Z2295,Z2295⟩,⟨Z3096,(R Z7185 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z335 79),(R Z4188 u14 14),(R Z7751 u104 104),(R u79 Z335 79)⟩,⟨(R u26 Z1513 26),(R Z5299 u20 20),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2528 113),Z6566,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3224,(R (R Z7258 u82 82) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z741 15),Z4694,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1854 100),Z5968,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2690 100),Z6684,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3397,Z7422,Z3397,Z3397⟩⟩,⟨⟨(R Z1046 u22 22),Z4899,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6188 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2878,(R Z6864 u104 104),Z2878,Z2878⟩,⟨Z3713,(R (R Z7549 u88 88) u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R (R (R Z165 u2 2) u12 12) u20 20) u36 36),Z4044,Z7676,(R (R (R (R Z165 u2 2) u12 12) u20 20) u36 36)⟩,⟨Z1371,(R (R Z5072 u14 14) u20 20),Z1371,Z1371⟩,⟨Z2345,(R Z6422 u104 104),Z2345,Z2345⟩,⟨Z3118,(R (R Z7206 u82 82) u88 88),Z3118,Z3118⟩⟩,⟨⟨Z377,Z4348,Z7768,Z377⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5485,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6594,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3255 127),(R Z7282 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4740 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),Z6007,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),Z6719,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3519,(R Z7490 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R (R u86 Z1126 86) u88 88),(R (R (R Z4920 u12 12) u14 14) u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2135,(R Z6216 u82 82),Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3764,(R Z7571 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4080 u12 12) u76 76),Z7696,(R u65 Z227 65)⟩,⟨Z1425,(R Z5168 u14 14),Z1425,Z1425⟩,⟨Z2390,Z6472,Z2390,Z2390⟩,⟨(R u127 Z3154 127),(R Z7224 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,Z4472,(R Z7824 u104 104),Z512⟩,⟨Z1655,Z5749,Z1655,Z1655⟩,⟨(R u49 Z2598 49),Z6627,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R Z7319 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4765 u14 14),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1960 102),Z6042,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2787 102),(R Z6762 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3613,(R Z7507 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z1190,(R (R Z4961 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u42 (R u10 Z2152 10) 42),Z6256,(R u42 (R u10 Z2152 10) 42),(R u42 (R u10 Z2152 10) 42)⟩,⟨Z3002,Z6968,Z3002,Z3002⟩,⟨Z3826,Z7603,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,Z7641,(R u65 Z24 65)⟩,⟨(R u26 (R u10 Z1291 10) 26),(R (R Z5008 u12 12) u76 76),(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨Z2240,Z6342,Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R Z7019 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4158 u14 14),Z7729,(R u102 Z288 102)⟩,⟨Z1482,(R Z5245 u20 20),Z1482,Z1482⟩,⟨(R Z2501 u104 104),Z6547,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3208,(R Z7245 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z712,Z4630,Z712,Z712⟩,⟨(R Z1789 u36 36),Z5858,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6663,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3351,Z7388,Z3351,Z3351⟩⟩,⟨⟨Z1004,Z4856,Z1004,Z1004⟩,⟨Z2022,Z6091,Z2022,Z2022⟩,⟨(R u127 Z2847 127),Z6826,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3668,(R Z7529 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,Z7662,(R u1 Z104 1)⟩,⟨(R u26 (R u10 Z1307 10) 26),(R (R Z5048 u12 12) u76 76),(R u26 (R u10 Z1307 10) 26),(R u26 (R u10 Z1307 10) 26)⟩,⟨Z2316,(R Z6395 u88 88),Z2316,Z2316⟩,⟨Z3101,(R Z7189 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z344 79),(R Z4206 u20 20),Z7755,(R u79 Z344 79)⟩,⟨(R u86 Z1534 86),(R Z5308 u20 20),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2532 113),Z6571,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3229,(R Z7264 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z745 79),Z4712,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1864 100),Z5980,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2695,Z6691,Z2695,Z2695⟩,⟨Z3467,Z7445,Z3467,Z3467⟩⟩,⟨⟨(R u86 Z1053 86),Z4903,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u42 Z2084 42),(R Z6195 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2886,(R Z6868 u104 104),Z2886,Z2886⟩,⟨Z3724,(R Z7556 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z4051 u12 12) u14 14) u76 76),Z7681,(R u100 Z180 100)⟩,⟨Z1382,(R Z5101 u14 14),Z1382,Z1382⟩,⟨Z2351,Z6432,Z2351,Z2351⟩,⟨Z3122,(R (R Z7210 u82 82) u88 88),Z3122,Z3122⟩⟩,⟨⟨(R Z400 u88 88),Z4424,Z7790,(R Z400 u88 88)⟩,⟨Z1606,Z5506,Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6600,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),(R Z7286 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4747 u12 12) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1899 102),Z6015,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,Z6723,Z2753,Z2753⟩,⟨Z3543,(R (R Z7494 u88 88) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z1142,(R (R (R Z4926 u12 12) u20 20) u76 76),Z1142,Z1142⟩,⟨(R u42 (R u10 Z2140 10) 42),(R Z6224 u82 82),(R u42 (R u10 Z2140 10) 42),(R u42 (R u10 Z2140 10) 42)⟩,⟨(R u113 Z2953 113),(R Z6932 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3774,Z7577,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4100 u12 12) u76 76),Z7707,(R u65 Z239 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5183 u14 14),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6492,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),(R Z7228 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4502,(R Z7828 u104 104),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5825,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6632 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3293 127),Z7331,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z936,(R Z4771 u20 20),Z936,Z936⟩,⟨(R u102 Z1970 102),Z6062,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2793 102),(R Z6794 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3617,(R Z7511 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1204 u20 20) u22 22),(R (R Z4965 u12 12) u76 76),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u42 (R u10 Z2156 10) 42),Z6272,(R u42 (R u10 Z2156 10) 42),(R u42 (R u10 Z2156 10) 42)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6975 u104 104),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3831,(R Z7613 u104 104),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R Z7645 u104 104),(R u65 Z28 65)⟩,⟨(R u26 Z1295 26),(R (R Z5030 u12 12) u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u42 Z2245 42),(R Z6362 u88 88),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3079,Z7031,Z3079,Z3079⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4170 u14 14),Z7737,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1495,(R Z5264 u20 20),Z1495,Z1495⟩,⟨(R Z2505 u104 104),Z6555,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3214,(R Z7249 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z719 u74 74),Z4638,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u100 Z1799 100),Z5867,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2681 100),Z6672,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3359,(R Z7399 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z4880,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2028 u104 104),Z6100,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,Z6831,Z2855,Z2855⟩,⟨Z3686,(R Z7535 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R Z7667 u104 104),(R u65 Z118 65)⟩,⟨Z1356,(R (R Z5054 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2327,Z6404,Z2327,Z2327⟩,⟨Z3109,(R (R Z7195 u82 82) u104 104),Z3109,Z3109⟩⟩,⟨⟨Z363,(R Z4238 u20 20),Z7759,Z363⟩,⟨(R u86 Z1541 86),(R Z5312 u20 20),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2536 113),Z6580,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3247 63),(R Z7271 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4724,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1868 100),Z5995,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2707 49),Z6700,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3493,Z7452,Z3493,Z3493⟩⟩,⟨⟨Z1075,(R (R (R Z4909 u12 12) u14 14) u76 76),Z1075,Z1075⟩,⟨Z2121,(R Z6202 u82 82),Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u104 104),Z6880,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3742,(R Z7560 u88 88),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4062 u12 12) u76 76),Z7685,Z194⟩,⟨Z1392,(R Z5134 u14 14),Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z6440,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3128 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4446,(R Z7801 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1629,Z5698,Z1629,Z1629⟩,⟨(R u113 Z2569 113),Z6611,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),(R Z7291 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4751 u14 14) u20 20),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1906 102),Z6022,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2775 u22 22),Z6729,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3572,(R Z7499 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z1168,(R (R (R Z4933 u12 12) u20 20) u76 76),Z1168,Z1168⟩,⟨(R u42 Z2144 42),(R Z6230 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2961,(R Z6949 u88 88),Z2961,Z2961⟩,⟨Z3799,Z7584,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),(R (R Z4110 u12 12) u76 76),(R Z7713 u104 104),(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨(R Z1445 u76 76),(R Z5189 u14 14),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6504,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,(R Z7232 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z645 79),Z4512,Z7833,(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5830,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6638 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3297 127),Z7348,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z948,(R Z4780 u20 20),Z948,Z948⟩,⟨(R (R u102 Z1974 102) u104 104),Z6068,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u86 Z2797 86),(R Z6802 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3632,(R (R Z7515 u88 88) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u26 Z1242 26),(R (R Z4987 u12 12) u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2197,Z6292,Z2197,Z2197⟩,⟨(R u63 Z3023 63),Z6981,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3860,(R Z7617 u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3950,Z7649,(R u65 Z34 65)⟩,⟨(R u26 Z1299 26),(R (R Z5034 u12 12) u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2274,(R Z6370 u88 88),Z2274,Z2274⟩,⟨Z3091,(R Z7178 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z320 15),(R Z4178 u14 14),Z7745,(R u15 Z320 15)⟩,⟨Z1500,(R Z5288 u20 20),Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6560,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3220,(R Z7253 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R Z723 u74 74),Z4676,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u100 Z1847 100),Z5955,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2685 100),Z6679,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3378,(R Z7406 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z4891,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2040,(R (R Z6178 u82 82) u88 88),Z2040,Z2040⟩,⟨Z2871,(R Z6841 u104 104),Z2871,Z2871⟩,⟨Z3691,(R Z7545 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R Z7671 u104 104),(R u65 Z130 65)⟩,⟨Z1363,(R (R Z5062 u14 14) u20 20),Z1363,Z1363⟩,⟨Z2339,Z6412,Z2339,Z2339⟩,⟨Z3113,(R (R Z7202 u82 82) u88 88),Z3113,Z3113⟩⟩,⟨⟨Z372,(R Z4250 u20 20),Z7764,Z372⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5451,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6587,Z2541,Z2541⟩,⟨(R u127 Z3251 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4734 u12 12) u20 20) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨(R u113 Z2732 113),Z6708,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3500,Z7479,Z3500,Z3500⟩⟩,⟨⟨(R u86 Z1122 86),(R (R (R Z4916 u12 12) u14 14) u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2130 u106 106),(R (R Z6207 u82 82) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,(R Z6904 u82 82),Z2912,Z2912⟩,⟨Z3760,(R Z7565 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4072 u12 12) u76 76),Z7692,(R u1 Z213 1)⟩,⟨(R u26 Z1398 26),(R Z5144 u14 14),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u102 Z2383 102),Z6452,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3140 63),(R Z7218 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4460,(R Z7818 u104 104),(R u65 Z449 65)⟩,⟨Z1645,Z5729,Z1645,Z1645⟩,⟨(R u113 Z2575 113),Z6618,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3269 63),(R Z7309 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4757 u14 14),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1956 102),Z6028,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6752 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3589,(R Z7503 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R Z1177 u88 88),(R (R Z4953 u12 12) u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2148 42),Z6242,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u26 Z2978 26),(R Z6957 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3813,(R Z7590 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u86 Z276 86),(R (R Z4118 u12 12) u76 76),Z7718,(R u86 Z276 86)⟩,⟨Z1464,(R Z5210 u20 20),Z1464,Z1464⟩,⟨Z2465,Z6532,Z2465,Z2465⟩,⟨Z3196,(R Z7236 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),Z4536,Z7842,(R u79 Z656 79)⟩,⟨Z1712,Z5834,Z1712,Z1712⟩,⟨Z2645,(R Z6644 u104 104),Z2645,Z2645⟩,⟨Z3316,Z7356,Z3316,Z3316⟩⟩,⟨⟨Z952,Z4807,Z952,Z952⟩,⟨Z1978,Z6079,Z1978,Z1978⟩,⟨(R u63 Z2814 63),Z6817,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,(R Z7520 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z1280,(R (R Z4991 u12 12) u76 76),Z1280,Z1280⟩,⟨Z2217,Z6302,Z2217,Z2217⟩,⟨(R u63 Z3031 63),(R Z6994 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3866,Z7627,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36431 ok36431)
