import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s27192 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 129204361715851) (lf 95667980976156) (lf 129204361715851) (lf 129204361715851)) (node (lf 981902380672499858) (lf 14362001480) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 111061815083046) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 878301994572759086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061900174174208146) (lf 783720897994670124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 139103322218715) (lf 14966423564) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975724) (lf 8560054953404329705510) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182981046450943836164) (lf 1335368) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 67624059232299) (lf 98967723868206) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040927463) (lf 990866690986377224) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 9003002015344788996178) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 94567664025616) (lf 1564833) (lf 1564833)) (node (lf 11953940565910645915652) (lf 864791188845625398) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194343) (lf 120955675049996) (lf 16175194343) (lf 16175194343)) (lf 3342667))) (node (node (node (lf 1597587) (lf 1134996725959720976) (lf 1597587) (lf 1597587)) (node (lf 129753983303820) (lf 819740899725983772) (lf 129753983303820) (lf 129753983303820)) (node (lf 12544308438262509879316) (lf 1117015860944044104) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872496543863466164280) (lf 108863597101106) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 702640716170477700) (lf 1008905283517022260) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134152768102578) (lf 7084369473998944649260) (lf 134152768102578) (lf 134152768102578)) (node (lf 1827035) (lf 14966636582) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 882806686598266936) (lf 2056439) (lf 2056439))) (node (node (lf 1237129) (lf 14631067738) (lf 1237129) (lf 1237129)) (node (lf 68723839311931) (lf 11677630510) (lf 68723839311931) (lf 68723839311931)) (node (lf 136905372803303) (lf 8560036922513145774088) (lf 136905372803303) (lf 136905372803303)) (lf 3162411)) (node (node (lf 6510092321) (lf 9150404794865009737744) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 9150593966940080570422) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194345) (lf 9003056020057410568204) (lf 16175194345) (lf 16175194345)) (lf 3391835))) (node (node (node (lf 4764917767) (lf 981874339434151964) (lf 4764917767) (lf 4764917767)) (node (lf 16174669997) (lf 9298023790048298139676) (lf 16174669997) (lf 16174669997)) (node (lf 16644833494) (lf 136353804124246) (lf 16644833494) (lf 16644833494)) (node (lf 16712016057) (lf 13556596796) (lf 16712016057) (lf 16712016057))) (node (node (lf 13892706439) (lf 1008913531129298998) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418967) (lf 105564659515436) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892581) (lf 14765514844) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 891820483057057852) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 123158389325908) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 102266661453876) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726059) (lf 7748515291257270468616) (lf 15906726059) (lf 15906726059)) (lf 3424567)) (node (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 138550948364346) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 1098969576328445972) (lf 16577880275) (lf 16577880275)) (lf 3178861))) (node (node (node (lf 9731907719) (lf 11543085091) (lf 9731907719) (lf 9731907719)) (node (lf 32439284424723) (lf 963856087936303132) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675210) (lf 9150666042126304673878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 134153707094086) (lf 2072701) (lf 2072701))) (node (node (lf 10805715085) (lf 1080966176089964602) (lf 10805715085) (lf 10805715085)) (node (lf 8120705081) (lf 117659287601196) (lf 8120705081) (lf 8120705081)) (node (lf 7315726437) (lf 1098999263142838335) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 8707755023276515573828) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084556) (lf 1135043456478969976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601568) (lf 12080283700) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104396091621) (lf 9003001974662858768392) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 7046897703) (lf 9150666003643397701648) (lf 7046897703) (lf 7046897703)) (node (lf 16175079569) (lf 123158187999296) (lf 16175079569) (lf 16175079569)) (node (lf 139104664576181) (lf 1044942872669356052) (lf 139104664576181) (lf 139104664576181)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 774708755769425936) (lf 1138821) (lf 1138821)) (node (lf 8633913990596238000266) (lf 6862999529118679597084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 16643981384) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 129753513033766) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887652990688889487364) (lf 1008913530592428078) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339638579221) (lf 6715425585324827770924) (lf 31339638579221) (lf 31339638579221)) (node (lf 138553499295962) (lf 122606955347988) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153060609204256988) (lf 1044926379994873894) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3691175955) (lf 117660831105096) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 6863008546213539004462) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 93467615510536) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 9003074085033454960744) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 7084333429808762830864) (lf 1564827) (lf 1564827)) (node (lf 125357547602052) (lf 9150449851752004452406) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943791) (lf 8560036924712169029644) (lf 16040943791) (lf 16040943791)) (lf 3490127))) (node (node (node (lf 1409359877) (lf 810737553593761820) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 102265050841116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672278) (lf 117661569302606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 134152364916786) (lf 16712130805) (lf 16712130805))) (node (node (lf 774704907479523460) (lf 1135014320561684532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1499191) (lf 8264961094718503436332) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922204) (lf 12819300408) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023663) (lf 1062950674377441336) (lf 2023663) (lf 2023663))) (node (node (lf 1515681) (lf 16107462768) (lf 1515681) (lf 1515681)) (node (lf 33539064438813) (lf 131953073193006) (lf 33539064438813) (lf 33539064438813)) (node (lf 131957033582820) (lf 8117369107938839773192) (lf 131957033582820) (lf 131957033582820)) (lf 3391789)) (node (node (lf 12953329821) (lf 9297996761853464100880) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 864793388674187322) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974509) (lf 12348489748) (lf 1974509) (lf 1974509)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 1080971123422527516) (lf 11208302727) (lf 11208302727)) (node (lf 12953428113) (lf 1008892084880998428) (lf 12953428113) (lf 12953428113)) (node (lf 104576584825608357357961242) (lf 136354475212896) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 15838576700) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 1135007172595253302) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 8265006130714777223212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 15839256684) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 1098986069003108412) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 1135024766928781398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 105565196386356) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 9002893888271801679880) (lf 16846250155) (lf 16846250155)) (lf 3391803)) (node (node (lf 3691307015) (lf 136349106503696) (lf 3691307015) (lf 3691307015)) (node (lf 61028197556295) (lf 9298239979323086733370) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 945857082320945172) (lf 16309182643) (lf 16309182643)) (lf 3375473))) (node (node (node (lf 5033271307) (lf 927836092177694764) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 1116978477548601372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 9150666047623862812768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 120960372670546) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 105564055601216) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 136350985551916) (lf 12953526455) (lf 12953526455)) (node (lf 7315693637) (lf 6124949611188743929864) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 9002956971651933814852) (lf 3318163) (lf 3318163))) (node (node (lf 120957017759884) (lf 702640711539064848) (lf 120957017759884) (lf 120957017759884)) (node (lf 1153027620231119008) (lf 131953475846196) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1135039063399416036) (lf 765688905285664780) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260741)) (node (node (lf 162734700691494) (lf 6641602571436743295004) (lf 162734700691494) (lf 162734700691494)) (node (lf 131956429406352) (lf 963875879145603136) (lf 131956429406352) (lf 131956429406352)) (node (lf 139104664461493) (lf 1044946171204288532) (lf 139104664461493) (lf 139104664461493)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 864780748316999696) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 810733700471226396) (lf 59927477723179) (lf 59927477723179)) (node (lf 46734814781461) (lf 123151745450056) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 107763548586026) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720907) (lf 837768497676632116) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 98967589650476) (lf 64324987412501) (lf 64324987412501)) (node (lf 138553297944732) (lf 122608834625556) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 7231925411090868355114) (lf 1007727) (lf 1007727))) (node (node (lf 1499287) (lf 138549404860488) (lf 1499287) (lf 1499287)) (node (lf 855786745484361882) (lf 837765193840148526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15503777959) (lf 107761266884616) (lf 15503777959) (lf 15503777959)) (lf 3473695)) (node (node (lf 1826967) (lf 7084360451406527102992) (lf 1826967) (lf 1826967)) (node (lf 56630687899719) (lf 1116992771199664182) (lf 56630687899719) (lf 56630687899719)) (node (lf 8855513644349823500462) (lf 1044912086343712780) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293523))) (node (node (node (lf 4630683653) (lf 837759151358033948) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 9150422815860589019164) (lf 16040452267) (lf 16040452267)) (node (lf 14430134423) (lf 14362001492) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283625) (lf 111063023042616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301985295) (lf 100066497462326) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 837764093523214380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922144) (lf 13154902084) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445859000902036996286) (lf 8560172056890246201400) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 16912769148) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 6863008549512073887796) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925227) (lf 8560117987306438590472) (lf 1925227) (lf 1925227)) (lf 3506479)) (node (node (lf 1843361) (lf 8265006115321614434320) (lf 1843361) (lf 1843361)) (node (lf 1477237857281671176) (lf 9298023806540972556346) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1990771) (lf 13556596756) (lf 1990771) (lf 1990771)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 878300894926897196) (lf 11208417415) (lf 11208417415)) (node (lf 105564794618000) (lf 10469670940) (lf 105564794618000) (lf 105564794618000)) (node (lf 121510733439131) (lf 138555109113976) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 115461874925636) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224996691971784712) (lf 107214866546746) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825655861) (lf 11543314476) (lf 3825655861) (lf 3825655861)) (node (lf 1892515) (lf 120959097602108) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 1044950569250865212) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237020685) (lf 1080987066810892384) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 8265006135112823734324) (lf 1564859) (lf 1564859)) (node (lf 68727060930605) (lf 8707754990291166740488) (lf 68727060930605) (lf 68727060930605)) (lf 3309885)) (node (node (lf 127005338427527) (lf 1116971880478834704) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893197967) (lf 1008911876090298432) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867061) (lf 107756703416340) (lf 68727597867061) (lf 68727597867061)) (lf 3506545))) (node (node (node (lf 10403029131) (lf 981879287706239020) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 9150593952646429409308) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332555816989) (lf 1826879) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 127558113624156) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013723795) (lf 963875884313002048) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 1008900880974118956) (lf 136902151184565) (lf 136902151184565)) (node (lf 15638241477) (lf 8117197971152999383048) (lf 15638241477) (lf 15638241477)) (node (lf 3457291) (lf 9003056050843736145988) (lf 3457291) (lf 3457291))) (node (node (lf 778273) (lf 8043483056850111528976) (lf 778273) (lf 778273)) (node (lf 680003) (lf 1008905279020630068) (lf 680003) (lf 680003)) (node (lf 1135037413930598572) (lf 1044912086343385100) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211591)) (node (node (lf 32438747504683) (lf 774704902646890524) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 1135012667535818816) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498612) (lf 1044956066809085972) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 1008895936393117712) (lf 1204363) (lf 1204363)) (node (lf 1351139265865949196) (lf 6863008536317934354460) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 64327672045589) (lf 1008923970718318664) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 129753781469226) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 95117487743109) (lf 12080930868) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325524299797) (lf 8264952087519248678956) (lf 64325524299797) (lf 64325524299797)) (node (lf 778331) (lf 122610311200788) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 1044928579018129450) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 1335380) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 11677532206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642313) (lf 127552476479496) (lf 66528037642313) (lf 66528037642313)) (lf 3424553)) (node (node (lf 4362346525) (lf 8264952072126085890064) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 136351656640566) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657395039200723052) (lf 8560181039900245147660) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408215))) (node (node (node (lf 107761535877253) (lf 10940022812) (lf 107761535877253) (lf 107761535877253)) (node (lf 96218744414351) (lf 864776895999770652) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711950551) (lf 16643981396) (lf 16711950551) (lf 16711950551)) (node (lf 136905641238713) (lf 129754720993336) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892722831) (lf 927848737836482614) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 8264979109117012951084) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 13557555274) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 8560235107285029503032) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 981897981551394894) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 819754093865517108) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181262891) (lf 1044909887320457224) (lf 7181262891) (lf 7181262891)) (lf 3309875)) (node (node (lf 319523) (lf 79170474934288) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 12482936890) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 15838576660) (lf 16577896691) (lf 16577896691)) (lf 3162467))) (node (node (node (lf 1122313) (lf 878304193461829676) (lf 1122313) (lf 1122313)) (node (lf 131954281660560) (lf 131951865233436) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407855819) (lf 1117015860944044116) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 134153572876356) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187983) (lf 963877535123947578) (lf 1187983) (lf 1187983)) (node (lf 8120639543) (lf 1116987273641525292) (lf 8120639543) (lf 8120639543)) (node (lf 1990851) (lf 1004423677276291154) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 1062977062656868412) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280076) (lf 1135030262339436640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 70922862567457) (lf 981883680853655604) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429788191944845590572) (lf 8117513223126915891208) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440961)) (node (node (lf 1035923583015338118) (lf 8265123208911926280208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 113262583201856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434528969722038816768052) (lf 134148203708436) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3277173))) (node (node (node (lf 13624270987) (lf 1116987276527599660) (lf 13624270987) (lf 13624270987)) (node (lf 133602945163411) (lf 9298275991627431346204) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057749) (lf 105012487749640) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 134155988795496) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161436819) (lf 1080969474624847936) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 9298167914032467279916) (lf 1531963) (lf 1531963)) (node (lf 1099008067021611204) (lf 74770817384456) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440913) (lf 9003002008747719229510) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614215221262) (lf 9297861653864642740240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 9298167918430513791028) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 9395732492) (lf 7584210991) (lf 7584210991)) (lf 3162443)) (node (node (lf 90068884532266470469812234) (lf 8264916049926136627228) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 9150666030031676768320) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 97867675353126) (lf 8121147479) (lf 8121147479)) (lf 3441021))))) (node (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 6862972516324592599178) (lf 7600842270470639566876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1089988771729391762) (lf 14630469704) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 115459861659686) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 11678277678) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 95669054717996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890977949) (lf 1564692) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 801731997163995174) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10182981059645083369476) (lf 1597512) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 67623924949035) (lf 810743596075876398) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577798375) (lf 1044909887320129544) (lf 16577798375) (lf 16577798375)) (node (lf 3227925) (lf 8707908153360427843666) (lf 3227925) (lf 3227925))) (node (node (lf 1826977) (lf 8264916043329066860560) (lf 1826977) (lf 1826977)) (node (lf 15302435010) (lf 105565330604086) (lf 15302435010) (lf 15302435010)) (node (lf 16175194319) (lf 127552744914956) (lf 16175194319) (lf 16175194319)) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 774708756574732316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9150404801462079504412) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1135030259721961544) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 111062620389426) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 774698310208405636) (lf 1008913530995081268) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134152768102578) (lf 819749695013699628) (lf 134152768102578) (lf 134152768102578)) (node (lf 1827031) (lf 12819185706) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 891813885987225656) (lf 2056431) (lf 2056431))) (node (node (lf 1515671) (lf 14631329882) (lf 1515671) (lf 1515671)) (node (lf 33539064504365) (lf 117659421818926) (lf 33539064504365) (lf 33539064504365)) (node (lf 136905372803301) (lf 765686707470549000) (lf 136905372803301) (lf 136905372803301)) (lf 3244331)) (node (node (lf 10625756967207516209168) (lf 7084387473004291375120) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1035945575395639430) (lf 9298276005921082507318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974511) (lf 11140382740) (lf 1974511) (lf 1974511)) (lf 3440987))) (node (node (node (lf 4765048839) (lf 1008895937198424092) (lf 4765048839) (lf 4765048839)) (node (lf 12953444497) (lf 10469572636) (lf 12953444497) (lf 12953444497)) (node (lf 1794139) (lf 123159932829786) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 14093533244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892968591) (lf 1080963977066709046) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 7600923344060025405484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 14967079004) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 945863679390810172) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 981902377450422358) (lf 12550627467) (lf 12550627467)) (node (lf 95509714816837451367415836) (lf 8264979113515059462196) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040943819) (lf 8117450172732132589576) (lf 16040943819) (lf 16040943819)) (lf 3473719)) (node (node (lf 1466531) (lf 9664364560) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 1008908577555513402) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 93462515236884) (lf 16577880243) (lf 16577880243)) (lf 3244397))) (node (node (node (lf 9731907717) (lf 11544059948) (lf 9731907717) (lf 9731907717)) (node (lf 63225878470707) (lf 981870486714220572) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191345281055680184474) (lf 9298276023513268551766) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558077) (lf 115462277578826) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1187981) (lf 1116994973108994106) (lf 1187981) (lf 1187981)) (node (lf 106115288719541) (lf 119858310889516) (lf 106115288719541) (lf 106115288719541)) (node (lf 7852597349) (lf 1099000919389798492) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 9002902928456405270596) (lf 3219847) (lf 3219847))) (node (node (lf 120957017759898) (lf 6641530507245635469328) (lf 120957017759898) (lf 120957017759898)) (node (lf 11806492703664705568800) (lf 117659824472116) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132507057823917) (lf 8707908112678497615880) (lf 132507057823917) (lf 132507057823917)) (lf 3178821)) (node (node (lf 7046750217) (lf 9298239956233342550032) (lf 7046750217) (lf 7046750217)) (node (lf 16107962574) (lf 131954281152576) (lf 16107962574) (lf 16107962574)) (node (lf 139104933028069) (lf 1098986069003108372) (lf 139104933028069) (lf 139104933028069)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 810737552788455440) (lf 1204357) (lf 1204357)) (node (lf 8633913991695749628042) (lf 7084360458003596869660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 16912449608) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 134151559610406) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652997286160605194) (lf 1080971124630487086) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 64325255864371) (lf 6862999537914772619308) (lf 64325255864371) (lf 64325255864371)) (node (lf 123160135155868) (lf 122607492284436) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056887) (lf 7748515307749944885286) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 119859854393416) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 100067235512366) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 97865662087176) (lf 16040911015) (lf 16040911015)) (lf 3391773)) (node (node (lf 1826971) (lf 95667175669776) (lf 1826971) (lf 1826971)) (node (lf 125357547602052) (lf 12214403126) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911055) (lf 765688906493804556) (lf 16040911055) (lf 16040911055)) (lf 3162451))) (node (node (node (lf 4630585349) (lf 878300893853155356) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 837755298235498524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248573974) (lf 119860592590926) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554745) (lf 12348522552) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1171471) (lf 837769597188259894) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 9150404810258172526636) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585320401457348640) (lf 14966784056) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2023615) (lf 7305793459875714990136) (lf 2023615) (lf 2023615))) (node (node (lf 1515657) (lf 16107724912) (lf 1515657) (lf 1515657)) (node (lf 68723570860077) (lf 136351119769646) (lf 68723570860077) (lf 68723570860077)) (node (lf 136355080093924) (lf 8560090965708674318344) (lf 136355080093924) (lf 136355080093924)) (lf 3457325)) (node (node (lf 15100813469) (lf 105562780467216) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 8043645209526441345082) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248952553) (lf 491540) (lf 17248952553) (lf 17248952553)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 1116982328255512604) (lf 13355786375) (lf 13355786375)) (node (lf 16174817453) (lf 1116978477548503068) (lf 16174817453) (lf 16174817453)) (node (lf 104576584825608357357895706) (lf 138553498501216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 16375513148) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035172900632860393480) (lf 1135014320695902262) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 8855301941074556616748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 15839518828) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 1044943972181000252) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 1008926174237950042) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 864790090139303988) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 7453376393276635529224) (lf 15772246187) (lf 15772246187)) (lf 3440955)) (node (node (lf 6912663591) (lf 138548129792016) (lf 6912663591) (lf 6912663591)) (node (lf 12322920488879339913230) (lf 9298276008120105762874) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 990893079265738772) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441009))) (node (node (node (lf 5033517067) (lf 94568939421740) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 1134992876326518812) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 9298276029010826690656) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 127557442535506) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 12886237248) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 138550008840236) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852564549) (lf 630578718649188360) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 8560280149878373056580) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 85771570872336) (lf 270363) (lf 270363)) (node (lf 565315) (lf 136351522422836) (lf 565315) (lf 565315)) (node (lf 9298240007368016167084) (lf 828739301008375820) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293509)) (node (node (lf 1333122668064718856) (lf 6715389547731715719196) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 131956429406352) (lf 1008911876090396736) (lf 131956429406352) (lf 131956429406352)) (node (lf 1135043461982863588) (lf 990907372917112852) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 864770297789153296) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 8043591149838238384156) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 131948912214088) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 108863060230186) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 95117487743115) (lf 878304193998700596) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538930286613) (lf 7600869300864496861228) (lf 33538930286613) (lf 33538930286613)) (node (lf 138553499295900) (lf 122609103093780) (lf 138553499295900) (lf 138553499295900)) (node (lf 974959) (lf 7453286339975785627690) (lf 974959) (lf 974959))) (node (node (lf 1761431) (lf 138551552344136) (lf 1761431) (lf 1761431)) (node (lf 1126004372998078634) (lf 9150422825756193669166) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266164902) (lf 108860778528776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490079)) (node (node (lf 1564815) (lf 810727102596153360) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 1135007169977581622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 7305793435686459179020) (lf 1974385) (lf 1974385)) (lf 3342675))) (node (node (node (lf 9463472261) (lf 864780749122306076) (lf 9463472261) (lf 9463472261)) (node (lf 11745419407) (lf 9297996768450533867548) (lf 11745419407) (lf 11745419407)) (node (lf 16577650887) (lf 14630469716) (lf 16577650887) (lf 16577650887)) (node (lf 17249018101) (lf 115461069619256) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956875) (lf 107214598111286) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 102266124582956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843421) (lf 14966882372) (lf 1843421) (lf 1843421)) (node (lf 2105473) (lf 9002893914660080746552) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 16913031292) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 7084369478396991160372) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315742795) (lf 882780298319200264) (lf 7315742795) (lf 7315742795)) (lf 3522863)) (node (node (lf 12953329809) (lf 9150449830861283524624) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 12482838586) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 14093533204) (lf 7852679251) (lf 7852679251)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 819749701120606252) (lf 13355901063) (lf 13355901063)) (node (lf 131954281660588) (lf 117658213859356) (lf 131954281660588) (lf 131954281660588)) (node (lf 138003542139083) (lf 8265105228598277226574) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 120959433146436) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224996691971768328) (lf 12483584058) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279136309) (lf 927836086473392172) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 127556167467068) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 1098993765584617532) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569877) (lf 1080987068958376032) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 9298023803242437673012) (lf 1564855) (lf 1564855)) (node (lf 68726792429613) (lf 9002902895471056437256) (lf 68726792429613) (lf 68726792429613)) (lf 3350935)) (node (node (lf 127005875298439) (lf 1134986279256752144) (lf 127005875298439) (lf 127005875298439)) (node (lf 16040714439) (lf 1080969471201968192) (lf 16040714439) (lf 16040714439)) (node (lf 66528305913909) (lf 120952453562388) (lf 66528305913909) (lf 66528305913909)) (lf 3539313))) (node (node (node (lf 11476770955) (lf 1008900885470511148) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 9298167905236374257692) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725718605909) (lf 122604673466376) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 129757136912476) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161207443) (lf 1008911876090232867) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 1135001672419541036) (lf 16711622837) (lf 16711622837)) (node (lf 16443613413) (lf 8559919828922833928200) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 7748542346939895201862) (lf 3178765) (lf 3178765))) (node (node (lf 221207) (lf 8264843985735028801552) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 1080962874132299828) (lf 1614019) (lf 1614019)) (node (lf 1135039063399366828) (lf 91268860657676) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424585)) (node (node (lf 32438613270539) (lf 94568469331996) (lf 32438613270539) (lf 32438613270539)) (node (lf 50033483997203) (lf 8855446067257749012544) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135041812513980596) (lf 1098999263142838292) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 1008913528579162128) (lf 1335435) (lf 1335435)) (node (lf 11611234445) (lf 7084369465202851627036) (lf 11611234445) (lf 11611234445)) (node (lf 64327135043605) (lf 1117010363385823304) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515496) (lf 101167015591986) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 95118293082253) (lf 13087703092) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716799950966136852) (lf 8855247897879028072492) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 778327) (lf 127556167467028) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 9003001993354556440618) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 1597524) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 95663149350958) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121098345) (lf 129751499767816) (lf 8121098345) (lf 8121098345)) (lf 3457321)) (node (node (lf 6509830173) (lf 9297969740255699828752) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173319) (lf 1008906378532257846) (lf 127007486173319) (lf 127007486173319)) (node (lf 1657395039200723048) (lf 8560235083095773691916) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3424599))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 8043645193033766928412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843415) (lf 16912449620) (lf 1843415) (lf 1843415)) (node (lf 16712114361) (lf 134152767569976) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745222795) (lf 981884785264377910) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 9150422824656682041388) (lf 101717107859607) (lf 101717107859607)) (node (lf 827459) (lf 14966931530) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 9002956965054864048184) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 1008919579315667022) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 8264961099116549947444) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040960235) (lf 1062924286098374664) (lf 16040960235) (lf 16040960235)) (lf 3326259)) (node (node (lf 352291) (lf 963849490866438160) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 123157785346106) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 16375513108) (lf 16846332147) (lf 16846332147)) (lf 3228003))) (node (node (node (lf 4899020805) (lf 864785697394393132) (lf 4899020805) (lf 4899020805)) (node (lf 131954281644176) (lf 136349911810076) (lf 131954281644176) (lf 131954281644176)) (node (lf 120410684874907) (lf 1135030259721961556) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 120959567364166) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520417976457) (lf 981886984287633466) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362543157) (lf 1135001672419442732) (lf 4362543157) (lf 4362543157)) (node (lf 1990819) (lf 1098993770618060882) (lf 1990819) (lf 1990819)) (node (lf 9482761497348356702400) (lf 1099005860212703292) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 121506572230797) (lf 1135030264486920288) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806208975238779568160) (lf 1008905279020531764) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139104396091627) (lf 8560235080896750436360) (lf 139104396091627) (lf 139104396091627)) (lf 3473729)) (node (node (lf 1035927981061849222) (lf 9150566924451595370512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079631) (lf 12885590080) (lf 16175079631) (lf 16175079631)) (node (lf 112434676543674628493180980) (lf 891820483057057812) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3309941))) (node (node (node (lf 11476885643) (lf 1135001675037114412) (lf 11476885643) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 6641611587432091074604) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555767837) (lf 1044940126038065160) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 134156257230956) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 945853788618670227) (lf 1116998271643877440) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 33539064487979) (lf 9298276000423524368428) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 882780298318872584) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 8707908146763358076998) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 6641602564839673528336) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 7084387493895012302902) (lf 1613893) (lf 1613893)) (node (lf 7449927727) (lf 107761535320076) (lf 7449927727) (lf 7449927727)) (lf 3244363)) (node (node (lf 102816082665643) (lf 9150359765465805717532) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222074355730) (lf 9298276011418640646208) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 101166210285606) (lf 8121147447) (lf 8121147447)) (lf 3539325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 734172510832263184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695816810658) (lf 783712102706954268) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089990970752647314) (lf 15033172040) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130775) (lf 120957419880486) (lf 16712130775) (lf 16712130775))) (node (node (lf 24740152582149) (lf 13087653934) (lf 24740152582149) (lf 24740152582149)) (node (lf 1482805) (lf 783720898799976492) (lf 1482805) (lf 1482805)) (node (lf 139103053766813) (lf 1826836) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606910172) (lf 8560090982201348735014) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 83418980840616371454885892) (lf 10939433032) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 8264952088618760306734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 1098953083653881864) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 9003056058540317540434) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 9150359758868735950864) (lf 1269911) (lf 1269911)) (node (lf 13222035588) (lf 864791189650931766) (lf 13222035588) (lf 13222035588)) (node (lf 16175194287) (lf 129751768203276) (lf 16175194287) (lf 16175194287)) (lf 3440975))) (node (node (node (lf 1089541) (lf 878296495806578716) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 7084387479601361141788) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 1135043453861691464) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710125199416) (lf 127555295051826) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 774704907479523466) (lf 1080962877555081268) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16376045746) (lf 100067101294636) (lf 16376045746) (lf 16376045746)) (node (lf 1827023) (lf 12819251250) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 990893079265771576) (lf 2056415) (lf 2056415))) (node (node (lf 12416458889) (lf 15033720928) (lf 12416458889) (lf 12416458889)) (node (lf 33539064504349) (lf 119858445107246) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117024664621465828) (lf 8117333079141820743688) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309867)) (node (node (lf 1319069) (lf 102264245534736) (lf 1319069) (lf 1319069)) (node (lf 8486466157489704943750) (lf 864793387868880954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177961) (lf 11408850964) (lf 16175177961) (lf 16175177961)) (lf 3473755))) (node (node (node (lf 9597689991) (lf 1008913529384468508) (lf 9597689991) (lf 9597689991)) (node (lf 16174817455) (lf 85767544700956) (lf 16174817455) (lf 16174817455)) (node (lf 51133398278219) (lf 138553095848026) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 14764703804) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 1080971125167358006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 864785692092792876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 15570821224) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 990899676335603772) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 981902379597906006) (lf 14698111115) (lf 14698111115)) (node (lf 95509714830349899516968988) (lf 9297996781644673400884) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040943787) (lf 8560172030501967134728) (lf 16040943787) (lf 16040943787)) (lf 3506487)) (node (node (lf 1368103) (lf 117657408552976) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1135009369000935482) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 101159096746004) (lf 16846315731) (lf 16846315731)) (lf 3342701))) (node (node (node (lf 79174032212100) (lf 11543273516) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225610002451) (lf 1008892084881096732) (lf 63225610002451) (lf 63225610002451)) (node (lf 9224371956933029675162) (lf 9150666044325327929434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 127556905664586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187977) (lf 1135009371618508858) (lf 1187977) (lf 1187977)) (node (lf 12416639157) (lf 123156845821996) (lf 12416639157) (lf 12416639157)) (node (lf 7047258181) (lf 630578715964833800) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 8117513256112264724548) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084556) (lf 6862891436130552741904) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526433) (lf 119858847760436) (lf 12953526433) (lf 12953526433)) (node (lf 139104396091565) (lf 9003056017858387312648) (lf 139104396091565) (lf 139104396091565)) (lf 3195205)) (node (node (lf 7046897673) (lf 9298275985030361579536) (lf 7046897673) (lf 7046897673)) (node (lf 15034073232) (lf 136352327729216) (lf 15034073232) (lf 15034073232)) (node (lf 139104933028021) (lf 945864778902454292) (lf 139104933028021) (lf 139104933028021)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 819744752043212816) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 810733699665920028) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 117653516222536) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 101166478721066) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997285959254020) (lf 819754099167117364) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538661834773) (lf 7084360466799689891884) (lf 33538661834773) (lf 33538661834773)) (node (lf 1135030266232520860) (lf 14965768212) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056879) (lf 9002893904764476096550) (lf 1056879) (lf 1056879))) (node (node (lf 1237139) (lf 123156241842248) (lf 1237139) (lf 1237139)) (node (lf 138001260109979) (lf 7084387489496965791790) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781959) (lf 101164197019656) (lf 16577781959) (lf 16577781959)) (lf 3490077)) (node (node (lf 1237135) (lf 9297942718657935556624) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 100061195862070) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 828739301277106188) (lf 16040911023) (lf 16040911023)) (lf 3227987))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 8264979100320919928860) (lf 11745452199) (lf 11745452199)) (node (lf 14430134471) (lf 136353267253326) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 107764488110136) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154255887) (lf 878304194132918326) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 9297978762848117375020) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695200) (lf 1564732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 7748515317645549535288) (lf 1958111) (lf 1958111))) (node (node (lf 101165808402568) (lf 16644333688) (lf 101165808402568) (lf 101165808402568)) (node (lf 68723570860061) (lf 138550143057966) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355549880550) (lf 7231952413996934955016) (lf 136355549880550) (lf 136355549880550)) (lf 3359023)) (node (node (lf 1319057) (lf 864770298930003984) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 8265006138411358617658) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974505) (lf 13153894420) (lf 1974505) (lf 1974505)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 1134996726765027356) (lf 11208351879) (lf 11208351879)) (node (lf 16174653585) (lf 1134992876326420508) (lf 16174653585) (lf 16174653585)) (node (lf 121510733439179) (lf 136355548954736) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 108864805060676) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224988445433233416) (lf 864793393975787578) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 9150449846254446313516) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 16376127604) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 1098989367538040892) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537319477269) (lf 1008926176385433690) (lf 33537319477269) (lf 33537319477269)) (node (lf 516143) (lf 7896071253637961613364) (lf 516143) (lf 516143)) (node (lf 9224444023324234301610) (lf 7748524298456525225992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506491)) (node (node (lf 100617059360903) (lf 9298086833846011674640) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893198023) (lf 12885491776) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 1044936275599491092) (lf 2007157) (lf 2007157)) (lf 3457393))) (node (node (node (lf 80396297311661228071944203) (lf 107213927120940) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 102816619602099) (lf 9150548916650155622428) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332555817045) (lf 9298276037806919712880) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 129756465823826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570207763) (lf 13087801408) (lf 5570207763) (lf 5570207763)) (node (lf 16711622839) (lf 927836086876094508) (lf 16711622839) (lf 16711622839)) (node (lf 15906709733) (lf 7231754255613330292744) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 9003002007648207601732) (lf 3211529) (lf 3211529))) (node (node (lf 270359) (lf 702640712344371216) (lf 270359) (lf 270359)) (node (lf 581699) (lf 138550545711156) (lf 581699) (lf 581699)) (node (lf 1080994218402152620) (lf 76969840640012) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342661)) (node (node (lf 162734700691464) (lf 6862963500321660567580) (lf 162734700691464) (lf 162734700691464)) (node (lf 16107962512) (lf 1080969471202066496) (lf 16107962512) (lf 16107962512)) (node (lf 9298276040563618513076) (lf 1044950569250865172) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 8264952078723155656732) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045637) (lf 136347495596104) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 120957688315946) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049483) (lf 864790095440904244) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325524332597) (lf 810742496564248620) (lf 64325524332597) (lf 64325524332597)) (node (lf 1826911) (lf 122609640030228) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 7748434245155675324458) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 13826023502) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 105564793733166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908841) (lf 111059801817096) (lf 1908841) (lf 1908841)) (lf 3293473)) (node (node (lf 8191210140627507527822) (lf 98965710602256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 12214501430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577380161132323242088) (lf 8117450174931155845132) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 89620667236380) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 864776895194464284) (lf 16040452263) (lf 16040452263)) (node (lf 14430036119) (lf 15033172052) (lf 14430036119) (lf 14430036119)) (node (lf 141303956283577) (lf 120958627840056) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956871) (lf 12215148598) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 837764094328520748) (lf 101717107957927) (lf 101717107957927)) (node (lf 2105569) (lf 13289119814) (lf 2105569) (lf 2105569)) (node (lf 8658067577) (lf 8560181064089500958776) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 113262784577614) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 819754093060210740) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742763) (lf 891787497708158984) (lf 7315742763) (lf 7315742763)) (lf 3162419)) (node (node (lf 15100813457) (lf 9298023783451228373008) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 1008908577555415098) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 14764703764) (lf 7852679219) (lf 7852679219)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 878301994438541356) (lf 13356032135) (lf 13356032135)) (node (lf 131953073684624) (lf 119857237147676) (lf 131953073684624) (lf 131953073684624)) (node (lf 121510733373595) (lf 9298239990318203011150) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 127556503011396) (lf 16846315739) (lf 16846315739))) (node (node (lf 79724190736521) (lf 13087752250) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543159) (lf 94563637723180) (lf 4362543159) (lf 4362543159)) (node (lf 1925315) (lf 134153237332028) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 1044956066809086012) (lf 17248952545) (lf 17248952545))) (node (node (lf 51131384569869) (lf 1117015863829921888) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 12080185396) (lf 1564847) (lf 1564847)) (node (lf 110016824881924623630630956) (lf 8117477194329896861704) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375425)) (node (node (lf 819750800901554310) (lf 9150548910053085855760) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893165199) (lf 1116998268757803072) (lf 13893165199) (lf 13893165199)) (node (lf 68727329169461) (lf 127550328635412) (lf 68727329169461) (lf 68727329169461)) (lf 3178869))) (node (node (node (lf 13624254603) (lf 1008913530458210348) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 9150666010240467468316) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398294557) (lf 12818907144) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 134155183489116) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013756563) (lf 1008911880586788928) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 9298140892434703007788) (lf 16711688377) (lf 16711688377)) (node (lf 15906676933) (lf 9126969352) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 8117513257211776352326) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 8855139796094808195088) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 1135006070466052148) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 93467883945996) (lf 1957999) (lf 1957999)) (lf 3490121)) (node (node (lf 58827831877675) (lf 774704903452196892) (lf 58827831877675) (lf 58827831877675)) (node (lf 102158438020456222141603906) (lf 9150593972437638709312) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982748852) (lf 1099005860212703252) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 1080953530431176720) (lf 1597579) (lf 1597579)) (node (lf 15906218155) (lf 819740898920677404) (lf 15906218155) (lf 15906218155)) (node (lf 12544308438262509879364) (lf 1008926169741606984) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 113643749955258445950943288) (lf 11945869362) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 95118293049477) (lf 963877534721294388) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025331) (lf 9297969755648862617644) (lf 134702591025331) (lf 134702591025331)) (node (lf 778319) (lf 134155384815636) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 1044932977064640562) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 14362632278) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 1008901980485648430) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584161865) (lf 134149546344456) (lf 7584161865) (lf 7584161865)) (lf 3506473)) (node (node (lf 4362346513) (lf 7084369458605781860368) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575865442498) (lf 1116992771199762486) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1657395039200706664) (lf 8560280119092047478796) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 89620667334684) (lf 2617319431) (lf 2617319431)) (node (lf 12953444525) (lf 8265006121918684200988) (lf 12953444525) (lf 12953444525)) (node (lf 2040023) (lf 119861129461846) (lf 2040023) (lf 2040023)) (node (lf 141303956185273) (lf 13153894460) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892706443) (lf 981891933365026870) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 9297996777246626889772) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 14094426194) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 9003002001051137835064) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 1080977173353726030) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 7084387492795500675124) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846266603) (lf 7305793433487435923464) (lf 16846266603) (lf 16846266603)) (lf 3424565)) (node (node (lf 417827) (lf 1008885487811231760) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 131953878499386) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 882796790993436692) (lf 16443662547) (lf 16443662547)) (lf 3309923))) (node (node (node (lf 4899086345) (lf 94568939323436) (lf 4899086345) (lf 4899086345)) (node (lf 1466419) (lf 138548935098396) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 1135039055815114836) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 127556637229126) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731940489) (lf 1008908582051905594) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023605) (lf 113261241024556) (lf 66524816023605) (lf 66524816023605)) (node (lf 8929278100447367282850) (lf 1099000918718709842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 7748524331441874059332) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 1117024662070427760) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601592) (lf 1080962874132201524) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132507057873069) (lf 9002956938666584981512) (lf 132507057873069) (lf 132507057873069)) (lf 3506497)) (node (node (lf 8486322024707295297670) (lf 9150593946049359642640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190289) (lf 117660629778496) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028083) (lf 945863679390810132) (lf 139104933028083) (lf 139104933028083)) (lf 3342709))) (node (node (node (lf 13624369291) (lf 1135014320024813612) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 6862972516317008347180) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057693) (lf 122604941901836) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 6567806593440074252326) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 46732801187861) (lf 1135012670153392192) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064487963) (lf 6862999539014284247086) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047274567) (lf 891787497707831304) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 9003002010946742485066) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 6715389541134645952528) (lf 1319063) (lf 1319063)) (node (lf 11953940559313576148996) (lf 102266795671606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449731119) (lf 108861046964236) (lf 7449731119) (lf 7449731119)) (lf 3260747)) (node (node (lf 129204361732267) (lf 9297933718055750565916) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953375891) (lf 13825065032) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 11140562982) (lf 7986798647) (lf 7986798647)) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 878287698908119056) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 8264925057125391384604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056095482002) (lf 16107044936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 127554489745446) (lf 16712130743) (lf 16712130743))) (node (node (lf 24740957921293) (lf 927848737299611694) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538930286643) (lf 8264925065921484406828) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103322218653) (lf 122606686879764) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 990883183661121574) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1237015) (lf 13086916680) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 9297969756748374245422) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 91268592222216) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 9003056064037875679324) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 9297933711458680799248) (lf 1269903) (lf 1269903)) (node (lf 125357547602052) (lf 8265006136212335362102) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943823) (lf 134149814779916) (lf 16040943823) (lf 16040943823)) (lf 3457359))) (node (node (node (lf 872488965) (lf 878297595318222876) (lf 872488965) (lf 872488965)) (node (lf 61026049810447) (lf 837755297430192156) (lf 61026049810447) (lf 61026049810447)) (node (lf 12618104422856248672326) (lf 13825114190) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775554793) (lf 129754318340146) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 774704907278172292) (lf 1135006073083625524) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16376070325) (lf 819749695819005996) (lf 16376070325) (lf 16376070325)) (node (lf 1843297) (lf 14966734898) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 1044936275599523896) (lf 2056383) (lf 2056383))) (node (node (lf 1319049) (lf 15033983072) (lf 1319049) (lf 1319049)) (node (lf 68723570860085) (lf 123156980039726) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117024664621465828) (lf 8560054936911655288840) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375405)) (node (node (lf 10805813393) (lf 8264979093723850162192) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 105565599039546) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248952557) (lf 11945787412) (lf 17248952557) (lf 17248952557)) (lf 3490139))) (node (node (node (lf 10134560903) (lf 1080953531236483100) (lf 10134560903) (lf 10134560903)) (node (lf 16174669969) (lf 981870486714122268) (lf 16174669969) (lf 16174669969)) (node (lf 67626206978123) (lf 131956428636256) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 15570108476) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 1116992774085738550) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 8043645201829859950636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 15571083368) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 1044942872669356092) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 1008923977362178134) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 864790089333997620) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 8707745983091911983112) (lf 16846250187) (lf 16846250187)) (lf 3359035)) (node (node (lf 3691372583) (lf 123154966773776) (lf 3691372583) (lf 3691372583)) (node (lf 1695823) (lf 9298167921729048674362) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 882806686598234132) (lf 16846315699) (lf 16846315699)) (lf 3285391))) (node (node (node (lf 2885787659) (lf 13087637548) (lf 2885787659) (lf 2885787659)) (node (lf 63225878437907) (lf 1080949679992766492) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029609626) (lf 9298276025712291807322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 134153975529546) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319057) (lf 1135014320964337722) (lf 1319057) (lf 1319057)) (node (lf 136901614297269) (lf 131952938975276) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852630117) (lf 76974940848136) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 8560235113882099269700) (lf 3293443) (lf 3293443))) (node (node (lf 120956816408716) (lf 7084252365015470014480) (lf 120956816408716) (lf 120956816408716)) (node (lf 17248559289) (lf 123157382692916) (lf 17248559289) (lf 17248559289)) (node (lf 139104127590573) (lf 9395404812) (lf 139104127590573) (lf 139104127590573)) (lf 3227973)) (node (node (lf 162731479318536) (lf 6420241642551826022428) (lf 162731479318536) (lf 162731479318536)) (node (lf 16107815056) (lf 138551351017536) (lf 16107815056) (lf 16107815056)) (node (lf 136905641205941) (lf 1044943972181000212) (lf 136905641205941) (lf 136905641205941)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 837759150552727568) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 98966515908636) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158341) (lf 119852807913544) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 11408998442) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997286160605188) (lf 878301994975412276) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 64325524299827) (lf 810742495758942252) (lf 64325524299827) (lf 64325524299827)) (node (lf 1135030266232520860) (lf 122608700391444) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 9002956955159259398182) (lf 1007735) (lf 1007735))) (node (node (lf 1237127) (lf 123158389325896) (lf 1237127) (lf 1237127)) (node (lf 138001260044443) (lf 102266258800686) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 9127297032) (lf 16577781927) (lf 16577781927)) (lf 3359007)) (node (node (lf 1564823) (lf 6715425569931664982032) (lf 1564823) (lf 1564823)) (node (lf 47834058006599) (lf 1008906378532159542) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040714415) (lf 8117396131735627300876) (lf 16040714415) (lf 16040714415)) (lf 3277139))) (node (node (node (lf 4630618117) (lf 878301993364799516) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 8855274910680699322396) (lf 11745452175) (lf 11745452175)) (node (lf 16577650899) (lf 138552290541646) (lf 16577650899) (lf 16577650899)) (node (lf 16712130745) (lf 108863999754296) (lf 16712130745) (lf 16712130745))) (node (node (lf 5301739535) (lf 864791194952532022) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 7084387488397454164012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695200) (lf 1826876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 8117450199120411656248) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 16644595832) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 1135002771931168814) (lf 35738221977645) (lf 35738221977645)) (node (lf 136355549880548) (lf 7305739390291907379208) (lf 136355549880548) (lf 136355549880548)) (lf 3440943)) (node (node (lf 1581217) (lf 8043645186436697161744) (lf 1581217) (lf 1581217)) (node (lf 1477237857281687560) (lf 9150449853951027707962) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 2105585) (lf 13288128532) (lf 2105585) (lf 2105585)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 810742501865848876) (lf 13355835527) (lf 13355835527)) (node (lf 16174817425) (lf 113260167282716) (lf 16174817425) (lf 16174817425)) (node (lf 138003542139091) (lf 138554572243056) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 111063828348996) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971784716) (lf 102265520717882) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558581) (lf 9298023798844391161900) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892547) (lf 16376389748) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 990907372917112892) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537050976269) (lf 1135026965952036954) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 8043645206227906461748) (lf 1581247) (lf 1581247)) (node (lf 1941613) (lf 8117459179931387346952) (lf 1941613) (lf 1941613)) (lf 3244349)) (node (node (lf 127005875364007) (lf 963849490866536464) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714443) (lf 105558754000960) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867093) (lf 1098979471933243412) (lf 68727597867093) (lf 68727597867093)) (lf 3482023))) (node (node (node (lf 9597722763) (lf 963864889196724268) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 9150566931048665137180) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725987057755) (lf 14965792788) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 134154512400466) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570453523) (lf 105564055699520) (lf 5570453523) (lf 5570453523)) (node (lf 12953526453) (lf 8265069181109560524844) (lf 12953526453) (lf 12953526453)) (node (lf 16443580645) (lf 7305541231908302716936) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 8707908145663846449220) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 7895909104260166680592) (lf 270351) (lf 270351)) (node (lf 614467) (lf 981883680853753908) (lf 614467) (lf 614467)) (node (lf 1135039063399415980) (lf 882782497342128140) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162439)) (node (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1116998268757901376) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 1098993765584617492) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (node (lf 11068532865973856059404) (lf 9297969746852769595420) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132995510293) (lf 138546787287112) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393833) (lf 127554758180906) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86321394720901) (lf 107214463893556) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864341) (lf 7896017206044386557996) (lf 64325255864341) (lf 64325255864341)) (node (lf 794719) (lf 120959097602068) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 8117369126630537445418) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 688163) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998013082) (lf 864786791604420654) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66527500755017) (lf 120955406614536) (lf 66527500755017) (lf 66527500755017)) (lf 3375401)) (node (node (lf 2214830097) (lf 810727103401459728) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 123157516910646) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657386792662171752) (lf 8560172032700990390284) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 107212853280796) (lf 13221601413) (lf 13221601413)) (node (lf 16040452239) (lf 105563585773596) (lf 16040452239) (lf 16040452239)) (node (lf 9076798001593970114710) (lf 16107044948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114409) (lf 127555697705016) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745239183) (lf 13087719478) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 8043618180232095678508) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843361) (lf 14966898758) (lf 1843361) (lf 1843361)) (node (lf 8658067569) (lf 8117513249515194957880) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 963883583041880142) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 100067638165556) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449960523) (lf 990866690986704904) (lf 7449960523) (lf 7449960523)) (lf 3227955)) (node (node (lf 15101075617) (lf 9664266256) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 1135009369000837178) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 15570108436) (lf 7718199347) (lf 7718199347)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 837764099630121004) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475363537040) (lf 123155772080156) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 138003542139035) (lf 1080987063388209236) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 129755526299716) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956877) (lf 102265520816186) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 1008900880974020652) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 945864778902454335) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 1098999263142838332) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280084) (lf 1117015865977405536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 98961684234292) (lf 1581121) (lf 1581121)) (node (lf 13429734148749317144620) (lf 8560199052099731406856) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408193)) (node (node (lf 1035927981531652258) (lf 9298122862643030704144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714383) (lf 1135012667535720512) (lf 16040714383) (lf 16040714383)) (node (lf 112434676557187077582389332) (lf 129749620326420) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3228021))) (node (node (node (lf 11476787339) (lf 1080958479508570156) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 9298239962830412316700) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 14966390792) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 129757942218856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161240211) (lf 1008911876090257472) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780468) (lf 9150593961442522431532) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443547845) (lf 747672307484491784) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 8560280150977884684358) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 9150287701274697891856) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 8265123228703135580212) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 101164465455116) (lf 7584211023) (lf 7584211023)) (lf 3539273)) (node (node (lf 90068884478223274941366282) (lf 8043555121041219354652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 9298167925027583557696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 93469628776486) (lf 2023543) (lf 2023543)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 1116982327450206224) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 100066027552796) (lf 15906218125) (lf 15906218125)) (node (lf 12544200348022960848916) (lf 1080987063388209224) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872528070710259515448) (lf 107764085456946) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6346382602072256233604) (lf 981883685752750132) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12349513906) (lf 6863008545114027376684) (lf 12349513906) (lf 12349513906)) (node (lf 1843423) (lf 12819152934) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 9003001997752602951730) (lf 2105535) (lf 2105535))) (node (node (lf 12416376969) (lf 14362894422) (lf 12416376969) (lf 12416376969)) (node (lf 35738222026781) (lf 1135002771931070510) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121032777) (lf 747672308961034248) (lf 8121032777) (lf 8121032777)) (lf 3522857)) (node (node (lf 6509830161) (lf 8264961079325340647440) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 8265105215404137693238) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194349) (lf 8707908114877520871436) (lf 16175194349) (lf 16175194349)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 107212853379100) (lf 4764803079) (lf 4764803079)) (node (lf 11745468561) (lf 9150449837458353291292) (lf 11745468561) (lf 11745468561)) (node (lf 2040033) (lf 123159664394326) (lf 2040033) (lf 2040033)) (node (lf 17249018041) (lf 13288128572) (lf 17249018041) (lf 17249018041))) (node (node (lf 11745222791) (lf 1008906383028650038) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 864785691287486508) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 14966997074) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 9003056044246666379320) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 119857706909780) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 837768491569725492) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726091) (lf 7453367386077380771848) (lf 15906726091) (lf 15906726091)) (lf 3359031)) (node (node (lf 1368227) (lf 1116971880478736400) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 136351925076026) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 945847186716147732) (lf 16443662515) (lf 16443662515)) (lf 3342691))) (node (node (node (lf 9740205138888510980100) (lf 107213927022636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32439284441139) (lf 7896134290838605381660) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 1135043453861691476) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 129755660517446) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731940489) (lf 1008913531397734458) (lf 9731940489) (lf 9731940489)) (node (lf 8120639541) (lf 11543412780) (lf 8120639541) (lf 8120639541)) (node (lf 1876069) (lf 1044956072647655516) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 8117459212916736180292) (lf 3187075) (lf 3187075))) (node (node (lf 87971467575436) (lf 1135039058432458864) (lf 87971467575436) (lf 87971467575436)) (node (lf 96718788228421268288241696) (lf 1135006070465953844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104127639725) (lf 8560280116893024223240) (lf 139104127639725) (lf 139104127639725)) (lf 3522881)) (node (node (lf 3825524745) (lf 9298167898639304491024) (lf 3825524745) (lf 3825524745)) (node (lf 16174932113) (lf 119859653066816) (lf 16174932113) (lf 16174932113)) (node (lf 136905641320629) (lf 990899676335603732) (lf 136905641320629) (lf 136905641320629)) (lf 3252619))) (node (node (node (lf 13624500363) (lf 878300895061114926) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 7084333445201925619756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718556701) (lf 12818939916) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 765703200144965670) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10182836931262867980292) (lf 589859) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064422427) (lf 810743595270570030) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047274535) (lf 945830694041583624) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 8560280157574954451026) (lf 3522833) (lf 3522833))) (node (node (lf 1319055) (lf 7084324422609508073488) (lf 1319055) (lf 1319055)) (node (lf 97926681115941660810297348) (lf 9150422830154240180278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194347) (lf 115458116829196) (lf 16175194347) (lf 16175194347)) (lf 3293515)) (node (node (lf 102815948431499) (lf 6862972507520915324956) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089990970954113218) (lf 688200) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 107763280150566) (lf 7986667575) (lf 7986667575)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p27192 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76e0df81da83af06fc0eb41dd837e0772104c1c1041109ee0e1827a84ff070c13f440786f2101a200c379080107560df81d487470dd41d14437894610da161c35305850b1e1a982c68507070c141427d838609f2140c1c30501082e0e0820a874b0dd41d243a186ea0e821cec37507390e7e1ba839e87830ddc1e043c386ee0f0a202c379080911a6250846888cb128423244638942118a233c4a108cd3c3e1bb8f0e9fc70dd47f14fdb85da3f6a7dbc3791f6d3e8e0e08fa28fe3070c3f84f4386a63d0a0ecc51103b13e5e0828f9706fd3fbe26685ec8e331f9c38c479d8f6a1e723a0c7e70e813fb609d815e8ed71dac3ed4dc181d63a3a6decdbd1b813fae1178077040d3fa628785070c853f9e2ad856109b93f960a28f369fc7015428883a49fc3070c329864d05053f7e05f80bb00450dfe1b5837e9fbb133c00b8f729fb70d4c3038111058d3a2e24b86c7095936fe18f8fd888070de42014dbd9b7a36fc20d8e8a9b7b104c2078dbc9fb311ec7e84fd78262055a772c4131dc93f5620d84131dcd3f4e0a280b303291e7e35f849b1f9e0fc43cf87a10ffe1fdc3d58799095a05b42144fd183422eba7e7c1350c960fc42244fcd835a04b2734c6530625394e7348e511b5a103472944b1892e12c21c4c03507113f2e251849f08813f262c0857f09b93f1e1a9811105853f160cd847b092e1afc256861b1f871ebc3f2c7e70fc93f0624b819b08f612b267cc09b02cd33c669c8cf3029e340a675cceb19e2054c0aa8ce499e334040a78cf099d733e467581511a6d3efe11a85a104a53b4e6f98eed08223c02764c6990d4219fa747c36b0062040c7cb837e880717242014abb957628fc518831d13f53a3609c809502bd376636585650d0137066e08e8f08223a3268fcdd91da61044764440381f2100a5d7c4970d8e12b47b0836095772ebc566831f15750c561a8831499ef05ec0c2812c99d3347c67b814f19d106460c1819102593ef67d98fbb834a06140b14fb99f6a01240ed4fb78942128c1ff4fb58a1e142c3584269837a09a27d9c1a502592ebe1948335175d3b3e2088ece9f63194c18a4e699cd236cc2048db49cd3105c2088e68977f2f9452d831f177d3d563658f5486d31b3c1b44faf86f2100a7d6c11105913eae0df850703ad1de61a781af06d11cb63bc872c9f5302b4115431786a20c5a7d3c3510ca60c5a7d2c13b02c93e8e2a5807f04113e8624383ec9f3f16342c484dc9e430dbc29c8f2103f13e760178f9a83f306ec03581f89f3713a41c0476b8f521daa383c7a90e0d3e662d585a10d613e5e3b687098ea61c226b0cd591ac2103c6a14f959f2a10642068d5c9f2b35642098d608cbf132c266865e9f27130c262865e975714445d54f9181fa055a0e8c6a70d46074411d41b7869e1b640db83689f1f1b3c3424f8d8af20d3405682289f1715e42a885989f131aec1af4f87892e1b0c2574f8589ce199c2ac463d81521b24358462d8c5a18f43584f83847601e406183c09f0301ac0fb47358fde1cd23b2c0f9080d0ac61a582b08ddb00ac1be805f0dda1d927aec3471eb93dfe015837c83b306fc02a823503b13df609e8139077d045e2518117004604dc0ca4f7b8eaa3de63ff872c9eef1eb47bac7f70e153d6e2fd8f5a8153193c32684dc814b029400480a89ee706fc0ec4f7180ea0f025d5c1bf17553dbe1a783689edb13bc31c85269ed705d40674f698ca212143424f678af2166a7b2c579038e08aa7b1c07507853d863ae87b38f6a1eca7afc34b05aa3d760d083629eb70d2c0e38579045605dc1594f598c9604d41824f5786a2196c7aac57f0d613d4e25083510cba1ac23f8c5c901f209fa0b4c5b909ba180c2f8416782ce05ec0b446ed8fe21bb27a8c0df00c93d3e32986b09e9b131c26083a08ccb199420c85da9e9714cc2ab4f498066037c0514f4786fa15647a2c7670f871f7c3e14f3f8cce176a390cf3f0e413d0e308811d058d3d0607280649e7f1fbc3b14385803a00241c24f3d802200240324f3b89d600c420d838087171364262838a9e73171c32e82808e0b104c07681048c631f1c38246278c4e18c43584f378ca2119279ac3770a9601fc1e04f3389ba16442dd86b09e6301cc11682068d1312942c783d88d0f1a1c34b86889e5f0444172812c9e373c6c3904f2d8d2a166c3fe87798ffe1f223b7c7ef0ef11b7e36f876e9e570dcc1c24f298fde1c82793c2111c793c9627a838a8f1f044c0ca46e58dca1e3a791c4fd07251dc6259848a8dc71b8c3b84f21876a1ba43924f1f8ab23c763bc8f1b8fde1f023bfc6b70b350e1e1b983868dd31ba43bf47379af613c46c147238e6e1f7c39146fb8f6215ce3e786fa822f045c08d80228adf15cc261856e822b046408a80229e33043c08680229e2f194409e84649e2b02b40684bab80aa076a5c4c7470ffe1fca1b0c34706c117d604380c88bdf17d426285ee958f0b6c16f82d117112ade563832f06362adc55c846d15692b1e78a8bab06462b1c2368ac897572eb42368baa9e2b2b141918ba89e2705f40c281649e1f04e409e83c29e1b3c34145cf0f0516392a786cf0d052a0a1c7144f1187e2247a145c28b1c393b361bc83771d9a3b4c76b844512453c3e7158f0d9c760a3c70d40279e1a3c3c0138d669e1f33d4786c029005a339a785c1a106bd) (q (ReplayFast.packedGroup 6 0x1d2a34ac7490d29045608a802304de0b1a57ac19b026611c47bb49f793ee2bd423889fc93ef11bc23e89f6a0f7047421b50798bf2187a83bc13702bd03ce07b80f3032941d61ec83e2a0e70d4409d8194a0e304ec18b5059821641627fcc1a103e20c7432581351ff20c1c837c7490ead1cae2a082068e4f06847fc421783e20c7410b87270e563de43ad82290d1a0d82836c13b1f61268616789a0a07b04cc23a8f908a5f1c4c81e452d8a5a1304297501f8d6e067c23c901e9ed7065c37e870d1ed541ae37d80cea07f40fc06750698066027a833c4f30bd941960cd8f5aa0c71a8479c82c68f0f1e1c3d8506184be3d6282fc4ad1f373e6c336505d86f20ddc231505b8276058a82cc5ff0561415e2ea80fd1be5406680c8784895f11f425750558d4e1a12829c0b103de40b2828c0351e55413e26184d30be1413627785f0a0971e843d6504985d206da823c36102b21c343ae5045822610da821c5791eca1cb42cc5041826e04e40114777827a059237fc6ff0eed3dfe28e805d0b2e3dfc069503f8ae61bc281ec7c90b313eb628e805d1f5940ee09d8fa6a0731a643508684a06f1bd43e250358416088280fd01f1eb940ce36690318ca61a12817c6090d61170e2e186b0a05b15f41144fa583523e92815cf0f07b140a62a4820aa04f196c18b50258ca21204342500789661a127c0c0ad0af23e023b9c339200d0ebe3b983ae83ef0cb40fb5023815a033a810c6a90475407e3d887bd0ae61eac7bc80ad0af23d9c3f381e301a115ee19c857aa03b04c43248306a03713dc1c3478f89461e3a337c6bb06c219bc3dd8756a0331e6c2154ff39fe6166280bc0371e553cc637d84b09e533de437b4baf831a04b22a6c1fd0a991cd608a82c88bfb02c41e5457b833211f45d740998cba11a2049c0990126008a0fbc64902620d2423e86b90336125c3d587ad0e8e3dd43dd8307060a055c0ac866f0cda3cc403385350b6a03ac2ab87c11e521cd438881f704d217f42bd8712a02b04441635013815a40461b09001019d403e0248f72a01b141c7b9500b89ea0e0a804d00106c1401e35d8360a00b04f423347ff80ba03422cec5110745112e323844a82eb19243ff857903e21f247bc874702ea08a22cbc59d0d1a165a801c1990d8a0d82348c691060d400637e875c9fff06847fec6c706c23fee3ae87b309613fe636383609fef044417b4ff589de14aa7bbc1591eee12b23e9c75f0fa53fce7dc84b09fa70e3c1d7417582ea0c1a7c4cf8900c93f3e0e282ca889304cc32383f108913ee63d987d0845715f41154fad81a23dfc2cd4fa98c8e11227cdc7bb0f593e2e37d80d09f13011402381949f071b9c3854f6b9ed605627c0c0cf0b323dfe37f87d29ebf02bc0684f5b8d7211f42564f5599ea104c68e4f4781f217241404f318cda139c3374f2386d63d1a3cfc5f90f3d3c861a98fac9e1706fc7dc46ed86d61bb2401c3771f05200616c8f5a8fff1adc7c5466589ce19922fac1970be91ff62508fd28fef12647e747f58c9e3d523f7c06b1e411f9e1a68fa88fbf0d1c7c447d986d63e6a3e7c36b1efd1f3629c8f808f8f0db479147bf8d8e3d7a3dac0331ea11ea60e08f3086c70d1c1b14229869a08a20fbc1bb03ed1e9e0ce8f14872b0db41ca42b386960aca115c34d04550ed61b783b4855f0d2c157426b837a09aa3b0c3471e150d7e1a3835e86bb0d1c1ae435b868e0d6a1bec36b06f90e061b5838087ef0dc41fb439386da0e4a1fac37107e90fee1b883fa88971264225475f8ec21d7a399c7610e651c7e3b0871e8dff1d8437f41798f6a05e2386c7b50e191e263da87888eeb1ed43d346fd8f6a1bf23a9c7b50ee900163a980048deb1d4c37a46ef8ea61bba39dc7530e75068e3d481a28dcf1ea437347918f521e42036c7cf00d91ef63e787cc8f0f1f3c3c3472b8f9e1caa38dc7cf0e351e563f387948e7b1f9c39e479b8fce1e6a3b9c7e70ee51eee3fb87f48f431fdc3d047498fee1d22394c7f70e511c4e3ff87128dd71ffc37547978ffe1e5a3c1c7ff0f051d1e3ff87468e7f1ffc39f47b98f8e1f623bdc7df0ef51d3e3ef874e8e231fbc38846dd8fde1b723c5c7ef0f151a5640086948e2b200c34a47138ffa1a5225fc7bb097d1c463dc84be8e1f1efc25f470b8f7a12fa0d1c715034505e638981788de31c440bc46eb8e1e05e2036c6f100d9001637580048dcf1b9c00246e18dc2001236ec6dd000912be0cd8497095e1eb43fb870b0262055c3fa86490cda1eac3ff874705220c161a48304860f0d24183444989321122213c49b084d10a624d84288857126c21543cb893a0f2a1dbc36f076d0fe61b883f8895b125c25644a9892e12a2255c49709553fae0e08fea9e4b0dcc7924fe589423f92745c1a11d1539a61a88e6887130dcc1c44f3789423cda1b4c34f06d13ec61a88fb09f0f0bbc3bc4f5d833e3e1a0fcc6c71eb9074629c81f8817f02fc0e84f7d86ee3df23b2c5c90ec93d8e1bb8f629e770dac79d4f3983863ce27acc3491eb13dc61bb8f709fe300dc1c34f17890a3c5a11dc35504750f6625283d88407070410142078382081a102c1c104091186250846087070dcc1c143c586ee0f121dfc377077d0ef61bb83bc858b0d4c16242c986a60b22165c35305950ffe1bc83fe86330d4418c431386a20c4a188c3510621) (ReplayFast.packedGroup 6 0x32c4132835106a60d540218ca305f62bf40e38b30808732b414680eb00d500ee6418285195a32a46528181031203ac01882a5029a052c0b182f301fe1c0c021803a80d7428c10690ae80871f0c3a786610cfa332425d8ca305f608441a1403b897200ec664820d0422428c651403b99b612e466484e9006203ac1b5826503720bec29a82ad0bd6130426184ef198a13fc25e85b7197a42dc65c806b03a21fbc39283c70dce00ec02183a1196912f6135873b0e1d0ab601880eb055912e601880eb217e13cc65185eb05f60ab62d885bd04d632f439c8411219105362e68031195a32a425c8411082e32f466085bd0c7612f4106814d194642fc27d8cc90a62132c26184e90bd61984791812b0a5631d41d68cc4829b09941a8835306aa0bec0a689ff038e28620a6c2fb04ca0d441a98355069e05343eb8b09161a2c4c15686c10c3e1fb43af83628faf32a4132835106a60d3c3eb8b7b16fe1b04095836318ea1d640f187e50c491f5e0e382648e031b041b144bd84ca0d441a983552146328c17d84bd153e071c53e44bd84221c0433e8cc8897332b41a8834f0972428c65182fb097a28ac19a8ba88e030d441a7870114660cdc512470186a20d3c19a8341176112f61a88ab4897303ac14287d9097a12e43808cad041a1f5a3ecccad050a03ac10690af19460bec018826b0e761f62857d0bf09f6332429884e90fad1f663b687d90e013cee63f8ca5059a32b414f828704ca0aac1a88353069e2cc459982fb063a328c10d8a8899b7328c27d8b7d89861bc626985ea897713a485184fb041a14c42ac425786a20d4c1a780e9943e2e0c18f8b7c80db01b437840a7a15e12ec6588c7f197a029c14280e91906336c2088257190632b48708ca3199214d410887d780620d441a783810eda1d9c38487c3020a156419c8539865a2ea2074d0af097631fc0538285196214e4641835106a60a0c0748cbd081e18c63eb80310c62040a3ebc7691e751c0610f8cc88a7342bc65e840f0b660a141b584d3098a13ec65187011992435c87185db0faa1e2c1fc84431ec632e429c87d6a1af435c64150e38cc2438a3ebc26503721c4427f8cc50b4a087c2b6470189a613ec6518535215e32f420785b3050a32b433382110bb61f5c3e18f84814f42bc1a8835304f609f400580e9003216fc6668cbd1962320c20880310b6232b414c80a70e02438c66440a78d4e1a7c33086810bb6087c3ed80a70e0e052c3824701883600c41a8834f0532199c79f8b4516a61f6c18f90c8897712ec2758cb0897742bc1a88353196233342df828301d232f464184110062139427484b9097609940dc835106a616fc141827d00260a146628c7f199242fc65181030e021e2c1fb83f90846110c85d8cb900d61b7402190a1196943ae00880a2a1d3002c00c80a099b703a466d50e786a20d4c2df829d04f93cfe20985b31e7d43961268528a1c7131426990e289f70d441aa84faa1c7087c2b850e18436428a86fc0df04cd4376005801921b7038c05050bf86a20d542a084fa993f16f47d74265993e42fc13250d989a6082a66dc0ed06a20d4c85782830b7e336a86bc0eb01da32948578cbc8e431c841be50bd86a20d4c1aa86e3840a42f410142658dc6099466284e5196109963718265193d434e2658568a18313cc2f584d30ad1425e84b872d0fcd099665887cf198a430465a83a719060994660841721b5099613290d721b20d4c1aa90dd199a13cc86950dd990632c43e78cc5218232d41d3841b21b70d4c1aa81d7099a436a5cec2d51739434e33e90d30bd5436e1a883531d1e03a407582831949436666282f31952426c0f28c74a1af1f3c8608cb1198a32d41d38b549b83106c6e050d589a617b23e7c2850f9e3294641828d195943461a8835306aa43540ea426586a20d4c1aa8265194a434486ac0130506434e26681d6a1a30d4c1aa81d48f9f0d441a983550f8f09f413d84cd00260772132c265198913ee039820a84cf12cc1f6426584ca426c63a4265a1820d441a9835503aa075c6588cb5199200ec00884cb09f600ac1d6820b1946099465c83c1078e1f1c36f87630f9d099629a836b037a0d441a9806b06fa1d8c38886dd04ce09945be50cf86a20d54866c54b00fe082a371cc9f06a60d5437184c103ad432e29a8710a1931c1c08250c780160e1a862c4cb0781430e2228a548dc7430c64f46e18dc61b82861c35306aa0e1c00381d4a1830d4c1aa851100aa077285fc35306aa3eaa85ec4cb0022077285dc53f1ec542e600880a084af0d541a785a9043e038c12b50b7889a3d8a85ac04b07452f1618f8339178942ce2598492a16313c41c150af86a20d4c856c0f90b920a0a855c53f0ad1428e1a88355214542a618f8b44a14f019c04650a5941628241908a16a14701cc10150a18a0a0e8a134c2690e721c1c081509f85aa2d2a84ec5ad04b1426e1a98355213301240ea50978af2166284ac3330fbd424e1a486490e25424639f8754a023067480845c38b8e170a847c4b307c9423627b8ff0a11717e430d4f5b88de191c35c819b1eb60cfc7cd5089828e1974232505f8d72417a059c0b3016a008a843c139026e018c0308022a10b40041b150838262192418250818c1e0b2a83fc6b908de12b283ec6c7203b067c2584f778bfe042c159474b868207c480e47498e82))) (q (q (ReplayFast.packedGroup 6 0x1ba465f84130322333a392c72519c6104c66c47258832103466e46e9a18e10021c5c4a3094a0e2a30cc2b505ed185e00987028727128c25283928baf01cc10345b5856a09f22cec4f30be113fe02087d718f9060e07183e880cf06ec27090ca808301042ce8041198e332c27f877d191213843928c8f005e060c033837c89ff331c66580410efa322464c84ff0e4a323a27fc5350426138401781830fb63c8a033c5350426019c01784fe8a83174c62e4537810608820c1c183074e324227fc49f09421db43b386f50f8602342ac814b0e9d13f62fd871289c71504104444581ca0f921c9c4ff09fa0e2e6508fe3196d0dbe0d086c706c63d8474540418f1a01020c1c4a3094a0eb41cf804b18e5010666387d91932324c1c58c9d1932323c0418183031605840208c9d1932323c20a879280831ba420a84e3005e0e043b487b90ec61b7c1b78c6f094612542508445088e32541bc8765191606f42da85d70c2e1864388853707661c543ce8a5f084e10a41d380410725297e24f84a3094a314c2388a5e8dd3128c25284ff09fa321c7f18c908baf16d42eb866919190e2e25184a1094a0e2c64a84450dd2324461e8c2b071e300a374c4a3094a1ba250cc0af13ff067c48bcf3101a11f7636187dd095523fe24f84a108ea11ec62147dd9f7216623ecc6e10106060c0c584a11932324c0b08c95088a1f6453184090322323a3ecc7d919311f6e3358c8c8fb305546464037806e3c9434e47d7893e129407183e48fab3f0c31147c58986082234ec6a50d3a127c250868109110e2e25184a108023edc005838a832313dc1c481910c763f2a3c9c4a118651e46222840918651ce633e87388f1b020c332c49f0306062c25086648f030ba47b7477d8942129403f854b07891dee2df82808e9f1984246473b8022027a39cc49f09421222392c4a1094a0efc1de800909860e1a2ecc4a309421762385c0b120591c1e0cd84ad0e0b3ee42cd46958c961a5483046f38d8a0d72374c39f073a1b9600384c1070d1b862de8fb68ccb057c24545d986f21d922cec4a1094a14fc1de45178cba051c18b44f180aa167226fc6cb1e9d12fe0798fae8847342c1488cf487f714141d043f98ca211821fbc44518650fd62a0856c87e714fc1e04371840e07d62658f72804b152c1e140058706000e01b803506f613dc27a84f1000a3d540038009004a000c2098d87000e00240128003081a104c73c8e7b1cea07d410a8e4a83eb333466784c309be13040fa8e6707860f0422a81e503c638ec70581db1ee60aec061837083eb14cc0fa86f30dea1dbc3e283b50aae0f1c2c983b789660f8a0fac06901120234063814b211e12cc24983c70cc207d2044c0690111000e6db800319e90e4609481230329000e26184df0982359c0018dbb098613042058db11b6a0f0c22a8c85190607940f18da91b46076c7b9823305760dc609481948553122409e849284d304f4234403d834a057a001cdb906e214cc6dd85b3081636d401e87810efa1dbc374877b0dea1b941348daf0746108c3e0853300d20dc4001870b09fe368c1548559011a19840a590b2855308341098da5045a081a001c00307f6110c25984890cc236ac10a855884d313f41d588ff097d00f6299806906e20ed41db83c707e20fcc1d08daf09fa0eac01f839511fe1b82002c0070722001467a8d671b72137c26083711b7616cc3328daf07420e8c25d83c7084636c429983b517fe245c3be86e90f721b9438583f50a2e110c22285d7187236d433084390911001626f8025000e001401e8d1b19ce1b9c687403d89be00f439285b301da137c260826907ee0a4415487070f221c140a581510cca0fe21fbc4c107ee1e343bd85d88e6f13f41d5803f072517662608bff075638841d084bb078e388c1dac0690a660ed21fbc3f708460e8c3328e2085531f6c2d985d90a3e2ffa134c5b301da389c14881e31c12076c15482688e4b13040f281e30e4a38e43818e088e4b078c0f285b301da137c26086e70e6e19946fe82b51ee638bc111822d074612ec70684231c6206ec10987cd07ee1e4439247378982076c6fe46e785323cfc0a787db0e0e1c121fcc3f707f2108c22183a30ee2396a332c3ab17fd00f601e8d850cca1b9a381c2b503b51b9e3ee8f3f1af1199601e80ed0dcd040e3298680807b0a646bc40059b0e39ec68e84c509820094005800701da0dc45ff8917075639841d083a3079a0f1c2118e6700d214cc1da87810efa1c2400286e5007a0fdc70581030b6e38a4142827f056a38ec1498e4a872336dc73c80250012001c73b84c309be130439b83910532391a1c8cd190b6603b41c883f70f261e2c38487d50e0a176c332814b0cc242cc73843918b6603b41b884230746397401f8bff122e0e4438183f908860f0c73280690a663e0a381c7930dcf1c2408144fb8bd21a0225ec61120f512ee26184c1079a0e8425cc011078107d603485331e3e0ed20f9c6c106be010c30f41c98032028a0dcc1f503e606e40e481cb1f050d0e0cc9046855b038c052414d81de16dc1fc40eb89e617ca053c5350ab101ae1908a8c80871d7c3f6403b814e32946588c7f1e7632a4656803b190600c40218411083632f466685bd0c7617c42f7812b09be130c27784f30cc231d427d8cc51992328c1d682110a6a3c8a021ccad051a) (ReplayFast.packedGroup 6 0x417a877c327174d43b60218620a1c726d419f899092cb25944b3832d134543862f082a4a1af0c941938a40a12f1b0484b50cb806602824b2c3210672259284ac5d10d6a067416e90952193010c83c50c78a7615a251dc46f147542fe29d90b98ace1372641c6bf0bf2023a07cc0f908092686240867e931f263c64189b2931f268416e82d7131d26864d08b6a9f07328421b499b84da3e0c18a4979833e31c24b1c97906660ce44b1497992f20cc44cd4f338a8a3cca85bc39900ad42be006801b0141427e00390b8a1370e9c63e50978d6a2fda847c32517493cc6351869b1e61420e03d9012a0f7134426b8590a0d728f45d6832d17ed411e8238a5d20af0c845145047953e0c7c5e0503d8642289a60dcf7718350e9628483a4a05b16fc13f50238d7e1b045f95019867e2fea809c5450415303e238847b181d0466284839c816b02d408c8056a00b13048024a3386360cc41998a32a00b130c2c84fe386620ccc53c4fb797d62fdc5a887a914793c2e2678f0a9f3b150c1e04eed9dda3c1c1d38ef89def3bdc1d48eea9f2f01c403781949943013c1d0442b8bf20e3c650842a9f2315141034f8780f6065273ac5f91ce93e0e0c282c69ecb041c1654f5588de2d927a8ca5f0c413d3e2a88b6c9e7f09d4531485f866240f242ec85f10ba13723c3c1c71eed12c61c7878709613cee28085288f0f1e1c2fe4cbd85ca32f2798c4870d093c8e26684d30b213c7e78f89e9063e2a2a78fc331063627b278bc2c7058a04647b94f0b89aa164277dc131064a3e42770c1bf03860b12745cfc30c4139ee351869b0d0139d68498649065a1fcc3364e678966372a730c5010a49397629d856c8727162c1c94e5b8d6a173c30f4e4d867e27ba718c1c306f2172426e487590e621d426e427184e20b1a717c2d7011532f613890148d1739741d48e548c4b02bc65e46218c4a1a2c3104e278bf2188a711c5cf0cd938860cd89669b6b11e45754daf984a305c2e98b5e9b0f31442e98b6c9acf02c465ec10b1979358e2ea8b6a997b0e3c2ff8cbc99c70ce44fc43b18a3e0ec2242c48520090d2e24c834a99bb1afc2584cdb8032004c0624cd984da3d0a666c11d0595332e6648c7d0756108a34ac10b08510d2e1a58694999336dc73c82911c49330635c8479095932f680c83ca953f11f419c8a9e8b2b1af42ca4cbb830a0b2a65cc25d056132de233846102823eba65ac7bb0fc532b636184b0994b1b0c2544ca38e820aca650c177079532761d683ab1c9932660a3813f0809325608e82c89927173c3124c919ac63bbc1d48efa991f1cfc15947df83320ce43ef4c8b8f421d5a644c0f308092c4e3208b12990f190429644fb8d461a6c27d44af8d7212ba641c99d05a62642640c05103b531fe73b8d1b075a395a63ece611b5e0a447104c73808e10da638c6bf011d31be2a88be698a7051c18c4c3d80aa3dca211c4231a3930ae02186228a8317442a04b7f80a610d41d14b7b9bc21a946fa4b318d6a174430f4b138c7613e2586c049008e0b2a39dc0070e752c267168b091a1929f60d08a7c8f0b10ec1ce43af875e1e12584c3a91c5d00a60148d1086bf1f843f6873f0ebe0acc0b6835e95fb0e3c2154af587560eb47704a9f9d163d843b04a7d8d8e3fec3b047d58032027a047c7d50961022e2fd86228003023c000808a94c704ec18a45958b2a188c52fc7e50f95200e401833306362af2401caaf064e2b3a3edc07301451f665758ab306422b023ebc1a702bd1f3600882068dcf1b8425f418388da060a273c4e70dcd1f0e2bc909682eb0cac0ba47b9833a404a3d4c47f20ad12be19384ae8f27426c785478d86aa200a34ec0f50d390fde0cd83f68717067c1c544df86a2137a1c0c02f07011e2e0ce9022889311d4224477d869a3d923b9c32d21051da60cc877286d70dac7ce41bb83761f323b3c21b0f511d8636387608ec71b3c7c3473989423c5a39bc44d0785140e28085030d611c962df829d0be10ac62fd82b08e2307ec28b4465827a1192377c4cf098e1492374c053073d1b7e28483a08dbb013c0ca46a5882a106c6f8469d8316062424ac5c30501111625280b9032910960df83750a2202a21fbc47109590ece1f884751bd50e5618d831f14290e4e2c384dc871702b48358f5c86db01f422a83c2837b01cc104419183523dba0c1c7f7209612aa0a6c6bf20f1041624f84a5030501b614e827e80bf127c2528444808301040c88cb280830e2c28a84e5074e017c392806d195e3204020802d029e1a7407682931f2d01b628a8cab09fe00c41c583a709ca1a741bf876d0e121c9402f8ca100da03b40188c81195e019c0a7810480bf1c9428a84ff00be332c34e814d0e72330a0a6c4a121760fdc65d41018d7e2bd202fc5150ece13fc041805f0ed101b614e86a480cf329c1468cae80bf0e2c1c98031074e139434e837f0ec61b7c01f8395084a1cdc3b686ef0e121e2c0768ca106da1254747810100be0a140cb80af18e21a9465381bd0b6e053436e871100ce0ecc099806c8d4b1a940c585bf056a09fc13e80130dd11da60958c768ecf328465581e518ee1d9601980491ea11d3e84f8b38806f423401b46e983aa08b418b469d8d3a1ba4659841b199d1ba637487258dc232fa374c69d082232ca34ec6e9098a3edc27b872509ea1a72374c4a30942)) (q (ReplayFast.packedGroup 6 0xe9c68951779b5a0a4470f51758996130c29551738b8609f26d7cdaf1ac62d5c2e88c149ac7173c6b145c18b8a170435846098c121ac42e28436a2e330ec5b085d1187145be5ff8c27071e30c2283c50703b52e265c48306a19316ec2dc86b09f37067436090c906c51ffe0ce87fe84571ae423c85d50c923e6c25440b1816208aa7fdc6c71ff545b63628ffaa2d7180c30084dca173157c85c42f18da60bc40c851698da23f9c30085dd0c85458e0ce916294bf297c87d516785e614b28b2c2ed1e41458e84280d0a2c31b0c80e467f8d9219fa396c51b0d7a02b47b3872d0ef9457e35e901d0f5e1ec43f287bd0c364576349859a9f5b15e40568faca2b70e7408c91598a1a1ac28abc51b199145562858fd516f5454e0df823aa2a33e8c11d4f518a323d4487d5021a0420b2a8a7c04f073d0d860ce8360a26714642bc9133211545362ea84731dad43ee35e90faa29711cc1f88f00a28315dc35e85190b361f2c3e8879b2281033e84280cea293044409651479bca3bd420b8edca28b067487651439dd6103477351418f1210aa378c4f30de215aa89fc5bd07fd44f628c86228a17142c778513ba2762d1c19b8b5ea2770cbc19e8bd6a013402406951398b7e0a0a89bc4c1099615aa89ace170422391a899ca5f0b352a2e0c3816280d72a2c0358a9ca257012c0324c2b98560d8a1dec547077944a61778190a1fb1af487e5125835e0da2886c5e50d0d44163608ffb83423fea861c5230a4202a2020c041198d42fe10e83f48e0f1b0c383506b85521f5c2494a77864229da5e5cbcb20d5425e0d6908702bd139e01684e68f3f11b43cf507b8d7e425a811c6bd204517f62be85fc997b182c65e4f3f8cae3cfa242c651090932563088c94987b144461e5043869a410a639c04b18e5401e2c7858304a53cee8038f3b17c9401e16a82e117313cee16c8b829e173c2c16c82e117013c2e5c882d517a91b7e1e986de9cc335d47244aa7954e071c5424e319af6084c7084df583d61c643ac4bbd97c62ef418f8a589aeb35d46fa4df7958244144f94d75842a08446ba4df5a25635e21c4c4f507112c5e0248d04836b03940da4b1196222c5c18f8a04921b35cc1078df68a173c142088df489f713ec4868dba89f7103c20d8db2836b168c0da4271a2523a3a0dac0e3224a09c411f83dd1e4641ec78581b509f6401479d81de89f7142c85f84fa906b17ec3fec51b0b2912fe0cc87d2836b09c4351869b200e038c13883dd08760464091912505ca44cc0da823f200a0e0c79d8f230966059c356890501b212fc3fe8545106a32766758155223d20d6521868b1a3232746a090c31a7d09c6351869b035a09c434085e5220e449413880e304421a8c34d8681053a1a140d6823f02460c147d8906d0a03051c2454271906a44942b3823f0a020f8c0ef8fdd04e120d689280e3035a159c1798e610a760924354910d07c603642c58e310d461a6c354868302ce17848228383106a0de434583931a3233ac28e8846a26708fc7995131863e2eea356d11d1a2d13ee351869b0d02178427d823f1a0a3ccc02886ac84e3163c35481bf1a0a3ccc1c9805104e13cce28581d68d5b1abc356869b0d523b8416483930a163ccc11047d38fa643e2718c67d054a38c4822512f84da39a2894d129224d44b655f836f15ad44963b1912504a6163c1db910ea257084c10a8e0ea2534454109911ea24f339c1098d089d1f3a3c68d510d87a60f8a2c8c50907a61642841d083221944963b186a30d3639742f4868304a633ce2c783b699df33bc1d38cf2a2472b141b78af08fa71f4c87a4ab5958a27d418f8ab49abb10542048d5c8ffb1abc35184610ffa0fca25fc6af0d5a12fa890cce7041e342288fcd8303c635ca88ece7103c63812732cf191f99380673281e31c013a3e70481e31ced37266e38dcf081e3722703c0ed08223a3a6fdc2a7056a0a920efc1df1a32341c0f08d0c83bf37ec0f281df1c0d37ee6fd81e31c6d3aee27484e51ced37fe2088e6a9a0b142c7b944138826106c2088eba88273acc2098eac9913322467d8cff081e3412644cc89083610446ae4c899a92104c6a0490d882239ba2edce551bfe078c68845b38b66176a482cd0f1c8e078c6fe48cf9ca236b42098e588a0314042768528906b1abc3548441208a1e3c1bc8c89028e0e4c4678905121a23a46df8834993b0e9c6a58d4d0f22353a345cc9d0d1541168228440a23730241708bcca2331a8c34d868109f617847e451178a3e147462651159c2e078c6fb40f98b9203e2886d10d1479444e16b836ea22317a427c5109a21228d455f83291749443e351869b0d0944365d683291591442e2388c32a213442419a831f156144264f8831d144d441e09681130881441618f8335156543b636090ed06c5440e1948ba6a2031abc35690ff81e6100287eccad0a321c1287dc5190b35322635786ad191137ae6f5840f1bbd43e63628362a1ef17ec15750f58d8a1662879cca51f733ee42cb4ffb9ff607e26ccc3a91b31420e8418a2d063a27e2878c5e50c85420e19a831f1571109e2fc842697972f2c190833914592f2e5e3831f14e528c65e58321067228c25e5ca79063e2f2a14dc0fd053502060c2818d01023c622a2c543079e0ef2182c6af0d5a1514105908300ee06520b9c2b102e60c1282fc5cf08f2) (ReplayFast.packedGroup 6 0x353c49a88b8911715dc2be888a92730b5c0fc4935893a254c1a4892f06ea0de448d892712564844491879f08da192c48f8ca509fb12f43d584fd116d22e64a98349125e24d449d893d1272125c3cf846d0c9622e425485fb0f661c542bc8887222623b26a7c37506f2489435490449a87350c6a783a71abd48c6170910492f3147c16c8978a45f15e4383522586ea0ddc91243f78d7e0fda916c6bd226548ae1748fdd1e41487e19982dd0ec1424e1bb83790e26424c323921ea42b0dd41bc85f90bf64852914c26d053d12c62be84b0a44f0b8454f52038dae06424a2c37506f217e42fd9202926f126c24c894491730dd41bc88b9097a24da4a4c6bf06ea0de430f814d0bf625223c3c2d10f0d256e32986828b6f1b1c35d895a83a316dc0e8522581720f62911c51b1e5948861a3834d11da222290fc94d0132237a907c0af015a483a90ec579127941be35d835c82af066409981568ee741bc3b9521b908a402440d5219848e019290bc18b0d61485644784bd11391c8e06f9068858b16a412d426b8c0e0b120e8c0ef05f609ac39181d0a15304ec1884a33a15228ca8e0c26d058a0b0c35091c0a4273f748b252118af215dc907c88523ea2452906d1c72371482e12d825506ae23b28fbc6a10d01252646584bd1291412e23e819b0d72112482584ac92af12041fc459b8a3a166a476c957048623b24abc8ed12ae091425991f6a40348040af5209857a076a903c1af05d20da2485c37706f2234404c890aa40b0bbc0db5203918212f44a351fd897a22da2ccc54f0b3135ee0bd8f6e92bb1afc2544957902e23b48fe8d7a92a7254c4ab86c312b9254e35e86bf12a519ae74786ad0cd62412900c13b050547fe0d48368a3fb08f400e800f0146059a6bdc8ed003a003c6bd823d013d0fe61bb837907f135ee1b98379107608f443380871b0235fc6bd8409123507de83284af03ed47ee8fd847f08fa25028fdc83f08f221128fcced11daa10247634483890641728fbd1f507d146e60108017003a003c8dc51f58b1e0dd41bb80c307b147ce77f84111be147c648d883b228f0f6c48a8903228e47be21d891ea28f4174491837306ea0de41f8838f228d417609e905ca3db0eac76f468981861a228f5c1a502c546ae13691aa870313ac1c051e98b8a0ffa8f3d01702c147960d29072a1530ce48524a33a14a28cc8544777834a1dda8f1c47f14ad4786190905e9c5338a46dd828f1b4d38a614682991c5111663588459239d45de33d86750d6137366e68eb108223ae22fec3cd07e51436286861121690ebe1d785fca1ab0ba47e3408f8bf6023a72cc2e9192914f68bb8e588a7714ec29e86b09793299c5f68c57153e317253bc5e709f128be53b8a2f06722f2253bc31f14ed3aee26190d49cab3aec72b84e11ca9477e2ee85e309b947761aa80bb00fa06528edc33f1761476636781029d0b0bec74251d79b6e0a347124005800a3caa599c2d9166533760cf8cdca0c304446404ccd8c22333282cc1af22911d26193825f20c21d2482c51d381e6113487f91cd0862134c8e951d58c5211028e9c36d032947462a384530785473e2e08404877b114c1de50c58b5a14b225dc4bb079a0e1c0038009218a0e828e6c44d0809472e0a384049daf3b5c20d8ec4a2cb181c8b251c988f60dba804c19d066a021c8045001a002033289ec26d1fb5400e2fc913c9e370c7c80145598422156478d81d0a38f1b4c3bc51c58986134c2f951c3829e42968528a3321ae2892817c0c704b1128e251902e8ecf170c14141f584663dca069c22d03ea1d9a066c0cd02de034a8aec6bd0eb21d6c3f287bd22ba188a8e0c18506290d0e35d813308ee0d0a0d9c6d303663dba8dfc4c1099a17ca3e6c1d703aa132c3e651bd8da606427dccfb91eb905ce1938172a37716a42b74f87840601dc7c35171838e02b42bc87e71e5203428b0c5790e0b1b0c38291609b93113c1ff4413882637226c3d1711ac6361a8dcc8ed11d6008a8dbc3f11d7146d635d86c118a12c5e3548b170591465e29f83c28ae3135c26485708543465c15051b3842a35da8d8d1b115d60c8455951b1866e0c745e051af89da14942b451ad89a2132429345258996130c29251538382454a8d5c607058d46a6820815e9c6338c472b408d838e2a22016c02d029e02328d3c32d174d46965528ac105ae2ba26b3c11106a61ac46b38f20a34704441a98611192a1ac46b3c2cb05ca323e186869c8ed715f46b3408f8d7e147c16c81c70116023c3f0816d191d16ce5288c3b08fa30d21c0c40f07021dac2d94b31848a0f9a0b9c2d304be17ec32481730fc22cc20b9c73f0e8e05ca7b0d1611ec243e20d5c13d0356120c0b147a188e61fda3ccc7a10f3116361aa858d0d61463e0a2918e80f301e41e051a18436145a8cfc4f30ad1467616681b6a3370b8c0db5199828e197418a477985ea1de28cbc4c909b617aa65accb50c35465627b8382a32713dc1c3800d09b946161bb84f32309464617a8258a31f0504011518d830e11a204cc1470131462e32a865909b946261168c3ca30f14f429f8460a30b14fc26e51838b3e1ac28c0c4cb0ad945fe0098faea2fb0d4c30386b0804b01fc012517980aa45e2291c5230a4213720e4c00b0391344e006801b01451a2e3458d12a2f704ac66551798a220e82689cd191a22)))) (q (q (q (ReplayFast.packedGroup 6 0x133c4878fdb22ca0b6c0d08fdd112e09b446882470a52110c7fe8321122506ce166801d036646e2221c6c921e110ae0be8f6e87ef449c68d43c98f4e3ca43f343778d461a0a134c6fb0f4d07762e982dd1f3500861168fdc803b0774134892f098e13541ba837706f2110c00e88d5124e1e7c481883b01320fdc24587b707921d7c25e8113116e10dc2fd869908560084106856d049e46e419a8738804340c4010401d8886069c0ee802104d2007426a88d506a240ec09d8447041a081c05b878f0881111e13488d5034e219c04d8fec88870774497837506f2110482284bd0bee249c481881712f222da215c02104d2235432981dd124e246c49788670d061a142e685651f8a146449543c98882077621d892f06e60de40ee83c91236245448f91f507b6221449586ef12061af428c91331dce10542598efe83bb07741e4c91b1e221e7a0eec90303ba0e3c48f41dd878e00844ab8937125e0dd41bb83791de6335c2598ef512361e7c23a84470856254a010c9330042246c239879e804300843cf864703ba136426385eb123624bc2e787610e2a110c27e83c90d6a127433687f30e961c4a3b0c4b319c11d2e21d892f0bf2247a27ec37509663be20eec91b125e173c35a876108861274134837706f2237c910894501322534323866d0ff21fcc3f290931cb615f444482e111d900863c484d9098e17ac48d87ab0042005c1b984cf06f21d2c47691b903ba06dc177827f1b7a38a427e474b88760ce448d892f0b9e1d2a3d5c91b125e173c1ba8379097a1e243d5919b23720ce43a5c4b31236136426385eb04d20dcc1ba837923e23c043778eed0e951eae3d5904923711eae199889a8f13249c3b0c7ab0f121d843d682e50ff51eb6497880711da1eb448d847912ba1ebc3f282e11cb51d8640388ed06ea0de43c484bd0f5624bc48d87ad08f225743d787e50ec21afc44e82e120f1201e497882705c2201a413c80712361eb4412c47906dd201e3c487ab125e246c3d6847912ba1ebc3f291b9100e396c90a82e30ff5201e1bc87890f5624bc48d87ad08f225743d787e50ec21afc26c84c70bd60dcc16687fb0c363f740f08dbc8ff70dd41bc84bd04d224bc2fb85f9242a236413690148f1324bc48d87ad08f225743d787e50f1222da3d5c92f12361eb423c895d0f6e1d7c3d58f790f5e1f943b0844304d21364010837706f20a1490f88ed0ff609fc4038881115a026445e8f5b105e414c85448078bf60b4c72d47fb925e246c3d6847912ba1edc3af921f237223b417481af1ede1a6491547ad8ec224bc48d837906ee09a44738099129e11b44ae87af0fca2524253837505b2232c25e84408ec324bc3b0891a8f4315dc87d4443923624bc22187618b9e24ca221c761124e24cc221879f84d20ddc1bc88d50132248a221c92f123611e44ae87af0fca1afc3b0844309b2131c2f5892f06e60dd41bc90450bee240c244861b0a2a3bb23c4c5fb05b2396a3b0c9031236136426385eb04d224bc1b9837506ee0de446a8933122a02642e783db12461bbc23984b31dd91d2e48483f112151c561bb84b31df9120e3298dd887f317ec16b861e86931a843414269925e1c5426c84c7069217ac1ba837904d20fe4241891b1246173c3a584bd123e12cc8a5474b92361c5413483f9125e120c49188b70bf61d2c8f743f984d21d841a483730e2a24bc1fc883f0b9e46e419084d9098e17ac1bc8d1e8ec3481438a892f07f220fc2e784d9098e0d242f5837306f220ac1938d1e84d309a41fc892f0e2a211441f876111da209c8dc85cf23f61ad4324879f0f122094195905f0cda05ac5c4479f87f224bc38a8845107e1d844768827237207c4412878984960924424901f100d09a6493826920ba1c5426c84c7069217ac17c892f0042007426a837506f2246c49188b90b9e1d843cf88ed123e082c25e8e9b05063a7c17d8ecc84d30ddc1bc8349091209a434b892f0e2a246c4938761237200843c4811122520ba4831478986ee0de41a4848904d21a5c49787151236249c3b091b9116e05cc894889a8efb222c90e88868ec319240d091e08e971a543cc87a08e730b5c3b04715869224ca1fcc34907f2192449943f986920fe4499847f12350fe61a4892f06ea0de4499891b0d6a0cb42e7866d0fe61fec7bc87470ebe1da447691b9110a1d2c43382490496205c495920f24221df48fe8349125e24cc48d891f0d6a173c24d8e7486930d241bc873910760d241fc846b12ae24bc48d89270d7e066c7e087ad1eea3bec44d8763126913f643f81c7111d0d261a4892f09fa248c24c864b127a10ac652891b08ea0dd41bc89030876247c1f8838f09663bd2215c3e11256240c90887150f3a1e2421591ee994b24f41e384fd12a7246c41d8487228e0f9a49ec9230c96126427e8349125e0dd41bc891523ea0f6c442892b120615e435e8519127a3cb238ac6bd06ea0de49088715127b17e42fd91fd123d13f649184fd124e24f48dc824f124e24bc27e893d11da46e448d879f003a092c00780a310ce3f7400e82f909aa082c1ba8379110a247c0f884bd116e071c4868e7e927b22e4497837506f2246c3cf891f097a444c45b48b988da246a34ac3f10d2913f64a98349125e0dd41bc88b91236249c49592111246205c3cf849708da192c7ae84fd123d24d66df91b89173) (ReplayFast.packedGroup 6 0x20fe16a8fc7117d208614f8820907706fc0e0883a8543070c1778763054120ee3d69121041e445241bc8371076215c19d883090770c8c1928822906f213c4488329105120be417884f11220cac453482f905e0c9c19e8856905f21ec19188e490570b94413c1c3037e3f1a410c2d51119206e0df8904902f471c8d6481190860c7c46e48079022203c18f88048ff71fec411831f10ad1fee18e833510611fe60e083f68fe7067487c47bf90b623f419588cc8f6f017433647ad837e1eae88f8ce68f3f005400680648f330b2c17b479786420d823c4c8830992135c0df84d103821e24123823f0ada218c07180e50a5209c23c4c8830f121e5c689824107cd1e5e4808815002a0704006879724320904431805d224e16a468d479787ce1e26061858f22a51e0e3cc87f68efb1594110824d215d1d8632886828e97070c166829e8e73070c0e090a88e2b1b5c7b742fb9a4e0bec6954319828e0c62377c58904751a5617a82ef0bdd19b636091628cab1a8434c8d7b06290f2e1c787830f2e0f2c3498afc84d309a483e46478d7e022a300c00f01ba425a2e5c58f1f3916de21684f08a1b08b412944fd8c5218cc35844cf9846292423b8c1c894b143479043ef882e104475b422b8b0a2c5a0c9c6030a25000e007822b0006133426d84a503261b442c190c90b82170c30085cb098a02a405c918b07b6122205cc17f1515000e11583db0b06030c06080b9094a10f41ea84cf05da075417a82f3059a05fc0c3800305ea0bcc17682cd0c760fbc27e8bcc87df2d6c6088b8f18322c7408581c70bfe1e1c6de874507de1e7421444fd82fe061c1b7846b02c5000e0ea84fd21623cac1c191e7232a002c001846b04fe3ebc32a8b5b06de2d1a267c17f030e133c80b815e89fb00d403244cf82fe061c26780650066057a267c6d105da0754179819302fe061c317863b0c82144c2d484cf0b6e058c27e84888b6f003c3178193162618f227ec00f0c5e1ac4589918a899f070c6658898845710f411543b38d8e458a115c4cf07b608ac2c184a507660bd417982cd0c5e18ec26f848b09fa16dc7db833116cd13f651b8a0f09070ccc52e43b3899e0f6c11585830186030405c84a509fa0bd417982cd00ca002c1d984df0c56120c12843b3891e100432385b716ce30d46218c3f01fa0eca323ca3714fa295a2dbc64706de47242d944fd8b5a030c17680c103aa2412267c5830da2064c25284fd001e12940c982ed05e61b442c191730b5a0f541ed822b018603040ea80bd031a061c35085130b6e193431d91e9091603ec267800d1fce1a1a32ac4231992078c70144cf801e122c09580230d5a133c8bd89008b6f12940c982ed05e61b442c185ad07b608ac06180c103aa3e4c2db90c90be516de7c9848f05ea0bcc166812b070647a432a866d0b6e282c5a58b4f16a6412c5a6466d96e24554644865b83c636f232ac48f0caa2f2c6218c4b229a30d232ac5b70c8f2f7c5f38a3717b6412c5ee45b7946629f2291c00f0cae196c29145759042017448844cf90522284238889e88cf0cb45a9422b87a215d4233865505e60bd432e82ed059a02e40c3812b08c63ebc8748493018602e411584cf187630d454f8bda8457191c2db90a5141e2974514822b14ad16de675805d0b6e47244e34647980a2f345218dbf1765119e1e88575030e119c1ed84928b6f26c44da89a3095e26422cdc19b0332065c4d845758b061b440c984a50ca213f631786b08633070c0e0865d0631136612884d58b520882267ca65140a29845108a1114721e1c84887be88c711a423186510925131e2638333066229aa263cb750672284224ec49d1a660eac763449d87520e9c69c444781ca096a1f5c2f523fd00767148e60801f007421f800e86f30e3c67e400f924e003c24e437387563aaa0d9c53d21363322007c00f1ff5008669783a71a61005e1d483ad1d69003e0078017003a484c1b94017802e06cc24e81a1195a1ec43de86c500420d5c007825906f248942ba859a86f3003c00b81b3093a068465687b10f7a1b14010877d0b35003e010800f003a10fc1bc40178042003c00e843f002e45947ee8379a3ea08fc1f543758bfe1a521b9c021093a0b544624021803a003c1208fdd22ca127416a88b6802f007421f849d05aa2302007c3730042131c323849d03660b3400e8017001e111c2db82d5118245940888fdd048e019440d8fb300ba486a1b9c0210c8e12740d9801d002e0dcc007837506f210f4223894705b60b5445188c10bca45947ee894123ea091c49d806510360e3c02e8d3d1aa6103c6a644c7803a136426384d5099e10fc43a4021893a0b3400e866d09fa008416d871510a1008624e8335065e0c7416a866d0dde19b4166801d0e2a223c4159165004240ea38ac5e5054d1bbe00e8893115a17946fd91648cdb12740d082cd003a19b437782db05aa3ff445488cb063a04448d588e68ddf12740d083371ff919b624e82cd003a21b443e82db05aa11e442888551fa204448d5832110b1191e90584c7099e14a407281b306e60dd434544fd9ffe1276906801c836706cc223c43f003906ce0d9801d002e003c032890f241a007448382cd05b60b5444b88b31fb604441368fb311a236fc41b41b383660b3400e88b3035a0b548dc86d31edd06ce00e843f0366007430382cd098e)) (q (ReplayFast.packedGroup 6 0x12463c485790a9e3fca112c1c1002a04c40e18e69044a20c4416831b105620a2112c1c1002a04c40e18e69063e0cc4455882b112104c609882251169112e3b188a486330924475430391d6092440a42278ae2070418c8220844b1e5c248414d8342067c0cd883304922012098c925029a070c0e080151cd2234c0988838829b1ce4475814d0e4e1d543638497037e112c3c4822503863a0c11381c1002a39a41a688d3060614dc389414d892e1ce40e181bf199a00543c4834d11d6068439387590eba1f940bc810705860b2c16686990d42181c7e8846b0d06173448e814d125915c62b888628b331ce4429457188961e240f887b88897112c2f685710496218a2b8c44b0386070400a8e690ae2166446e88430efa1fe6192876311411df60df81c1109239fa2ccc44b0386070400a8e690f1209243fc88e1101e15e43618f8d1ef21f242cc877c8ff300543c481c3037e07048e387630e7246b43fc8819038e097c73e48198382231c40488c30a363a62404c82d064a22323bec44b04920704428444b91d6112c0e080150efa1ee4404831f063620a4225801b0382003442388190a9e436c11048198f1215e442181a10fa60b54415882c8aeb07043be8014889717b40e181c1002a39a43c4822310b621cc12882530ff61b1c22587551ef215d23f7c789044609643dfc1c1002a159442847b98386070400a8e6911a517b60e181c1002a39a410685ed0f7223343fd88088f7308342b8c1c3038200547348571101117b62f687a7865220223cbc1c70f1117b610681c3038200547348809063a20dc3b188328ae31d8c41b45698382386217dc1c10652362c0438814802b0bec00a820d038215c4293ce6101c6344a00ac52705f6083400a81c303820cdc1a087bf215220ca293c2fb002a070c0e088fd0ad20c7419a852711c915a617d8789038212440e388c90bda21144724491837e37f2150c75b0f7a1d7437e8789038243d4150878a8687126c24c894285f70bec00a8789044615a41288259002a1e2449888d311d6124440a86bb0f2e1ee43ae80830dfa0d0c02c87a68ad3218c12680150f12088c2b482528e1703944824569802a1e2411184c909ae070412c85690cdf038c11046458992134487245758e160f7c43445378bee14ae08882ca892324c419088d28897070c0df835d0e4e0b3441f4343837e070411085a512090c6600d800d21b50bee49881c303820c4409d85ed002a1e2417d8343038e112c0e181c1062204ec18c852b092206fc702452b8a562102225c01505f60ce44754343915e0ce441642fb802a1e241a181c705f50d0e0e181c1062204ec18986450bda0c644578853117620b40cc847706860a8433742fb802a0be418c81c303820c4409d81bf1cfe04bc3c482fb1066210435d82d506ba1d743aa87751ef202c429587ef089514ae239883c85f70c6417d847f08ee24fa17dc1bf1d0e0c640e181c1062204ec24840158386070400a82490a5614dc189869705f514de00a82490a561e2429b81c7038606fc42b8855105e213c12f8e828a5714dc3c481bf038e37f43c48537002a092426484d7049e15ac0e381c1037e243406e91c70a5646b47478211222914de29b84c909ae005412782490ad6070c0e08575215217b441688c910a60d0440c45758a6e132426b8015049e09242b587391192214c2ba88198aa23922404c1c11c1d14de00a824f04921e240e0895f10ee14dc0e388c30bda23840f8832b1c1d17b60e181bf03820c4c18886a1197514de0e181bf038214dc47090a9108e0d046fe45378f1206fc0e081f1065639fa150c54f0a6d005600a824b238e0a8439c91ad0992136c2f681c30ff220244b0915712bd1fe63fc880a90131e240e181bf1c52392c2e884ad118d1fe63c488a510ea2daa00ac7890446005412a4739838606fc86a457591920cac455452b837e341a293d0a9109912b60e38dfc85f71e2426d84c9037e21ec0d791c705423dbc43c85ed109e0ba42e88853038e382a00ac4db0992135c268857505f612b400a805d10b90056689800d002a019426484d1238e14ac41d881a895b003400a8065099213448e382a10a56219c40d42fb85f620642ba86b9001a0054032801b0a4e12b404f85a90ff1149e3c48809015a27fa256c1c3038242a4006801500ca149c4078789033e3c5437d86b920fe12b423588db027a47aa293c78903820cac0f88d2285f7149c17d857590f61e7c2ba8d130ae21fe217dc5270496216439c879f11ca257c26484d10a5224442ba881b0a3a0bea293c87f0496208c26484d10f3e149a43fc82310fb1e7c40d8789044616b412a486d8b523982411c789003606fc0e0800d10da21f404f882306820cf44868829038e466c416482390da21f40db8823067e0bbc427487d90da1b640e181c1215244a4417486da38e0a84125878909b613242f6886710da2dac452904910eb1cb4446486d838638a2433c1c30382202c193833f101e42a440248598992135c0e0856910a342bc11042fb8386070417d481992b2206442888a110ab471c150485183860704193833f11ba42a44214819837e2064439824b12a221248e38955235a146c74448498f12070c0df81c721aa22fa40cc819003600341068849013e210c0438d7890931e240e181c121522374422c1f11c1d149e40d91c70a4d) (ReplayFast.packedGroup 6 0x3c8c544c9801e463a256c00f2351126600790408923003c8614485801e45a2225c00f22d50e4e00787348717003c7324361801e4462040c00f01010d660078392869b003c84340b3801e02ca08ac00f02290d160078f9e8127003c0494343801e3f9a18cc00f1f910c0e007863c822f003c08b4169801e05a2054c00f01510c060078f188047003c01142ff801e1372135c1c3037e0b9c13542fd871e0eba17dc4e90dd90aae88a8d088543099466281e11951097e0c49216845306741b14225866e41ba10bc5fb12f107c61ab8a3283471af4801417983423d820b8c0af0ffd055e17391aa829b17146e4413585d24162098c00f04461e247ef41078d6a324a04fc5bd0dcd006e18d90d6802b1b04717400d8382006c006820d002a16a4293401b90c60054126800d02f1005600a88b5001a05340df801b235a1c2a00dc1bf22c900563c4800d037e12b2006c01510c6006c2c98015001a1e2426484d70f7207c42b680e3038235d42b4401b801a038c00a800d125203942d6883b10c5005600d809f001a026c00a81c10442153c12680c7038639a43c488d3060624a418d85790fa61d2c44c401b8f120034124824d020e23e42bc801b02de027c04d81c10442153c0e181bf02621b0c82188af0222459416588fb0bee1ff2098c00d0492093447c809f041a031c0a580150cc223d40d1875102620d12083c789034204d42bc8106826b027c006809b049a00544a8848702cd041e1ac816f013e003404d8015038208842a781c31cd21e24821810702de1e2487a87c91ef208a41ac81a102e20d340e181bf11ba22fc1808111059617dc2974107890e33e2006c157001a23aa00dc1c3037e0b347e388af05a20a7c44a400d8f72070c0df831b001a0b347e382cd03862082006c8150f12055c0a68223038200340fc875d0dfa1e2c04184d8801b1ee418d831d102a1e240ab8015029a088c0e0800d0036071c12885650442020c3c5801f833a1bdc2b98f790eb61f9c346836280371e24056809f002a214c45f888d0aca121c88688b10f6e231a006c14d0f720c7418d881502ae027c00a84db0386007c264801b09ae06fc0e0800d199a04d424383db07820e1c2428407020e0bfc17e8e971d2a3a443c88e92826b0054365809f10e615947b48107026a252a083c1c3037e33341a18789044609440ce8789015a00541a681c10aca08840418217114240fc0e181bf020e0b9416142178f1202b404f8015069a070c0df848720723d9481f4157813e00540a686cb04961ee43c481bf0382085c0e381570f12071c0e181bf2252213c12f8df8842f166419191290e7222320abcd131219053618c814d0f12070c0e080151cd2203c470873911561cb48e388e2829b005404f83190d9e44a418c814d02ae1ce445a415784be1e240e181bf038e37e20a6c7891016229418c8739111a1cb48e38b6a82631e2421f843b11f623a447788f10ba648b204fc8390262070c0e080151cd21e240df809f02ae203c0a6881d042e08943cf881b064a202c8cd91c7101a207c0e3851b1d0a3a02112c78902ae0a840a6c1570f7e053210bc78902ae088c40b825882af038c0a6824d049204c400a81c3038239a400682210c8a085c23584811e4a19f4475892911a6248448c8f1b063e1d7471e8e4b0e1a106c0ab4217837e1c2c0df80e50f5a0554356414d90c600540e181c11cd2234c3c481f10f4d027e063814d013e21f20bcc79f0b5a206a04fc09f029a031c26484d104961e7c294881a813f053406381c303820054734801b001a14dc3df809f02f221b442b4179818e14dc3df838b044a05340988217026612643c48197015a070c0e080151cd20d3422586eb02f20bec3aa87310e9a214c1b0835b1eb21a3415587e68897070c0df81070896214c16182cd06b61d74172870d10d6217c427444b821610ec4374217818e006c006820d013e085a1c5c537044a031c098801b001a1efc04f80150896085c1c58870842f065c3c480ad0382021c6ba8216889700540e181c11cd2236c1c5c5a9044d0bee3c480ad069a070c0df86eb02f21d54398836106b61a3436082cd045209ac47181f110f1089e3669024844b031c11281c30382005473488cd0f12006c006809f10b607c417d414d818e0534113831f06521fbc42d43198f120a861118258844f070c0e080151cd2053446687fb044b031c3f7414d8f12005409886cd038607047348855106e092c0a68325114a1ce440487790e5a2daa0a6c015038607047348855029a1ce4455414d802a070c0e08e6911221e240df81c711ae03f46d141318386070400a8e69026208940a688dd0ff2210a0a6c14d044a0c6409881c30382005473488e1108e0c94225414d844e1b0c3c485790ae2053411283570262153c3ee8303107205547c0422591d60c6409885710386070400a8e6910220534363822504420a84248884685430c7c46942258262089418f87b8844b038c09881c3038200547348831063620a43c48319108e15e42b8881101060894403821f05420e2c49c846b221a212a24bc75d0dfa1e2a18cc5750ae1089609885710386070400a8e69044a0c6412588af10662334192889505ca209c45743198ae2089409881c30382005473484970a6e0c6440345378f12088c81744978262070c0e080151cd21ce445587631011))) (q (q (ReplayFast.packedGroup 6 0x234e12380e50b5a16bc073820d0dc523263c7839e8dc7077c15088c90dc60c3c45148d1980a302c521847d119b30147e88bcc919708143df84d30226184a464c1df0542189c0eb48c7840e130c1c148c5861e097a461c20d23622e9c1958be6917f22fc5eb832b174923063658680917f0cdc18e8bb6917b1e7c2e182a491770cbc19d833d148122e661a88b786de2f6a45acbcd1ff63012459c86d202918c643682ca831f106c31841818302063c09648b180f60822276c4ed0ad9140e2818f6c910f1f943d1486b8d7a188a29ec79f0be1108e03a83d8869b31f429e83a908450a4620a8dc681b70d440ca8291110d035606a80db00660d34048886a915f11f451d48ad8cba314a2b5c4f31d7615aa455c79f20cd22a62e08fae914f00dc1d148a58f3e17c4260861291471ffc0ea48a1834e058244fc17f1e5d2276436819491370b9c2ef8642913310ec1cf488f911e33bc1d68d98912f181c1738442912b0b9480a48938c4e076a448c1950c4e21b40ed488f9b26365c1d58cec911b0af40ca488b882e1fea444c7fb08363b4a1fec3fd0911221e32b82fe910b128c30682fe85a70b4c5fa488389a60822440c3ad07563b74771840b1dbd21fe5348c59153e317a43ec00f0a1121ee265886290f335c467283ad1add21de2e0887581e63eba439c873082e106475948739d5e106c75e4871882a372a437c86f1bc2340c1d48de690df21bc1d683a719f921be67d83ab1bb521b6307860b05fd21ae180818a90d3082426982828b1b1b2411187890c56163400748678a8e0652431c4d30c25217e315863503292176317863f0329216e2c483451e7e082242cc3cd1ef9215e6588c79075a334a42acc9115ea351c1d38d508ffb1ff4754483f8896190a24ec49d107e3b02429c9a3065626d2428c84b0d42110a427c50f24111ff63fe8ed8909b118c245484b8bca21263648680908f1a8434b8642906f211c41b8a34908f0cdc19a8a4c908b05740ad818a9087137c7a984889083210419b833514d521065f88341147120fe76583ad1a6920f60d2878e907719dc3cf483786822f5a092ce47075a343a08fc125023e1e9a419c121024e062a14bc2971c9520c63d380a281c312640c540d781c2035c0c542d385a62e1a417c97f12fa0b5c4c2482d89a21182415c309044120a62e1827e878b117c2a383c4904f117412f480f901e25ea411c30f0411156629a8558904337d41b1401f803e05c240fc30f0415207632881488a470d44291819490372a744f48a8d244e2a6240ccd7d1cbe084c70948179c2a36041098e72902b11f42378a4690232a3c5a38b5915fe2cfc7fc8b5a901f2a645448217151d007e16a81c7003d20360bf8bae90170d4c088818a9013145c07c40b7835a02dc0c545ed8bda36aa1dcc3b90cb246341ec480785ca3eca215c26d0855041623f8104900b04c411d454b845a152a3ffc051009a062a3fec1e51a751fee3fd87fd1bde10546ee47fd8812102c6f147fb9bd637ca238c47106dd1fe603d818a8dbb06a47f64037806e1b7226ec03709b9169e01b85a689fb00dc27e47f5806e45ca3f7c03723b914ee01b853a88b300dc22c47df806e473a3eec03723c91f2601b9176872300dc1c847bf806e3e1a3b3c0370ecd1ee601b91d28b1b00dc2c647b7806e359a3d6c03721fd182601b8608892b00dc24a47a7806e3e5a2e0c0370b811e7e01b90c88f2f00dc8ad4793806e3e22370c03722f9140e01b85028d6300dc7cc44df806e137a2e1c0370b85199601b907281e700dc079462d806e1fd2313c0371f69176601b879289ff00dc3164303806e0c0a272c0370c4d0a4601b8f56832b00dc358418b806e0652082c6b51c45017e2d69166806f017c01b4041899a131429440378cca31dc082818b198600dc66384ff008232cc27283ad1c0e32fc37085d9199e0a446534791845a0882082c5ad02090a4627582908ccb062c3328cc280cf13342f840418f2e04ac63b8067198e1e440f1804080cf1e443cb80670c7213bc3928ca68f23333c65782991909019e3c88067051e0a346678cab09fe18e47e5406784ba019c64642918522370223bc47708fa11bc509479799561e466428293195d1e2e00381da8cab1954526478385c22e723bec5f90d7a488a24fc241164d062e235818b23d6127a3bcc0dd0ea300cc87580648e4f2f7c2378be688e311c452e846f14a911c6238847d188912863938b6c893f128424f846d88da11ec885446d94aa11b4528474d89a613142b6474b800e43aa24fc49f14ae127c47f8c348e7310142de864d0d051cd616482cb05ca0a02399cf2b0706001c7a64731921a37f232ad03d146910ae171865513360b1c34b842a8b4f169c8c145df8bce177c17f43158a2e0a0a04cc1470cba145c18a854b0fe20262393cf5516cd11de50a847716ed15c623b85708e2713bc2f946dd80a61b72385c1470cba422420183148ddb12640b0454b80fe152c10346eb827647aa373d0bb0786151c3424645834a33dc0af463d87b60f7412d45ed9c960a4470e45998182008a2bac1a5030a057c0488097060115c60998fa919161f7a2b4cfa30482433229bc18b234514be32886808a4f1ccc3f6435f8d82005416b85fb06bd1426354869b0c851376284915889b71e0c1ba400f801e477a26cc00f2171135e007919289a3) (ReplayFast.packedGroup 6 0x2de1aa80b6900f044440349418d9e256a475c5c711d5113622684c3078600642628404927f15842ad800d05fd189e0e28626822b3b8408a4361801a0d8249ecae51ff62b0249dcb15038e2e0a49ccbe517ce173c5ed47838f062e1416c8bee925b0b94790492b925624b41998339142924de5f3847d146d1ae683d86b917f524d649a857505be2f9249ac575169124ce80c8a3e911710344458ee89263132c497c0111ee524b65a8833f147924ae5398bf706622de2494cbf1067e28e22e4c5c919323d1a1c9cee1072515567a28554924f03d40c548ff91fe2f2a13ac275062524963688642924328fc16c8a1a91ff411c47f439592420e545a8832517590e561ca83311685248651e83951459247e1398310923b1a1c297848a88cf119c59e49198036476a488c03b19a2325c1a891c2921f0c7c5db490d89222302483cb8317ca2c540478bcc920301ec10548ff974e28dc1968be691133b4c4448ee50ff52216253888491f328345a3833916bd03ce07987de910b16cc412c47908f62972251cad9157e0b5c55143438ac21b2c1a180a90945206e44281948c032a744958a8c80d7200c03545018d96194c4608685053a14047d845279232393456744b18d961a121f0c91f15910f7e56b8ffb157d093e1708ac0849b01f41df41b3952a06cc56a4247859a3fea030c3e100c1050e0cc836280c301841268143049e2b0206bc6bf0ba63a2c7e040b18f3e4132030c061120e050c12680b10aea24a403080b10aea06b4483824d0286249c7fd811115320c6c47c8ab88163035c0308907049e09340a181b50162091c56b908313f22bdc26f819905c21b0428f85f71855091e0588061120e093c126814308823fec16691a505c2336455d40b180c206b40a1824d001a093c12383df0c023cbc8d289011ff62a1c57b8aa915de147c0e380150a4e02c206bc061120e093c126814301ae247c48c881b0286093448e890709620b840d083630eaa3de43ae87b306de091c48883df05ca243206bc061120e09340a180d7104a15d616d82e116d5035e03081ad120e050c126800d049e091c30085751e5e46947fd8a8715f2243c1908ab90276035c7f644b193f60ce457d40618b5a241c0a1824d001a091c4908061124a23fc36381a1087a24b416d8a8f14f62a5c1ef84b1152524b60a1824d120e01840068921124a24a67fd88fe924b0bcc4284061835a00340308925124e0bb48a44927849a050c5728ffb05b60b54544490195ae2a045518ad303f2071c4804921920e050c126800d049e249c48f8919087a248416a8929153a24ae19c89e8925324a44fe8aad063e3f6c1368abc92530ce419089ed227a27aa490c1a11241249e0d68061124a209416682db05aa4524544492585e615d47d94825904a248e57c8af31b6a0dba412c3331532209454a4061835a037403049158ca62302489cffb15ed2446483824f048e09340a1891507be243466c8912921b244448648ff95320cc44fc485191fe2142490c6c703f20dbc3ae87b31229247e6718af8923b1b0435d8afa92372b6c19c89f092330ccc19889fc922b11ac4fb870b12272ad4488cfc1198227f2487c35304ca071c554490d950a2bb455380b0921738ac72381e51a1d24267158dfd03c2391a40dc81b16d5241e127824d02860f84481cae51ffe2b02480cf7b016123fe2428603088523f62bf85810bbe142247dc1c503ae189e132862691eb1ba447a48f981b2199247acc3d21020e72107cd81041e3852478c8bb14160cdc50b43298652282a477c31d066a28a2476c90522424454107911e91d70c3407a828291d30c7419a8a0887e700641f94063880a12f2030c00d00c2018c25648e7a4020a92472c47d1489238e136889491c311b46218c3508ea295a46fc79f0bd5050e2d4814290ff21fc5f7460d8c1a144a46ec3510315235e56388d6902b00340078680899f133c40a8c0f1499236e68482111a1d23667008d1485f739846c2820f1c3100fe01f82fa9023130426685ea8dc71524102460996ce0c2e1b78b4885cf15240ca427183f2010c323414381c60c2c12385ad028609c41f083df01ca036412785a301ce1b44370820d05ce1824730913b0ca619444088323065e2e92304c6d10dc20b9c1fb860706a635d473b83ab103245e43048185191e0b2a173c3f705ce232c469430b828609c4368820d048e168c3708549040a0c2c7ed427181c6050c1f083df0dc603942d6824f07ee23641fb85ad087a09c43998f2b0706001440c800b098a0eac7d78e6a91b322d4465c1e5119339dc6c182131c2d1b8e0a186d1041a091c07285ad0b46039c371862f1192232c0ca48c9841a152446a820700220752138c68b22f209c2304c03711911176245852f0925050e07385af0b4603641ef814306a6202c22e91790a6e23643db445d87c203642d185af01ce050c405844102220d4c30884bd0c12065407b845c91b31a843cb414381ce16bc2d680e5048e038c1f083df02862362372c1d70dca075246cc271038a45e40eb81d50a1e0994266862700261ffc220845d830a10dc22e840491af2dac1708b3291a738e46bb82131c19050e07385af0b4616b406c80e5048e038c469820d0286232e85e88d48287083446588d70996081c0a1839091af075c46ac9051d1e08543d548cb840a132c2a488cb0329)) (q (ReplayFast.packedGroup 6 0x59651681d70d5a24145778165027a1282581cb3916e22c0c5b98997038e1b0c3e149d382ce17b440487fb140a274c19f8a22965f145c7a349d398b6274c5978c5f18ba146c8b04cd183ae228c47586268caf0c4c188865719321fea667cd1d1cf2078c7054ccb9a3a0a3c6854bf794ce0f9a577cb6d141e0cb45a047cb8b2e1f2c3f2886a94e72bbc20346ab8d421aa4355881a91bb237413f4a6788562eac3444809901242b2510c6831282171c13e4a0594d2299c5108a050e5a25b22e5c53f0f1a1fbc2e54a239c8a36ac0a88d7891a32ccc468492184da238c3508312903b2f848988a568aaf04447d9437d86fa155a285c1d70c4e194c0e2826503ae075445186270022004c40e41e583ca39c2207c50b1faa37b42078de088d3134423448ef91de440c51b43e192420b8416a8a2286830f845398bf7068228f2539c337066a29ca442c88523c6312a1f2c06107c9331e12885a304752cee2d681de859f0b3c5b58b5105ae2cea48dc91b0c89330e0d89148974302a434042d393de3fec4fc42cf85a60b3c16e8ba099830c0402b4cbf90da3c8265dc5d321d907765e68bff136e302460081dd16a92aae23586089237027404a83011f651fe603b87f8917f2a4457482dd15811f5600587d485b32aac5b582d91511229e64a844082930e8c4538011029120de1ce839f0973132c25c4373917e2afc558832115b5008641b891a802f0dcc00b8020996710bc22c457f8afe137a567c3d1031521f67d784128aff00342bf858110f9248e4918ace93532f9c7fd8c4a91b7236c68d49638da20034291849491f3150c7b1411b823623e2211c06f084523e606090b69187258c871896690e3094c47c449790e6371c4388dce85cf428c17381bc86e73ac41b98d2c86fb3d141be4229892e08a2429c853066e26d418e89a88fb3230c3ec4caf8d42144a655c00d01b61a848384c459c7231147154ca9848230f21c9c09d012a0e4a050c7a7014125965288bdb063e2ee22e0c5c107fd15564b289ca86ff13a42aa837e994f001c1d14ca58026311a64bcae905b22a92649ca51010e270a648c0f104fd323e6e18d6d0426375a646c86d039e3c8249fc93f04b5322e38a81af06d30da42b74715835e1c52642d1c704b5141628288a68403080411d4aab85be0b445554c7d8b1e1a24061915098f302b47c54c77904e062a637c0c12019314e1fa8e5d047510ae2c7842a92630184052442b818608ea102c22d0f9a094421582051262080a465c8cb11a5161e2c3829e8f9b08b43e64c51832a13743094c47802205243ff4c45842238325e4cbc91c71310e6378be2983303c41414c0f861205225e9c25b17a609425fdc51720e2122a5e9c0d904752f268d98e2a978b091461e4bc3a3fe096a5e0c4f30e9a17c25dbc2311f21232e46583f6975f0d3c1aa8250975315442cb4ba581e20a025cec5ad04b52e3e28b8f6297131d9c14184c5218d2dee6b9814f1b452de65328beb063e2f0a5bbd0f906c6408c6344b59a1de2f9a5a1cb4306422de257ec31b06662f02494c4c712522d2a129cafd17ae0cfc51a425184a2018412943038c0e0d141814b3398162f3419c8a42962f2f5428d8bd2955b2f045f3831f14b92586602836f179914e655689610a722fc257ec3330662293255ecabd07452bd657a8c1095f322f44734af586de2f3a579d197157242aa193cbad064e2fda577c27502912bb62068ec28037006c0f88ba8955b2f144b048cf97c22eec1908c4a89f713ec4674a0390fe146c5e442fb9aea0bea2bbc5790aee280a181caad0605120e2418b49141e0ce45b64ad39c3e394470881d11c9d17b671485ec8907120c5f3833f146d120e198848293eb2b1419c89f4958f2b1c6ca81531add2b1e0aa814f1bbd2af632f84dc957719dc338889c928706144a14ab9898a0c5255ac53f06d9249e2648468911713047f7488985023c8c24a40f181e2249a3fdc8890ff610644454aad839e064a553cb5b1ff62d1a39bc73709a6473254fc4510915209e41380f2951714748794a87a05a16fc46ec0f501e2237413e4a8596d6147c28d8b5c92b7445c4ad4a818a860f0a4abc6c90c851a965bd86a512ad29ae007848c90cf3c8c3cf45438a86219a530cb7106de2d2a523c5430a8e2172520cb7116e645b45a54a3b8dc2224a51cc00d060528ce1a0833516a515ae33e856a945b130486948238a92208a515c51f0a3a2fe2352cb7b0d4a105c78345298d9220fa276c52909d9246e48d8abe94371b24341489d86a6227242fcf9d07820efc32c885e942b06d48634a138abe21b4505c1b50f9127fe18490d90505183e307900e8a53132c261852893fb11ec23c8a4c93ef04ec48049ed87c60f644cdc0252332433243dc87b032925e619c8ba492c328ac53583211471257e28e851f14e9256e604851b180d25667518ea7074e3a824abcef108323baa4aaca5917c6311c54f8c4e92a7296428d8a5a8adb13cc33b853b0ad9254661c851b186d253e2609180929b31445f2833914b5252e52c8c4f06722f8a4a4cbbf0a362ef24a3cae7128b146c57444af95d62b9454889f3095e2aca4a1c17d02bd148e36885228e6b044439a44ad801a12b2474cf4f152122ee4748f1e8a4f22ec29348e9865e23a21fcc6c107f1161e2df831484eb195c13a43b98b0e0ee2036c5bf00d9) (ReplayFast.packedGroup 6 0x119c85244bfa0ee239a1f9c0bd0b310dde5a48a37064a2e9a1bac31b144d0d7e34d8376869303c43b3430b8d320d2212bc52b05ed006e00d863b04ad0b2e1858b7084af006c27987250256003428b852d04ae17bc2f8855f06be0b2c1a7823d10761644345435f803613cc3cc825785de006c28b860d05ca12d4279872502560b34091843b218219ec10f8167007214b4006821d0a9e19c42f08e6909b2189c2fe83e707e608fc1af86170f2e215c12b8bbd177e12fc2fd83748c2f14b4345460d8c1a006a28bc01b09e6185c2f885bd0bde157c33d8725001a153c16687d7059608f41748e530a2d0b2e2dc84f305ee2aec08882cb046a09641ee8f228faf006c27986170f3317c42de85b90bde19dc338855f0e4a003482283ed0246076412487988cf719f48604617803604ac30684b3096a321c860821f001a19c42f084d90c4e24140b3861714851836643844105de0b9409490c109e6003410f867d0bc219dc33d8a1507c6059c26c823f0a160ffe1cb860c87e70ffc7d783f3196d19ee006821d0ce2178433b88790ceb189c26c459591c21ab20d3c72d1669039e1b68ace8037039c0d3801b047a08fc17b811d887e0fb200dc01b09660472250c493088b0aa401e411d888a047400d821f20d6096208ecc8701ce069c00d812b043e157c08e868b088a19ec33a8c8708d60b3417b862f0b221f2412f835104ca215c01e839506de24ea08ec01b034e11ac10e82cd023a111612483ec823b2bd455385ed094213ea073c01b0966039c11f83ec81cf321c0d3801b0256087416684b307da0924073811d05da110208ec3b709660fb41a9811d0c221114154855f0f92164425e84a10d1617b455341a785de069a28bcb1b182630545c6857910690dd635e851b0c4616543f585790f3a2c8c58583751649069e28b801b0966069c1f64517990e1fc400d812b059a11ac006821d0a9e12cc859848b07da2bd433d887f0a2e08fc073850b120a2de41b78a8b17d9069e10f81a720ee003483587d70cf606d443f818915f121fe1a98567142521e6457825883b32eac0ec889c8fe3087417282a5101213ea185c30b14c11fbe2e39070861b062c1868ba4898f19448f4446d99d6131c56383ad1be20fa60a78d9c84e7087c0b3401b843e059c643846d07d2006c095821f04e60d3c1b2824906ce08f421f82e9140a33443e7c9050c2f327435645b584f61fd413e80f107ae3c8a139c46d07d2006c09582730b6a24a421f8619120916d6006821d0ace1b3434186a10d461a9c32680a90ca612542da8513002622642fec3dd0b9710ac12c42738b9604ac23683e900360874172861706a209cc3e785fd0fdd1f3e17284b5096e087410f87cf0fdf1fbc12c461785ca12d409585390bfa09641aa853905ca2414516861717111fbe51683e714ce10ac57980110e051f3e11f8cd10d5a327452845fd847e28b40eb89048b9711b400d821d0abe1b3434186510d4e12dc1728fe1003203c41e180d917ee096225fcb11097e1ab452885c582a6055443c44bf98262f3c5228579097d131e69b8ec5075a3b52236c3e9054a17b45b044659ab234a469b8d2503a235521f4c21d08ca0fa425087fa88cb006c15285ed190e1a9421f8a848667243c5eb43279aba35042058d488627299c12c43119e721192185cb7508de2dba0b2c23b04b103e607c832706660c6c5e3414598762f6c1908bb881f32d0c5a840b58a2e03e4188401b843a087c00d81670ff60fa425085ed016a2d9c23d8a0e816b087400d87fb07d212842f6821f02ce05941668145061602d2188c3130622171464c40b5816a24aa1f4c2e50fe20a920a2ced71ba502d605a863f143610f435186a70ca2170205ac0b51012050615282f6816b0b942508e69072a391200dc1650256087410f854f059a006c0a0814505ca048c0b38039054a202405a823f098e075c0ea84cd00260c5461a83e908da3fec879851b17dd131e006835f186a11b445b435f8ca23cdc7f284610992061c2fe8056816b087400d82cd02ca051417282a51012087c0b381230252050412c8355115e07145d58233072223ac3418699086e02d43f791970e220d7c7fd89ad17da2fbc5f4819f0a36320a1afcbeb18b22de462b8b9b0a360d7a1f4cffb17d905160a08165043e0b340b391af028909e68688cd0828b280c2d98e7082830bcc00d40b584b2299c1f440b38b661ab200dc1650256087410f82cd0f9e0bdc01c801b098e17b430c8c8709420b3426381670252044400689050d5a21fc05a846d0a2e3cdc0a084610502172c0598258816b2fac1988a6481670d4c13c827701660e541c8846d028a118426485fd016921fe329865108da0e5200dc167059a21fc00d8b4b16e22dd49138a108037059c2f68619190e006a3e7c1650256087410f82cd0c7e190409482ed02ce29042f687cf0d061a8c35386530fe91f3e2f6801b0f9e334411a823301e220a2457c42b07d1131e5a58ffb16e1006e48286ad003624ac2638517115e2fc20b2c2ef02c91fc640487fa8caf30f40eb88a31e66143c0c28187104e10da0b2c54f049208f44e982e91606471c1b383650256003410e821f02ce1fec3f8865702ca159c341850b0d421a8c054865123d210b4296851282cb46bc0b249d3a38e08f41b38249043a087c17489d3144217b2250cb2f01f1))))) (q (q (q (ReplayFast.packedGroup 6 0x23ac22b85ed091a26b43e488d4866b07341288123016e03645d782f7066a17bc33c86730c1613d411885370881182e11a888c89eb06b481080f117f61dea19ac2f7039a048c12880b7035a03645d78061066a14342648ccd0881132603d830911062e9219ac2f704a22ebc16683350c3208d415e85ed135a0bec3e490b2866b018421583b6839b048c12880b7035a036403083350c7617bc17b81cd0a1a172412b860b0b3a40e20e6c3350c760bdc2f7825104461e2409180b712220b340309195007213d430c81cd1cd213243c58a4505f51e2e4a389ad1c8e2adc73844f588560f8a19ac12304a202dc5d789ef066a08c403d882310b90cd64f782ed0c7e18bc0918251016e06b448880d9175e0b3427a89f9046a217441388eb0ff617b419a89ac89eb27bc176812304a202dc48880d9175e0b3427a82350f16217417d88eb0bda26b227ac4f50d0e27c24f7c12304a202dc0d6891101b2018417b89ef046214342e482570d320c2c0aa8ac51411172603d86590b9211824f7c061059a24440918251016e0bdc4f780d904a20b344fc86190bda2a144d686a5066927e611d835f13e3149c48249ef84a2110480586870a4e10644f782fb0462143429b49ef928e29044918d631db51f5e27b85ef0cf21f5a4f5c7610d0617b48f489e78ff62d824d4c43b0c021a141c8864f0ca6240449bc2fb15dd240e2df8978831f03c40c7403f80c2031c190803e91e301841288689076d1db679086991edd1cc68478a348deb0c2447346018d3e4152293c52711e218021b4c1ad00c20da4128418f99223c8c41440ed81da063a361d1d71c8d0d2e1a58ae489cf2a445808b37038e1cc2247c9e713e227e44fd808f13d50d2e5418ae713e62ba45528ab315c615e436185fb064a0d2a1c0d1d90132123a1b5caaf064a27ba0ffc1ff00fe0c1208cc4f1047610ac08c403f893a00fa077c955135203bc1a08ffb126e43cc6218ac081df3b642a889028003085400040899b3e3c0c77783811e1100be6ea8ec71db63a7476880ef031d0006273836b005e1db437a80890002053c6f444e79bc23b9c2738ef0807f3b647638d39007e3b2a54bc0f110561dea549c1d70a16222a191c32306511dae5478a93152e2a243b58a7a8cb30d4c40580f10cb12bce3ee8163031204dc5d282e50505196603d8c0e88c342247d182090cb21182515ca7b15122a640478a8e8a5714ac667432186423fec5154ac78a3245723c5c061129e1e2c7924a7d958e29f45158e46958f0c847234a2b94562c5a190caf3158e0c82579c51f0a36307a578c2151b05235617d87cd11a913d603084f518a52bbe5708ae915a22b9c8a08adc959f17b45428e46958f147461040fb831a03ec1f94ac59ea60ae48cc4abb95fa2d6254ac9af136211bc4da4a8b93560dbc4e34a799d1e0aac108890494cb1a046578ba094670a94401822091e328cc4784a51929e184c2b64a4586a60af42b648798b9e3e6a23cc47914c120a643c88288cb70bbc12d4477810e29e2147cc890cb6103a0aac6ad0f562414147847702aa285a504c6ad0f5624141478155141227a41958a1694832b1453e8af0945b23bc48148ad915a0ae47a9440d881a3ab23e1c7c31629289e2c28d048ceb19dc338855f09e622cc65f85bf0ce928960e98114923324645a84a21833a42140644a13832a144c2684a118942059a23ccb6716c211e45b649ff889624924fac5a9116d07960f28d1690b743048cf86330c5214ea135c26b10b51b9e0e086e68f8f06fc3e3480380f627fa2c5ca13100508e6026823887ff162c1ff49118b5a321a452c21f0559080605d8200878b01f41e2489b869e24423bec6991149126e24d877c90b7181c44d46e790b63e4203ac0750dcd2056364881490a3003442846e9a0c204b219aca1116960cd43744841908227d2107c20f1c892856502815502a635aa191c33b11760c8c512447d953a27a423e8a9894270cbc191833d176128166e28ea502a23632501c76304b523be4778df693a72a847fd8aa8935b2a545468a99239227a24bcc27f04fa03d47d3432991762cf41948a8c8ec31b3424087609267021c548432198d23fec5fc429796da2d241908b40852b24cc14a82971b550a5614a82931b7524ce71582999c760a646d446ab8d321aaa48cc19f132113662af8567191a1362487c19f1c410f3e1e78cb2864f0c9c6b048e781e209ea147c28f120922de805801a8b2316445b548af98ca0fc4630451797561a2428b46db8c2e0f6211cc23903a9106625a86da860b0c141ec44158832105244cc431085e31da43cc35104f511a6264846890af02b4336478587ba1e121d3cd4b1aae0e9c69f483b9982008a30fc6bf0c3d20d65218bff08ea300a0e8cda71b5636cc6d281d11b6100ae015803119e91fc604a809d00451f1e33886770bc219d215ac2b50f8d1f5e43385f08f972cfc5a3831f14191e667678ec48dd32d2c53e8b708cab24a40f880b50ff5105620a8dd08c2f061c0bf815e8c1b29f45e745fd8a321f2a199c353073a23d43cb86e9073e1334027830c856f0adc15c830d04be062a17cc65506660be44bc4599869e0d440f842f985f20cb432a45919fc624ca295c2991b6d119e612833f14950a3e667828f199637e40f18e2483e3119c85281f11231145e61e81d51e6601341ec446783e2) (q (ReplayFast.packedGroup 6 0x18640c381ad031203c40e1812b0882046c049882b0502134c4808220828303b401f8187035a062407883090312018407184b510562222076c03f00c222dc0a080ed00c200fc11f824907ba1104152852d059a0bdc6668c3d097a0c846648a9f0d4a2d820a0c0ed007e3cac1c1823f04920f7400384c108823dcc666814081db01841f184b3087603b4296895b0d4a0db2076c061030e06b41f1843b096612d401f8249047e06247958383000a001c00584c101da3dcc152852d04ae3b241dd895b19910eee2968a851b0e3c121c0c60d182100fe072803e861f019c7b9403f81c600fa044c08904bd063e33c867304bd022618782e68103105c576407f85ee2eac0c7403f80c2022401f843f0a5900fe04480810382036401f81ad00c204b467b8181220e044c28290b107c600e41c5807f238e401c1ec436d97fe309c61b8c31228230e21b4ceaf07de372a1a0c22d03bd0226040803f035a45243e681de81030184040843f0a5a020401f8369175e465421f83dd0876018404484f30de21d344a785f114a21e1434581b7225e0d021b4c081096610ec06c81ad00c22ebc1b4900b0e9a253c43a87850d161fec5ff4369887e0f7401f843b00c202264658aee8103018404480810c6e14b2040c089007e06b40969195007200341c5808106120eec470848b03cb079471a434b88be0f0a1a0d10912150c568e38250861301841f142d387ee38c41d688c8851732548b28440841f0b6c1688aa0831f01843b181b517a503b643a8f231151022601f82a7007e018404484ed035a441c09680610a1203b436986c917a644dc83040ed835a441c4238509025a043c5d780d9147608ec1b44089835a441c03091c7025a043c0868cf7229203b442483170a4e09ec14582fb011103b635188470a0e2f4a033c4c100cd035e22f8a80816f2ad483a409989460f7a044c527153211f47e88a8c807f00fc21f843b175e048c0d680d9096a0e44044807b176e026417482430f7e081c187887a81332ebc06c8391011201ec01f84b3096a018404c84e30ade42fc18784f30d05026601f843b087e018464383dd01320b9446a8aee81332ebc01f843f01b212cc1c8808900c2143464381ad05ee172412b90390bde149c0308ace811300fc25984b501b210fc21d83dd175e06b4030808905de0ba4121818f013214dc3a6900b10ea17b44f34099887e10ec04c89a90bdd026617d85ed0ed502265d780d9072200fc25984b500c210fc21d81ad01121d342b7894f2016026417281b514a22f4c3b0868303b6194c65240998ade1d342ce835f0d0627ac329869c811300fc21d843f00c20f7449b403f975e048c0d6806101320b94177825101b202dc06b82af007e0a9427983f4807f06b45d7809905ca0bbc06c812304a202dc06b82af00f608c448882f3059a0184107846b054a465422088d5225a00fc20c848d11be46643e2403f8cf219cc0ca84330d15000604480011b42366c6cb80ed1ae100be01f842d005d0abe03d80f1061221a2107c09905de035c17287cd12220b3446a86ad120a327416941d19f4603be0a3802481af035c0d6809901b20b941798baf00c203bc33d82a509161d34078831481df035c235812301320bbc12880b7035a244406c82e505e60a145d782cd00c20bec89180ef053a073617d846b22464654220912d128e1a2c5d5842d0dde24141b681d11bfe2b4a077c2a5101203c427d83831572122a06bc09901ae0bbc12882230f12036417282f3175e06b403081cd01de0a7437886770ce213cc0da90e11cd22f4c0ca8a5111261aac44c8013230e311a077c91105de0b9417982cd054a2024030894701de402c72386a51082248a0e6c2ef04a2088c3c480d905ca0bcc5d781ad00c2083c0e6829d0de219dc33884f3036a43845e98a510c4e238444c91851059073610780d905ca2ebc0d68061054a03c43a6831511c103be03081b506162f4c5d5904481af048c04c82ef04a202dc48882e505e60b3403082fb01ae0a740e680ef128a25520e6c2fb1cd228b206bc2fb13a609445d782a50d0e09744758419124619ac0e28235032a17dc157894714fa1d1473c83410cc61ecc33484a881332ebc09181ad00c2073417482f504860d2c1c0856b01ae026417d40d7975e07341b3806107020d2c17a85ef0ce6140c0d6824305d22a4c235800d059a036422b839101ae4654220848b0072046c2288455124d035e2f786730fae219c2f89005032a1df4219868b128e123c56c8ad501ae2b5a1c0c34b039a090c1748baf024606b41c080998f7e0264245438181b20d2c0e6836704860ba40d68381216613d42f6850b09cd0e06235824305ea0ba45d781ad00c20bec22b85ed0702239a22bcb6b13d22a6c53d8a990a3648ba1a5c1cd06ce090c17a84570bde14dc34286530dc6115c0e682f50bde0d9c12185370d0a16ec1748979069514de0308bc0869717bc73480610d0a0bec328834b1521115e0e6836704860bd41748baf035a115c32b844088af073412182e9175e048c0d684570f7e02644a080d912220e4437a815488af073406c891108ae13d42f686ad120a23b464e89e889eb0ba40d680610e9a237222bc911039a090c17a82e900c20bec24789471ce23274723433594562daa0e6c12304a202dc4888061039a0cd41768cf30c7618bc5d782cd10ba) (ReplayFast.packedGroup 6 0x42d400780a923d217a42778735025a2bcc1fb895b0d850fde5b58b5516ca2d045b48b3716c22d8c1f8851909b63b9c20b8dec87eb0e04243860087bb121c1c0910f072e06ac3668075096e058c0c383d9207202241ee843b02310f761cb83dd04a90f961c084870d0d0e5e1cb83e687c7201412a43bb9ca62b521dbc899086d0e5e24380e302cd0e2e01980df0f250a464398e670522373a1c0c5a9090e059c07183e7090e059c10f84b7090e058c0c3816707ba0f6c1c0894f06ea1d2c1ec843b07450e0625b84870a7e3c3c0b143758d521abc1af856d221d029e8539037014d0db64bd805d151d0dae00082c4869b000412a434b833e3c52086c1870276043215bc2b711b90cd6000811c86530f941f143278002096a191cac70fe50c263d5890511da08543958e8e811b023453d42b98ee61da214ccb1517b20bf45ee42438df6033211fc19505721fd2098c209040e04c43ee420189660f941db41d181c60fb2032c00b002601920e6c565003506d602280c4835b16a40d640fb830e03ea0d6c9f50cb506261ff84d082e70af40eb4141864e22048aa411b9756145c659843681db147463640d7840e080c2a48a6281ab1a4c63840b78d1e396a04dc9131599025e25987fa812322ec191836b065101fe5478adb154605cc5584063886221d201fce7b14c900be259845c800300040c48355069e00fc01e809b04a10006000803f005e024404b800d01aa0e2a000c00100c2321a017c0e500c20004296803f0c821912000c0e501c6000401f8061005e19140b3803d238e094409d813d027218fc31782ed087e28441db8a81200e299c42e864f116100be01f8001007a1914076863b0c7e18bc11f843f142239ec06b4001807e06b40008cf7220e12cc450400180c600fc403802f007a04e40b384b30c2e0bbc0d68fed00c228440da81410002138c03f80b6805f00fc0d68383232a090a000c03f00c60bbc0a0825100c2059c1db84b30882185c01e8807050a0b340d68001053a073401c8205023612b2000c14100c20b3403182ef007e059c259832108d6185c01e81ad1fda201c00090ad055e103c17d9122800300fc03182ef028209440b384b31422198403083b7059a0c842208617007a201c14281ad018e00bc10081d111e210b42078000840312cc2358a670f720a620a0c03f0c2e00f40b38063047e03b410081408487131425f4201896600fc50881b50882018414e818f044210cc4f64141807e03b411f81ad20ee00f403188071465018e01f8167096611040d68061076e018c174824904860d9c32b811b095a0c2410081408613402c01c4141807e00f409c813b040606b403085b502ce12cc17d85ed0669018e01f81670966284403083b7088200f423582cd05ee18440318141200e0c84478818f085a0a640028e6a82830bdc01f81670966284403083b7088200f416681ad047e03b40a0803f007a059c259844100c6184403083b7027611ac0d690770c2e39ec1ec8c3d085a1cd4262838300c2256c14cc40f117108068ca803880c704f409b8f0f10b2134c03141ff84461e240c982010bbd0606161860f20290436458823a81b313741d140b392a2254c07e8a8481271f2c398833106e901067e1886a807f018401f823f049207fc21f8041116a2c645e68bff180e290c4688c050af20b6c16a847b0e0e2d545c58515112d01060728093035a45240d6803f0126039411f824901b207fc059804081af03c41104041830210fc21e81ad00c23f3467b810d1146077c02085050c6e0a9c46e834d01ae2cdc16a8b4884bf0f6412bc07d0696097a059d0b1016507fe04981ad01ca4524030852d007e08fc0728093035a02ca0aac74f05b60b445c240d790fa2c245538299070102ce0ef818119ee228a04fc63f0c5e0f6442e807d01ad024e0308093087e0f8c04f803f0256036407680e3047e0bcc31d82ed0c7e18bc320843d024606b411080b303fe05540c586af219e0f620aac22103121bd407886a31e66404c340919909260552059c06107c606b427883d301e2062c353868120d602cc2cc889b082a3352078c07b04be152440f409f807e04ac06c80ed01c608fc04982f305da190421f81ad04423cac1c186e50012130c262820b11ba466424585948127038c0308093232a14b409181ad013e03c421d83dd12b60db406c84b30316337c6588417193503c6049803f047e09240309195003608840d6812b0882027c2968123059a0364405818b0d3e1abc35390e7219e27b447d842d0642118c63d848b11c2447204fc03f049208fc0308093232a006c2e6852d02560b340d68187031203c421d83dd096a12cc04f822112b60db48fc8e7104ae2ccc4a5894d0b8a15dc7a842578d0a1524329890081e304ac01f8249047e0184049919500360b340d68441001a0f8c01c822100f60504172829d1336145c07882570236008c09f88fe84af266c03083e30882061c8ca852d222206d44f68433085a0e5c1cc818f08d223844ad8e708283088403d818705ee019c0a08ccd133630f47b983d9097a004c80985bd239505060c48a9681e301842968a7c8127024c06c839100c214b4662806112b5024e01f80ed012500be030852d064200ba076c061116d024e01f823f030e06b40c480ed01e200fc04982e5100619ba049c14107ba0504076803f0492))) (q (q (ReplayFast.packedGroup 6 0x17464444ed83321c02108cc8f042208546b442bb8576228a273cf271c211376651872e89b73de439f8800884f133465e81da806b00d4213444d85fe02a429d8684870f11341c3800900161cda1d0c5a307d907060e083a0893713a47a543dd81860f72186c6a7061907d6366849a809b01340fa413f827e247a26cc1a10002243a07bc0f714e50d4e0fc8b7686070d4c18141d9837e07621bec4e906f9128e27b853c861b171c186429795760a5a24dc6511341081e3fc8206891f1af435b8c248817102c67f4487942a28146c7814f1b950bae175825088df302c2378c0288fb08f44f9447b84363faa234c4690d7e1b045e8446998421b1c5ea4463910a16ca0bacb21186e30ec56f81751771117622e86c50d76313a22ecbe30d6e2f9a228c24b1e75087e1e6820081c7087c0714431887a13c2213c0491e8105be12282e92131038e2d4856f01c605bc45241898312206a028c1c504ca427c02680511089018e2de8062823313c4215914f023110860db83ec80ff01fc56c43b78b120eda20ec00104b10f8e1e5819124061a6c1f143cb998e096a1d4c00107cd0d460de88b102bd0cae61d8c3317722e543a48c3080d7162c0358b53153a0c745a2406b8cc201ac19583371679060e09d83510f2600cc7f6410f843608bc12840bd887e04ec1a8800107da0ca405e8003072102f61a8813b087e0ca40878833017a060c7a4803c821f10fc00083ed16763ecc087843f065200041f68583034a45240ed86d10c06210c82d4377924a096a15bd1bf1fd1060e0d2813b02be0d44000800d1d1a027418087931f6505ce5bd8dfc823b170c15b40e98ef60a52065c6a10d32189c0b9401b86ee010c218831f01960b94074811d000226ac00d8bbf07962ab45e6821717c2089c22889648197032c1538376819704740218431063e006c5df83cb155a17344b28183063e00044d581970876089c5e68bdd17be17e41f884750fee1e8c3d2879b0f2a15cc2138429084210740bb814f0752032a228cbdf08ea136c2284183808610c418f818288a310ec5ee411d801a23bc1e58aad06ee010c218831f0aca2ef408e801b177e1af422880011356157c2b3854f197a32fc26c81c50f85114647783cb155a010c218831f003615945de8bcd177e153c07485fb1e7617f2218c37707962ab4477800d08ba2efc2f286c905e611442b3855f0862145441f44518d921794886852f087e122a218c431177a00044d2845d177e2e9c362854f0b2e1f443d9843f08a1117630a843112922e9c1708ba7000226942188bbd22ba1fca22bc6c105c230aa218cba707962ab41bb88ef0aca10c45df8001134a090458782e1015a19b402e8bb288630bcc20ac43110a10d1e0a9836e823b22dc47740438086031e000896a808728dc22b8bbd018e2efc20a8a5700860f2c556811d044e2954514864b068e10ec24d8a52823b28dc22b8bbd018e2efc021819d0a9e0b843e940c788ae031c08e4457946e0ddc1e58aad11de159422b8a5b0bca21248868431108e11ac25982cd06de207222bc8ef146e090450080ad05c219b402e8a4288a3407440e4431801a179448640438c2a1a4c362859312920b8431180430fe510569188bbe86ef0ddc20a8a290636283a20ac31f06622d021ffc64f2069060e00d83ff177d006e51b8ba7064a2d241e58aad11de00342f2843f103a060c4258dd914362ef42a7846b0ace157c225801b0a2a10547dc89aa882b21fc50583551276099200dc5670bca255c1c1801a83070f2c556865117be10f45ee8a3703362e9c0c1896487ff0ffc0ee440f815a0fd635f83f487ff207435f8061135623bc51b819b04822c540568bcd07eb017448b43e5800226aa1e5c3cb20ae28da1e5c339234d0f260ca84fd209e05a21ddd0010fe50ede327854c87270e4c78982c8875f36a471684111c650e5e8059195072d0e861a29012872f405c110838d1cf6007c000803d07da1b2c12080f082cb086c0b2438d8d3247da1c0c5ad0533007c0eec00107d9074e5a88b3d12322d3c0c18b4c82df0fb400fc43f0702121c00f86868163005c5ff401f803e0f941288487096e0e5c030801f081e46541f283ff07b60e04366834f1f1e168c0d581670e721b8c3a5875102de019c1d08f73016105be3669128816302c43458a790775007e24386cd096e0e041cb806107b60f94798824b02c6061c0b3809d001a12643428fbb20720ffc30081d3053205bc61689c918122cac2be801f00ba2e647e783c882df1b3425b839700c20f6c1f283811e62092c2438fbb0c0240e40b181870d0a059c04e85ad232a003424c83ff03a60a642e6843b02de225447a8b0d0d1607720b7cf3b07ea147c8768621228a05bc0b687e1138a0f2c4e0429993562f6458a8be5179a017428f83af05320e341db41d38f3e2e941a485e9053a02a40e982c887cb0e5c12083970b0a01841ed8b3106aa0e0425b86cd090e0f942e69195081e06ac0b38fbb02c640e439c87a7030e02247a4823b0b5a45e421b8fb3059a1a2c1fa440f801a002c00981c90dd90ffe1c086cd090e40c21cbc487072e059a1fbc3831e56130465343f5979a26dc6008f9b18110f7608c8688872f0e5c0068381096e1b34243901707ca0fd41ee8f691e6202747dd81630d0a40e403a879f030e04ec09b84990c9e0f641cd839900aa) (ReplayFast.packedGroup 6 0x76c40880970f0602c21e9c4b302cd093e259824f071f405c0b3424f80021004088814507ce16142e0823b034a202c09c87dd0b5216b41208245035610ec25a83d7073610fc00f824f032a3e4c2ce80970a3a30c42fc8c38849f00042fb82bd19863d2428e824f07a62b42127c38f0a3e23241278dcc871f2ba46208c2d071e20622e0c40102221f740d2880b00020f9c0a282410b0a09140d5843b096a0f5c21f801f045a22c43db84c316fa17dc1c180970a3b2ffc61c89c308ae2f6a0a2c4b3028a059a267cdaf099d051680b851d000217041f3824b027612cc0d581a5087612d41eb839b003e394c8b781451c7d144e2d185128b83405c28e8139027612cc0d581a5000210ec25a83d7003e3d247de82cd04a204d434a868f012e0caa28ec401034a00041f385950722202c2c48b3a880312cc05c43d78a9e17041eb83e70b0a1002267c64b181910068808cdb08010f4e88d88d2873712cc21d81a50736061c1ea8036873706940b184b50876007c09d813d07360e7432f851c873706140d284b50876007c09d813d0bbe012c09682cd000e3cac2a7843f07b60e6c5be87fb0cd204d4894832a873712d421d801f027604f42ef839b07a606140d2804b025a13c421f800d0d3e0bfc2ce84cf0c6210ec0d2854f000e3cac3fd82cd003e0a9419546a386462dca34fc3d307b606140d284b50876007c09d813d0bbe012c09682cd000e3cac2a7843f098a3e4c2e48807026a17bc3fd8669887e0004334469b87b60962067c19d019d1a3e36c9128862b0c548ba467b8d120c12337c03302b613fa335cbfd179a302c4db8ad1015e1aec19b90108cd32ffc5ed8c39186e0c8c4e14663801a0f5402580e0806f00dc1cf465b86920a92150c9670542264222bc19d08ad0cae1958b608caf15f42c545138ab20a7a226d0390a261132325cbcf13723e6c60a43ab9bda0eac6f2440b9f2a36ec2058d008b9716a41f3821d0c96172a309c6131aed192e125842080e301bc03885948c7f39dc0f08e088c27360c0f08d728577184c0ca418f831e0aea226c18f089914160c785048c67063c60c4063831e018a0c4c18f031118b60c787f88793063c1e4438b831e0e2a11fc18f047d03660c780d8823b063c08e411b831e046a04fc18f013d0abe0c782ae8993063c264461f831e239a30cc18f10b5183e0c78a128c1b063c44c43cf831e0f3a050c18f0141182e0c786568693063c1a440e7831e039a301c18f12c517060c785c08c03063c47c4149831e05222fec18f108917ce0c788308947063c25145df831e2af22e4c18f18a1171e0c788a88b87063c5d245bd831e2a022ddc18f148d150e0c785428b6b063c51c45b3831e217a2d3c18f147503ce0c780f28687063c1a1459d831e237a2ccc18f1179165e0c788aa8b2b063c419458b831e224a2c4c18f114515f60c787fe806f063c01b4577831e169a27ec18f09f915b60c787f48a77063c29d4459831e11622b5c18f0fbd0e460c783908ab3063c3b3454f831e1eb224ac18f092915360c787a68a93063c3cf451d831e1e5a27fc18f0f2513960c7878e89af063c35844cf831e170a1bbc18f0c590c560c784fe822f063c08b4303831e13920cac18f0329062e0c7818a84ef063c43b426b831e22420ecc42503b1099e02587b480e7086c00080a500e617bc8e280bd037901ce0398001014a099c05e86330c52179c37382e684cf01cc1338b7d0411099e0008073014600cc3a580a5034a452440881db1676099c82d401d91920074542420b831a3e0a07ac18f0ff2082a075c0eb05da181c1bb89570bc63f6c2df800d22ca10f42788303062903ae1358fdb099e16fc389818f099e3f6c13b826b0ef6002c07a8013003216fc8e3806b087a0974088916505da000400684f1237e03ac8e284d70412013441980e10ffa12743ea8d75156227cc55f82b915b513be8e38326899f471c2a44377a38e147213bc277238e0bb4303800106ee45948e38607000200347df854c84ef3f6c13b826b0be613042a784cf238e09ac08891651fb6000412d900f0da208cc37081270619133e2a784ef09ee130c260826b238e02f4293843f22ca181c000800d04b61b447a9843d14d613c424e84cf1c89153e8e39165046a09422a6c52304b509ae8e3916504d6073c128426b831e10f4303832722ca13c46fd86370da2003465e85e7063210fc1358543009a0f6419445498c0e0bb4000825b0b5a249229fc92d1e7514f62878a248a6f10fc244411f831e047c865451d80022e7206ad0fd0a32035228ac19703320f92070c18f034a0382286c1b11e5d13a61e68836895b063c00081270f250c1686683048527069425641bb89d21c840dd4207831e081a143c2870526369a22bc51f08ad142e6498ade86ab2e3c110434f8bf6187a150c325134509962d48266831f063c66282a104ca078c63a42a18256063c150421f8b7e0194141418f86aa0d3c000909c807712cc10083d307aa00ec8ea844109e2063c31b863b066a2cec1508832807712cc10f842d04020f4c219818f109a0f548ca883d007a020c01d418f831e0aa2283c6730cf2189a282c4f3063213f20a1c6c502850bae17581d489cf139c72b43e9879a3dc2034c4e90ab100b610a853300d23e1481b802c82a70fa40a981511b210fa61f48ed48a0706742fd845689eb)) (q (ReplayFast.packedGroup 6 0x1560268b3a80a30144030805386523cf400e90ca80a3086c2d185ad05e600dc2d486d100c2108c80b804d14ee2cec0c990cb00ca32ac8b28512809f0f643448c6e809b16b42d78241009a190c423860711f5013621f80610b4616bc01b85ad048204c4194804d00a2181c0274051843616bc2d481d703aa145c265801306aa144a027c5ad00c2168c2d78037048204c4194804d0bce108c125800d2452013c1ec818702fe0e2c02b404f832a09bc8e8853d006602744858539179620940f2404d856e471402681d71ee60f643038f170026014484f8f6308b20c42025c5ad0b5e190c09885a3032a00dc59d8f2100661ed4256804511d60a7c8e2825f065100de030800d0096002c00c8013039243a424c80df19522cec20080368097013c2d486d100961b7c133805301b2015431d819501b600bc100815b02ba0f5413284350315036e02a82f5009e012c36f86d101b2405c030826700a601542d4863b0d0e065406d843d073e171c1ea8123057e06ac48240db8c760b342d4800d09e214445e287030b6e2c4c21c80a909a212242f682ca80ab099c2188b3a80a71b4406c852107f6190430190a116fe2cec7a1811a809f16b413386d10096036436f800d05e62cec22186430a222f1465485e701b61f64485404b8096015459d82f300c21b442d48053009e012c02a909f057f17f48b2843f1f6602f480b863b087a0e4416683a10d0e171c09e87fb06550a4e2d181948503150c1f440d98d42181406c4229963a08a44de426f832a13442de423fa0f6188a11bc97713ca15c44ed420b834a441a101c43707aa082a0fec3290772122a0e1c97b153229ec0cf8c7919b9058e21985c8822b189c7b940c5845e080a011c5bf004617a408a827d050204dc00980190982003c0d2880b02c6013433c86730f02007c453823f046e09642c180c4838302046d54115827640ec01185e90986069401e847b10162a1a011c0230c2e250c3ee800f0b7e0704365802302ce070c18c8673032a1c9408a81fd0506007c14541fd8016004c1494115857e143c0ed80130ab1008e08a85bf0386070418c86cb001e19cc0ae87250be206540fe82c104de0afc2fe854d16760114019802283fb05740ad86cb0cae19bc59d41c1801e16fc22586790ce60e6439280f523fe437c0d28e8d0386185c7f682210c66070412c81fd1139112e0b38115801e16fc08a85f0876f26641148b04822b16fc14e81148733003c3928bc2853319c4139857705310d161cc832884e719f41a282730b52000450143458b7213cc2f8800f8bc6003c338800d068a156c2258576868b1b242f2800f0ce20d1400685e307910d16007867d0bba178c05f800104e60952163c00d063102fe11187890689003e05e86c90bba178c2f2800f23fe02fc0b389430ce6185c0068001034a00f432285c3027218a41e482c70382176411083ca81eb003448d40bf803e0e0409881dc801f18e431586c91ed2003400084f501ea027404a813104360c042de9191076e16340078673017e133a07ac4f5034a000431589430a0a46441bb80f50441141631586c9001a17742f183450a0913d6315800d0bba178c36484f509de0c64282c1950ce6059a27ac639026213ba08ac1a520723eec05c905b1f7a15343198033022a012416442e7a0620b9a274c5e10bd20d6226ec0491e5e075a267c0b901c1083e45f84cf01d6083a267ca8d117e0b540758a8888ff211c2d343e387c6308c524847f18210f8e4fe88e5182d04c631d85e30b521b44030800d0bba0c642678ff10262092c33986530bca0f8c59d8ca912163ef4345809287c70034019912b0f6a01242264131899e19cc329864f00c200342f180a90d421b442ee831905ce1374019807120d202e40758595026e0f8c098909889bb133c3398fbd12610f7e62283de899f178c00685dd063213f225ac6710a0904c601987b51e7a019402380bf02621cea165c7fb059500de0d2843d006d047608e85ec893710cc274440187aa0e4206fc0df001a00cc18090cb003a198c19443d780ca327a1e9c63721890e6e00083a0872716bc0ca438f887e17ba1a4c46b02cd0c4e2d48618857703948954265896611041c88846849f000413241b3876a3c7424d41ab90e2230c27a892882eb085c564416189ba1f9a0a2c8e916d102c633285c280af000c406401d89660e3c00e801f073600040d2843b096a06ac1eb80b107b6015c1e98145036e330c04e84b3095a1ed40c3804907261aa40b24145887610fc00082cd02560b94174852d0bde025c34584ce80af12cc0b3801d00ae02c41ed8001034a10ec25a81ab09660e6c21f800d013a02540a2830102c602e409d867b0625015e05881ab096a12cc1cd843b087e00340b381b7013a051428b8fbb017204ac02b80e0803b02c41ed8001034a10ec25a81ab07ae12cc1cd843f003e093c34785ef012e00740b0905b02ea05167b184cb0289058608881350a9a3d2200ec001034a10ec25a81ab07ae007c21f824f0d1e17bc04b80b107b615bc259839b02c23e9409c81750a8a00941e1869d0a4a00740d941758d1205d2127c63d016105167b188630c0102c600081a5087612d40d583d709660e6c21f801f07ce10040a282450b0a09042d6824f071e0f4c3a8874b0162048c17b87dd0692166415285eb10223e4c15d40b19676) (ReplayFast.packedGroup 6 0x334041861687ef1be438c81ec82bf007417783e905ca2e1c00081c50796061c1e7851f0bf60b340d2813110d6022c310823f17e61acc2e680db02be166415283ef83920a0a1f4c3cf05ca0bbc16680010d7e0fa44ce851f0262022a1f4c21717050f3e17982ef003a2f941668ffb18910426130810905610ee628f809a874716fc319439984960da21c4c24107d906860d0819f13650da600e81dc86c31b1c35c4353833e0fd208fc565116d037606e811e831f06140c742578a86095a062c07701890a6614c80228523061c14841bf830e06fa16bc06105ad020682880810f310c26106830884270034532416582ca096a053c213014d027e0c3809e86270d5c1a942af8c7e38e20c0c11103010636306827680c70634031429182f60aba0dfc17b099103962d4804581ca011422340e582560392023ce3b008e39e2072cc8b008b04ac09380451ede1b6412581dc808b0004006812b008a039421f83ed0aba158c0df40e581ca04ac18983890002011414a8b6b0b520fb41b084b305210d860008b57132e1a8c5a5431381ca24d20dfc5ad13fd0396022812b054d01162d480e5008a1862072c04909e604ac0df830b01ca18a40bf831281cb012427980e506c106fe0df84cd06d2076a0e6c1cd1be237842048dec839b450c20b91f281cb19c402486770b1600341c480e5039a19d2072c0e5009219c433b858b0c4e0034279812b224a24fc1b4c4d30b7e22ca022c0e502560114072812b0b950d862f784270bd50d7e31982a486ab24cc4ca43378b5241b4030802312290cbe0308501122a008c836432ba0a20cac85881df1e560e0c00384c11986076a195d0b10b5e41442d1802d05ce077c8288f2b07060ca44068007001613041ec8441079e12f40ed43198a7e24d2185c0bf1a090b9e8589051232a3cac00382e70da20cd2173c50908fe077a118c25b05ce1b3c14c830b06be3eec05c823104750b9e12d86cf2072443c0b380b905ce08ea188cb6b17aa0cc452541f183e20bf60fd822085e30afc12c42eb81ca019216ec5850b02160c4978f9c85af16142c18cda85972b2c030897e858304ac48442899b5638ac1448e1c857f00040db871507d90ade7238af11ced0ad62338b6a82ff19c40bf42318a763fac31684e3046223140c5427f916e096a139c4d90b3628f2137c5a903b909962f78d631b75097e568851f15d100c61b483ef081900a6018802884233c4c7d941ff842236e20f3c5f908ad06ae13d87ef04fd0476142811d052900b60d5802d000a402c73641e1987a1ab20d5c42d07ed00b61c184c11e56001c1d1842d000a405c8ca8d7f1cde36cc72184bb005a398a0bfc6770329055e0d4905a82ab121c021411b801a046c4ab81ab0719046e00685a51219037e007868681b7167c1b040d5a07209cc18540c78ce619e40ca405184962b92021c04300a2147c5214055838e3ddc3a1871b03cd0146063806112d6035452b819f008601540288c8314a50356063806112d6010c0288a530bf2290c28f805d08ae28dc1228a0101aa0bf452740d587b6031e021861512a6296402a805114a617e443587ed0ebe031c06f8a36818f01543f980c680ab035452c8055023628da06ac055146e0b3438a405585c2010a028c055146e0144021843b14ae01548828a3680ab031c02180551486010c21d8a57033e035406d8a58808705540bf8a59000225ac0f08a370086287c16a81788087296c0aa81e1146e04440ff82db141e055c02141ff82fe29640aa81e1146e00040bc896a83c3471c52d417f94b6471c0aa8a37048e05fc5278583146e055452d88391ff63ffc00d81e10a46181c16a8a1e83c3055451b8fff14b607844f98337065e29744288a0e83c3290c51b806112d605541208a0100ba09a20d5c4850ab6158426684b50a5105fe030896b02aa28dc52186c700ba28620aaca5b087e295a08dc593238e037c52d405580aa290a06fca4301be015602a919d14ad037e5218a590a32185406f8a4314b21464000896b05d2287c2fd805d023604c63f6871f03d9046e28c886a81bf14b471b4055800225ac06d8a5900aa0b7c50740db833e09142078a0080ab1d8c52e86bf000225ac80e87b10f7a14647b38ba908fa2802028c357087a296c21d82d705ba295c50f8a0f0c22238c021c0431ffd01360fd825a808f07847054045a24a0b1201fca8f16be15445ae403784863372001c003087e0ca2001d017008a18bc2d180370da200fc3008002807f16a4023803f0b5a13e401b85a3008a18bc095824100a21b440068f530c1e0ad42f6868b16a9000e00183d8809713ec53040478c76011680b803f0496168c02880370b521b44030805507b6108c0268b3b0f6a01948658045008e10f48b2804b0b8e17f44148629071a1fec786815508f1015601f806100a6015202bc01d014900fe03080a5003a16a402b8061006e405c589862f0c8218ec052874b0da2003419483a101b21a241ec82eb0172183c01f848881b318bc36885bb04ae0f441c8405780c21de43a58b3b144e16b402b813100a246fc030877916761d2c07581da80a316b40308051014a00740308051001a0bcc47e80570c5200dc05282f104a2036410285e70da2072419484230d1209bc2de81cf0b0d036600688fd167607fc7a4405780c21d2c368847f0ef22cea028c2f300a2)))) (q (q (q (ReplayFast.packedGroup 6 0xf202bc4cb03260f541f583510795015602a83eb04a1015636485a9003e0154007810306ee069419485a300ae03ac28b8c8101cd015e0618c7d021a2dfc0c54055801e0e32026c00f023500e6026842a804f2ffc02a80611386017401382cd00722f6c0db8c35002a0914590834b0ae61ec437b8f79033e02b41fa8c3901d62e540e3901d0d1a1f9a02ac1dd004e0b3401c81b717b5009e01c8bdb002a2ffc00089c300ba009c00382e905ea2e5461c8951042e07b461a871d003a1bf428580cc804f000401c8bdb08422ffc00089c300ba00e45ed8015048a06dc5908c35015a067c1fa8c39087a03ac013403980722ffc00a80011386017456f805518721b04882900902d630d202ac039087e3fec61a4039802a03fc16a80eb1729005601c8bdb0002270c00a8c3507122ffc02e82691641005601c8bdb0002270c0ce8bff087e30e407f87010eba1bf40b88c270d3600545ca8001138600e45ed8bff087e03fc0ce8c390e021d7437e8171184e147c02e875b0f7a1d543a386c1104207140d8801d0482163c061842b186e059440581ef043a07ec87d812f02be1a445dc40158002270c01c8bdb17fe10fc07f819d18721c0428f87590fca005201ccbff0492092c11e89c3186e2c8402e83990086065c7d691710d6e2e549038c3a804f30c402a8b948013061c815400782de00e42e6824504960bbc17482f5059a00040038b6b151e25ec53d808d15120db428f81eb0bf61c5c38d8f790fd21f9c346861c800f00e4003800904960bbc17a80671fea097c3614009848a0bbc17481af000201b454383db19b5001e01c82ef05ea17bc17a84410002092c00381af022604ac2f9811300020bd417482ef049600e400382450dae06bc80d904f0c16035c10385a3120639a40338ff50cc2002436b8027032a19cc0b387cf13e5009e72a802708661a2c55887ab055624147478325014d00e60b7824b00ae06bc17786d705d2000417a8039001217b40768fed13e6091413c812b218a053a0b7c1230256015c17482f5048a092c0d7814b0f9a081c31691750611015e1258007035e000409185f28073092c000801d014a04ac01c80e304960ba42d488d480730074177824b048a1b5c17482f5035e00044f9803900ae17b413c80e3029f24143d5852b029e05cc0f18cf481c70bd4862405796d62a3c046836d0a3e33a47d58cf080730074177824b000e091436b82e905ea06bc000816f09fe061c86285a3023a2dac547808d01aa147c6c440078256001a004c80f16d5001e17a82e905de1b5c00580570072000412580070b4620a425185ec800f00e4122800703aa00245b585a92162038c46382fa81c72a3c046836d0a3e348202bc0e300ad035e2cf82ef05ea003434a80670685015e02b843b04960914174800703aa002c36b82ef05ea000486285a31052035c2f686c3209e175c53c825e81af431400381d5001206e453c80d70559015e125800100ae0bd422041b996d60db40e141a1800205d61f683a1072505b622784d682d70074021415f85fa006a0a5c5a905f503b6076856c821307ec49040ff85c230e2076c27b05ae187a06dc39d073e13348bf40d586aa010a067c53506fd032640b81ff082e38c2062c0fd1b51023e1bb865309be160440a4089803a2f8202fc0ed1849016e17282f305de0b3400e800100b60ee402f808913062614138897c81133fec57b85031551017e4bf8aa102ea2b3202dc2e505e60bbc166801d034a000402d905b08d6017c04489b1133a26cc28f86470fd61ecc4ae408980be069402d905b08d63fb4041800105ca0bcc177801d0112022c5c385fb00ba147c16680cd0df21f94435823f17e60b14197408b80ba00da044cbf500ba0684042c2430955017e0d2805b20b611ac7f6808302760b9417982ef059a0074000836f00be021402e80890156288435d8c6b021e40ea044c05b02760e42042c19d034a416c235836f1fda020c09d801d0e021d7437e808500ba115c06485f9015613945cf4085833a1c043ac87e50e821b041fc85cd054a09741588177019d017e4ee899f0d82147c00a87e10fda1cfc3af822506c6277c0b68cb91f61016e17282cd003a00041e7805b0d82017c04287590fca3fec4cf851f002902160fc835d063a269a02fc05b079e0b340ce87010eb21c6428f805d03d9016e1e782e505de0b34000805f00b601744ce405b800200742fd805d1362268c409851f011e016c35f8c71011626240b6816b0fd61f843f187b30e7e1d1c39484a902120acc158846b038a098c0428853136a2a543248777060e020c0dc8553043102160d2800104621b2c06d91eb01aa02e40b380890795017e1e782e505de0b3400e81a500020fa44d88b870a3e17ec02f81eb0e3a1c5c38d86fd0e7e1fa406690f70c4208fc041825d0b9a438425f405f879e0bbc00e82e507d22e1c28f8bad000226c416681a5038a017c130810907f60f2c20783f680bf00741f482ef05ca2e1c47988f7000226c40af8401018a017c0e582cd079e147c042840d050a052c21185310e1e1c2407f8db6884722c41c8440f8c66134c1a84401803a0fa417782e5170e0f3c28f8bad000226c416681a50b62098c200863307ef017c0958d2a810b02141fb80cc87f71d1437e83fa881b147c0f6871d0e361d4c3f483b109d61882200c3f707f7) (ReplayFast.packedGroup 6 0xf620b7c5a90d0e0f4c08b803100c20294125909f0b5212c432986870482423459d8ca903aa00540b6c01b0939045e0b682e50b52443c34385ad02de0f6c0b685e900c2045c0528241213e1b2c2a4800d03aa10ec1cf844c82df16a4343816d00c2045c87484b10ca21b2c39c829d050a16b4052821b0482083406e909f01b63d8c470846505ca075488e416d8b52443c3438061022e0294120909f21d2000c25886530d96152481c80c5061e1cd208bc5a9221e05b41cb80b90d9606940c6811682db16a48878687096201840e486510d9642342b581179ca6009a070c5a90ca612c2062c00705ed005600a8093800e1c5200ac0151799023e2d4808f0125005608b80c5059a000417682e5002a05b44b489bf13260664198843b137226ec2e980e082db005406282ed02da10ec07486c1181105b600a80c505ca0bb46048c0b16aa10ec84a8c00802b00546024117802a007460240c5818a18543608015000226dc60283db0876045a062c14b02da005480a825d181210fc524816f16b60b6c21f8a49018a30420b7c43f0b5244f45da82b9082a308a0b6c0010c0e26dc60486070c2205b41ed8440829704440a5416d8c0e1b043088001022f0d5c88d832901d2034a00acffb022e0d5c00082cd223600542d68607088615fc0498ffe822f045c0888ffb059a052e0118fb2822f045c253835722360f8c1b74117822e000c605857b06ae05b40a582db1fb6283413682f91ffd05b616680230c89052e16a8a1c822f000c253836f08d6045c237836e822f1ddc1f140e9803a2ffc1ab911b181230040ce83630eba1dd42d48f9b0b9a07d448a883517661fdc60140e18bf207ca069cc0b181226dc600887917fd03262708e48814716a482788c0813711bc60e8c1108e6308a04cc2cd1f79025e2d4805705e100be2388c4a805b00b480b8d78805b020c0168001232a402c04b84b304020fb41d080050b5e390c01783870db5025e04181671446010a037cdab01fa009a032c57d01a5008e0d2802300c2019404b818304f60444115806100ca025c04c806f0046125436b89348133069401186d1017a03b424a81110455025e026807100de008c04b824b11ae09040c0409780460b641078245030101be030806500de025c0d28fed0496008c018816708d618240748112812f01bc125832b034a008c01880610b520134194866f04ce0e2c2c1813b001222d48ba80db052e2562037c061001a025c019874b014601bc04c4097812e09140388031009a057a04cc4990b29025e2d48bc90062018402c8a8315ca2604056806113020ecc38a8ac0804700c404b807115ca025c0308071009a02642c992030596008c0188ffb051620ba04cc071009a025c9018099234a01340188023114d0266018804d012e01c40cf80232406016404d8ffb01321afc66e84a5238228643d88ac30ae631f406880ad14fd026604c809b1ff6085c5504023801a0124901809704a208cc09080e1006600c40b385a900c20a7c15380230941025e04b81a50b52018412087650306403c110803d0996240204bc061034a060c01882a7053e0a2c030821e80e30324018828b009a01c42d482fb0e2a0834128822f012e052c2ca407180e20324018828a80e3083403080711e7a41a2038c20d0e2a05b40308083012e00c402c8071022e044c00182cf131e00dc5b5411780c207240d5407182da0834030829f054e16fc03886a120e20fba038c003054e0a7c0b6803100c216a401181a5006600344088809024201c42208c730406045a0b6c20d006601843ed414b91ae0a4414f40c980921ed41068061029601241168f3d06e1025e10687790b522f22029d04507fa1102026d0510062018436883a100a6013424584930ca213f42d4838d032901360298031000601842d4804d0889014e013843d00621b4403083a100ca171c729403188761b548288061004e00c404b85a300ca171a018c3db096612dc828843b004e00c4090843f003a06dc2d4806107a605b464f81cd00a609043bc825f1e7a24d479d80c9040a0b0c230822f0cb1014e0138c9f0b5201840298f3d1e7609440da81810b2a20ac00d8081810236aa0b6c06100c900c6030849707ae00c20b4c031004d0596110825082bf2b04574923115c9053e4c0805d15a103c60c780f10315053617a81b6820b1924082412f89021c2a08fcd431dee0eb48f6411b803a082a089c289050e36a41468e1a821b000400682e705e60434089833500ae046c36880450a5e1dc208dc335000610fc25041138c5618d427b80c70a9247148df82fe821b000421f83a082071a6421785c681ff171c2b5842f02d903ce2e9802680d7149c09d806a81cf006c6d540b7816e0412018c0311b51037e0ce819912e900a60148dac81b740e41bb40d785c60d7a053c00d09220c0a04fcfd30dfe3d7a046c16902fd01b621680da80af015c000811f0b523214000805704de047c0d685a917820f9c80581b10d9a09543b0858f018603cc08e809716c1015e4fa91ba80ab19841324045801a0054026805523fe096c022891a80ab013400a83eb04fd013600a8fa101bd005600785a90d0e007c194800f000616b40268055072e3764327812b034a10f44a182ed029a039c28b828f002901560d285ad001e1b242d48103003e0ca402680550b46000c02b8511013e)) (q (ReplayFast.packedGroup 6 0x26035846b000e0b3400e81a500120bb405e86d105e604340768003007a185c09e863b087a153c2f6804a8013016c044809d003a0ca4035815b034a0024109839104020b94061858900c211ac00382cd043616b409f80531209022600e806b000e016c0ad832904a2030c1c8405b8012022402d801d04de0b94035846b000e0b342d6912d02562352044c03d0272007413780091286185c0d28fed0652160c1728221048240a44fb83050342134c2d7816280a7233c1b78906807701746874009800e3fdc004801d065200ec03583d50bf900ee4a18617001201ac2358007059a069402984c5016200ec2f6808880a7014c035846b003a002430b803b018a07b44a18007059a069404485ed061a0682044c01d0c11014e0d286171286134c0588009003a01ac2358007059a00ec2f686088013001c17b801d0652160c0358053007a185c00483d90a8e028c154405382220074194806b000e17f406180c100a608ac128405380d6018400e84410c22014a035c007003a1bac0b391eb00c204dc04480c70b5a01ac1158241043a026c0248c3d202e0a5c24e409ba3d602e4044801d05da16b40b3806100d60ca409b85830456026c12183d8813747ac05c801d0b5a059c030806b013a0ca409b8139079a08e2044c1670006059c0308007003a47ac09e82f7013609040a7808906c21c9c25487af0fca0e6c194809d01721bac16685ad0b5e078c2e68249047e0aec0f0424997aa0d3c5c0409b82ce018400e809a829f001c17b91eb026e059c04182cd003a3fec0a7805b04560ca411f8243868a110211fc01d00b60e6c0b391eb026e08ac04e81390172069400484cb09ba08e6095823e829f11a40a742258b5e0a4a0f1c1a505ca196a04dc5ad00d7001c035805b034a416c1b991eb027a026c722406b800e078c03591ea83c704ac0b38e471a1e078c10ec00300c9078e1d690171c7901d60f184d900ea08e20c6c18d033b0674137418d839e0874072826f0b5214b402b841d1216163c1278419096e165c805858f0186063400e87fb1251087621f826e8433087421541cf8b520ea20cec057036d06560e7841c805b00b471e410f817e1072063c2e5029501460288be080df40cc00f804316aa01bc0218b55064a2eca03ac19d021d00ae2f4822907a6018402b801f044e1b340e682ad005608644278195018e109403a822505c608f40ea4225883a1a241d44219803e0ab410d8061240a107421583a88057007c0e685e10bd20c2c10c83a50d9a12cc8878224805300ac0144229887601840ee4065802a0312000c00100c9034e00080d2829f000411440df8002053a046c00101bd00e60008038801b003404640458002011211fc00d107508e6000827281ab000406a4237800208da118c001053108ae00687f0844b0034226421f800219aa10cc00d09d1084e000866e84170034135420780022a2a102c0010795080e00683c883a700040e940a180020282100c00d07e507fe00085f283fb000446141f980021cea0f9c0010aa907be0008f3c83db003443641e38002166a0e6c001213d072e00683588153003405441c98002261a0e1c001131906f6000898a837300044e641b5800226e20d6c001136d06ae00089d4832700044b64189800227420c1c001139d060600089c682eb00044e4416f800227120aec00112e1056600089be826700044ca41178002279208ac00112e9043e0008972820700044b441018002278207dc00113c503c600089b281b700044b740998002260204bc00113ad025600089ca811700044ed40218042468417c40858002025a032c22d01960964171836506ce08e479980f080c316b4030809907b60802030c06500c2427c03280990916021404a80610d9616a400183a106520194874824101320034328852f02ea04542f484410076040c0fe8188810b1b2c00180610f6a025412080850ca205d408a8b3b018a18442204085812a0184125800301b6019404c846b0106022c07d82db04e60b7c5fa8085136503ee5b582e101f5022e04a80610496000c06d824100ca0264235808301162dac07d836f0d820eda07dc27316a202144c8408b812a018412580030742036c1208065013211ac04180fb04e6022c08789af136226cc28f810118e20a842fb84de821f0184041806501b6000c04a824b013211ac12080fb04e602145fa805d0a3e3462042c05d0109022e51f8a3d0116259a07dc36f01f6281c4b98a7100ba215a07dc36f0b360cc41ad875d0e1a3dac0ac813313b1036e0328061213e1ed42d480950482019400a800303aa092c0ef8905018a140400d40959262019604c815d00c219bc36580990b523da400f8061001a019404a809d060217f406d82990b46031c08780fb0651043e217913e81b70264032809d012a00341c083010bfa16a41cb8241003e1b2c73d832901820f5406d81d50d160052032c065000e019404c815b022e043c1c841178132056c0328251014a007c215832881b713e410940a584660e42032c09900c2072436585a91ed2007c0ad815d08d647fc12890170b0a2cec2b58065000602940a586e911ae141c15340a5988a0ebc8914099801a16a425880db0ca6045c052801f004647fc04c891b037a311449e40a58b52443c030909f014a05bc08b84b10ca2036c7b187b506522cec6548173901a) (ReplayFast.packedGroup 6 0xc00e8cc3087606c44068cf70cae020413b911b077a05a2018d195054e005e2d68329004600f400b804d198600c2026c3290daa150c1c283c0806300f41948f350d4206dc36a80230362203467b865700c1005e01e8329036e009400b8031041d005e01e8023167645e40128d0d002e037c00a8241009900f679a800300a201642c2878d0996130c2a3803d003a008c0588315070602042dd8064807b001c02c85851e6a01443c685470482089434c823b01760efc0c385ad007a01c406288ad01220412038cf3500b209042c280510f1a08ec0c38025007a01144f98593204e022201ec003007901660038f35000616a40b2405185ba014436b8365048a032c05c854304ae01e2028c031004a16a402882f700b201f4126845508be051c7be85b3087e19fc25740598062029412840518062094411982bd044a0f141c840319e6a00c2026c1d709720752012c0030b520bec79a820d1f4600940a383d10a960e440118b3a8063000c26a40238256013403880310046014405682bf006e24d402c8fff018d0166914801a80a3016401180430256013403880311b52033401b80510496066c574825f19062b82066c09f189230140c081e7187d027e1a38ffe80b304ac0668da900b2027c0268031004e105c20d8093006e2584103836f00963122066c023008604ac0268071006202b415f8f43006e24d4136802700363f64063c2e1189102b62288c96811f00dc6248181011e1b0480480ad093e057a047cc490cda0602044c865011d01a6077856880c3000c2d482210409000e001803303de436c00180238012008a009c59901ad000e2d6901700c2004c00380c700122ccc001868b093616bc140400380d2004c001802900120ab410681cd018e0b94179800700c2164c0448d191a2a3444299837d0a3e2532044c5a901123a3a034c0130012073415680c700060b9400385a901123a3c15688d90bb6086c01b8043222a0ce418f8068818f004c00182e500120ab40e680891209000e0668013000e000c17b901702520ab406386d507b610ec12083330d160872063c013019a0ab480b80c7000e018423184931c8a086c32a40cd8012004a063c061000617ba009c0030026405c59d85ad00c2020c06381b707b645e4345821e818f031c90190170b5a033488d868b1676033c06340cd8026405c59d8251045a16b406380cd002e033e2ab8baa819b16a41ef40c7855a004e80b80130496446c2d68b3b19521a2a009d0170482086c1068b3b1952033c2d085ab07a6403406680c7002603fc20940cf967632a410d820d019e2cec654801704820184408801503ad033e71d8da9018e106c71640cd892e031e01485a90b2638e471d8b091c5a38347158667019d03060ce820d06d502c68bc8ca1047502ae1a6809304a1027e04f8e2c814f0a14816409fa0a23432047cae515d621840fb8ab280f301e40c540898482075201bc089096600da044c08f17ba2f3401b843f17ca147c1f2805d003a010c28a80a701120f6c04f8bd8814f00dc21f8be5004e02c405387eb179a147c00e80ab00360f9402e808f17ba422c2e6868701ca343a053c08f17ba2f342fc80ab07ca017401b801d00861454386879d0ea61bf41d880d102ee10a42048411014d02c6013808f17ba2f345f285f90a3e02ac5d38037003a010c5f389390d6a32d406340ab979a00dc00e8043011e2f740558bdf01622f9c21f8be50a3e17e435a802712721124443861a816302ac5ef83e5179a017401b801d008601145f280270a3e11d42598653016240cc29680e51abd02ae0478037025e02ac5f18bcd006e0074021851507ca11747d68b150e220c9a055c08f006e009c36a81470cba03340d88bdd087e2f942fc810d021e2cec16680c10156396c5f3410f8cae227c40540ab8fda1c7c3f586fd179a00dc21f8be50a3e051c06683e500ba007402182cd07220b940f580ab127617d43888ac0821b04ac01840cd87ca2f3402e80371692033421f802717ca147c2e981310c41033601b843f1269029e0218515174e006c7eb408f887600de0ee8bcd07ca00dc0228be717c2067c053804320ca1ec42b9805d019a0344056808f1629029e01b800306521b4402281a50012052c0118211167633dc29b851708a6195a01bcbe107ca2f345f2805d06a6085c01b81dd015a2e0c58a808f008600240a5408f87ca021c1208ac081132f8c22e86bd008a2f92020c705195a1a4c020408190de223c259804302a2047a022c00f0d9210fc0228088801f10fc00781dc809311b42e281c0801f17742f182c7014e024c2d48049021e179400786290c7613f426f838316761094040816d00dd02062ee85e3058e13f4024863b014e1794007809307062cec21286510c52043c470811f011e2332024c63b009a471c21f800f0bca044427e86510ca6178c31485b502fe18ec08780270d9213bc21e84c7009245942b6811303a604341ca8080809301243b281950f220752087d1c70bba178c09282c7021d049633984fc822317742f181cb058e0ea2086c00f1ffe0d5c00d410585822412035c33700d503b6092802c818f0cb408240c180ae089a05cc17d031d02c62d484b080c705f403140a3841a235204ec1f10a4d026e33883fe811309bc48e406b84de140202dc1b5182205e45e7405380120da2025c51f2289))) (q (q (ReplayFast.packedGroup 6 0xcfc7234035829a12cc862805d029a00342f7802f014a0cfc3d4806d1c8d00be013800900a22d240db8035001201445a4814d00de358c006818d005e17bc5b5813305d2431403281a71e122bfc11e803e806b01bc0048051169205345b5802f0a32358c00685ef026601748628d65096604ac3528035008d01be015800900a22d240a68b6b005e1af4099800d1816285c0cb8fad160e08f406a808f1efd01460178133001200340c6835701164314032857516aa01741dd801d0106008c04e8e4680570074004401f808a24ac05e80f88033297c0d14011a38e4312006c4b30d9a007c02280110d0e089c34290330c9a00641e9802b0be2019c27b800d21ba08a406e81b100de0524345400d80221a1c3668685003240cc0068051010d00ae008868700321b343429033001a021c01580518136088403d8077072100660db800d00450046042800d810e004411387610abe159c024858f04321f1c0064011816e021c024858f04320114862900b0ace157c04481b70d9a076434483c3002200640f7820b0e7219c4054809300a205a205bc0b7008a40e404481b7010e007c10d822d0632055205bc6cd2072021c1108601087602da044c0572072021c3668089044208a430080b787ba0122044c087047a086c02b868707a640cc022801f01ce010c0348152810f02ac0439205002d021e36680870ca640cc05b8682810f005c04386cd011206dc02b86870a920114862904904fa01a43614087836e015c00f82ad008a43145488065056d01463c181411e15013e07e80508097012c043804e814300cc090812703fe0e6405040b789e6073c2c782028167083400b40b198161544048405f9816147c02f40af8446008a052c091015e02c416682e905ea2e4c612848f0bf6146c6d7861d014a1f8426d8b1e814b024405882f5184a146c07180af16be0294611801d149a08f4723833b15b502c605281b7184502be0529205184502b636c8190814b129c004409f85de0afa04cc51b02b1025610680aa8007000c059409380060652000c003000102460018c06811b000c0464039800600e202fc00300bd00fe001803e811f000c0a2408b80060cd2044c00306e9020600181d080fb000c457407980060c82038c00312a501b6001895080d7000c18940698006256a032c0031509018e001895e80c3000c517405980061502028c0030229013e0018100809b000c07d404b800629d2024c003075100ee0018b288063000c626402f80062da2012c00318a9008e001841c802f000c193401595f611dc08b400ba3b21b3c174856c8013000c0ee4007835603c404583f1046d00160ae83f101b5000e001843f002a000c1798007000a013c0118009180a005c01d4005802a001c01b82cd1ff60602001c003002a001c01b82cd0012010c28a809f000a46d41b187590eae1f943dd80490876034c0018015059a001c01b80090086027c0028515236a0d8c3ac87e50eae1eec024843b0062000c00a82cd000e00dc0048043013e001428a91b506c61d643f287570f7601241ed875d0dfa0094005802f0ba2012a024cc4918960ce405b8026800b000c00a8007006e0b340048043013e00141ed804d1809001600a80070012010c28a8023000600dc16683290876009c07e800506c601443ac87e5005e00c60ba816f0a3e389a017c015000e00dc00480430a2a0b340118329000a0d8c3ae86fd0876002c01781e7185100be00a8007006e00240218515059a0d8c3ae86fd02e1002e0b88c2c800b10ec34686c102ea30246168c4116d618942868b98800700540038037000a1b1c36091b502ea312400f83db004e010c6168023181210ec001805d18821ccc1bc4005802a001c01b85ad059a16a401783db003a008c021843b0a2a0d8c3ac87950062009c028800306f63cac1c19195000a1ccc00584c503ea107c203846b0756102a001c023003a16b41ed8003010201b4259804880a310ec00a8007006e03a40d64031802a001c01b82cd005e0074021851506c61d7437e83db1b560ce40188b32805f00540038037059a000c01781a51fda01645dd805105ca2d9c18d8daa80b30d241b7402f802a001c01b82cd005e0b947fd8051802a001c01b818118922e5c2fd8457180900be017804f18922d9c0798dba809f00540038247006d00be0278043002a001c01b82cd053a36ac00d833900d64664017404f9b56010c00a8007006e0b3400d848306622aac0704031812a00960b88c2e802f011424140158b5a005c0118b3b004a0ca428b832b07360afc00a8031009e30f400185a90482462416980eb02bd013e1e380030b52164c344804f074e223c42a8251076a08343b781b30f8235142708f4a8063005c011802506520e6c0b9801700462cec01283290a2e005419580030b5230f42d6824123120b4c06f402580460cac0db84b3096e00940138169025a018c24b4025887e330c79d40178b5a0094195802300621a2c0498017002a0f6c01b8b8b05aa22d2018c3cd002d009600b80250b060362012c01700620092026c03700863fec0c0805d011d009600b83db004a001c0af403187a2000c2d4839100d2088200bc0031e6a16a41108031059a005c012809915ba037c057800705e600dc3368ae8807b00b47218e071b5500c6194843f004600c459d917905ba0ca40db86d50b5a) (ReplayFast.packedGroup 6 0xbac013400b805e014403b85bf006e471c057800b004600941378221001e0bac00980330035003e012826f0442405c01b91c7015e10f400f802f00a201dc201800f07a603d434583e3007a008424681e4806f00bc15f802f00a20f4c0128039006301e471b4025805e0034012801d006e01441e9843f000a446c6058e371c560ce4038402f80ae244400040198032077a016c0a70225009e1a0802680570a14111803080530a140334023817e009a00fc119004d006e40280268033088c2c4400b8bce00ba004c22d004d001e0fd802680070b6c01b40018256000401f80028003000c00080070016004402283990012097c11886c28017001c0018001050a029400582e905ea0e6403d807e801702c419e8e4880130a1473d800b0bd9001e004800300020034052814d01220a141748011000e0ad419f89f30206287411e872d004d000e0298001059a000c0208005006e0a140768ffb003d000e0008285059a000c01b801b008a006200dc03700ea0244142805b00f2391c65d8310803321c400c400380020a1400688711c8e36ac21f8002803300ec3ac873d18160f8c57a836f0baa0a6c5244001805e04ac17780530002005c00c821b004610ac02440198036000601782f3000a04a409182e5002e008c05982cd038a000411987910722405c2a68029005602441118037005a01d47fd8079003201aa016c091001a10ec6058043005a0ce43ac87f30205006e00b8023044207ec00d8904805b00bc0168e491c1e00f40dd80f708b63902021c0910e821c640f4851b18362e4201ece47019200f2020c43f000900fe17a8004802b459400a403b86b61bcc0464039800a446a01ac23d004d00c689281350062403c8e3888b00a100c60d7876c804f008c8e38023037a011c0218197004e2c9c5958b210076146c0de804122be0b7c2e7802f0ec62cb2013cb19004605340024019a2ba3082003c0911c8e343c038803501310016004843b003200dc00b8023000a002400e800d0062015c01f8a3103f6088406e8019002e00c4004800d003a001401f859100ae008c01b8a3103f60884041813f04ea1c442038039059a4314003805d0776356c03e8026800f001c0c4403fa18a03b40958031803200dc00b8023000a002400e800d218a00c4518859102121c440fd80b5007200fc19c8c6318be2e8c63382d5236d00fe5368a6907c246dc537403980be0ce40314031a18a01a4723401980120074006801900be4814036800300a90066004904900120064012d205005d00660028009001a00445cc8ae90062310400c823d165500662bc82d102161e1c0e385ff0e8605843de877f022d0016004801d001a431428f80050032481401782df00b2009c2f78ebf025635946dd805d009d0066004816b0d7a001428f8009001a431400c81971f5a00e4902823d004a2cb201cc51f001243140088039004a00345754039813e001200cc0050a3e00248628011003248140068025039100660028009001a481411e80390386006421d8096803315e401782df003100e60028009240a00bc28f90c5007d009601f802e800b002400e8043218a00240118005004a00dc360851f003a00340cc806506720b844108143038a1d6c3de87a1009a07cc01c81b8809b0b841914025806e1b0428f801d001a0234170836310421d643ae81c50fca1bf4026817100c201bc0124061806e00e40308e46809b0b84006806f0099001601b86c10a3e002400e800d000a023402e82e106c601343ac87e500df041c0134005806e002400282cd003a2b1c2768042800b0024862805d087600dc00b80230a3e007400682e100de1bcc27681fd03e607ec388813f04ea10140c980051d7101be21d800d0eb21f940d18097020e060a032c51f00c9005600a805080cb4314723404780460e640554015a27201da009c7650f22008a008c20d0156083400b80150022185406090c50a3e0afc0958013056e405c0394015808e0054058404b85de00ba023c0110c2a431404880c10a3639da00ac00d0011004e00a8047059a004c0ef404780221854009820d002e011c72c90490881011e1068017045e011c1c882ef037e00bc2f680670011011e1068017045e06bc060820d1792011c03b83a300a100561178595030a05ec106812b002601dc14882c90d323dbc00b4011841a005c8e3820d002e0054095804b0022004c1068065120a085415687aa8097005400e82e90096004406080810145012e09580158026083404a801523fe012c03d811b03de0bac194842b18fa082425284d305062df4037404b815a00568628013224a077c86280c1002608340f782af0e46184c0258551002901ee02386dc80230834008801680cb030400980111d1d004e009806501820bea033c00d071d0196106822d0155004e1068065002e0bbc10680650026005c03d82f5005607e403381da80f7083403282e9002d01de14f8113005d019605980130142083415681a9008e203409a806507460a7a039c8db09ce0eb489a8c7e8027083400b80ab008e08d4119801280df0a8c786802e802701441b38365023a004c0174065a3fe46f40324047855a055c2598047055a04ec0378390808f0ab409d804700a2064434b8073062d01be05580c3065101962f78051852a0a9c01740478ca61b3c006826f0d020ab4118906c807f)) (q (ReplayFast.packedGroup 2 0xc12f40098006005a003cad90007022c004802f036e002400e800d000a001c0178002801300248628007005e0bac0058035005600b402840038006094c7154009a18a00240178cf7000e002c01a81af00560062005c00300610026017800700520142003c02f00a20f4c01b91c7015e002c0038009002a) (ReplayFast.packedGroup 1 0x440178009036e022c137800b000a4314001800700020b7c71b400b8012012c15f80088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27192 : (runProg 6 (evenMask 217) (s27192,get4 s27192 0) p27192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h74 h76 h82 h84 h88 h94 h100 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27192 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1065,(R (R Z5093 u38 38) u102 102),Z1065,Z1065⟩,⟨(R Z2131 u106 106),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,Z4320,Z244,Z244⟩,⟨Z1286,(R Z5317 u100 100),Z1286,Z1286⟩,⟨Z2377,(R (R Z6036 u18 18) u82 82),Z2377,Z2377⟩,⟨(R Z3225 u94 94),Z7304,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4554 u38 38) u100 100) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1456,(R (R Z5422 u38 38) u102 102),Z1456,Z1456⟩,⟨(R u113 Z2621 113),(R Z6744 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,Z7839,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4790 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1737 u38 38),(R Z5598 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z6913 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5120 u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2159 u44 44),(R Z5784 u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3095 u44 44),(R (R Z7218 u18 18) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z295 u102 102),Z4406,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5341,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6172 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7633 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4602 u38 38) u102 102),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1504,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1504,Z1504⟩,⟨Z2678,Z6776,Z2678,Z2678⟩,Z3517⟩,⟨⟨(R u15 Z768 15),Z4836,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),Z5648,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u88 Z2892 88),Z7035,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4170,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1212 88),Z5147,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R Z5805 u38 38) u102 102),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u108 Z3117 108),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4456,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1383,(R (R Z5364 u38 38) u102 102),Z1383,Z1383⟩,⟨(R u113 Z2525 113),(R (R Z6218 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R Z7688 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4660 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R (R Z5523 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2733 113),Z6842,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4868 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),(R (R Z5679 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),(R Z7067 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4277 u38 38) u102 102),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1247,(R Z5172 u106 106),Z1247,Z1247⟩,⟨Z2342,Z5860,Z2342,Z2342⟩,⟨Z3177,(R (R Z7264 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u88 Z393 88),Z4502,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u20 Z1412 20),(R (R Z5384 u38 38) u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2542 49),Z6697,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,Z7739,Z3319,Z3319⟩⟩,⟨⟨(R Z719 u74 74),Z4730,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1630 u24 24),(R (R (R Z5552 u38 38) u102 102) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2790,Z6880,Z2790,Z2790⟩,Z3620⟩,⟨⟨(R u20 Z979 20),Z4901,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2076 104),(R (R Z5721 u38 38) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2998,(R Z7134 u74 74),Z2998,Z2998⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3986,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1074,Z5103,Z1074,Z1074⟩,⟨Z2141,(R (R (R Z5759 u38 38) u100 100) u102 102),Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4356,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1291,Z5327,Z1291,Z1291⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6112 u74 74),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3229 u94 94),(R Z7350 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4568 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1490,Z5431,Z1490,Z1490⟩,⟨(R u113 Z2632 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z7852,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),Z4802,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5606,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u127 Z2847 127),Z6929,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4134,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),(R (R Z5129 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2212 u44 44),(R (R Z5790 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),(R (R Z7226 u18 18) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z299 u102 102),Z4420,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1341,Z5348,Z1341,Z1341⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6186 u18 18) u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R Z7641 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4610 u38 38) u102 102),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1508,(R (R Z5478 u38 38) u102 102),Z1508,Z1508⟩,⟨(R (R Z2696 u84 84) u100 100),Z6814,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3528⟩,⟨⟨(R u79 Z787 79),Z4848,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1822,(R Z5656 u106 106),Z1822,Z1822⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R (R Z7041 u18 18) u74 74) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4180,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1222 88),(R Z5153 u100 100),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2318,(R (R Z5812 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4466,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,Z5369,Z1392,Z1392⟩,⟨(R u113 Z2529 113),(R (R Z6226 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R Z7696 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,Z4692,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5533 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),Z6847,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3591⟩,⟨⟨(R u20 Z925 20),(R (R Z4874 u38 38) u102 102),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1989,Z5706,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R Z7112 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4282,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,(R Z5176 u106 106),Z1259,Z1259⟩,⟨Z2347,Z5869,Z2347,Z2347⟩,⟨Z3196,(R (R Z7279 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z406,(R Z4514 u100 100),Z406,Z406⟩,⟨(R u76 Z1426 76),(R (R Z5388 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2547 49),Z6715,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,Z7758,Z3326,Z3326⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4758 u100 100),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1655 u94 94),(R (R Z5556 u38 38) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2800 u102 102),(R Z6886 u74 74),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3637⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z5074,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5732 u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3009,(R Z7149 u74 74),Z3009,Z3009⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1085,(R Z5108 u106 106),Z1085,Z1085⟩,⟨Z2145,(R (R Z5770 u100 100) u106 106),Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R (R Z7192 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z275,Z4374,Z275,Z275⟩,⟨Z1298,(R (R Z5331 u38 38) u102 102),Z1298,Z1298⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6136 u74 74),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),Z7413,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4586 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1494 u94 94),(R Z5447 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2636 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3464⟩,⟨⟨(R u79 Z753 79),Z4815,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1773,(R Z5615 u100 100),Z1773,Z1773⟩,⟨Z2855,(R Z6989 u94 94),Z2855,Z2855⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1159 88),Z5136,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2219 108),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3108,(R (R Z7230 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z320 15),(R Z4430 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R Z5353 u100 100),Z1364,Z1364⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6194 u18 18) u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3263 127),Z7649,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4618 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,Z5509,Z1512,Z1512⟩,⟨Z2700,Z6826,Z2700,Z2700⟩,Z3542⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4855,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5662,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2912,(R (R (R Z7045 u18 18) u74 74) u82 82),Z2912,Z2912⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4260,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2328,(R (R Z5816 u38 38) u102 102),Z2328,Z2328⟩,⟨(R u127 Z3153 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4476 u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1396 20),(R (R (R Z5373 u38 38) u100 100) u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2533 113),(R Z6518 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z7720 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z689,Z4710,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5538,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2768,Z6854,Z2768,Z2768⟩,Z3603⟩,⟨⟨Z962,(R Z4887 u106 106),Z962,Z962⟩,⟨(R u104 Z2007 104),(R Z5713 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2978,(R (R Z7118 u74 74) u94 94),Z2978,Z2978⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4294,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1265,Z5188,Z1265,Z1265⟩,⟨Z2352,(R (R Z5886 u18 18) u82 82),Z2352,Z2352⟩,⟨Z3208,(R (R Z7287 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z446 65),Z4530,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1433,(R Z5399 u106 106),Z1433,Z1433⟩,⟨(R u113 Z2570 113),Z6727,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3366,Z7767,Z3366,Z3366⟩⟩,⟨⟨(R u15 Z730 15),Z4763,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5568 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2804 u102 102),(R Z6898 u74 74),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3644⟩,⟨⟨Z1025,(R Z5078 u100 100),Z1025,Z1025⟩,⟨Z2084,(R Z5737 u106 106),Z2084,Z2084⟩,⟨(R Z3015 u106 106),(R Z7167 u74 74),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5115,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2155,(R Z5775 u100 100),Z2155,Z2155⟩,⟨Z3082,(R (R Z7200 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨Z285,(R (R Z4386 u38 38) u102 102),Z285,Z285⟩,⟨Z1307,Z5336,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6156 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7441 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1499,Z1499⟩,⟨Z2664,(R (R Z6761 u18 18) u82 82),Z2664,Z2664⟩,Z3510⟩,⟨⟨(R u15 Z761 15),Z4822,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R (R Z5623 u38 38) u102 102),Z1809,Z1809⟩,⟨(R (R Z2883 u24 24) u40 40),Z7006,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z4154 u38 38) u102 102),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1167,(R Z5141 u106 106),Z1167,Z1167⟩,⟨(R u108 Z2274 108),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3112,(R (R Z7236 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z335 79),Z4440,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,Z5359,Z1371,Z1371⟩,⟨(R u49 Z2511 49),(R (R Z6202 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z7675,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4632,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z5514 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2719 49),(R Z6836 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4861 u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1911,Z1911⟩,⟨(R u113 Z2940 113),(R (R (R Z7051 u18 18) u74 74) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3765⟩⟩,⟨⟨⟨Z141,Z4268,Z141,Z141⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5162 u38 38) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2338,(R Z5848 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4492,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u20 Z1403 20),(R Z5380 u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2537 113),Z6660,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),(R Z7730 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z695,Z4718,Z695,Z695⟩,⟨Z1622,(R Z5546 u100 100),Z1622,Z1622⟩,⟨(R Z2778 u38 38),Z6870,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3616⟩,⟨⟨(R Z966 u84 84),Z4894,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,(R (R Z5717 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2989,(R (R Z7127 u74 74) u94 94),Z2989,Z2989⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4306,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1277,Z5192,Z1277,Z1277⟩,⟨Z2360,(R Z5986 u94 94),Z2360,Z2360⟩,⟨Z3215,(R (R Z7291 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z452 65),Z4542,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,Z5414,Z1447,Z1447⟩,⟨(R Z2593 u82 82),(R (R Z6737 u74 74) u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3394,Z7793,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z741 15),Z4767,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5583,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3661⟩,⟨⟨Z1048,Z5084,Z1048,Z1048⟩,⟨Z2108,Z5750,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R (R Z7175 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,Z5094,Z1070,Z1070⟩,⟨(R Z2133 u106 106),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,(R (R Z4334 u38 38) u102 102),Z247,Z247⟩,⟨Z1287,(R (R Z5318 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2378,(R (R (R Z6102 u18 18) u74 74) u82 82),Z2378,Z2378⟩,⟨(R Z3226 u94 94),(R Z7321 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1465,(R Z5424 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2622 113),(R Z6745 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3415,Z7840,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z746 79),Z4795,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z5599 u38 38) u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2840 127),(R (R Z6914 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4126,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z5125,Z1129,Z1129⟩,⟨Z2189,(R Z5785 u100 100),Z2189,Z2189⟩,⟨(R Z3096 u44 44),(R (R Z7219 u18 18) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z296 u102 102),Z4408,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5342 u100 100),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6174 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7634 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4604 u38 38) u102 102),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1505,(R (R Z5475 u38 38) u102 102),Z1505,Z1505⟩,⟨Z2684,(R Z6782 u94 94),Z2684,Z2684⟩,Z3521⟩,⟨⟨(R Z784 u12 12),Z4838,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1815 u100 100),Z5652,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R (R Z7037 u18 18) u74 74) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4174,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1216 88),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2295,(R (R Z5807 u38 38) u102 102),Z2295,Z2295⟩,⟨Z3119,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z346 79),Z4458,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,Z5365,Z1388,Z1388⟩,⟨(R u113 Z2526 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R Z7691 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4674,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1525,Z5528,Z1525,Z1525⟩,⟨(R u113 Z2738 113),Z6844,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5689 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),(R (R Z7071 u74 74) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4278 u38 38) u102 102),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1248,(R Z5173 u106 106),Z1248,Z1248⟩,⟨Z2343,Z5862,Z2343,Z2343⟩,⟨Z3190,(R (R Z7266 u18 18) u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4506,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1421,(R (R Z5385 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u49 Z2543 49),Z6700,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z7740,Z3320,Z3320⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4754,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R Z1631 u24 24),(R (R Z5553 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2792,Z6881,Z2792,Z2792⟩,Z3632⟩,⟨⟨(R u20 Z980 20),Z4902,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z5722 u38 38) u102 102),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z3002,(R Z7136 u74 74),Z3002,Z3002⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1075,Z5104,Z1075,Z1075⟩,⟨Z2142,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4360,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1292,Z5328,Z1292,Z1292⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6120 u74 74),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),Z7356,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4572 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R (R Z5434 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2633 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3452⟩,⟨⟨(R u79 Z750 79),(R (R Z4804 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5608 u38 38) u100 100) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2849 127),(R Z6935 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4136,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R Z5131 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2214 u44 44),(R (R Z5791 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3101,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3101,Z3101⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨Z1343,Z5350,Z1343,Z1343⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6188 u18 18) u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3259 127),Z7643,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4612 u38 38) u102 102),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1509,(R (R Z5479 u38 38) u102 102),Z1509,Z1509⟩,⟨(R (R Z2697 u84 84) u100 100),Z6815,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3531⟩,⟨⟨(R u79 Z788 79),(R (R Z4850 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R u88 Z2903 88),(R (R (R (R Z7042 u18 18) u74 74) u82 82) u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4182,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1223 88),(R Z5155 u100 100),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2319,(R (R Z5813 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4468,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1393,Z5370,Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R (R Z6228 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R Z7702 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,Z4694,Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5535 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),Z6848,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3593⟩,⟨⟨(R u20 Z926 20),(R (R Z4875 u38 38) u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2002 u40 40),Z5707,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,(R Z7114 u74 74),Z2961,Z2961⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4286 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1260,(R Z5177 u106 106),Z1260,Z1260⟩,⟨Z2348,Z5871,Z2348,Z2348⟩,⟨Z3197,(R (R Z7280 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4518 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,(R (R Z5389 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2549 49),(R Z6720 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z7763,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4759 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5557 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2801,(R Z6889 u74 74),Z2801,Z2801⟩,Z3639⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5075,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5734 u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z3012 u106 106),(R Z7159 u74 74),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1086,Z5110,Z1086,Z1086⟩,⟨Z2146,(R (R Z5771 u100 100) u106 106),Z2146,Z2146⟩,⟨Z3068,(R (R Z7193 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z276,Z4376,Z276,Z276⟩,⟨Z1300,Z5332,Z1300,Z1300⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6140 u74 74),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3241 63),Z7415,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4588 u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1495 u94 94),Z5452,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2645,(R (R Z6755 u18 18) u82 82),Z2645,Z2645⟩,Z3465⟩,⟨⟨(R u79 Z754 79),(R Z4816 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,(R Z5616 u100 100),Z1788,Z1788⟩,⟨Z2859,Z6992,Z2859,Z2859⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1161 88),Z5137,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2223 108),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3109 108),(R (R Z7232 u18 18) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4432 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R (R Z5354 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R Z6196 u18 18) u82 82),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3264,Z7651,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4620 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,Z5510,Z1513,Z1513⟩,⟨(R u49 Z2706 49),(R Z6829 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3543⟩,⟨⟨(R u79 Z792 79),Z4857,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2920 49),(R (R (R Z7047 u18 18) u74 74) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4262,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5159 u38 38) u102 102),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2329,Z5824,Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R (R Z7253 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4478 u38 38) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1398,(R Z5374 u100 100),Z1398,Z1398⟩,⟨(R u113 Z2534 113),(R Z6522 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),(R Z7722 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z690,Z4712,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5541,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2771,Z6855,Z2771,Z2771⟩,Z3613⟩,⟨⟨Z963,(R Z4888 u106 106),Z963,Z963⟩,⟨(R u104 Z2009 104),(R Z5714 u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2981,(R (R Z7124 u74 74) u94 94),Z2981,Z2981⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4298,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1267,Z5189,Z1267,Z1267⟩,⟨Z2354,(R Z5960 u74 74),Z2354,Z2354⟩,⟨Z3209,(R (R Z7288 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z447 65),Z4537,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1436 76),(R Z5402 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2572 113),Z6728,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,Z7770,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z731 15),Z4764,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5569 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2805 u102 102),(R (R Z6901 u18 18) u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3654⟩,⟨⟨Z1031,(R (R Z5079 u38 38) u102 102),Z1031,Z1031⟩,⟨Z2090,Z5747,Z2090,Z2090⟩,⟨(R Z3016 u106 106),(R Z7169 u74 74),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1105 88),Z5116,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2156,(R Z5777 u100 100),Z2156,Z2156⟩,⟨(R Z3092 u44 44),(R (R Z7215 u18 18) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z287,(R (R Z4388 u38 38) u102 102),Z287,Z287⟩,⟨(R Z1314 u18 18),Z5337,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6158 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7485,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R (R Z5466 u100 100) u106 106),Z1501,Z1501⟩,⟨(R u20 Z2665 20),(R (R Z6762 u18 18) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3512⟩,⟨⟨(R u15 Z762 15),Z4825,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1810,(R Z5634 u106 106),Z1810,Z1810⟩,⟨(R (R Z2884 u24 24) u40 40),Z7024,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R (R Z4156 u38 38) u102 102),Z88,Z88⟩,⟨Z1181,Z5143,Z1181,Z1181⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3113 108),(R (R Z7237 u18 18) u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4450,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z5361,Z1375,Z1375⟩,⟨(R u49 Z2512 49),(R (R Z6204 u18 18) u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),Z7677,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4636,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,Z5517,Z1517,Z1517⟩,⟨(R u113 Z2727 113),(R Z6837 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4862 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R (R Z5676 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u113 Z2943 113),(R (R (R Z7052 u18 18) u74 74) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4270,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5163 u38 38) u102 102),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2339,(R Z5849 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R (R Z7261 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z390,Z4494,Z390,Z390⟩,⟨(R u20 Z1405 20),(R Z5381 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2538 113),Z6670,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3316,(R Z7731 u94 94),Z3316,Z3316⟩⟩,⟨⟨Z706,Z4720,Z706,Z706⟩,⟨(R Z1627 u24 24),(R Z5547 u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2781,Z6871,Z2781,Z2781⟩,Z3617⟩,⟨⟨(R Z967 u84 84),Z4896,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2064 104),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2990,(R Z7128 u74 74),Z2990,Z2990⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4310,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1282,Z5313,Z1282,Z1282⟩,⟨Z2361,Z6018,Z2361,Z2361⟩,⟨Z3217,(R (R Z7292 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R Z455 u74 74),Z4546,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1452,Z5417,Z1452,Z1452⟩,⟨Z2594,(R Z6738 u74 74),Z2594,Z2594⟩,⟨Z3395,Z7794,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),Z4785,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R u63 Z2824 63),(R (R Z6907 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3665⟩,⟨⟨Z1051,Z5086,Z1051,Z1051⟩,⟨Z2109,Z5752,Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3978,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1071,(R Z5095 u106 106),Z1071,Z1071⟩,⟨(R Z2134 u106 106),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z7184 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z259,(R (R Z4336 u38 38) u102 102),Z259,Z259⟩,⟨Z1288,(R Z5320 u106 106),Z1288,Z1288⟩,⟨Z2384,(R (R (R Z6104 u18 18) u74 74) u82 82),Z2384,Z2384⟩,⟨(R Z3227 u94 94),Z7329,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z484,(R (R Z4562 u100 100) u106 106),Z484,Z484⟩,⟨Z1470,Z5427,Z1470,Z1470⟩,⟨(R u113 Z2623 113),(R Z6747 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,Z7841,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),Z4797,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5601 u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2841 127),(R (R Z6915 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3683⟩⟩,⟨⟨⟨Z35,Z4128,Z35,Z35⟩,⟨Z1141,Z5127,Z1141,Z1141⟩,⟨Z2204,(R Z5788 u100 100),Z2204,Z2204⟩,⟨(R Z3097 u44 44),(R (R Z7224 u18 18) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z297 u102 102),Z4410,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z5343 u38 38) u102 102),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6182 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7639 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4606 u38 38) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1506,(R (R Z5476 u38 38) u102 102),Z1506,Z1506⟩,⟨(R Z2694 u100 100),Z6789,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3524⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4840 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1817,(R Z5653 u100 100),Z1817,Z1817⟩,⟨(R u88 Z2898 88),(R (R (R Z7038 u18 18) u74 74) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4176,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1217 88),(R (R Z5150 u100 100) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2300,(R (R Z5810 u38 38) u102 102),Z2300,Z2300⟩,⟨Z3124,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3124,Z3124⟩⟩,⟨⟨Z349,Z4460,Z349,Z349⟩,⟨Z1389,(R Z5366 u106 106),Z1389,Z1389⟩,⟨(R u113 Z2527 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R Z7693 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4676,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1526,Z5531,Z1526,Z1526⟩,⟨(R u113 Z2739 113),Z6845,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3578⟩,⟨⟨Z917,(R (R Z4870 u38 38) u102 102),Z917,Z917⟩,⟨Z1923,(R Z5692 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R (R Z7107 u74 74) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4279 u38 38) u102 102),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1251,(R Z5174 u106 106),Z1251,Z1251⟩,⟨Z2344,Z5866,Z2344,Z2344⟩,⟨Z3194,(R (R Z7269 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4510,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u76 Z1423 76),(R (R Z5386 u38 38) u102 102),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2544 49),(R Z6713 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z7755,Z3324,Z3324⟩⟩,⟨⟨(R Z721 u94 94),Z4756,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u88 Z1649 88),(R (R Z5554 u38 38) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2794,Z6882,Z2794,Z2794⟩,Z3633⟩,⟨⟨(R u20 Z990 20),Z4903,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z5723 u38 38) u102 102),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z3004,(R Z7139 u74 74),Z3004,Z3004⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z5105 u100 100),Z1076,Z1076⟩,⟨Z2143,(R (R Z5768 u100 100) u106 106),Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4370,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1294,Z5329,Z1294,Z1294⟩,⟨(R Z2397 u106 106),(R (R Z6128 u74 74) u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3234 63),Z7361,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4574 u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1492,Z5443,Z1492,Z1492⟩,⟨(R u113 Z2634 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3456⟩,⟨⟨(R u79 Z751 79),Z4812,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R (R Z5610 u100 100) u106 106),Z1765,Z1765⟩,⟨(R u127 Z2850 127),(R Z6971 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4138,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1156 88),Z5134,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2217 108),(R (R Z5794 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,(R (R Z7228 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z308 15),Z4424,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,Z5351,Z1356,Z1356⟩,⟨(R Z2477 u44 44),(R (R (R Z6190 u18 18) u82 82) u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3260 127),Z7646,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z4614 u38 38) u102 102),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1510,(R (R Z5480 u38 38) u102 102),Z1510,Z1510⟩,⟨(R (R Z2698 u84 84) u100 100),Z6819,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3536⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4852 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1834,Z5659,Z1834,Z1834⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R (R Z7043 u18 18) u74 74) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4186,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1224 88),(R Z5156 u100 100),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2326,(R (R Z5814 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R (R Z7248 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4470,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1394,Z5371,Z1394,Z1394⟩,⟨(R u113 Z2531 113),(R (R Z6230 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),(R Z7711 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z683,Z4696,Z683,Z683⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5536,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2750,Z6850,Z2750,Z2750⟩,Z3595⟩,⟨⟨Z960,Z4882,Z960,Z960⟩,⟨(R u104 Z2004 104),(R (R (R Z5708 u38 38) u100 100) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2965,(R Z7115 u74 74),Z2965,Z2965⟩,Z3829⟩⟩,⟨⟨⟨Z218,(R Z4288 u106 106),Z218,Z218⟩,⟨Z1262,Z5181,Z1262,Z1262⟩,⟨Z2349,Z5872,Z2349,Z2349⟩,⟨Z3200,(R (R Z7281 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4520 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1430 76),(R Z5390 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2568 113),Z6721,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,Z7765,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z727 15),(R Z4761 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5558 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2802 u102 102),(R (R Z6890 u74 74) u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3641⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5076,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5735 u106 106),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z3013,(R Z7160 u74 74),Z3013,Z3013⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4014 u38 38) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,Z5111,Z1096,Z1096⟩,⟨Z2153,(R (R Z5772 u100 100) u106 106),Z2153,Z2153⟩,⟨Z3071,(R (R Z7198 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z281,Z4378,Z281,Z281⟩,⟨Z1301,(R Z5333 u106 106),Z1301,Z1301⟩,⟨Z2401,(R Z6148 u74 74),Z2401,Z2401⟩,⟨(R u63 Z3247 63),Z7417,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4592 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),(R (R Z5455 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2647,(R (R Z6756 u18 18) u82 82),Z2647,Z2647⟩,Z3473⟩,⟨⟨(R u79 Z757 79),(R (R Z4817 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1789,Z1789⟩,⟨(R Z2880 u40 40),Z6997,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4150 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),(R Z5138 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2224 108),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3110,(R (R Z7234 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4434 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R Z5356 u106 106),Z1369,Z1369⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z6198 u18 18) u82 82),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3265 63),Z7657,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4624 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R Z5511 u100 100),Z1514,Z1514⟩,⟨(R u49 Z2707 49),(R Z6830 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩,⟨⟨(R u79 Z793 79),Z4858,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),(R Z5668 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),(R (R (R Z7049 u18 18) u74 74) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4264,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5160 u38 38) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2330,Z5836,Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z380,(R (R Z4480 u38 38) u102 102),Z380,Z380⟩,⟨(R u20 Z1399 20),(R (R Z5375 u100 100) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2535 113),(R Z6530 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),(R Z7727 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z691,Z4714,Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5542 u38 38) u100 100) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2775,Z6859,Z2775,Z2775⟩,Z3614⟩,⟨⟨(R Z964 u84 84),Z4892,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5715 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2984,(R (R Z7125 u74 74) u94 94),Z2984,Z2984⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4300,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1268,Z5190,Z1268,Z1268⟩,⟨Z2355,(R (R Z5962 u18 18) u82 82),Z2355,Z2355⟩,⟨Z3211,(R (R Z7289 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z449 65),Z4538,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1439 76),Z5411,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2573 113),(R (R (R Z6731 u18 18) u74 74) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,Z7783,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z4765,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5571 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R (R Z6902 u18 18) u82 82),Z2806,Z2806⟩,Z3658⟩,⟨⟨Z1032,(R Z5081 u106 106),Z1032,Z1032⟩,⟨Z2104,Z5748,Z2104,Z2104⟩,⟨(R Z3017 u106 106),(R Z7171 u74 74),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4038,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1106 88),(R Z5117 u100 100),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2157 u44 44),(R Z5779 u100 100),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3093,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z290,Z4400,Z290,Z290⟩,⟨Z1318,Z5339,Z1318,Z1318⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6168 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7585 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4598 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,(R Z5469 u100 100),Z1502,Z1502⟩,⟨(R u20 Z2666 20),(R (R Z6763 u18 18) u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3514⟩,⟨⟨(R u15 Z766 15),Z4827,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),(R Z5636 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7031,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4162 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1210 88),Z5144,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5802 u38 38) u102 102),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3115,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z341 79),Z4452,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,Z5362,Z1376,Z1376⟩,⟨(R u49 Z2518 49),(R (R Z6210 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7684,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4640,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,Z5521,Z1518,Z1518⟩,⟨(R u113 Z2731 113),Z6839,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4864 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z5677 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),(R Z7058 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4274 u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1235,(R (R Z5164 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2340,(R Z5851 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3166 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4498,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1407,(R (R Z5382 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u113 Z2540 113),Z6672,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z7735,Z3317,Z3317⟩⟩,⟨⟨Z712,Z4724,Z712,Z712⟩,⟨(R Z1628 u24 24),(R Z5548 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2783,Z6873,Z2783,Z2783⟩,Z3618⟩,⟨⟨Z969,Z4899,Z969,Z969⟩,⟨(R u104 Z2065 104),(R (R Z5719 u38 38) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2992,(R Z7131 u74 74),Z2992,Z2992⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4312,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1283,Z5315,Z1283,Z1283⟩,⟨Z2364,(R Z6032 u74 74),Z2364,Z2364⟩,⟨Z3220,Z7294,Z3220,Z3220⟩⟩,⟨⟨Z478,Z4550,Z478,Z478⟩,⟨Z1453,Z5419,Z1453,Z1453⟩,⟨(R u49 Z2597 49),(R Z6739 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z7814,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),Z4786,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1735 u38 38),(R (R Z5589 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z6908 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3666⟩,⟨⟨Z1053,Z5087,Z1053,Z1053⟩,⟨Z2122,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2122,Z2122⟩,⟨(R u63 Z3036 63),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3980,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1072,Z5098,Z1072,Z1072⟩,⟨Z2135,(R (R (R Z5758 u38 38) u100 100) u102 102),Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z261,Z4340,Z261,Z261⟩,⟨Z1289,Z5323,Z1289,Z1289⟩,⟨Z2390,(R Z6108 u74 74),Z2390,Z2390⟩,⟨(R Z3228 u94 94),(R Z7349 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z512,(R (R Z4564 u100 100) u106 106),Z512,Z512⟩,⟨Z1471,Z5430,Z1471,Z1471⟩,⟨(R u113 Z2624 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z7850,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),Z4798,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5604,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z6916 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4132,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1145,(R Z5128 u100 100),Z1145,Z1145⟩,⟨(R Z2210 u44 44),(R (R (R Z5789 u38 38) u102 102) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3099,(R (R Z7225 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R Z298 u102 102),Z4418,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z5345 u106 106),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2454,(R (R Z6184 u18 18) u82 82),Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R Z7640 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4608 u38 38) u102 102),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1507,(R (R Z5477 u38 38) u102 102),Z1507,Z1507⟩,⟨(R Z2695 u84 84),Z6790,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3527⟩,⟨⟨(R u79 Z786 79),Z4845,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1821,(R (R Z5654 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u88 Z2900 88),(R (R (R Z7040 u18 18) u74 74) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4178,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1218 88),(R Z5152 u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2303,(R (R Z5811 u38 38) u102 102),Z2303,Z2303⟩,⟨(R u63 Z3127 63),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,Z4462,Z353,Z353⟩,⟨Z1390,Z5368,Z1390,Z1390⟩,⟨(R u113 Z2528 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R Z7694 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4680,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5532 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),Z6846,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3589⟩,⟨⟨(R u20 Z922 20),(R (R Z4872 u38 38) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1977,Z5704,Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z7108 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4280 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,(R Z5175 u106 106),Z1254,Z1254⟩,⟨Z2345,Z5868,Z2345,Z2345⟩,⟨Z3195,(R (R Z7271 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4512,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1424,(R (R Z5387 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u49 Z2546 49),(R (R Z6714 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z7756,Z3325,Z3325⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4757,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u88 Z1650 88),(R (R Z5555 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2797,(R (R (R Z6884 u18 18) u74 74) u82 82),Z2797,Z2797⟩,Z3635⟩,⟨⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z5073,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5724 u38 38) u102 102),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z3006,(R Z7142 u74 74),Z3006,Z3006⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1084,(R (R Z5106 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2144,(R (R Z5769 u100 100) u106 106),Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4372,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1295,(R Z5330 u100 100),Z1295,Z1295⟩,⟨(R Z2398 u102 102),(R Z6132 u74 74),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3237 63),Z7387,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4576 u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1493,(R (R Z5445 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2635 113),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3460⟩,⟨⟨(R u79 Z752 79),Z4813,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1770,(R Z5613 u100 100),Z1770,Z1770⟩,⟨(R u127 Z2852 127),Z6978,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4140,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),Z5135,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2218 108),(R (R Z5795 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3107 108),(R (R Z7229 u18 18) u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4426,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1363,Z5352,Z1363,Z1363⟩,⟨(R Z2478 u40 40),(R (R (R Z6192 u18 18) u82 82) u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z7648,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,(R (R Z4616 u38 38) u102 102),Z618,Z618⟩,⟨Z1511,(R Z5493 u106 106),Z1511,Z1511⟩,⟨(R (R Z2699 u84 84) u100 100),Z6820,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3539⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4854,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5661,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R (R Z7044 u18 18) u74 74) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4258,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1228 88),(R (R Z5157 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2327,(R (R Z5815 u38 38) u102 102),Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4474 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1395,Z5372,Z1395,Z1395⟩,⟨(R u113 Z2532 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),(R Z7719 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z688,Z4708,Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5537,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2753,Z6852,Z2753,Z2753⟩,Z3601⟩,⟨⟨Z961,(R Z4883 u106 106),Z961,Z961⟩,⟨(R u104 Z2006 104),(R (R Z5710 u100 100) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2977,(R Z7117 u74 74),Z2977,Z2977⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4290,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1264,Z5185,Z1264,Z1264⟩,⟨Z2351,(R Z5882 u74 74),Z2351,Z2351⟩,⟨Z3201,(R (R Z7282 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z426 1),(R Z4526 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1432 76),Z5393,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2569 113),Z6722,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,Z7766,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),Z4762,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2803 u102 102),(R Z6891 u74 74),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3642⟩,⟨⟨Z1023,Z5077,Z1023,Z1023⟩,⟨Z2083,(R Z5736 u106 106),Z2083,Z2083⟩,⟨(R Z3014 u106 106),(R Z7162 u74 74),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4016 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1100 u24 24),Z5114,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2154,(R (R Z5773 u100 100) u106 106),Z2154,Z2154⟩,⟨Z3073,(R (R Z7199 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨Z284,(R Z4384 u100 100),Z284,Z284⟩,⟨Z1304,Z5334,Z1304,Z1304⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6154 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z7419,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),(R Z5457 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2655,(R (R Z6760 u18 18) u82 82),Z2655,Z2655⟩,Z3508⟩,⟨⟨(R u15 Z760 15),(R Z4819 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R (R Z5621 u38 38) u102 102),Z1808,Z1808⟩,⟨(R (R Z2882 u24 24) u40 40),Z6998,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4152 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1165 88),(R (R Z5139 u38 38) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2241,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2241,Z2241⟩,⟨(R u108 Z3111 108),(R (R Z7235 u18 18) u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4436 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,Z5358,Z1370,Z1370⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z6200 u18 18) u82 82),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3266 63),Z7674,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4628,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,(R (R Z5512 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u49 Z2712 49),(R Z6835 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3557⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),(R Z5671 u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),(R (R (R Z7050 u18 18) u74 74) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3764⟩⟩,⟨⟨⟨Z139,Z4266,Z139,Z139⟩,⟨(R u88 Z1232 88),(R (R Z5161 u38 38) u102 102),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2331,(R Z5847 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R (R Z7255 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4486 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1401,(R Z5378 u100 100),Z1401,Z1401⟩,⟨(R u113 Z2536 113),Z6577,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R Z7729 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z694,Z4716,Z694,Z694⟩,⟨Z1606,(R (R Z5544 u100 100) u106 106),Z1606,Z1606⟩,⟨(R Z2776 u38 38),Z6860,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3615⟩,⟨⟨(R Z965 u84 84),Z4893,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2013 104),(R Z5716 u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2986,(R (R Z7126 u74 74) u94 94),Z2986,Z2986⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4302,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,Z5191,Z1274,Z1274⟩,⟨Z2358,(R (R Z5964 u18 18) u82 82),Z2358,Z2358⟩,⟨Z3214,(R (R Z7290 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z450 65),Z4539,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1442 u84 84),Z5413,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2575 113),(R Z6732 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,Z7791,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),Z4766,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5577,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),(R (R Z6905 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3660⟩,⟨⟨Z1046,Z5083,Z1046,Z1046⟩,⟨Z2107,Z5749,Z2107,Z2107⟩,⟨Z3018,(R (R Z7173 u18 18) u82 82),Z3018,Z3018⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1118 88),(R (R Z5118 u38 38) u102 102),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2158 u44 44),(R Z5783 u100 100),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3094 u44 44),(R (R Z7217 u18 18) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z294,Z4402,Z294,Z294⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z5340,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6170 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),Z7629,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4600 u38 38) u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1503,(R Z5472 u100 100),Z1503,Z1503⟩,⟨(R u20 Z2667 20),(R Z6768 u94 94),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3515⟩,⟨⟨(R u15 Z767 15),Z4834,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),Z5639,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u88 Z2889 88),Z7034,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4164 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1211 88),Z5146,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5803 u38 38) u102 102),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u108 Z3116 108),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4454,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R Z5363 u100 100),Z1382,Z1382⟩,⟨(R u49 Z2524 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),Z7686,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4654 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R Z5522 u100 100),Z1519,Z1519⟩,⟨(R u113 Z2732 113),Z6840,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4866 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),(R (R Z5678 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),(R Z7062 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4276 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1236,Z5166,Z1236,Z1236⟩,⟨Z2341,(R Z5852 u106 106),Z2341,Z2341⟩,⟨Z3175,(R (R Z7263 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u104 Z392 104),Z4500,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u20 Z1409 20),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2541,Z6690,Z2541,Z2541⟩,⟨Z3318,Z7737,Z3318,Z3318⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4726,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1629,(R Z5550 u100 100),Z1629,Z1629⟩,⟨Z2788,Z6878,Z2788,Z2788⟩,Z3619⟩,⟨⟨(R u20 Z978 20),Z4900,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z2066 104),(R (R Z5720 u38 38) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2995,(R Z7133 u74 74),Z2995,Z2995⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4316,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1285,Z5316,Z1285,Z1285⟩,⟨Z2367,(R (R Z6034 u18 18) u82 82),Z2367,Z2367⟩,⟨Z3224,(R Z7296 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4553 u38 38) u100 100) u102 102),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1455,(R Z5421 u100 100),Z1455,Z1455⟩,⟨(R u49 Z2598 49),(R Z6742 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,Z7837,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z744 79),Z4788,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1736,Z5596,Z1736,Z1736⟩,⟨(R u127 Z2834 127),(R (R Z6911 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3668⟩,⟨⟨Z1057,Z5090,Z1057,Z1057⟩,⟨(R Z2130 u106 106),(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27192 ok27192)
