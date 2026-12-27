import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s33898 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 972854492306014220) (lf 57349)) (node (lf 1315075282931302404) (lf 8855301925681393827856) (lf 8707809067571555745862) (lf 1315075282931302404)) (node (lf 7315628045) (lf 1117012567778066522) (lf 7315628045) (lf 7315628045)) (node (lf 7449731119) (lf 122609103093816) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 3342709) (lf 8707854076080038838292) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 109961632448540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 105015977697340) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440295481) (lf 990902975072010314) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1243008891726479364) (lf 837765199141748782) (lf 9002857875967457067046) (lf 1243008891726479364)) (node (lf 94905178124558541550600218) (lf 123151745450028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 891789698409218060) (lf 53332555767837) (lf 53332555767837)) (node (lf 9335178535360133824700) (lf 1098959680723648520) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914654638221) (lf 1008923977362178134) (lf 115455700910136) (lf 103914654638221)) (node (lf 11953940565910645915652) (lf 981894682412531770) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 909817291058266148) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 8707601870102859120652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3342675) (lf 9002749779680795328532) (lf 1335431)) (node (lf 12282290311) (lf 963849490866536464) (lf 9003002010946742485066) (lf 12282290311)) (node (lf 7584096335) (lf 8265123242996786741326) (lf 7584096335) (lf 7584096335)) (node (lf 140753663541484) (lf 103361073111100) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 24740957888517) (lf 3359103) (lf 9002776810074652622884) (lf 24740957888517)) (node (lf 11289920815357227327522) (lf 8043744272225569259548) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526426882133) (lf 105015306240008) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200461528) (lf 122609640210514) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5838921751) (lf 1135014320159031342) (lf 9002857878166480322602) (lf 5838921751)) (node (lf 68723570860077) (lf 7084369475098456277038) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520860) (lf 1099000914021089292) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 118753161838600) (lf 2056431) (lf 2056431))) (node (node (lf 516129) (lf 6715317483540607893520) (lf 882808888037507132) (lf 516129)) (node (lf 118210990497927) (lf 9298239979323086733370) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 105014500982822) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 9002776796880513089548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 945837291111645204) (lf 2483200005)) (node (lf 129205167022219) (lf 9298167898639304491024) (lf 1062970465587101788) (lf 129205167022219)) (node (lf 102158438020456222074355730) (lf 1117012562409111636) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306159701) (lf 990899676537126980) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 8707709969688055742500) (lf 9731956871)) (node (lf 12684927125) (lf 1116988373152940076) (lf 12684927125) (lf 12684927125)) (node (lf 16711885001) (lf 115455096930312) (lf 16711885001) (lf 16711885001)) (node (lf 9298289549712696230074) (lf 1062970465587028060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14496825494) (lf 107215269298240) (lf 8707709977384637136946) (lf 14496825494)) (node (lf 139101174472861) (lf 9150666020136072118318) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890961569) (lf 909808494965243924) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658034753) (lf 972888576092618760) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237135) (lf 109960826814480) (lf 990895279094595644) (lf 1237135)) (node (lf 6107553867) (lf 1080969471202066496) (lf 6107553867) (lf 6107553867)) (node (lf 7315742763) (lf 882810541734133802) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 7231970430594467725324) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 882786897804951572) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 8264961085922410414108) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 64327135158293) (lf 9298239994716249522262) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 1004418178912763974) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 963877533110681628) (lf 8707836070477622345764) (lf 1812111379)) (node (lf 135801968418983) (lf 1008911876090232876) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 860277698176778252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 76969572139016) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618171440365453450) (lf 963883583041880142) (lf 103361072824376) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 1116992771199762486) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925351) (lf 1099000914557960212) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075))) (node (node (lf 15100813469) (lf 7600878292670588829712) (lf 8117513256112264724548) (lf 15100813469)) (node (lf 614413) (lf 1080977173689270350) (lf 614413) (lf 614413)) (node (lf 68727060930605) (lf 1004411580500721714) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277117) (lf 7453376395475658784780) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548869) (lf 3162443) (lf 8707854071681992327180) (lf 548869)) (node (lf 10773348923200854310916) (lf 981894679593959440) (lf 1098987168515031110) (lf 10773348923200854310916)) (node (lf 131405532717255) (lf 1135030264822464608) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 134155384815672) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3424633) (lf 9003074038853966594068) (lf 11476787339)) (node (lf 12953444497) (lf 1080973872201596956) (lf 12953444497) (lf 12953444497)) (node (lf 119311441649815) (lf 120959097626716) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 122609103339594) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981046450943836164) (lf 927837191689322542) (lf 8707836071577133973542) (lf 10182981046450943836164)) (node (lf 138001394393259) (lf 1008923970718318636) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369941) (lf 945832893937762316) (lf 8389369941) (lf 8389369941)) (node (lf 1007735) (lf 882795691481792520) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 1008926176385433690) (lf 118754235842616) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 1135017069743407162) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 1004418176631062564) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 8117315066942334484492) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3424599) (lf 9002758786880050085908) (lf 1597579)) (node (lf 1360036) (lf 1116971880478834704) (lf 8117540285406610391122) (lf 1360036)) (node (lf 794641) (lf 9150593980134220103758) (lf 794641) (lf 794641)) (node (lf 7718199347) (lf 1099000917242314812) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720901) (lf 3473791) (lf 8707664933691781955620) (lf 86321394720901)) (node (lf 12282388627) (lf 8855419025868775440412) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346977364) (lf 103360468844552) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8389615707) (lf 1098993770618060882) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 963877534855512118) (lf 7969903260431649685546) (lf 1761431)) (node (lf 68723839311901) (lf 981894681607225390) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 860278798225293332) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 891816085010481160) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 7600761199080276983824) (lf 8707755018878469062716) (lf 778267)) (node (lf 7896134315035445444742) (lf 963880284305670208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 1004410480183771174) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 8707664920497642422284) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 1062930883168108564) (lf 11074117765)) (node (lf 1053944578863022218) (lf 109961632120860) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089988771729391762) (lf 1135030259721961556) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798484) (lf 122608700686404) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222791) (lf 1008913528579162128) (lf 8117450188125295378468) (lf 11745222791)) (node (lf 103366039732372) (lf 1080963973643681836) (lf 103366039732372) (lf 103366039732372)) (node (lf 104576584825608357357961242) (lf 120952655151112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 129755190755432) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 113263121031246) (lf 9002920932959310135346) (lf 3959660571)) (node (lf 516155) (lf 9150422830154240180278) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 972858889748545556) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050873) (lf 1098993765584617480) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826959) (lf 981863889644126224) (lf 1098981670956892220) (lf 1826959)) (node (lf 129207314800843) (lf 8855401031261475225664) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 909832139498405930) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 7969840193544191967244) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 9002902902068126203924) (lf 13356032135)) (node (lf 1433647) (lf 837755298235498524) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 9298167939321234718810) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 1004423676470984774) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 1098968476817358884) (lf 10134659219)) (node (lf 1107989974220161190) (lf 113263120072748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555817045) (lf 765688908842614796) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719037) (lf 909804095508938760) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 1080977173353726030) (lf 945863679390810168) (lf 51129237020685)) (node (lf 1597507) (lf 8855446061760190873654) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 1004400584444756004) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 9002677717688710758412) (lf 3285391) (lf 3285391))) (node (node (lf 15100813457) (lf 9297978747454954586128) (lf 8117540277710028996676) (lf 15100813457)) (node (lf 7315628107) (lf 119860189937748) (lf 7315628107) (lf 7315628107)) (node (lf 110016824881924623630630956) (lf 105015306682418) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440961) (lf 9002902897670079692812) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 9003074034455920082956) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 1135017066924834832) (lf 8707809069770579001418) (lf 30239724199943)) (node (lf 1071978770998051014) (lf 963883575726997582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 909832140706365500) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3219847) (lf 6936741473815424745508) (lf 13624500363)) (node (lf 1974417) (lf 8265069172313467502620) (lf 1974417) (lf 1974417)) (node (lf 135804116066455) (lf 122604941836296) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445145505848) (lf 1098989367538212938) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312403) (lf 963877534318641198) (lf 846770192461004842) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 1117012562409111596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983196) (lf 990868890211549196) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 974943) (lf 93462246801416) (lf 974943) (lf 974943))) (node (node (lf 8117288054694580748428) (lf 1080987066810892384) (lf 1062970465587003448) (lf 8117288054694580748428)) (node (lf 12027736550504854511682) (lf 8043744288718243676218) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 105014367158308) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 6936741460621285212172) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3211609) (lf 9002776801278559600660) (lf 1089541)) (node (lf 58827831877675) (lf 8855401004873196158992) (lf 9003002015344788996178) (lf 58827831877675)) (node (lf 1728595) (lf 9298276019115222040654) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 909834889686761540) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771571798154) (lf 878287698908119056) (lf 90166933258276) (lf 85771571798154)) (node (lf 133603213598867) (lf 9150593952646429409308) (lf 133603213598867) (lf 133603213598867)) (node (lf 136904298930391) (lf 122608700391432) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599019) (lf 118754235899992) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 1135014320695902262) (lf 9003001993354556440618) (lf 14429642887)) (node (lf 12953559227) (lf 1135017068938100782) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 122605479067668) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 990895278289027080) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319063) (lf 8264843985735028801552) (lf 8707773033276978577468) (lf 1319063)) (node (lf 119310502125765) (lf 1135017070146060352) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196226605860044900) (lf 1004421475300212774) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457325) (lf 891789696731381772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 7748479269057321205780) (lf 13221798021)) (node (lf 59926403964965) (lf 1116978477548273692) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972369477) (lf 8265123247394833252438) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549875) (lf 1098986074036666436) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187857) (lf 1134986279256612880) (lf 8707755005684329529380) (lf 1187857)) (node (lf 134153036398740) (lf 102260219002924) (lf 134153036398740) (lf 134153036398740)) (node (lf 121510733439131) (lf 129755190755336) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 134148204068959) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 123158725419104) (lf 9003001997752602951730) (lf 10537361547)) (node (lf 1564859) (lf 963880283634581558) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 105013293416468) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 134148204068872) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346525) (lf 1134986279256424464) (lf 9002902928456405270596) (lf 4362346525)) (node (lf 1053962173398212802) (lf 9298167925027583557696) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 1062954526829281322) (lf 16846250187) (lf 16846250187)) (node (lf 3211577) (lf 9002857861673805905932) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1188959098322862084) (lf 3441009) (lf 9002920916466635718676) (lf 1188959098322862084)) (node (lf 11142328850567594819598) (lf 9297996768450533867548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 9298240000213807661152) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 1062958370959122502) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 13423108140) (lf 882796790993584166) (lf 12013723795)) (node (lf 171528109367350) (lf 123158724870188) (lf 171528109367350) (lf 171528109367350)) (node (lf 6241869909) (lf 105012756152332) (lf 6241869909) (lf 6241869909)) (node (lf 139104664527069) (lf 1062926485121237000) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663780156267462668) (lf 119859854393428) (lf 1062957271447273528) (lf 85837127663780156267462668)) (node (lf 680003) (lf 900825491073138746) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 846766896274964516) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 6936714439023520940044) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 8264979093723850162192) (lf 8707854102468317904964) (lf 319523)) (node (lf 892997) (lf 138551887888468) (lf 892997) (lf 892997)) (node (lf 1135039063399416036) (lf 1098983324385181746) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3547567) (lf 909804097522712588) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 7231862348601457147924) (lf 1335429)) (node (lf 10847144912192639614982) (lf 8265069165716397735952) (lf 8707836091368343273546) (lf 10847144912192639614982)) (node (lf 8781650092016033906830) (lf 8043744299713359953998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 990896933999181884) (lf 7584194665) (lf 7584194665))) (node (node (lf 24740957888523) (lf 3441021) (lf 7969759141945038684196) (lf 24740957888523)) (node (lf 32439284424723) (lf 1008892084881096732) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061472918) (lf 90166329114632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200477940) (lf 990907373118521426) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10537312389) (lf 1080959579020197934) (lf 7453331375972059414570) (lf 10537312389)) (node (lf 35738222026797) (lf 1117024657037197356) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 122604942589964) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105583) (lf 1098976173398310920) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 1135030264486920288) (lf 1099008059235991608) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 8855446063959214129210) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 1062972118612672548) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 7969759128750899150860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 846758097833099284) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 8855419019271705673744) (lf 990910672257384536) (lf 90068884532267569981440010)) (node (lf 102158438020456222141603906) (lf 1117010363385823316) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 945863680263340100) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 109964250185744) (lf 7305757420083579682852) (lf 5301739535)) (node (lf 16443220147) (lf 9298275991627431346204) (lf 16443220147) (lf 16443220147)) (node (lf 16711885015) (lf 111063492804616) (lf 16711885015) (lf 16711885015)) (node (lf 16846315707) (lf 120959097700444) (lf 16846315707) (lf 16846315707))) (node (node (lf 10738647188) (lf 1008913531397734458) (lf 1098976173398360114) (lf 10738647188)) (node (lf 16980091067) (lf 8855401021365870575662) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 1004410478975811604) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 945863679390810120) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 783705503087034384) (lf 8117540273311982485564) (lf 1269911)) (node (lf 118760746303684) (lf 8855365002464456196160) (lf 118760746303684) (lf 118760746303684)) (node (lf 1621361844068098148) (lf 1098983323579875366) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3440943) (lf 990868890009927692) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 9002857866071852417044) (lf 2617319431)) (node (lf 33538124849165) (lf 8855220867485170778140) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045651) (lf 8855446079352376918102) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 909835982755938374) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956877) (lf 878301993364799516) (lf 8707773020082839044132) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 1135009369000722476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 134148203995144) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 1099008066416705644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 131954818703472) (lf 891816085010481208) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 927841584434233398) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 1062930883168428052) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 666609714423037964) (lf 17248952513) (lf 17248952513))) (node (node (lf 6510092321) (lf 8264925050528321617936) (lf 909834883848290372) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 113263120121934) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 8117450174931155845132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3178869) (lf 8707809040083765051412) (lf 1138699)) (node (lf 11745419407) (lf 8855301932278463594524) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 105013293342740) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 1099000917913403462) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 123151745122339) (lf 7969840207837843128358) (lf 14161436819)) (node (lf 1531963) (lf 1008919572671741996) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1004406080392364044) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131228) (lf 846758097832804360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386186381) (lf 138551552344148) (lf 972888576092618808) (lf 103914386186381)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 891817740586237988) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 7748371178268217606156) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 900825488254566416) (lf 9003074065242245660740) (lf 1368227)) (node (lf 892941) (lf 1117010368754810966) (lf 892941) (lf 892941)) (node (lf 138554573168868) (lf 107758515421240) (lf 138554573168868) (lf 138554573168868)) (node (lf 3293509) (lf 945832894541742092) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 8707836057283482812428) (lf 90117)) (node (lf 1315106069726666786) (lf 9298023783451228373008) (lf 8707854103567829532742) (lf 1315106069726666786)) (node (lf 1695823) (lf 1135026966287581274) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 122609640030264) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 3252619) (lf 9003001981259928535060) (lf 10403029131)) (node (lf 1581231) (lf 963880281889751068) (lf 1581231) (lf 1581231)) (node (lf 135804250415315) (lf 107764958093380) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 1004423676739420234) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182981046450943836164) (lf 864786796906020910) (lf 7748515307749944885286) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 131948912214060) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 1004411577950584844) (lf 8389402717) (lf 8389402717)) (node (lf 9445872510601273245884) (lf 765702099425329160) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506840682637) (lf 1080981571400237142) (lf 1062964968028782648) (lf 121506840682637)) (node (lf 125907571875973) (lf 1008916280176803898) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 1004413778584485924) (lf 7315693605) (lf 7315693605)) (node (lf 3195157) (lf 9002749775282748817420) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3391829) (lf 6936723450620822208532) (lf 1597575)) (node (lf 15503646887) (lf 981863889644453904) (lf 1062960569982451786) (lf 15503646887)) (node (lf 6510206993) (lf 9150566958536455831630) (lf 6510206993) (lf 6510206993)) (node (lf 1990771) (lf 1062954528037240892) (lf 1990771) (lf 1990771))) (node (node (lf 3020136461) (lf 3383707) (lf 7231925407792333471780) (lf 3020136461)) (node (lf 11289920813158002606098) (lf 8265105201110486532124) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769431) (lf 122607492284424) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 1062964973599031378) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 837769590745808950) (lf 7969876238833885413418) (lf 1237139)) (node (lf 68723570860061) (lf 8855274920576303972398) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297944732) (lf 860277698713649172) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 120952453529608) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 6862891436130552741904) (lf 8707746011679214305340) (lf 778273)) (node (lf 127008023109831) (lf 9298276008120105762874) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 122606687027238) (lf 16040911047) (lf 16040911047)) (node (lf 3260711) (lf 6936777489418304241676) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 972858889278521364) (lf 4630683653)) (node (lf 837765199679471754) (lf 9150666003643397701648) (lf 1098999263142936668) (lf 837765199679471754)) (node (lf 133605361377491) (lf 1135026961187029076) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 1004423676336767044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 1008885487810928656) (lf 7453367401470543560740) (lf 13892722831)) (node (lf 16443220133) (lf 109963377033260) (lf 16443220133) (lf 16443220133)) (node (lf 1117015867454570696) (lf 122609640030216) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2072701) (lf 1062972122370768988) (lf 2072701) (lf 2072701))) (node (node (lf 14496825492) (lf 1008913531800387648) (lf 8707746006181656166450) (lf 14496825492)) (node (lf 16980091037) (lf 9298239972726016966702) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474209) (lf 1004413777510744084) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657969249) (lf 111057654333448) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564823) (lf 927820693310373904) (lf 8707854098070271393852) (lf 1564823)) (node (lf 7181295691) (lf 1135012667535818816) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 882798991828877354) (lf 7181262891) (lf 7181262891)) (node (lf 3227955) (lf 7305757406889440149516) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 8707745989688981749780) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 8855256896282189807644) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51133264076869) (lf 9298276023513268551766) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 1004421477447696454) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 9002983975657512042532) (lf 3422724115)) (node (lf 135801968418967) (lf 1080969471201902636) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029609626) (lf 738667311078342668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 846753699786227720) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 981897981551394894) (lf 1062952873400696888) (lf 1286173)) (node (lf 12953559201) (lf 8043744286519220420662) (lf 12953559201) (lf 12953559201)) (node (lf 1990887) (lf 1004393987374891044) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 7748299120674179547148) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 819734302656217104) (lf 945863680867319876) (lf 1319057)) (node (lf 6241738821) (lf 1117005970708299854) (lf 6241738821) (lf 6241738821)) (node (lf 7584194605) (lf 909824987639660594) (lf 7584194605) (lf 7584194605)) (node (lf 3350935) (lf 8117459182130410602508) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3195211) (lf 9003001976861882023948) (lf 90119)) (node (lf 1351813) (lf 1008916277358231568) (lf 7969939306820854759498) (lf 1351813)) (node (lf 113813078204559) (lf 1117024662405972080) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 882810542942093372) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3449251) (lf 8707610890496253411364) (lf 13624270987)) (node (lf 16174669969) (lf 1117002669220626460) (lf 16174669969) (lf 16174669969)) (node (lf 135804250415255) (lf 129755190755423) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950943320) (lf 1062960575552520266) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1243039678521843716) (lf 927848737299611694) (lf 9003001991155533185062) (lf 1243039678521843716)) (node (lf 138001260109979) (lf 1080981565829988396) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241820701) (lf 1004418175020449804) (lf 6241820701) (lf 6241820701)) (node (lf 1007727) (lf 990882084149297160) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 1080983770423492698) (lf 1062968266563715128) (lf 121508719730837)) (node (lf 1026930679425286276) (lf 8265069188806141919290) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 990896932388569124) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 8707610877302113878028) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3490135) (lf 765693304271880212) (lf 1335443)) (node (lf 1400875) (lf 1134986279256752144) (lf 8707836095766389784658) (lf 1400875)) (node (lf 925713) (lf 9298167932724164952142) (lf 925713) (lf 925713)) (node (lf 16577896691) (lf 891820491177246788) (lf 16577896691) (lf 16577896691))) (node (node (lf 702640716170477700) (lf 3506559) (lf 9002812838871671652388) (lf 702640716170477700)) (node (lf 16308953267) (lf 9150566931048665137180) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248956297302) (lf 122608163454984) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615675) (lf 1098993765584724050) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 981891933365026870) (lf 909820590197129258) (lf 12282159251)) (node (lf 68723570745373) (lf 1008916279371497518) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 1004393986301149204) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 909830483788398600) (lf 2023615) (lf 2023615))) (node (node (lf 516111) (lf 702640712344371216) (lf 7969903270327254335548) (lf 516111)) (node (lf 8486430125394151096454) (lf 1008916280579457088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 1004411579695415334) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 9002812825677532119052) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 1098959680723943444) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 85767544471580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 1117024657037197396) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936103172250566740) (lf 1062957277017636932) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 882795693897973796) (lf 13892706439)) (node (lf 134153036513444) (lf 864793387331960876) (lf 134153036513444) (lf 134153036513444)) (node (lf 104576584825608357357895706) (lf 122610311200776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 129749620686943) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 13423370324) (lf 8707809056576439468082) (lf 6107144219)) (node (lf 516151) (lf 8265006136212335362102) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 1004421474092253204) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 1062968266563715080) (lf 17249050865) (lf 17249050865))) (node (node (lf 8191210140627507527822) (lf 1008885487811002384) (lf 9003074060844199149628) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 9298140903429819285568) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 909820589593149482) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 8117414146134136815628) (lf 3424567) (lf 3424567)))) (node (node (node (lf 891803995751956615) (lf 3244397) (lf 7748542319452104507412) (lf 891803995751956615)) (node (lf 11142112669538808283150) (lf 8264979100320919928860) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610133) (lf 9298239996915272777818) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 108864469794886) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 95668450738220) (lf 9003074047650059616292) (lf 10403094675)) (node (lf 1107989974220161174) (lf 13422460972) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321755) (lf 1004396184787566604) (lf 6510321755) (lf 6510321755)) (node (lf 141304224653533) (lf 945832893064773640) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85835946946058649289785356) (lf 1117005970372755534) (lf 972885277557686328) (lf 85835946946058649289785356)) (node (lf 565315) (lf 9150593966940080570422) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 105014366765092) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 6272631652368769122316) (lf 3293443) (lf 3293443))) (node (node (lf 15101075617) (lf 7084387473004291375120) (lf 8707836088069808390212) (lf 15101075617)) (node (lf 6241738765) (lf 123158724870228) (lf 6241738765) (lf 6241738765)) (node (lf 139104396091627) (lf 122607492726834) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473729) (lf 7748542315054057996300) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3260753) (lf 6272631656766815633428) (lf 1106053)) (node (lf 56628540203047) (lf 927820693713305616) (lf 9002956974950468698186) (lf 56628540203047)) (node (lf 999912930287337614) (lf 981897974504915022) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 909830485197799484) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7231889378995314442276) (lf 7453250302387237781643)) (node (lf 16174817425) (lf 8855364982673246896156) (lf 16174817425) (lf 16174817425)) (node (lf 9076798002144061571270) (lf 81370235961352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554777) (lf 1099000918181838922) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537312389) (lf 981891932828155950) (lf 972870983906426922) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 1080987063388209196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 1004423672578670604) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 846770192460890120) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 1080987063388209219) (lf 1098999263142838328) (lf 8117414157133615939732)) (node (lf 12027664488512300269574) (lf 8265105217603160948794) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443547813) (lf 90166933577764) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 7231889365801174908940) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3227993) (lf 6936777493816350752788) (lf 872488965)) (node (lf 58827831894059) (lf 9150548910053085855760) (lf 1062964968028962898) (lf 58827831894059)) (node (lf 50033618231379) (lf 981902372551442516) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 909834883244310596) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771370446980) (lf 107212047745040) (lf 1062939679261130788) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 9298167905236374257692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272279) (lf 108864469516296) (lf 15101272279) (lf 15101272279)) (node (lf 16980599003) (lf 1062968266563772504) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 109964250529850) (lf 1062942977796407338) (lf 14429905047)) (node (lf 106115557187741) (lf 1008901980485746734) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827035) (lf 1004406080929234964) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 103361072824328) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 8855139796094808195088) (lf 8117513251714218213436) (lf 1319055)) (node (lf 118760746303684) (lf 927847081992372288) (lf 118760746303684) (lf 118760746303684)) (node (lf 1621357445551800420) (lf 1004423674323501094) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3506477) (lf 909804095509299212) (lf 3506477) (lf 3506477)))) (node (node (node (lf 882795696851353733) (lf 3514795) (lf 8117414150532183326740) (lf 882795696851353733)) (node (lf 33538124898317) (lf 1134992876326191132) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327403610195) (lf 8855419057754612645974) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028069) (lf 1098986069003329604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973581) (lf 107212853051420) (lf 7969903257133114802212) (lf 1140973581)) (node (lf 1499191) (lf 1008908577555300396) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 129749620613128) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 134155384815720) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 123158725681248) (lf 1098976173398753330) (lf 12550643867)) (node (lf 1564855) (lf 1008916279908368438) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 81370840555540) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 1099008059235991560) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830173) (lf 6862972500923845558288) (lf 7748542345840383574084) (lf 6509830173)) (node (lf 981897982089117834) (lf 9150666030031676768320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 1098983323848310826) (lf 16846250155) (lf 16846250155)) (node (lf 3277113) (lf 7453367388276404027404) (lf 3277113) (lf 3277113)))) (node (node (node (lf 145136138895364) (lf 3457393) (lf 7969939277134040809492) (lf 145136138895364)) (node (lf 11745452199) (lf 900825489059872796) (lf 11745452199) (lf 11745452199)) (node (lf 64327135043605) (lf 9298276029010826690656) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 1062972120894373958) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 13423370284) (lf 972868784883171366) (lf 14161207443)) (node (lf 1405189058732695606) (lf 131954818023468) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725718605909) (lf 122604942196748) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 1098955282677071880) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736230924) (lf 123156241842260) (lf 1098986069003108408) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 864793388674187322) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 882810541331480612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 7231862344203410636812) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 8855274904083629555728) (lf 9003002007648207601732) (lf 352291)) (node (lf 565261) (lf 981902379933450326) (lf 565261) (lf 565261)) (node (lf 131957302051044) (lf 105015977410616) (lf 131957302051044) (lf 131957302051044)) (node (lf 3178821) (lf 8707773006888699510796) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3195219) (lf 7748371182666264117268) (lf 1597573)) (node (lf 12282355879) (lf 8855364976076177129488) (lf 9002983996548232970314) (lf 12282355879)) (node (lf 794703) (lf 8265105228598277226574) (lf 794703) (lf 794703)) (node (lf 13577380161132323242088) (lf 990895278490615868) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740957921293) (lf 3473789) (lf 8117333094534983532580) (lf 24740957921293)) (node (lf 63225878470707) (lf 1080949679992766492) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 122606552645640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 1004423677276291154) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237015) (lf 1080971124630487086) (lf 7969840210036866383914) (lf 1237015)) (node (lf 35738222026781) (lf 1135039055815114796) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553499295962) (lf 1062926485121916940) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105567) (lf 103358120001544) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 1117024662070427760) (lf 7453367414664683094076) (lf 270363)) (node (lf 127007486189767) (lf 9150593969139103825978) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986815079) (lf 1098983323445657636) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 8117333081340843999244) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 882786895388934164) (lf 1409392645)) (node (lf 102816082649227) (lf 9298140877041540218896) (lf 9003002018643323879512) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 1135024762163740756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 1004418178778546244) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239499) (lf 927848735286345744) (lf 7969840206738331500580) (lf 3154239499)) (node (lf 12013838485) (lf 819750793317302316) (lf 12013838485) (lf 12013838485)) (node (lf 136904298930377) (lf 111057050353672) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846250203) (lf 120953259155548) (lf 16846250203) (lf 16846250203))) (node (node (lf 118757994446996) (lf 1080971125435793466) (lf 7969840214434912895026) (lf 118757994446996)) (node (lf 139100906021021) (lf 8855446057362144362542) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321753) (lf 891817739512496148) (lf 6510321753) (lf 6510321753)) (node (lf 8658067521) (lf 972885277557686280) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269903) (lf 819734300642869264) (lf 972880880585080892) (lf 1269903)) (node (lf 14497161414) (lf 9150512907644345892928) (lf 14497161414) (lf 14497161414)) (node (lf 1925227) (lf 1099000915765919782) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 76972793724940) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 7748515297854340235284) (lf 4764803079)) (node (lf 59927477723173) (lf 6863008536317934354460) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995624981) (lf 9150593984532266614870) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 1004413780866187334) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10805715085) (lf 109964250284060) (lf 8117513238520078680100) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 109964048203820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 134155384815624) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 666609712007053320) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 136352865214584) (lf 909830483788398648) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 7896134305132256542774) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 1062972117538930708) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 6936642381429482881036) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319069) (lf 8855220860888101011472) (lf 8707773037675025088580) (lf 1319069)) (node (lf 614469) (lf 963883583377424462) (lf 614469) (lf 614469)) (node (lf 7584194667) (lf 882803389875388466) (lf 7584194667) (lf 7584194667)) (node (lf 3391803) (lf 882782499758440460) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2885787659) (lf 3195253) (lf 9002956945263654748180) (lf 2885787659)) (node (lf 16040452263) (lf 9150449837458353291292) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 105014769737770) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 945866978798223434) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 123156241842220) (lf 8117414160427787976742) (lf 1220629)) (node (lf 33539064487979) (lf 1080977167783411756) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 882810539720867852) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 882786895388639240) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572230797) (lf 981902377450422358) (lf 990902974870536248) (lf 121506572230797)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 891802892548751396) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 7969732107153134878732) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 7600923328666862616592) (lf 7748542346939895201862) (lf 1400995)) (node (lf 7315628101) (lf 1135024767264325718) (lf 7315628101) (lf 7315628101)) (node (lf 1957999) (lf 122608700391480) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 8707809035685718540300) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 9002983962463372509196) (lf 155653)) (node (lf 10773348923200854310916) (lf 927851484065415184) (lf 9003002008747719229510) (lf 10773348923200854310916)) (node (lf 5302214727) (lf 1080987069293920352) (lf 5302214727) (lf 5302214727)) (node (lf 16175194343) (lf 122610311200824) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3375481) (lf 1062930883168501780) (lf 11476770955)) (node (lf 1433745) (lf 981894680399265820) (lf 1433745) (lf 1433745)) (node (lf 119311441748119) (lf 111063492976714) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 111063493050442) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243039678521843730) (lf 109962841055278) (lf 9002893904764476096550) (lf 1243039678521843730)) (node (lf 138001394393267) (lf 136347495596076) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321693) (lf 909804096918732812) (lf 6510321693) (lf 6510321693)) (node (lf 1056891) (lf 90163711868936) (lf 1056891) (lf 1056891))) (node (node (lf 121508719763613) (lf 1135024766928781398) (lf 1098993765584617528) (lf 121508719763613)) (node (lf 125357748953282) (lf 1080973874214862906) (lf 125357748953282) (lf 125357748953282)) (node (lf 7852564549) (lf 945860936114782244) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 747674507715854348) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3359063) (lf 7231871355800711905300) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1008885487811330064) (lf 1098989367538286666) (lf 8486322024707295297670)) (node (lf 7583948817) (lf 9298140911126400680014) (lf 7583948817) (lf 7583948817)) (node (lf 7852679251) (lf 1062972120223285308) (lf 7852679251) (lf 7852679251))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 7453286336677250744356) (lf 80999653353768227677749252)) (node (lf 11289920815357025861650) (lf 8855401011470265925660) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769429) (lf 12818251784) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615731) (lf 1062964968028889170) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237127) (lf 927848737836482614) (lf 8707746001783609655338) (lf 1237127)) (node (lf 35738221912093) (lf 8265006131814288850990) (lf 35738221912093) (lf 35738221912093)) (node (lf 138553499295900) (lf 738671709124853780) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056383) (lf 129749620293640) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 7084252365015470014480) (lf 9002893916859104002108) (lf 221207)) (node (lf 118211393151111) (lf 927851487286640704) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 860290894061338662) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 8117369110137863028748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 990873288056438804) (lf 4630814725)) (node (lf 1053944579064422562) (lf 9298239956233342550032) (lf 9003074078436385194076) (lf 1053944579064422562)) (node (lf 1089990970954113218) (lf 1080987063388209236) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250681444) (lf 107764958167108) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 7748515306650433257508) (lf 11745222795)) (node (lf 16443220117) (lf 100061195714604) (lf 16443220117) (lf 16443220117)) (node (lf 1794139) (lf 118753631862792) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 1098999263142862940) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1080971125838446656) (lf 9002893911361545863218) (lf 1269787)) (node (lf 1135012671898730652) (lf 9298276001523035996206) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564942040) (lf 945837291984273428) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657969217) (lf 1062960569982205960) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826967) (lf 79170474704912) (lf 9003002003250161090620) (lf 1826967)) (node (lf 6107521035) (lf 8043744292016778559552) (lf 6107521035) (lf 6107521035)) (node (lf 16040960235) (lf 891817740988891178) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 7453331359479384997900) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 9002893894868871446548) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 7084387479601361141788) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672078421) (lf 8855446081551400173658) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986667575) (lf 990900782491205702) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 8707854084876131860516) (lf 5570207763)) (node (lf 135801968320663) (lf 1116998268757737516) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1004392886252634124) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 882782497342062600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15944730714125) (lf 1008919577168183374) (lf 1098981670956531768) (lf 15944730714125)) (node (lf 17248559293) (lf 8265105215404137693238) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 860280998322323492) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 666609717644263436) (lf 3219847) (lf 3219847))) (node (node (lf 1581217) (lf 7896026197850478526480) (lf 8707809066472044118084) (lf 1581217)) (node (lf 7315480645) (lf 1135020369217814606) (lf 7315480645) (lf 7315480645)) (node (lf 68726792429613) (lf 945860937054306354) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375425) (lf 891789699013197836) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3178833) (lf 1062926485121990668) (lf 155655)) (node (lf 1876133) (lf 1080973871396290576) (lf 8117513259410799607882) (lf 1876133)) (node (lf 131405532717199) (lf 1135039060915486832) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 882808887433527356) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3539321) (lf 6567806592340562624548) (lf 11476885643)) (node (lf 1581201) (lf 1135017067730141212) (lf 1581201) (lf 1581201)) (node (lf 135804116164807) (lf 105012755791880) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 1062960569982378058) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312403) (lf 95668451049518) (lf 1098969576328986662) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 1117010363385823276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 972854491702034444) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 1062939679260966920) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730829) (lf 1135026965952036954) (lf 1098997064119550008) (lf 121508719730829)) (node (lf 125357547602052) (lf 963872580610719802) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676933) (lf 990882084351082532) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 9002758782482003574796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3539287) (lf 6936741465019331723284) (lf 1597587)) (node (lf 32438747504683) (lf 8043744265628499492880) (lf 9002984000946279481426) (lf 32438747504683)) (node (lf 7584096273) (lf 9150666037728258162766) (lf 7584096273) (lf 7584096273)) (node (lf 16846332147) (lf 891820484734795844) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 3539327) (lf 846766893926121508) (lf 702640716170477700)) (node (lf 12550824083) (lf 9298140883638609985564) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248956297300) (lf 107764957872136) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 8255135803) (lf 1099000918718709842) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 8707836073776157229098) (lf 14429642899)) (node (lf 11658900734477227884572) (lf 1080973873409556526) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 778327) (lf 1004396185324437524) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 945859281344233480) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 7895909104260166680592) (lf 8117477222917199183932) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 1080973874617516096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720617126) (lf 1004413778718703654) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375405) (lf 846753699786588172) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 7231970434992514236436) (lf 11074183301)) (node (lf 33538124898341) (lf 1008892084880769052) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 1135039055815114836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 1062957271447494724) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 1116999919636250640) (lf 8707745998485074772004) (lf 13892968591)) (node (lf 134153036513428) (lf 109963645501484) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439179) (lf 12818645000) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 129757338239080) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 117661167542358) (lf 9002956961756329164850) (lf 6107389979)) (node (lf 516143) (lf 927851486615552054) (lf 516143) (lf 516143)) (node (lf 1153045214564909216) (lf 990873288258060308) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050849) (lf 1062970465587003400) (lf 17249050849) (lf 17249050849))) (node (node (lf 1318945) (lf 1080943082922672144) (lf 7969885260326791331908) (lf 1318945)) (node (lf 129206509461643) (lf 8855446067257749012544) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 1004423674591936554) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 846753702739410956) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 909808495569223700) (lf 1188959098322862084)) (node (lf 11142328850567594852390) (lf 8855274910680699322396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 9298276025712291807322) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 108858631249990) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 107214061027372) (lf 6936741474914936373286) (lf 12013707411)) (node (lf 1107989974220062870) (lf 117661166649388) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725987057755) (lf 801717705861644300) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 990868890009567240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280084) (lf 1135020368882270286) (lf 990899676335603768) (lf 85837127663781805736280084)) (node (lf 581699) (lf 9298167919530025418806) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 122606552809508) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 6567779557548658819084) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 900822189719633936) (lf 9002983993249698086980) (lf 1335331)) (node (lf 7315480589) (lf 131954818023508) (lf 7315480589) (lf 7315480589)) (node (lf 139104396091621) (lf 1062954527366152242) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506497) (lf 7969903243938975268876) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 738671706507608084) (lf 1138821)) (node (lf 10847144912193109418018) (lf 7896134284241535614992) (lf 8117540281008563880010) (lf 10847144912193109418018)) (node (lf 1071978770998050958) (lf 1008919572671791182) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 1004413780195098684) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3391869) (lf 7305676355290286866468) (lf 1155085)) (node (lf 131954281660560) (lf 9150512887853136592924) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191327264458147414166) (lf 122605478772744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 972892974609006674) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1286293) (lf 1008901984982138926) (lf 1062942977796014122) (lf 1286293)) (node (lf 9224227823600260169882) (lf 1117015860944044076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977949) (lf 105012756545548) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 1062942977795899400) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 1080987068958376032) (lf 129749620686904) (lf 8117414157133615939724)) (node (lf 12027736546106338197510) (lf 9150566947541339553850) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369543845) (lf 1062954526426628132) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 7305676342096147333132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 7748434233061047418900) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 9298122862643030704144) (lf 1098993765584797778) (lf 90068884478223274941366282)) (node (lf 63227757764691) (lf 1008923970718318676) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880243) (lf 1004413780731969604) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771571798148) (lf 783715955024183312) (lf 1098968476816965668) (lf 85771571798148)) (node (lf 12685041829) (lf 9150666010240467468316) (lf 12685041829) (lf 12685041829)) (node (lf 136903762043081) (lf 108858027065352) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980598971) (lf 1098997064119607384) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563860629) (lf 927848738104918074) (lf 1098971775352242218) (lf 14563860629)) (node (lf 139101174472891) (lf 1080959575597416494) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827031) (lf 882810540257738772) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 1062952873400696840) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 9150287701274697891856) (lf 945859282820808764) (lf 1564833)) (node (lf 118760746303684) (lf 7896134310629814681664) (lf 118760746303684) (lf 118760746303684)) (node (lf 1621361843598311524) (lf 105014501376038) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359023) (lf 945832893065134092) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3539297) (lf 846758100785922068) (lf 1105927)) (node (lf 59927477723179) (lf 900815593455075356) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933972369429) (lf 9150566962934502342742) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980582645) (lf 1099000917779185732) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140957193) (lf 783715955829489692) (lf 8117477209723059650596) (lf 1140957193)) (node (lf 31339772796967) (lf 1080966172666970156) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 129757338238984) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852565098911132447113276) (lf 1099008064269221996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698127515) (lf 131954818023459) (lf 9003074055346641010738) (lf 14698127515)) (node (lf 1564847) (lf 1080973873946427446) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 122605479460884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 6051198665889813790732) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346513) (lf 900815592649768976) (lf 7969903274725300846660) (lf 4362346513)) (node (lf 1053955576127045770) (lf 9298239982621621616704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 1099000916034355242) (lf 15772246187) (lf 15772246187)) (node (lf 3309881) (lf 7748515293456293724172) (lf 3309881) (lf 3309881)))) (node (node (node (lf 145136608681990) (lf 3482023) (lf 8117513229723985657876) (lf 145136608681990)) (node (lf 11745452175) (lf 864776895999770652) (lf 11745452175) (lf 11745452175)) (node (lf 102762974726248130400518164) (lf 9298276037806919712880) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 1098987173548294214) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 13086916652) (lf 7231970444888118886438) (lf 12013756563)) (node (lf 171531867463734) (lf 136352864600108) (lf 171531867463734) (lf 171531867463734)) (node (lf 51133398294557) (lf 860290892316508172) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 738671705165299720) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86322065875085) (lf 123158389325908) (lf 972886377069330488) (lf 86322065875085)) (node (lf 1630403) (lf 8043645209526441345082) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 882795693293994020) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 7305649320498383061004) (lf 3260681) (lf 3260681))) (node (node (lf 417827) (lf 9150422809263519252496) (lf 1062957271447568452) (lf 417827)) (node (lf 893021) (lf 1008923977697722454) (lf 893021) (lf 893021)) (node (lf 138554573168874) (lf 122608163455032) (lf 138554573168874) (lf 138554573168874)) (node (lf 3195205) (lf 9002920912068589207564) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 8117306064141126238228) (lf 1138823)) (node (lf 11745419399) (lf 9150512881256066826256) (lf 990902975675990090) (lf 11745419399)) (node (lf 925775) (lf 9150548944137946316878) (lf 925775) (lf 925775)) (node (lf 16175194349) (lf 1004423675799896124) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946296333) (lf 3506557) (lf 765702103586127908) (lf 1946296333)) (node (lf 63225878437907) (lf 1116978477548601372) (lf 63225878437907) (lf 63225878437907)) (node (lf 1777753) (lf 122606686879752) (lf 1777753) (lf 1777753)) (node (lf 136905708437720) (lf 115461539561554) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3691175955) (lf 1116988376039227438) (lf 8117414162626811232298) (lf 3691175955)) (node (lf 68723839311931) (lf 1135043453861691436) (lf 68723839311931) (lf 68723839311931)) (node (lf 123160135155868) (lf 1062972117002059788) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105535) (lf 107756703383560) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 1135039060579942512) (lf 7969876248729490063420) (lf 270359)) (node (lf 113812943986823) (lf 9298167921729048674362) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 1098968476817285156) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 765688909446594572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 891794094777892884) (lf 2483134469)) (node (lf 129205167055019) (lf 8855446040869469945872) (lf 1062968266563846232) (lf 129205167055019)) (node (lf 102158438002440724053245970) (lf 1008926169741606996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 972885278027612228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 89619862028304) (lf 8117414159328276348964) (lf 5301985295)) (node (lf 16443138213) (lf 109962840096812) (lf 16443138213) (lf 16443138213)) (node (lf 15101272265) (lf 122609103093768) (lf 15101272265) (lf 15101272265)) (node (lf 16846250171) (lf 122610311299164) (lf 16846250171) (lf 16846250171))) (node (node (lf 118757994446996) (lf 109964250579008) (lf 8117414167024857743410) (lf 118757994446996)) (node (lf 12953559197) (lf 9150593962542034059310) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095537184) (lf 891794096455729172) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034801) (lf 1062957271447273480) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564827) (lf 837748699420786704) (lf 8707836083671761879100) (lf 1564827)) (node (lf 14497161412) (lf 981890277923520576) (lf 14497161412) (lf 14497161412)) (node (lf 8255283307) (lf 860285396771553322) (lf 8255283307) (lf 8255283307)) (node (lf 3506479) (lf 1062926485121597452) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 7969876226739257507860) (lf 2617368583)) (node (lf 59926403915789) (lf 900819991501651996) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 9298167937122211463254) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147507) (lf 945864786217418822) (lf 8121147507) (lf 8121147507))) (node (node (lf 87970662170764) (lf 927848736091652124) (lf 8707809048879858073636) (lf 87970662170764)) (node (lf 93696104730988573316399126) (lf 927847081589604396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 666609717040283660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 738667307118723080) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 138551888470140) (lf 972880879511109688) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 1008906378532257846) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 1098983322371915796) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 7231790286609372577804) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10805813393) (lf 9297942718657935556624) (lf 9002920942854914785348) (lf 10805813393)) (node (lf 761931) (lf 981897981886939214) (lf 761931) (lf 761931)) (node (lf 8389501035) (lf 1004410480989077554) (lf 8389501035) (lf 8389501035)) (node (lf 3506491) (lf 8707745985290935238668) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033271307) (lf 3277173) (lf 9002983966861419020308) (lf 5033271307)) (node (lf 96218744414351) (lf 9298023790048298139676) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 105015306608690) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393833) (lf 1004418179181199434) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190509587) (lf 123158389325868) (lf 846767996390572070) (lf 46731190509587)) (node (lf 94902964506261946789871642) (lf 1135020364117164076) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321749) (lf 882782499154460684) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345000124) (lf 945837291111350280) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730843) (lf 981902379597906006) (lf 1062960569982206008) (lf 121508719730843)) (node (lf 6778691653) (lf 9298023806540972556346) (lf 6778691653) (lf 6778691653)) (node (lf 7047258149) (lf 1004411579561197604) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 8117306059743079727116) (lf 3457297) (lf 3457297))) (node (node (lf 1466531) (lf 864770298930003984) (lf 7969903275824812474438) (lf 1466531)) (node (lf 6241689613) (lf 1008926176720978010) (lf 6241689613) (lf 6241689613)) (node (lf 7584211023) (lf 108864469516344) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 9002956940865608237068) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 990868890815528972) (lf 286725)) (node (lf 1315106069256880132) (lf 109960827142160) (lf 1062958370959196230) (lf 1315106069256880132)) (node (lf 7449731143) (lf 1117015866312949856) (lf 7449731143) (lf 7449731143)) (node (lf 16175194319) (lf 129757338239032) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 3408249) (lf 1098959680724336660) (lf 13624254603)) (node (lf 1974447) (lf 1008916278163537948) (lf 1974447) (lf 1974447)) (node (lf 135804250415303) (lf 115461539487826) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305946681) (lf 111057654505546) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243039678052057092) (lf 109964250431534) (lf 9002956955159259398182) (lf 1243039678052057092)) (node (lf 103916399583387) (lf 138546787287084) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 1004413776973873164) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 846766893925957640) (lf 1056863) (lf 1056863))) (node (node (lf 103914386137229) (lf 1008926174237950042) (lf 990910671452045368) (lf 103914386137229)) (node (lf 109964384813188) (lf 1117002671233892410) (lf 109964384813188) (lf 109964384813188)) (node (lf 7852564517) (lf 945846088077295652) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 6936723446222775697420) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3408215) (lf 7748380189865518874644) (lf 1335435)) (node (lf 1368229) (lf 1080943082922999824) (lf 9003074068540780544074) (lf 1368229)) (node (lf 925793) (lf 8855446074954330406990) (lf 925793) (lf 925793)) (node (lf 7852679219) (lf 1098983325056270396) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720907) (lf 3441023) (lf 8117369123332002562084) (lf 86321394720907)) (node (lf 12550856883) (lf 8265123215508996046876) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987498068) (lf 14965735432) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8389615723) (lf 1062972121699680338) (lf 8389615723) (lf 8389615723))) (node (node (lf 1499287) (lf 107214598209590) (lf 8707755008982864412714) (lf 1499287)) (node (lf 68723839311917) (lf 109962840408110) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 1004392886789505044) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 882808885621522440) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 900805697044971536) (lf 7969885255928744820796) (lf 221199)) (node (lf 8486466157489772093634) (lf 109964048367680) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 882796792805621798) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 801717706465624076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 81370840236052) (lf 10000375941)) (node (lf 1053937981793255562) (lf 9298275985030361579536) (lf 1099008059235991656) (lf 1053937981793255562)) (node (lf 981902380672499858) (lf 1117015860944044116) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724918087124272316500) (lf 107759119622212) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706443) (lf 1008885487811190800) (lf 7969876235535350530084) (lf 13892706443)) (node (lf 16443023509) (lf 1008906378532012076) (lf 16443023509) (lf 16443023509)) (node (lf 51133398278219) (lf 120959097602056) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 1099000919389798492) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378251) (lf 113263120769102) (lf 9002902918560800620594) (lf 1946378251)) (node (lf 532543) (lf 8043618185729653817398) (lf 532543) (lf 532543)) (node (lf 1013431976714764448) (lf 1004418175557320724) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8657838145) (lf 1062964968028782600) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564815) (lf 963849490866208784) (lf 1062952873401057340) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 8265105220901695832128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 1004411579963850794) (lf 16846266603) (lf 16846266603)) (node (lf 3326259) (lf 7748479264659274694668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 8707754996888236507156) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 900822190524940316) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327403610181) (lf 9150593986731289870426) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130803) (lf 990900776048754758) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 1080971123422527516) (lf 1062939679261524004) (lf 5570453523)) (node (lf 855784546461073558) (lf 1135012667535654956) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 1004393985764278284) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 891789696731021320) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 1008919579315667022) (lf 909834881834975288) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 9298140897932261146678) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892515) (lf 860285396368900132) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 8707529812508821061644) (lf 3252619) (lf 3252619))) (node (node (lf 1843361) (lf 8264961079325340647440) (lf 9002956971651933814852) (lf 1843361)) (node (lf 5033730061) (lf 117661166649428) (lf 5033730061) (lf 5033730061)) (node (lf 8389500973) (lf 1004423675128807474) (lf 8389500973) (lf 8389500973)) (node (lf 3408193) (lf 8707754992490189996044) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 1098955282677825548) (lf 155659)) (node (lf 1368103) (lf 1117002668415320080) (lf 945866979402203210) (lf 1368103)) (node (lf 131405532684431) (lf 1135043458961997944) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 891817742196850748) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3187075) (lf 765702100364902436) (lf 13624369291)) (node (lf 1974465) (lf 7896134290838605381660) (lf 1974465) (lf 1974465)) (node (lf 118211661586583) (lf 76972189384712) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 1062972121162809418) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220755) (lf 107214061338670) (lf 9002812842170206535722) (lf 1220755)) (node (lf 9224227824150620029098) (lf 1008926169741606956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 1004421473555382284) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 846767993437601800) (lf 974959) (lf 974959))) (node (node (lf 6936696433977169445004) (lf 1080987063388209187) (lf 120953259130936) (lf 6936696433977169445004)) (node (lf 1630279) (lf 1008908577555513402) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1004423674189283364) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 765688906225369100) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 8707628896098669903892) (lf 7158066364012550996100)) (node (lf 25841543503883) (lf 8265105194513416765456) (lf 990907373722501202) (lf 25841543503883)) (node (lf 1513271053890732048) (lf 9298239990318203011150) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16443662547) (lf 1004411581708681284) (lf 16443662547) (lf 16443662547))) (node (node (lf 79174300680324) (lf 95668450910254) (lf 972867685371543588) (lf 79174300680324)) (node (lf 16308986035) (lf 8855446047466539712540) (lf 16308986035) (lf 16308986035)) (node (lf 123709622509769) (lf 107758515421192) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980599027) (lf 990910671653404760) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 1080971125167358006) (lf 8707854088174666743850) (lf 12282159239)) (node (lf 11658900736126696652828) (lf 1117002670428586030) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 778319) (lf 1004400583371014164) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 972880879511109640) (lf 1958079) (lf 1958079))) (node (node (lf 1319067) (lf 8043483056850111528976) (lf 909830485801779260) (lf 1319067)) (node (lf 8486466157489704943750) (lf 1117002671636545600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 1004418176765280294) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391789) (lf 882782497342423052) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 7453331363877431509012) (lf 13221666949)) (node (lf 24741897609229) (lf 1080949679992438812) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076883) (lf 1135043453861691476) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712114419) (lf 1062972120760156228) (lf 16712114419) (lf 16712114419))) (node (node (lf 7600842263877932630150) (lf 1134986279256350736) (lf 9002893903664964468772) (lf 7600842263877932630150)) (node (lf 134152365310100) (lf 927843783054671916) (lf 134152365310100) (lf 134152365310100)) (node (lf 138003542139091) (lf 6980100104) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 134153237332072) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 119860190797914) (lf 9002983983354093436978) (lf 10537361555)) (node (lf 1581247) (lf 109963377279030) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 1004423673115541524) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 129749620686856) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214830097) (lf 1116971880478507024) (lf 8707755023276515573828) (lf 2214830097)) (node (lf 129207314768011) (lf 9150593972437638709312) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943787) (lf 105014769811498) (lf 16040943787) (lf 16040943787)) (node (lf 3178809) (lf 8707709956493916209164) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1188959098322862084) (lf 3375473) (lf 8707773011286746021908) (lf 1188959098322862084)) (node (lf 11142328850567594852366) (lf 9150422815860589019164) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 9150666047623862812768) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 1062958376529264710) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 100060054863916) (lf 9002812839971183280166) (lf 14161191059)) (node (lf 66524816023607) (lf 119860189937708) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 1004400582834143244) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 76972793364488) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736280076) (lf 117660831105108) (lf 107759119401016) (lf 85837127663781805736280076)) (node (lf 614467) (lf 9298276005921082507318) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 860290893927120932) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 738667308461096972) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 837748701165731856) (lf 990899677141106756) (lf 303139)) (node (lf 761925) (lf 136352864600148) (lf 761925) (lf 761925)) (node (lf 1135039063399416036) (lf 1062972119552196658) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522881) (lf 8117477196528920117260) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 6936714443421567451156) (lf 1204357)) (node (lf 10847144907794593103878) (lf 8043708236831480463376) (lf 972888577166475338) (lf 10847144907794593103878)) (node (lf 1071978770998018190) (lf 1117005965339295822) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211049) (lf 972880879981101116) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140957195) (lf 3416479) (lf 7748398213060121411620) (lf 1140957195)) (node (lf 1466419) (lf 981870486714220572) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 105014366601224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 1004421478253002834) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1220741) (lf 1008913530592428078) (lf 7231970447087142141994) (lf 1220741)) (node (lf 1548349) (lf 1135030259721961516) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 76972794044428) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 846774590507466760) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 1117015865977405536) (lf 134148204068920) (lf 8117414155484147122316)) (node (lf 12027736550504384708614) (lf 9298140900131284402234) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099008066820014244) (lf 1062939679261450276) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195173) (lf 7748398199865981878284) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3293529) (lf 9002812830075578630164) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 8265123208911926280208) (lf 9003074072938827055186) (lf 90068884532266470469812234)) (node (lf 47834460741651) (lf 1080981565829988436) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315731) (lf 945863686705791044) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 878307490117713936) (lf 7231970443788607258660) (lf 3154255887)) (node (lf 12685041813) (lf 9298239962830412316700) (lf 12685041813) (lf 12685041813)) (node (lf 14564384969) (lf 122608834625544) (lf 14564384969) (lf 14564384969)) (node (lf 16846315739) (lf 1099000919121363032) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563942549) (lf 107214866645050) (lf 9003074050948594499626) (lf 14563942549)) (node (lf 12685107357) (lf 8265105211006091182126) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 882786897200971796) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 1098981670956531720) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826977) (lf 9297861653864642740240) (lf 9002956967253887303740) (lf 1826977)) (node (lf 13490503876) (lf 8265069192104676802624) (lf 13490503876) (lf 13490503876)) (node (lf 1621361844068098150) (lf 1062972118746890278) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3408175) (lf 972854491232010252) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 8707709960891962720276) (lf 1543577607)) (node (lf 59926403964941) (lf 8264925057125391384604) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 9298140915524447191126) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114405) (lf 909835989198389318) (lf 16712114405) (lf 16712114405))) (node (node (lf 10035172900632860393480) (lf 878297595318222876) (lf 909817291662245924) (lf 10035172900632860393480)) (node (lf 93696104730989123407855654) (lf 1116994970222805036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 134153237331976) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 1099008059235991647) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 131954818023491) (lf 882808885621522488) (lf 12550627475)) (node (lf 1581121) (lf 1135017069474971702) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1062954525352886292) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 6272559594774731063308) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830161) (lf 783705505637187600) (lf 8117477227315245695044) (lf 6509830161)) (node (lf 1053962173196812426) (lf 9298276011418640646208) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234301610) (lf 860290894866645042) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326265) (lf 7969876222341210996748) (lf 3326265) (lf 3326265)))) (node (node (node (lf 145136608681988) (lf 3539313) (lf 945837292588253204) (lf 145136608681988)) (node (lf 16040452267) (lf 8265006121918684200988) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 105012756471820) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1098987168514957382) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 119859854393388) (lf 7453331373773036159014) (lf 14161240211)) (node (lf 171531867521081) (lf 138551887888428) (lf 171531867521081) (lf 171531867521081)) (node (lf 8389369947) (lf 846753702135431180) (lf 8389369947) (lf 8389369947)) (node (lf 139104127525053) (lf 81367618715656) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572230805) (lf 131954482479188) (lf 1062958370958917688) (lf 121506572230805)) (node (lf 1663171) (lf 8265006138411358617658) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1004410480049553444) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 7453223273088327909388) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 9297996761853464100880) (lf 1098986069003403332) (lf 1351843)) (node (lf 761869) (lf 1080981571735781462) (lf 761869) (lf 761869)) (node (lf 138554371817700) (lf 107764957872184) (lf 138554371817700) (lf 138554371817700)) (node (lf 3260741) (lf 8117513225325939146764) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 8707601874500905631764) (lf 1204359)) (node (lf 15503581351) (lf 9298086833846011674640) (lf 8707854105766852788298) (lf 15503581351)) (node (lf 647185) (lf 9298122896727891165262) (lf 647185) (lf 647185)) (node (lf 17248952557) (lf 105015977771068) (lf 17248952557) (lf 17248952557))) (node (node (lf 3020038157) (lf 3539325) (lf 8707628904894762926116) (lf 3020038157)) (node (lf 11289668611578869858322) (lf 1134992876326518812) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287348821) (lf 105014769303560) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754200477912) (lf 115455701016658) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5838659603) (lf 1135002774548742190) (lf 8707709972986590625834) (lf 5838659603)) (node (lf 33539064438813) (lf 6863008546213539004462) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520860) (lf 1098955282677751820) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 111055640920072) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 702640709660016656) (lf 8117450201319434911804) (lf 270351)) (node (lf 127008023060679) (lf 9150666026733141884986) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1004400584578973734) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 8707628891700623392780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 909808493555810324) (lf 4630618117)) (node (lf 129204361715851) (lf 9150593946049359642640) (lf 9003074076237361938520) (lf 129204361715851)) (node (lf 102158438020455122562727954) (lf 1080983764853276756) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 1004421477313478724) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 107212048072720) (lf 846766896878944292) (lf 9731956875)) (node (lf 16443138197) (lf 1008901980485435436) (lf 16443138197) (lf 16443138197)) (node (lf 16711950553) (lf 115461539381256) (lf 16711950553) (lf 16711950553)) (node (lf 16846119099) (lf 1062970471157170268) (lf 16846119099) (lf 16846119099))) (node (node (lf 14496743572) (lf 927848738507571264) (lf 846774593460338738) (lf 14496743572)) (node (lf 16980123837) (lf 9298167915131978907694) (lf 16980123837) (lf 16980123837)) (node (lf 141302345474265) (lf 1004411578487455764) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658034785) (lf 1098986069003108360) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826971) (lf 864770297587662864) (lf 9002983988851651575868) (lf 1826971)) (node (lf 1663051) (lf 1008911876090396736) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 122606955462698) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 1098955282677432332) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 8117450179329202356244) (lf 4765048839)) (node (lf 59927477723149) (lf 819740899725983772) (lf 59927477723149) (lf 59927477723149)) (node (lf 46734814781461) (lf 9150666042126304673878) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 945864779774967878) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 107212853379100) (lf 972867686445547556) (lf 1204243)) (node (lf 100617327796375) (lf 105558753935404) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 1004384090159480844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 765688905285599240) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 113262784577614) (lf 990895278289027128) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 1080963973643927606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 1098959680724262932) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371))) (node (node (lf 12953329821) (lf 900819990696345616) (lf 7969939303522319876164) (lf 12953329821)) (node (lf 893003) (lf 1008919579651211342) (lf 893003) (lf 893003)) (node (lf 8389533805) (lf 891817741525762098) (lf 8389533805) (lf 8389533805)) (node (lf 3522875) (lf 9002893890470824935436) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033517067) (lf 3309941) (lf 990873288862040084) (lf 5033517067)) (node (lf 131403384971407) (lf 927851484870721564) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 12818571320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295513) (lf 972888576562495562) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46731190509573) (lf 819750800632234030) (lf 8707709970787567370278) (lf 46731190509573)) (node (lf 94905178124558541550665754) (lf 117653516222508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 1004410478438940684) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513899808129212) (lf 1062930883167813640) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88521223348365) (lf 1008923975214694486) (lf 972892974139195448) (lf 88521223348365)) (node (lf 5704818693) (lf 109963645714490) (lf 5704818693) (lf 5704818693)) (node (lf 7852630117) (lf 909832139095752740) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 738667311682322444) (lf 3490065) (lf 3490065))) (node (node (lf 1351717) (lf 8265006115321614434320) (lf 8707773038774536716358) (lf 1351717)) (node (lf 7315431437) (lf 1080983770759037018) (lf 7315431437) (lf 7315431437)) (node (lf 7584210991) (lf 122608834625592) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 8117540246923703418892) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p33898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4a98dc3510d6a0c4a98cc5d50122092298bc57b0b694c56307860b0ae515363ab854ca62328fc04d8ab0a61f4c3c9888fd907ca4022988d30f26220f8c7ee53138af60e02988c3e9261f3fcc7f783fb1fa54c361fb83f307c2475a985c71f0e2a1a7a984c7370da14c1e0948496a60b0fac1f391f0a60706e409d530186a218b4318830ea5ff07cc03f82368ff3211c3fc52fd835e06e40a052fb81ca010423092ab25f34a940834787908e1e1a97bc7fb0f131f8c3c446c18ac2158c36052f5894a14f220ac53101861052979c34f0eb607ac1b352f18eb6152a977c5ff069a02dc13752ed8e760d72104c57f006e0822975c5830b8207cc03d92cb046a49fc3ca52e9816a1d2439852e786ea14dc29a83aea5c71d6c97147c1911e1f02972c5e30bbe2c5a971c53103d61532970c1e325bf030c06e41438ae619342f7413f827e06c40a152dd81f2113216cc34b05b101be03787610fe94a9e1a392a6a5b70dd403180cd075d4b6604383d2a5af14d42fc802f029e072a96ac7e50f6b228c3da52d390961e3644b878ca5a30794967c129028102d635886af0ae502c6058801501694b1e04383d4a57f17441ea83d1004e1adc2b952bb8d66145c37f52918a6e033494852b5810e0f5a958c7ed10a3214c42852a783b20d82821c04701d200ba435c12703ca05023fec3510d7a1ea63018730871314cc1a886bf0e6106660278388832f065c0d781988ee711cc0718108840f15f4103476d840a1d9e03887658f2e1d864488772841307bc12d820881d7462410680eb0451123e02d807281d73c8410690af254e15d4247858d231603ac10287990ece21ac3ca87610f521d948bc85bf03de4aec8c687fd222601fc11b82f920861b0c36286c7230e45743b6804b031a149405a834503d21d6c94e50438b7e18642f447fd9e424a9c247858d23161d948bc855f0ab24a4c3b6c3ed1f6d03ae2af855904a24ac40759112891f3c8410690af03de4a9c2ba8207256a3c848b592bb254e1d948bc836f231a15d43ce876d0ff20e041f383e308e611743fe8fb7230e410c8bf80470312123c0a081e301694ad62ae8557256a1ff6790820d215e4a9c2ba92bd0ec21ff295ec1ef0f2a081a3fecf2122ea016c953876522f20dbc3fe840524f94ad603483bd07591a8635a87308d3b1a8438b869ca54f00e401b92c722d51d9695a855d0ab21d941b5837122d645fc2c6918b07ae13341fa91868edf1d2c37c47658aea4a9c8b585950b1a42bc8c583f91f6e012c431879f0ede20843b2486383de081a3b2c6190aba156495a83d7098a4aec8c685750abe1e5c3b288630b66154c2ce859f22ea43cc034802f01be0fd48c384cd22fe10fc23090432573062405952b381a202ba953d2a707de461a953d2bb231a4acc95a8f2125721fd43b287730fe61d8440c92bd098a1334953917f2086189421f800d07e63edc0238189015a034403852bda56a15742ac83d6a56711cc236845d2086461c8bf80ef25654ae62ba855d0ab20e04236845d25720f5a95acf21257646342ba8025010e3edc01992cf22d60dac95a8381257a4acc8c352b59e42021c7db80330122444c95a85750ff21db43ce92bf2316163c10290aea57f4b3c95f916aa59f021c7db858d07f2462a95ec3fd07c64af2959c55d0ab6117495952cd8d8a11c432452cb83de00f412e8208a593220c43552c78b2a42ba962c6c70c914b0e30c85b2a577162c95d918aa583078c0a052bf87ca0ffc95ed179010e3eda95dc59107e245aa95cd187099a45fa95bc67702660baa95ac257049e462c2c790aea56745fc266844aa563094412e9113010a3eda957c56f0ab60e32956c46101ca0422955c58704114aa633b8133092d4a9e26284cd22fe0dc431280e5087d4a963cd878590da1e12951c04b07114a8635984e0a53f0214055529d8a62153294dc3770baa02441ea52998af21dcc3bb87650eda21ec43386470aa616d294bc2c3056a40da94ac6bd061d4a3e2a885b2800f001c002928ea5270214075c273048d03a607580e903954a0e2488678a503167c94185b50f434a043d052918c221052381c5370c2210621c3c373070d1c0638087150e054a3e31382a2a51b049c09c528b8a6e1052944d26b03951e9e3b787a6900b211c4024809911e2022943c37307194a163b087fca507001c000859f042d49de003800524ed4a064478860a4e70dcc939527f911e1ea240ec12903951f5e3b787d68ed31da440e40098012000493ec59d072949ee1138f86a4f31d94431527785f6189c15247c58ed21f123ffc7650ffd49d63428fde87170dcc1c552738b220e32937d26f1efd1f0e44787a08f571f0c44187aaa4e3167c2da526f8b2a3f6a3bec8750ef917e60968131005d17d62fc85590be949b6097812b005d49ae0928123005d49a6359815509c106ae0d581a70d560c0436992678fb2228c449435f868e0d7a932c09b01ad09f60fc827d0485498e5148a2509462882930c1b10372065292fc127028149760a8815507ad496e0fc80230aca089292cd2591f9e0ff48e1525987fe0fec7e5420583de081292bc71d0e2a054c1885255a2c218648b15253980a10a45065251884e10745ef524f80c201940e5524d80960e32925d24b249a00cc01b8f54a49b492c77a803d1db5492e01a803b00823b72924c1d906b9) (ReplayFast.packedGroup 6 0x21f442553138ff21daa982c08901224a2a97dc0110ed54bd63038416a5e3069c0b752ed8b0a4dea975c6070c414b361cc8498a57f1ce4283853ca5571ebc131529783fa4cca949c5852579050e2c58142a4fb19849ad5265894a4d3a3b6c0370ed9492639f92f4915b15fc96648ab839e4992454c52b26ad229e1f693048f5300e498946b18d621ea2451c1f92695225e1a6931c912b14c49784891868e4bb2447c1ef25f5222e12e92ea91070db493e487580824aaa103c1ef040d214e1bb92be8ee7010c3b9484785824a5a420c1fb25250a7e0fa829e840307bc1004361868e0d82137c34d04dd08de0f98236847307cc11c423583e608d21e3c36f078d0e461b68390872f0db41cb42db86960b6a10cc1f1043108560f88214842f07c410b4271869a09c2135c34d04d50b761a582dc85af0d2c16b426d869a09b2101c1ef04050a960fa82a4854307d415047f1868e49221aec34706b90d6e1a3835a86b30d1c1ac443d86e210f21c9c36d07250e561b6839488730dc421c444186e2110221dc3710875132e29584ca8fdf1fc43f747df8fe21f7a3e6c7f10f991efe3f887be835b214c0d6478f90a61e3a3f1c85310811dfe429877e8f3f1f8c3cf47798fc61de23e3c7e30f8d00464238010906f211c41b4815908e205240fc847103d21ce43a88728f7721d43dd47b190ea1ec2414c88b105121f644b8894907b225c41e4823912e208a3edc8970fb51ebe44b87ae90b7228c42d483b914620ea412c8a310491f6645187d88f93228c3e4486d90da21f241ac86d10691f8643687e08fa721b43e9484591062112408c88310211dee441877a90632244418480f9122203a3e8c8910fa1215e44788568ebf223c3af4819911e2062389c8a90e252296456871291432294389485f91561c4a42ec8a70e25216e45087128aab216c2aa485990b2155242bc8570aa91e4e42f85548ed721742aa41ad8f2606b2008c76b00211d8e3b180108ebf1d7c0085383809e4a1a17ec34905f90bfe1a482fe86030d2418044c98a56132223dc52d08f511f6296847c88ff14b423f443f86e210fa29ec5290a794dde0fd9376871b0dcc1c6536d8a664db2839c1d920e5406e1a8901aa54314cc950454d8a621532995c34f26554cf6298933ca49b0dcc926533986e64ce2983c535260d4d160fd9344a03b0d4480e533586f24cd2953c747254d4bfe2e192fea5b30ddc96c52dd8c764b7295ac37725694b2e2c192caa58f0ddc96352af80964aba0ccc37303314a8e1b992a2a52b0d4494a52698a2e49a2140c3550501106629b8418848707ec121424783f6091a122c1fb04894e061bb924c89bb14cc26e438586e60e121ecc37707b10f4e1bb83d287a30ddc1e844138a6e104a208c5370821105e29b841685d30d4c17442ed86a60bb2222c37908890c561a88314861f0d44187430d86a20c32112c1f9044909260fd824884fb022413e444d86f21132223c379088d0eb61ba83ac893714d424d44998a6a126224bc535092d0b9e1a982e685d70d4c17542b383fa0aca125c1fb04950ebe1ba83ae87570dd41d543a786ea0e9a1d4c37507510f561bb83d487af0ddc1eb444b86f2112a249c5350925125629a849486cf0d3c1b345498a621522272c53309c9138629984e089bf14cc26f44e38a66138a92ec37724b9151e29885468a8b14c42a2454b8a62152a9b5c37526d54cc61bc9330a63307ec98c52a98a6a4aa295bc353256d4dfe02792729057214c41547cb91161f2a9bec06103954dee323937987021fe443f510581c646da812d02522094dde13a8089048d4dd63c3887ea6e716a434c438d8b1a0e329b8c1e7097a05029b7c5eb0bda15ca9b6c15d25414dae03485ab075d4da60fe86b50d5e0aca9b2c0c9018a00ba1c0c36b0701440e1a9866d024e0baa839c5290e8e14f2813d02708a611ac233905aa0bb0c6c9b25027a04e118422e905ca04f41cc23991de88930de42245025a04a409c2399102a04b118422e9024a6cf0c949b2c501268d4d8e0e8831b26c305240b6535f88c247829aec47308c2478a9adc73f0a5a4d5c219883b107a228c44b8849104e4bd40ce847ca6b31cfc2528501269a074c42a816d0f231fc43c8534783b24d1a9abc14d0d5a10cc26450c583c604e280dc6b5061d406680d90c52032116c86453558a6a14c426153538c0a180c2b9535186a6049c173534f8a521cfc97a868b109a22264458888a69b14a40e985010a794d2e1398244a693420c8f9845f24614bde38b871f0df146de1b58043020e4bdc1c044498c7611225bdcb7b14f629bc18c8a50a20f14d4339839f09314416814910708be441282cd059236e117c8d2444981f211229a3c5290e8e14f4958835ea68b0ddc2ea857296f72dec572831b15ad4d0e023929e86230d441885341835e4cfe0dc8138a67b12f40f38548a67706dc0e28138a67301441c65337a65a076c0dc8192a66b03bc2255333856600bc11d815b06254cc6299853508894cbe2d485a50e610a8e0fa82a2a65b076c09c4b7b863e0c945bd50db86f203bc224501d8d6a0c4280dd0db2036115c80e50db88de117c86d47a98e961ea2995c74f06cd4ca61bc8448a64f167402d85b5264b01cc991c8670eef211c3bb53219fd210147fa51d1a3a210148ee531f869e079419f8366a63b02dc138431386a2)) (q (ReplayFast.packedGroup 6 0x18a423b93291d5136f61a8835305660d541258dc91bbe359c6f48dbd1bda0db42ce81ef006e170412882050f2a4a1442b83970c4a37926e8c86329c610f26e4c72f038e395c6e48ec9082e0f541ef8e849b930db431381f506a20d54125859d29f24a1442b94f51106374420185bf07aa3722a7cc79510c216cca7b86191b2953de01b8206a9eb16741b694f49caf1cbc0e38e6f082e0f541ef8e56a9eb4a1442b88830b86170420183d51d1553ce66b8cd11966333464b8c9f194217041b6859d03de094431388570f2a080aa78d3e30b6553be2e08856a9db004c1c554eb838606d4943804f027153a63b48802a7cb15f49f28206a9cf1d9403954e58eca0812a71c81f0f39379623b93291bc950fea1f8bdf083e282aa70c35306aa537e2d580690449537602094aca9b70d4c1aa83d107a653662b0801d0449535e2e492b4a9ab007405654d38f3e218aa68c79f0405533e9fa816ca99b4f2410254cb8b3a0e42a64c4cd2569531e02d80d500e1531637b94c3831a0d12a60c59124992b2e1918aca9b731e6c43686449a5334a41144db58c5e196a6d2c35106a6368607c863b05651eae2e485ee846f4b242f440038006001411b87ab054934a66d083510e3a1cac1a78db5298234a416382c11b721a646d286852979530607d94b8a97f0d441aa94aea97b04545bd53d786a20d549eb54bb820e4dd432354b9838606d409c477b8ef61e62a5bd28b075d52d636185f4a96718642dc54b181aa01daa57c085048552b608392a5040d52ae2ce805b072d52a60ff8228a94f0104a4d54a5a54a218aa51c59d262d5286310949f86aa0d3c14a549d8902436aa4dd2f910c552663c38106a92f191ca4ac86d0f35524e3138646a92318bc99a534b88de117c9a59072a91f0d24355885a8f931f243f2548da91a523c5ef84251415523e2168421140952365068be108463012a45c433078213c490653e78c724f9a369c6ab0da5522604e81cf02dd521e3ab939aa90b07a42a654838ebe1e04083548183721392a3fd28b082e0f249d5547d825204eaa3dc0370b0e51e603994778eca218aa3ac15f0d7e1382a19c739286551ce05f80c1005d0bfe0a486ab05fd22560f58894a8e307842a4546f83d24a729eec32b045a4f72a36c50702dd4ede19193b6a8cf49b401782a905d5410e04281fb20854b96a3392e5162551ae2108a88a8d3074c0a584ef271b4e3429e42db8cc60b6aa33d2e50bce31c2a32d465232a1a1c92354658d061a248cc54638bc21b5aa30c1330935487e98788a723ae0ffc90f40f381ee03cc0e5545f8bc6177c58e545d8a06141427e8a9e9853054c19b818e943b30a451f841b143930a6214841f1851516e1a881530395516628a854aa807032c3039402a8af054c1895455897a0e2aa29cc17084628a2a28c21b0501505612386092829513ea278c6f1486108c616544fa89e10b42128c28a89f28fc2108a1ca89b18440668416a7670c6411693b2a8970a54a24c1df06824caa3edc7db0fcd511e04294458b96091aa21c5ff063208b413287ad0f621ed43f5826f033e4e4a9f7c33b27dd4e3e0ec938ea883301c507842317c550fe20d8429140950eea1d8a3f084e290aa1ec153203950ee214842b18dd50e60dd9377062550de02c8218a86b1aa436947dd8fba05b2a19c53d263a1b420d5c22d035550c61bc837709bd50be11692eea85b054c0c9542b82ba138aa14c7150e32138ca13c1bb251550969da816e8fbb1e3c3ee47b78fb61eda9dbc1490d564edc0b7542380b2167c97d542182524b32264c14b0991507e93c8858a83b077496f541b83c24f62a0cc04b07194fa61a893e8a82f4c7429e54158baa4a2aa09c5a7075950463ab93cca81f1d5c9c3540d873a104aa05c4bd25c550261428246a80f1d349c353b9848e090c2ea93b8a80b0a442fa5403873a105aa00c39907654ffe2578444a7fb1c8431053fb8e9a4f329fcc83d10954fde1af816f27eb1e3c3f653f388e64f269e483808c6b18d433c52d781524b5a9edc14927b5053e0a78151005d4f6e19193daa7e318bc86d53ef82a64c6a9f6c7170e3e1bfa9f5c66f0e614fa635c831127cf18d439853e58b6a4f8e93c8796a7c31af418953df82920c6c0b753a786524e9a9eec14927b71aac18053d98eae152a9ebc5cb04894f562c8838a903b14d440e53d390fa1f9a9d7c113275d4f461168300a79f12cc96752f18e9a4bc29e6c1e70a954f2e0258386a7931e7c3fd53c7838204e29e2c6ad0782132a9e1c6bf09c94f0629284e2a77f1994090847ea77b049c17553bb808e02b2158c6b902ae0ac418a53b982be138a9dbc6d3276b1e4444f53b3829a1ab41804f999f32097489653b1829a132a9d7c10d005d4eb609382eca7570e6c2b953a98b1a0e129c8d39106bd4e9e39d835ea5e3078428c854a8eff1dfc3c792f101ad4e960aa84e2a74716ac1d653a1837603729cfc14b09f64e7635484caa73707a42a5535b90de1ed43ec935b04dd06ae35586d30356224c3da826ea733057c35f84e2a72f0e6420b872709314e560e893938e8a0d7a9c8c77f0fd94e3e3a3835ea71b4b4c0b7538b829205ba9c4c087016521de3f78876a70f079c25e929ca70b06342a5537b826a072a9adc1a706014d5e0a586a9086613229a7c7690fed4d2e426882908f94cce0e08140a63b) (ReplayFast.packedGroup 6 0xe423b5c8050ed532ce01c8dc8994b15842fb45dd848a536412145db8eee123a1c8cdbd0722176c2be857b1ae5176e72285891b210e466de8d290bb60e442ee8e45008a5384735871d0e56218c3ca879d24fe1fe4666805b19a20e046a88ca50d32162c32a82bf058a37a470f93d70bee373c2e482fb049a4bfc7424ca586a20d3c1f78eb926263b3c22e8e9d1b4a0b2c37b818b068917766948dbd0722176c38e872b0bba19ec34c86551c1e0114431879724f2377c2dc4c9f8ac217ba2eecd291b7a0e4464f85dd008a218c3ca8797250a49e465294e106a60d546598599044a0154a3d4cb3a62e16cc3428dfd00b610741ca4ca5872218fca708cb3194a32822eecdbd1a761e5c93c8d2929c236f4715859d0bb9383e69494e11b7a38ac2ce8d3b0f2e49e42d98ddf8c2a17d269dcd3b10c5327e6948dbd0722176c64f88690f3e218c10180450082394469a93d7058a37041268e0a993f34a46de94e1193e38ac2ce85b31a5236f41c885db1ca2162c30a8d790ca21bc43798e0b0be65384715836d03de1c941a881bd06a60d542b085c90b96089471884e31b82015400f807f049a112c1598cad040638dc6ec80370f2a3716073875e9af3162c32d85690bdd34ee01b8cac993f34a46de83910bb6538402288630f3a1e6c3fc87e10702327c73a93d71b8a35e469d82bf058a4c4c6ef8e0f1cca0bec126850b0a120cb26bcc58b08be11bc72e8e650c5e39ba6b5c5570ac217ca64fcd291b7a176c1c8804510c61e743bb848f193d335e1a88353198f03b41594c9f99ae4c4c1f78cc6872353846b98d790722201c3bc8c970072123a1c8c5db1ae6395c1c88d2300863a8c3fd877929c2539c6bc43918bb635cc72b8d91072253846bc8c9f1b1635ac98994db1b35327ea708d79193e366c6b594db8d0a528a64fd4db29c235e464f87fb0ef2539e2478c96872353846bc8d9110c2219c94287f91d46348c1c88d8b193e366c2368381007e00241f18ce1080635fc92dc5c9258d327ea708d7906a60d5492d81f90b16536c1c0845707c60ff46c28d7f19c218bc07785c9010e011c2b9802f00aa327aa6dc039192d0e466c888670ff23a8c69188610722366c989c58b26250e46a708d790b3a0dac1c887a9192d0e46942836b08ba36146d28d6703ea189c42b94e11af20d4c1aa94db044a158c86d933508ee13341c883c31afd536e2dd8055003a0e5420183c307aa35fa989c6f11d93196c75fc5690bed3a8e021838108be11cc2378d851b36362c3178e8b8b1639be378865a9caf19eca708d791b22325c725c039264d37b62668444994301146508862994b335c3428ca499a30104a3c479380b651e22edc79329c2176c7158e451ae61674656803710c61e5c93c85dd8b6a1a146fb45db8f2653842ed94fb29ce0fc46ca85dd19a132863cb927929451776022859d0c4e07d41b5805b1bda395c942885707020e54236845d08060f0c75f8ea31d161334a6d45db8f26176c6c88de9008a36947258e9c8bb70daca7085db1af2377c73781ef008a369472e862508ba218c3ca879d0f361fe443687a90c9254042ee88568bb732846d285db1b2a3a8c0228e4b88ba32e69e488628bb736942ce836b06a20d4c1aa85db1b0a189422e8cb9044a15842b182b3004a03b41258d231aca010c0f985c126260e0265cc36b06a20d4c1aa8055003a007c1598c970ad21ea412587f31aca07cca7a45db808a07bc2ce836b10c64a4c3ce87970ff249e41c094a30b6619042ed88568f2753841a883530f263b246508cb9003e0acc3188e511cea335c6cd80391aaf538c4314cb9994253841a8835306aa08942b182b301da32e47158d731c9634d410180410f3a1ddc2478cac99730d441a98355044a158c15980ed1b4a53846ab8cb91af23974a7e8d3a9aaf36547518d5729fb0114103845f279132e61a8835306aa08942b182b301da009406f85990ac2369465c8d851a4632fe22f91b699730dac0f78045040e1e543ce879729c64a143fc927907ca0e042d98cb90bb60f5465f8857080610d41c84ca1a9c237646ef8d67008a081ca718ca09c9739446b98e4b1bb2096c15c8e0a9d9339146c88ecf1d9237a40228da5057e3a7415c8d511c3e117c12d94cc8f271e4c72294e79b223b2466694e707ca3a12a75c0850495539e6f28dcf04a25384735805b008a3b56a738204993f15842cc92c708060e523c9ced529fa32b466883e5197237943c985c1193d1e4e1f28cb90f26188c3148cbf86a60d5465f83fb07fe331ca758c8c8f2701141b5950103ea0d443c9879f040a0944a7f9319193d5406a70859d196553fe39283510e5e0d4c1aa94ff0ac2175c112801d048553fe1a8835504a2091464f54fd992e3b56a708ed51c5653ee1f88e6ea9f31e7c1034ed59daa35cca79c3f11b2953ae266808708960f5c00f85610449538e01c8df09dab167402d8037040e1e543ce8797250a1ddc93c8ea9910601c421285b29caf00dc2ce805b06aa0d3c3fd87f50ef249e403885b301a2185414a4df180b6539a6f6c03700b61dc40394de586a20d546e9c5d50122092a6e4c7fb0ef201ca6decd2929c20d441a9835529d6155c2ba85590ab616542c8858d044a015400e801f04960acca798dbd1cea3b3c6f88d9b1daa374c1b6859d03ea00dc2e08251040a1e549428857072e))) (q (q (ReplayFast.packedGroup 6 0x922837c24f1e293d8639386209ebf12ec2a64f518d06129a779c6b309b93b6e2e585f69d47172c2f9488f84e651123c0c6730ae5197e2be82048cbb17241ea43c38baa0f5a1c1c5771c564f8c1024165809601440278031002a004c1bd85910b1a0e0c1e1878108c205947a983f91de50596009801500621e0422d845508c2059432f901108c215d47c185590cba08143cb92790aae49bc32e82050f2a4a143ce87770f2e49e46b38fe9075a11dc40c80e5088213141eb83df1fe91976072825104b63e847e8824905f20c0c32e8faa8cbf004c00a80310f02118432f83f921d5197e009801500621e0423085590aea0fe432f82050f3a1ddca58465f81ca00c400a8259049e472c89b824905f20c0c8aa865d8c523a8c15244cb8d661cc20b2c5590aea155c92390e9201e3d4400992cb0f2a20643e181ef01ca00c400a837102ca443402c875f00f601f489a922507ae13142658269042e154c2d08441241211dc1d644cb802a091a0b2c01325961e6c3e9879d0f0e1e5440c81ef01ca00c41b8888f044a0b4c8cb82f102020bd40e8874102ce05941af87e90fda22243f1868b0e12198432e865f0882215c2df84ca911f09a4139888b22691e0684287811dfe0fe476d47818ab2155c3c083e107f2223a77ac51b02aa1492774c51b0a4a37460aa84e4911f422480f906f0c4a53dc1eb83d50f2a1e742628403250a20643bb8dcf20ce0eb423b844101aa003403847818ab2155c7b38f551ed2081c3ca879d0eee1e046f88f5e8f03206431283ad08ee0f7c7b083d7098a10f622083c5801a01ca1e1c5590aae00c400a8013078a10f43c083c31ece3d547b48625040e1e549428819111e0f7c7b0488f87ae0f5426284030872373c23b83ad1ebd1e0e2cf8059042d0f0e2ac85750aae0dc41fc9089203e18940f7878320ce016c1e187710f2a01c404f82048787167494288571b9e0f0c20183d520dd1e0e31283ad08ee081c1f0879520de20641eb84c508711e062ba8eff1dea3c0476d862525961e6c43686470d0a3bda21ec5590aea155c0188015002637443c0843d1dba15561fc8f0c887b1894072837103de1e0c778888f087a10fc23b84c5075a0f5c7738ee90b3a16fc26385551dda21b43c28649255a3d1636181630a451e0e3c1888fa9f220823c1c88f0c4a039421f84c507ae0f847a2478181ca15d42ab87812936155c3c14dcf8b3a016c1ca4cd78b3a373a3c1c0e519ae1894072843d08ee0eb408387830ec20fe424790d0a5f3167ca1b47818c4a039408387810f061e1440c87610f3610f41038477075a123c7ba4dd19ba24be2a61c59d0b694be607294dd1f0549be2a992c29ba303941fc94dd21d50f1684283c5248e43a480780e500624be21e2c5590aea155c018801500260f148738f4f201a531431280e500620054009843d087e11dc26283ad07ae481c911805b00fa530a1e2c62501ca15642ba855707f249bc7778dd12986531421f84c507ae0f147f84dd181ca016c7f283ad08ee3742a62d4d31041530e0f780e506e2520a66bccd71041421684283f91ec94be697c92ca911f097444754a582521252a50c71f0e2e518632c86faa7ef023c0488312a7af19dca3052b9877a0e9a767c03d006e3b926c2c0e7054a36141024ea39b0a218a737c4cd266936962c4804510c5366e3a08d9586ba348c3474d9186a20d3ca624d8b8b0e189c43182a31b0b1f043ca429b83a24fda10ac29b04290426a5281089aff1bcc6b24d738b1201141024d6f81c60402007c00f054935962c58d298b9217da691c7ef11192e5e5cb8b9d09de29c2670c7410d1e22343f78360992f1d041b04ad986522b62081c7fb0f12040a456c5590ad2196a037c35106a636947378ecf27ae35cc6708d85115a366c15f86310572348c159845f002e009469480ab072203440378c969a5353cc2c581b5037a064c37885f70b9235fa66bc789020d22b67378da527ae36143128ecf19c235cc22e8d2919ae348c1a883530566005c06f8025008635fc4568d9529ae131421f88210f123592456ce6f1b4a4f5c6c286251d9e33846b9845d1a52335c691835106a60acc00b80df004a362c32486c3069e3ae44568d6e9aff0f6c6bf4d8b8086117443f87871acb04240b180b29a5336946c2845d0c4a0dac2b48ea31aca0fc46ca8d292572192443c8819087e131495a8d7f0b86362a694c3f11b2a36946948d230ad2361422e862506d6364432492b98d863aa26c8c879008e3a8c6b28725037a362c2e18d7f010e535c95c84e09b170e440f888570b3e36426b7cd6f2986362a9ebc1c3036a4c4e15d81389d9f3b3c2bc85851c893b3e73793130af63b3c2bd82bd1b214c4e6b982bd1ca14bfe00b8025015d4b1600e80ae9d7f005c01280ac80df01640374eb988c218949624ea98ab63afa751c35106aa53aa74ec05900e539d634286469cdf07fc735c3911ccb083c1144e5d86a20d542e594ea9caf1e543ce8797250a1ddc93c8d669b9f016c6e74e2b8b3a4b0a707c59d00b618646fec0711bd34c8c2d94ddf8d1216d26e7c4050729000e17d8002991b323401c803319f53236656803f19193726397871d294136f62ce85b29acf016c2ce8ea89aa318bc9944d3b81a202b2694c0e301ca359c6d28d84999b01ec03e8dc11bca38c2037c03900de0e021c8cd29044e) (ReplayFast.packedGroup 6 0x360a75bc57725853ab63b995150aee197c3cb9279258537be50a8a171cc60724756851f1d6e072450a8a171cc637ba75bc3ff1c693ab60268595250d3a9e0198cbd1bdf0f7c28fce8f00fa0dbc28f4cab9ce64dac6db451fa8d63a9c3b985350a6e381c28f82c7057e36646f781ef007a3a2407386290f2a1d7c3e082a305aa36dc9b58e7300b6335228fce0728d63a9c3b985310a663b642bc86250d0a147c6cc8e890f3621b4a8686448a3f1c8c38d85310a660b0437d950a8393398c50a8a170ee61c8c38d81b7037e1ca475681c91c4a09646cc82c71db2381c34c83670d0a0aec18894bc839351ac753877319560254396871b0a6214cc18b818b1d6e3b64312851f0d8618840e48d990af2381c10386851b713ade0c585310a6653f2659c05919653ab650b825d04be0fb46c182c11c2907263b981c90e3614c40db87290a6e0b1c34c82c101ba38a46fa8685289d3a8693c8e2a995700cc01e8c9b00660b0466a825f1955398e7318a169d2f3ab43428e029cf3172c1244e63aa1e0fcc1f08e349afb167c2ce8d639ac64dac6be4deb83b21d1c1b092b120e5352e29885331bd61bd428d4a179a86285c50a4d3f876204ea695d4ed0751285e0db81bf012a53ec0c7947107da356a50ac095036e06fc7508a151a9e350c0c88a1707fa34e2620c5350a6e167c2ce8d2b26d634fa50bcd610ee61c6c2988729142e352c34b868308ca398c62384ef1539285e50b8d47098e02540e481b70a66310464a80dd29d5310604a81c9036e14cc29b83b11a7e325406e9510942f0dcc03e836f0a6a14cc96e8d2f2662111c0fa856301be007c9738c951a7e00cc202805b0ec61ffc6e74a159d4202540e48531036e14cc29b93752a0a51aca8b8ebd1882336c1d880dd142a3984661840501aa284c50c84e9142d285675093752a0a545c75e8c4119b63a5c22c8a1499b71c6c394869926a9285604a81c9036e0ec473c80dd19b6101406a8a149d2f3a849ba9517098e3af4a7f4c41a8d61c6c39485330d2e3a5c75b84c7089e310275bc5311d5a119429d8c469d2f14cc75b8e9708b2536a75ed3751d425414a8b946b2a323af2a75c0d514113af629885350a663af475b8ead089e53aa75ec0950ee61a0c74b84591d79546633d946b012a1dcc0e485310a6a06dc299853709860ec406e95191d5a336c73c84c72a21546629985370d0a380c6ff8459098e101460955178ee63a4ca8c95170d0a3802a8cc71b0e521a62a8bce9328d639f422c8095039214c40db8537188e0374a295505a6ea3a841fe9504aa2b14d429b859f0b3a36b49b58e5aaa0b1dcc71a8e552a0a1a146fd55138a6a14dc2cf859d2a0f36a49b58e2eaa0b3954a358e3b08b2131ca7fc71b0e521a64731c533188136c629a85371b624dac73154eb898e30f42518c329b7714d429b8dbb26d639e2a6dc4c718814dd674194db2a1e4dd2a6dc3ed1d853b4e15d8de69d9b14d429b859f0b3a36cc9b58e689d433a849bf8ecd1da64dd61f38e42a36f1bcc70e4ed387d63b3674183fd1c693af626381c90a6206dc2998537182630f421180dd14453a866a183eb1a9d3a262be8e49807a081242ec68b111221726f5d4c10a6206dc0df853326fe536a6aac62529d64ab268cc04b071a346250ac5350a6614dc50a8433142d3466391871b0a6214cc28d851d031a1bea3b9c77329fe0f7c7444ca58aae32923b9d5051a323b3429a85332a263a841bc92dd28d6111c99894dd1bd6355400b80df0c46156c76987731d7a11c49438e490b0a46da3b9c5310a665064a83851b0a3a392436181630b0a19249ba8772aa27541468c8ecd0a6214cca8a8ed30c4a544c75e94190a36147472486c302c606242c2845d1aaa010ca75810aaa27545476994ff1d12131c22c9512aa2b3b34a848ebd29fe3a24263951308b6115c6aa937f1c91544e29885330a6e30f460984230842288c1488c3eaa2303542028a1682d302540db81bf0a6603ec0b48191098e116c54b55098a6214cc378851aaa0b3b34a828ebd2a12543c72494ff07ce3a22a87c58d27055436361950b822a147aa84c0950a6206dc0df85330a3a51c40c755078a6a14cc23984611c923a841c68017088d5416a7f83eb1d1153fe299853729fe4b6468c55038a6614dca80c0910baa0f62a7fd4ff29463b32a7fc3ff29f23922a7ec6f50a3d53ee29885330a3953e6299853707a60f4400a94f58ab24a1aa69c5350a66534aa79c2c70df153ae9ba8648a9cf0bac17682ab044615caa72c7230e364e0c0c5937f0b1a1beaa70c8310fe953663a2835aa98b539403b40ef8a6a14cc31186251a1603bc226546b8a6a14cca6c5105a20a00e464851059a3215ec67994c507021fec3fa879f24f2218ca358ce50d0a348416382bd19be441467754c59a3215eca708cdf0a6a14cca628ce5058e043c690844708ba342aa70c47308be348468594dd8c5e4cc2a62c8630f3a1ddca6254db831e1472a6cc0ef088d534e1bc92dca96352c468154c58a6a14dc648848f00e6340c02c94b1a6d6339aa51c5330a6e526e2e483d0a8e314c429986f70a3551ae2bd85350a6e528c681936b24e2339aa1bc7390dad4e8e3a6851928e14e8654f84ed152d4b2e35f815f062549be03493a2a4130ce480e5197a8d629fa89ac7510d3d1a863a586a0a21b06bc9d0508585f2)) (q (ReplayFast.packedGroup 6 0x218466d4d278b7616fc1ec8dac9a430dc422681c919de3484a60888a9a4311343948c9d0afa015429a85370f5211e43fa927919b64dac9618e7299b715f402a92c31b6d222e29a85372a0d1ca60e48cef0e3614c429a85330a6e51ac2cc872926d6222c717845718d639a2445c1c919de1c6ca3585990a6e14d4394936b26fe36ec22c845d1cd2346471747298e3651ac2cc8dab0e5236ec229845d1b6236a41d88cda8e531c6ca358599039233bc2988533298236a422b8c6b1b65113664e80370a6a14dc6908db11a4e11342cc846108be116c6dd872926d636a41d885911a551ca67178d4b1cd1113622685350a660de496e94dd088e4cc43948dbb002e007c2b18d8b08e64b9c1698e2f1b564abc112838d19de09a41398e731116371a693cd27089b0394071844d0b3218ec3944d27993a00dca564d2181f606dc0e2849d0275113629a853301be039422685989a1f1bcc2f84d0b8b8621046e34d038082218a65bc4610c8d31b63e081f510ae0a942dd90848e5314d429b872897972f2c2cc4c6b831214725e5d46b0e351ca66f0936b1b3d01565b080548b3314d429b8daf26d6398202ac599179601522ccc59f0b3a340c64e805529a6153c2cc8dbb0d0a2d840e4804d19de31b401b88631a161e743cd8c6b0eee21b4a0c8cb70e52544c22e8e6096c303ec99d47298a9e154c73a4055a676071439482eb0b3e16742a7859901f62d846368c9d006e218c3ca879d24fe1ddc65b8dab1a1e14c429b807300ee01540688225050e5232687c59f0b3a166407d8b6118da327401b8cb71b560724677855100e6002c02a822504d209cc6e3823504a231aca0c83b6996f4b9c02a8072993b14d429b8cb726d63272685c54f10c61e5c93c94b29a0714d429b8dff26d6368a677c5350a6e52c2673c037091d337e3e18770992b011465c421780b216d43d0821698db14d429b8d7c88f31c6c02681c90a6611e467294d726fe54246c18d7707c6363a620c2bf1ad130e6042824697970afc38d4b6f8b9621025b3c779100d11e638d877308f22d9c33d937f2a2615f42da88690f3e218c01b8cb096cf11e433d81c90ee614cc88294d7008a15f4431879724f216d4a8a950907c63b3223cc7730afa1c6ca3581c90a6611e4022910510c6535c3ce87f9070254245b3845707b63a0a23cc4790e361dcc9bf857d1b5232c4263c03700b251e223cc71b28d614d429b936b16de11e49bf8e3a88f314dc29a936b16de1c6c0e4847926fe33fa23cd37f1bf64dfc717853329ae38d43b985310a6a542472184c708f238fc5cbc3b7098511e629a85330d1211e462a4b6f8ee615f438d946b039214cc022910510c6535c3ce87770ff20e04a848b6708ae39a42478cca96cf3a6c1f18e7c8e471634951471b8392337c38d8d5b0e46506469c47238a66535c1ed8d428e37013469387730e36081c01b8c948e3718642be8c4129e10f662998537010e0f62362c5330a6e4b62026cb610ee61b14026871b0e46356ca608d390a6614dc96c83e51a851c8ea608d390af653746a383710b26310437882bd0bea17dc69786150b7607d4314941f0b651c6e3b98b61009a1b1438d87290d32358469886850a6214cc29b92d91a862d9c391818d0a391c8e6ad8d610e461c6c29985371a661bec3638c31078231b25b3cd611a621a1402485310a662d9c0c682cd29a6351c312851b0af231043618645283221ec69c9279262d2d9e391871b0a6206dc0df85330a4202cc37b80851a660d9c1898b7a96c31b1402686cb831253ea026c1c9009a337a077c453187101363b981c50e361ca4679822705da339c16386991a4203bc3428d03058e3484a358d0b009a1b2c5b082d5057633ba365c45d08a633fc68785950d930ec41c540ef871e33cc3b9822719ce167c0f886cb1a3a15dca358d0b06e2348434280ef0d9216d4a7c88611a0e16fc42b46cba20a543c67f41f383e615dca7746c58e461c6c6f78b9729e62e5c6f78b67058e0b043628ed91d8e1b2c71446c99a3a33fc6488d030aee392a362cb6f0d8a1b241608e2496df3b0c36382c11c392d9e5cb8def03921dcc38d8729058e1a645b38ec71c0a1a141138e05038a1ca41768db316de0b547694b6785821c6c39482c70d321dcc2988d2d16ce51ac6df8bcb1d2e31cc2748c4e979714cc29b84c717964b6470a4bcb8ee61cb438d8df51db23a4ca818bcb1ba937d63428459189d36fe6fa8e031b7e131c7004dbf9c0e1dcc396871b2a0636fc5e5c62104aa186458d4b67836e1c6c1b382c70a6631b45e5946b1d2e2d9c704845918852d9e0e287290a660bbc5b3822705d934b629881b7037e14cc6908cf3032a1a146398c6d09de2ae25cbcd4f1bde356c5cb8d610d8a1c8c38d86f90ee61ca46968e6309d234c434c8685189d398e6b087730e361ca42998d310d321a146364d2d9ac21dcc38d85310e5234c434c868518e5285650a8ab6972f37bc6ad81c919be01246a787230e3614c40db81bf0a660af41618d2f0622064c69986ff0d962e5c17d8d2d010a090c142929e9bdf0724a518def1a0e3a0c1f794191c6937be1ee83db1a2650647214cab852202c20e4c1c929460fe40e494f907e6393a635c5350a6e167c2ce8caa942f01643b64a1598d613bc638451f84b23a220e4ca15142e398c0e4851f1bde0fb4753851f1d5a) (q (ReplayFast.packedGroup 6 0x15643094b658cc62d925cac14b02922e52a77c56529dd545e39787210e5a1c64a8b55278b9a0f52a92c72f0e5a548e04180810395548602580aaaa3f018c1d5551d8b9e091aa8dc3b7077a12dc1d75519811a072aa8bd32f044953f693594fd005d545615a8314a9671984a595513822a4cda0bac1750165544615392092a1b06e4175550b8026007405955099286106c49f55078d0a48ea753c5e71d4d3b6676c853ca587141c9618daeaa0b173c12254ff8ca2330a94fc049253d378619b82af1bc14ae695c83b2a8e704e4087811728e553f608781389a474b2c28e489183a20ca44488d2328d953ee2b185690c2522862978d9f0d5a2282a79c1b1092d53b60a994eca9e3056c123416d8a1a05b2a77c56b0c2553b6390833728ae53140c754eb897651baa71c5c50be1536e0a98337054e0c42a6ac1f903fa0ba2a62c5cf187152f6390871906861beaa59d48f0d560c8ca58c8930da152b62968d990d52228641e88a0a8f31cbc3968177023251cc0e554778b8a17ca68cc60d1a3151c61578310a8db1cd4321868ea8c7006c01480b2a8c31c64393864f0d3151661bc8375092523f60fe83790c7615ca47dc8fb11fa15ca155c2ab2779513e2fc8498a86f028c635541f82aa0642a0bc31d0d564f7e32186d0a79f033c0e553c583a62692096c499025a124a9dac089048d4e9e99484e4a74313940dc849a9db3212c051878d1db105b636893b502d94e2ea0b86d2a70b0ca45264ea78e6a190c75353758a2e4e929abc30304894d5604e8a48a69712bc2a65339854e4ada998d417286d4c7e090847ca5cf1bdc44a51058e321c9c88252dd885a10844e152c3a5a614f2958c05b29562d9e5b38070a4fb0cc415982cea4d31ce427f853ca4930c948ce510589761a5a096c12d089543261539208a10b01c43b1c7610ec53b660e9831f27153b4e27184dd02b24ca2767d335260d221e43e88869d9b144c2714ebda6d60eda036d47700d93ab62ce93e49c03016c7008dbc9d4f142436b4ea18a062c1a74bc03729893a4e07a81ca9d13030c04180871a5638bc2094e7d806e197c02d8766826704cc1764e75806e00f47784237846e1e62739ccdf0f0505ce41e87e682e305c40cd81729cc71c8438c94609cc30c0c1a24b5f98962f041778b5e97732f3420d8bb89cb7057c18a4df59bea436486683e321c91e862cf87830f4216ca50dca1b083628f2725cbb908462f3271fc35d1a461a42717c06709120eb2715c01329a938a638c87270cae1a62712c307049138560c680b09c0f41cc95887f09c034c8c0384dff8d0a48fa6facdf521920fa48614df587ca0fec86a4def88462bea6f0c1530621375604280ae9b8f0c4ca2b815b016536163148d849b7f127c9a54db78af239d2696c1d51a5932862bd8ca09b631cdca314daf83a651b26d6c1e1270936ae251927c9aaf119c6ab4d0f8b16343a350c3510d4136a62bb8e2a9b47079409c4d9f829a4f126ccc4f526ad362e29492489a5f04bc697465f806e197a6c4c0451d9d0bfe19182fe9b070784a2c4d7d83a24e9a3d4c1e7279d0dae1b587a890eb07bc43a47f18e8e1fc26bbc0c325e935a63a7931e9ac714cc9344d6180964e225b0c46116c1356e23483809aaf16141c04d55899a0f5a16cc66305b1352e0aa84e09a8f07842a34d438e4e1c8431e93529a7f019c1d44d39837206c40c84d3380c6072a697c22105d934b61ac92d5112d34ae29b80c30395349e0fc83750b5602d262dc5290a5a316a690c5d50122145c1eb4d198c1215ca685c54b035e06cc2718721251533e6318865a99d7023c26a83d699ab02141244cc38e321c8437c4ca383be0d9a64dc1d302d931ae0e893de9883165499c4b618082355223cc627054505a6a5183f91d85013602681691882393c5b08478821301040844c41809a05a429985371882072467f83df25b238d2620c04d0ff205a46bb857d089a38ac43487938f3e340a0b4cb610b22072423c8169249a34720b4c1c902d21fe42bb844d1c56218443492850f3e373c202879319ca341c01b82052a06094467547938aee1b146c1871b806e218a0b4c59102d207249268c9082d353746618591250e012c6488d4b29f2332c0b48cbc8b7f4e8454c404d8ff216fc026844d16c2072423c8ce519f23474022825b070516fe02682c307b211342bd803916c207246ab8ce487b33274648404d889a0f645b0857b009a1c6ca358d89008a1e4a1ecc7f907b211345b0857b08f2366402288630f3a1ddc2478cd487b333bc113844d07b216fc2bd83811d421fd21ecc44d16c21c6c1ec85bf8072011464d43d988ae15ec1b6805507b216fc9428c6b10ae07bc0fa8c4098d7015421a8629072e016c15f8ca28b7f14c4299879510c631ac6c743d98af616ec2df83d91b06218ca718cbc99df2d84026822899b7530468c4c9d96c207223c9c79319852016402879c8b3300d4247444d889a16643fccb6100991ca60e281b71a7e0e2a364c59500a21b222ccc5350a6e358a226c44d0e361ca4a3585988e5311340e48cef193a00dc2be81ef00aa0dc46908dbb0c4a1ca46d587f91117215c95e47f98b760f646858e5a8e530dc422687290e36327429a853726d6336c693879d0ff21ea4a87888a9a4f53dc64e4cdb9a4236ec3128371089a0724677857d03de01546db8d2710ae) (ReplayFast.packedGroup 6 0x3ef41279114a123095c12f90909dbf565476f4f999f32426412b8f7aab2b095c12e8f02aadf44b4801824f21c10e3eab7838eab27424c1298f7295a32b7c525831b15a1564617d8d84ab1f4284849845d212d563623692eca5f70cfc995405f80be4bea9e4d26b218935ce6b98589008a4f22ac5c58521d13d2681d904b08ba410265fc0e5197d16062c0857b21cd3cfe2be85830b1247d279ccf3908e6117c8c24f39a2e611848b44efd80be07c403f92fa9df73ce477d8efd08ba3c0279ccf3908e6117c7a44f399e7e118479c55898c4a1922ac3c4a117e955fe32c957e9cc71c8438c86fb1cc655fe3289352aacf0c6cac555538c124ad4a9a554188362f8276fcedf04a23b72899c24f226541be778906f1e1954fe02c806c9f3309447cc406d806e01b2a9bd0cd224a09348d15525a4d60502a77c24d237948ae91591eb23f2114c8f2522ba45611442339236a45748fc22e922a8c7718ecaa954ed8b06218aa62c03700ed52f616486f5059d51ce4308da8871f0e3c53b5251841a3b6632c85969d2710c45398adb063e2dc25a5c149045a0bf20bbc7210e321bec73186511a3104460bb828506860444a5e81dd29da0a4408a954f268207040928127031e3a4c05480a703ee54dca7e4177aaea05da1acc427175505de148828502ee53bca9f835916950e3e5bb831f15c10d661ac8285052205dc0f181110e421c64ab39551071e1bfc37c8b79858608a21c7d5670252048c0dc94fb0e424ca428e84e50b9a4b1a1acc285052205dc0f1828d02221c8438c83590dfe1be416182c52b0d0d6638c93872a7e53bc2738513071e0d645a5c1e301ba55aca39435983c60254ab3812706b211ee5d2841d17590d66218847b03a20d64535874505362d2c1778b4694d7302c1778b5488f729545448a4924a2299a218c431064a0c6c566443194920c64533438f83c60e3c39080dd221a02fca8e957c871f0ce439094c51b8e55f408b934082ef0a4414281110e421c640bb86f90cb21944970953718d634620bbc285022255fc76c81e301860a4414687210e32139caa092e1012a1474ac480b3004a549404180870252049c20984e5071e10c49948651255e1bec18b847b02ee12741de417794d605dc0e9842716f105de5708bcd0bc605da535ca77084e29e223dc47b093a04fc07d8a6b02e21e343f39395271e5632535ca6b084e2a942518ab488f74d1c53593472b1a1d149ca829b0fd205244148b9308f62e6aac6cc6f17321d04ac5c1490535562610581172b0f04e4aa8822896f32de45e9476783a21d9a535ca57155e29ac9288a4caa8355fcaa0558589864bf2ac1c1f7041600baaa0c1e301864b84a8595410166045cac055418c1a549404381292a81560609c813f0252130a76cc60906725604731951d00523b62ac0c7210e320ce4965851d0dfd55fe306860901861c640f4854b0a264b843d49387256a542caa0557d86720c4a8cad19504ba42c2749c7210e321bec16486511d2553b6a7682bf28792de671f8b78aae33f3412e90bea8873f3c88f824f21814ece0798446a4a3178ca215075aae2293c18c8a6c98d7006401380b295574944602435986b21fb43f2878f15561f643a093b3053631ac0a58b80a0bf41d422e905eaaf7052c2778c9aaa532eaca948bac972b08342f943618e8a0d825b2c66116c90b5e33182d6968f052c0a48b4696972e54545426d845a09b20bbcae1164a2d2c5bb8bc7045a04843328176aad307e40fb8228aa5310845d24ed9867253c476c81fd1a3151e616a82fc9db30ce415794f082230a4414285c50be60834a9481e325c20444ab44b7995c629e4a3c8ed916f105de0bb847ea8f3141453c4177904e1ebc13241118686077439087190aae15742af820d0cb20b4411486fd059604440bb947905be1cb2abcc11505a121ce439861aaadf55bc5358319149955de3a2861aaaeb1c6439395738caa1a62ab8c32506362b52ab7c32506362b4aa73d4d529cd55b6595822d170553c680d94f1203955ae0d881c101b955a611495512acf04e4a92811701654ece5428a6714aa4ecc524447b8cc211ea8d6d1ad07de0f748cd51ada35a0f6c8cf43b586ea0dcc1da5565aaca0c741948a6aaacb2e7418d8ab29d273a4c1594aab8fc61e3cab28a9514de367c5555565972a05baab1c4b325395586aac8a02a61f06e40e0809324d5487e32184a509fe50ca453d30f243e229c20083fd23b5557e02f8218aab355644d2832313d5557628a93a4aa871d04aa14c438a1e13e42858c42aab713c44505559863a0ca44d15557883e309aaaac4b302794df62138a008e5b1cbc396953326fa0892a10c4b72841554e07c844aaaa3049ca99554f822a4cb2a86c2a72a1a0c423b3c66305de1d9aaa6c1af0a9501ae1d2806aaa97078494e49e58cc22792aa4c019004e02b2aa3c39d00d555164a9841b12914e8639087272741550e39a8bd0a717141c9c54e938e5e1cb40788e92aa830eb4209553f8ace15b4309553d8e820d72a9bc3752a6d54ee53b8b7706462f42a9cc5a3075d54de1bb94ef2a6b030c2094e3f8e7e1d045e647678e8238fa100c0370ece0802a99c0652a2d519e6979466aa63168c1d355298aae54a2a97cbd514f20c8c5bc544fa8b2513aa96c7410e8a302aa95cba9175e12845d34bb99772109c20e8bb6aa53))))) (q (q (q (ReplayFast.packedGroup 6 0x17d430a861f085e1cc4068848d269d192e287864a900b2014a6555f781aa32baa66c0871d6b011c0574cb9810e02ba3c4c43b1d6a1e2465c54c5903210e29f9c3f11d8132e665c83f126f70fbc7604cb98aea163c1f78d8d008a4a4c76b8cb91d5d3b5e296852908ce1a0c76b8380997315d40228d9d1d32156ca4e8d4d08e632e2949c0451cce532c9429292a69f4bfc994478987e61e22768c4cd090211123c4c789087615d47688d9d00720fc464c858f19a53b463c48ed10ab24d3c2c78d8729920f6c6c0534f89ce15641f883db1abd3b5ea7084a69da3338c2c783f11a351e2675a843b03fe165c1f987889983011c29380ad010e02040418c8526f51e261ed8575008a36742ac93f30bea330476b80b102c606249a7804508e60e043fd87891da13b5e2ba80451b3a156c2ac8d091a0a355426680250895330630a8575008a36742ad852f0a520344217880d102e203c942879f0fea532c1c0846708e63b5c2ba80451b3a1564a7b94c5299233029f9c3db0dee53342ba80451b3a156ca6293f31a1233dc2669335078633746748473049a35ca9f9c575008a36742ac94c9256a145c9c48cc1008e53dc9f98d44a98b034465d94f70f3a1ddca6254cd8aea01146ce855b299a341473d80b125fe145c22554cd8aea01146ce855b0ab257dc6848cf7099a4cd41e18cdd19d2093423994ccabef532495a8d63016132a665495ed8dee17d275aceb508754d3e6a094c91a893b5e6848cdd1a0252746864ed188e6001275acccf1d6a0fbc75d4ec582c602c275ac5750072367474f855b1d224cd46a98eab88e6394a748c4cd07b63a1a729c52f0a5614b42948be9182630cc61e8399095e0eca6cec45d07024d3c21c4d5f9d82346c74694c91d4910e6295852d0c4a10e268fc5c31b8533660c4818d1a6e3ae470640df8c4a320c2af855d0a5614b4220843901be03942298d371c7a011c0c4802f015a049409b8d2a887757dc6af852b0a5a3364729804307e60fbc1f883db1a3e3b1476b8e910b92021ca648eab01ca117c21d87690fee0e042c48d9d00922e5473bc291015d336666c83850b1a3b5c1fc93cb1a3d336666c8ed12bee357cb018eab2bfa3ad41d895fb1cee201caf6805b0ef24a1c0258d1f01aa57baaf6c5750b2a16346ce95ed1dad57f6296852908aa12a4afe9605903220bab01d6030ab2163476b83f907ea0f7c68f8ec529923a42b01d603249a347ab01c3f907c20fdc76b8e911d8a17246aa8015250d58062e48d54abff0204043928aa99714bc29694caabfb14ac29680e5087557ee29683b119b252ac73b55f98eae4baaafbd5f72bf23a42afbd5f71ca60f7cafd55f9abfa57e468f55fdabee394c1fc95faabf357dc72980872bf2062476283f52bf7543c76b55f9abee394c02780b2abef0f6c74883f307de347c76295f5808e06249c455f38c520a8aaf8c6890b7157be0198070abdb201c942879f10c2197c2f18dbca60b181c98294448bd31b1c2bf85e8abd754146e9928aabd30d4c3368730878702441e155e180d25782af3c1e70a8d57963358698abc7006401380aea49f493c1125355813e4d52af0c5ab0755577e33984988fbb05243ee93daa4cf18dc31987308603499c18055dd8c5a18ac39855db839e0cac04d816eabb34ad435e85d50625575e0ea95d5864e0d7aae9c1d506320d7aae8cc5d063a2e4aae7c46508d605c2ae6c6690cce15caae5c7552b4146363a8936f0cce193434c517fa2fe463422e916aab9319acae3c399259a57160e08416ab8712bcae0c399077556fe14a92a5819a184495255bd87325132addc02707ad33c63a586b10e621acc95a407799e20fcc6fb407580ee000403a55b9866e515aadbc75309761512a98c3a72a6256d62d38730ab6716541c545498ea612fc2a44151822604341aa9365039605449d7539183f20a02952d29126320a0291ac1d506bd04060208863254a04028f1d1ef08b6478a06bc1d52722035a479d23523ed23c647888f3005d56c631882b2993f155c64f4063874e0eb4031928aab5f013c1c355ad8ba20f42ad5c5c70be1568619e8ca2809b01343b9410b83ce12fc082c7532539001608580050209559618e8ab6aa775594a9d4d5b806a356a5b0c58716c13ae62bf8eb89b5713a46d545818b121602aa1c73f2a8555f635a957c9c7f1cf471f4ecd8d663b326abc0391aad53ae3a994ea855719c41554de18d7237829bac6b326e904ce33b8132a87b0ceca1e549981ca5262ac3d5a12b0e301c24f8bf8ab530b2437982ce9fe73fcc1f883f907be3f4aad3d5a707e20fe47d755a7a2e20fcc7de55a584ba423aad1c73f0a7948561ef91669fff47a47ff83e72429510e8489442ab0f56842529586ab432fac5f784a317cd3e4e7c9825d04ae424a7c9cf9304a23dcaacfc983131610cc4bb5091ab3e42428edc5cd07a144ce873913320193fce7f983e107e6476a7f9cfdd07b63fcaacfc25f04aa096c7b55091a1223dc41288f90a1230974848558f8e421c9c24d81b909c155be27c850518793e5eab78f972b1e094c7bc845d1f053e5e12c824d1f2e11747d0559d9f8e11747e8559388c23f52ab7d56f2b2548d691a845f210d55be12682591f25533602294cc9f333e64ab7536d9da61974012932926d9566e0f492deab330a9c80d55978afa016c0365595a166) (ReplayFast.packedGroup 6 0x1e0606f95f70a5e14a4217861507c217cc2e48e328d2f188c9f392671bb638e40738440878f15e49a7407f9906037c29386970f0217cc2fb874b00fe0f1c30382912bc620241bb94d71ac6499c9d583b690134dd440a8410878f14bc2958529258e4dd4610407f8c2a14bc29480b101a210bc406881710121e7c14594471b8601fc7199389009232bca7b8d7480ff14bc295807f0b860f1a3c0cc830a5e14ac29385290b7615842e385c50b92172c7198dc300fe0f1c40587ff101e532c71687810162542c068842f0c2a0f742fa8e4101b21bac1de928b0e62121c1d74781902a38cc9ba8780902b14bc295852d0a5231441cc8c208f0314bc29485f50c2a10bc1ee80d11c82385470694570f020e6457c8c2b06422e2a3c0c52d0a522e4c584832118b91a5e06f843b0a5e14ac29684ab0b7615842e385c50b92172c7198dc300fe0f1c40587ff101e532c716869703c24bc4aae85f51ca64d2c7af8c570c86315234bc52f0a5202c4a8580d1082a10bc1d78615095e17d42bac74d28dd12ae297852b0a5a17cc2fb875725e202c4a379487095e144c60c94d70c0e105221ece4d01be10f40fb84ab19fa01242ba86970be617dc9788caa8d2f14bc29585bb0ac2171c2e285c90b9638cc6e1807f078e202c3ff94cb1c5a1a5caae95b917ba2bbc5c09291045a2ca234bc0b12a1610541d54575990614bc29585270a5a14a44a98bfd17be2bc45fa851f0b8e17142e485cb25224a2c6e1956d01860204adc80aa8a3f17cc2fb86070e961acc398866f0f0112ae06f852b0a5212ac28f8bfd07c2028c1fb8e33150e39042e485170bed147e28f85c907c238ca28fc4ab0bee4bc429580a307ee2a142898e40895714ac2948aef15e20f841fb8e331c82172428985f6887b35d465794f71aea00dc21d85790f2a1e743cb92850eee49e4a658e2d095638f421e8e39090249bc6d3859f00b216cc2158070887b1e743bb8795103214ac2968625087912ae3ce8837095610ea06fc0df0b2a156421d85290a3e364c738869707be2a542ba8d81256a53246c388151ae21b1c5dd81890a2a145c692846118912eee1ef8d611b0120560c68d608aeb53dc738861907be364c02585750a5e14a43ca879d0f2e4a1440a9279299610bc2dc80d10d0632e472c94731cfd2a5630c83df07ea012c29785291b1a3a0404394f70f3a2054959842e8d2f037c2c6843b0a3e3d446168683093a364c73880950a5e06a438391050eae4b8ca4286210a8a552c39387210c0e139c70a86970df630c454a8bbb0d8e0a6a882c43b01be147c7a88c2d0d0612742c68529296e525c8828c06a96f14bc29685291836316c30394b58ea21882882c43b01be147c7a8849d1ce2364c2ac9104a92f1d443358696a20b0eec1cc92c707be32ea616c51f08761a0c24e80df1ce218646c985570a5e14b42948c2d180a3164ae08c26985b012c9e583bb185a4414a7581050ea606cc0f08697015a38ac3358087296d30b6297852d185a570c62f4f519b263d44738547387620e1a7a8cf5129964a14a394f51998a32d41d893ca9ce316542c68d971b2615d47a88eb319a653dc3ca92852796532c1d88e709ea312ac41c879f0e36334a255c6830a5a14a42554ed18a5a0ec46698e71006e4ac2710c52d0a523d423c4c0d50f121e743bb80749bf337e46714d938b1a16546c98d9707f2338a6c9c58d0ab615d46c98d1b0c32388400b8165191e342499494f70f2a1e5c9429279299616e4680868309023432710cd1b0c320e1c6fccc8f006e53b43ca8797250a49e4a6585b91a021a0c1d88d0c9b271e241fc858d0f3a1ddc6698d3b81aa01d268fc0d519a52116205951e8f1300f4103451f81be147c68b858d07f23b2a28fc0df0b2a364c2c68ecb0ab210ec28f816307ea0f7c75d8e87299206240c68e9f1aa638843638b608a3f037c025858d1d9602cc04383df1d0d037e3c480df1c8d144669b80472711037e21d87890a22147c72683f919fa15641ef8e33299238e404392c7256a135406f881910f2336440d880f0a5e14a430c8597085e012469d451f8ab6163c7238d75108a33f41f08e331a3e383428f87950f3a4a1441b94cb105e38b471e8ed11c7257dc2c78d751c8e383428f879d0f3621b440a85750a5e14a42178615296a189432286851bf1347e2c78d75108a33f42ba86f70bea4d3c30a852f0a521e7440a95f7085d2116657858f1aea391c2ac85750a5e14aca7b87950f2e202440c9279108a38cc68f842b0b6615442cf83c71b4e01fc4208dc29a3f391c2c78d7529ee1e5440485590aea14bc295953f00da369c00588411a3e0f1a9a7c03d10c521162ac808729ae532442292c69cdf1864723464b99b210e405684610c95211671c84d501bd20ce29f8620905f14b42948683094e11ac2298d371cde38e2288c7890a22391a325c0471a6d14463c48e41087615d41fa8e4d0b1e35d42888e3d0c9638b4a658807250a1de44308caf006e016c038842b1b79192e2c78d750ab615d465780370c9637e434293e5040e154ca4b464b88b211c471c949d1a6d00160b180048a231e24720843b0a5a14a43418465094e20bc4198831250a2064408884510f6532c21c8e2d1c721e2472083dd1c660fd472683f719fa535c26b8559258e1024641843b0ab615d4297852b0a4e14a432585110d86)) (q (ReplayFast.packedGroup 6 0x391a03fc43b0a56149c294807f0c320fc425385b10c821e0464183df07f238cc67e80870a2238e4217864b090e1da42e885cd0e6214fc3f9839907922ff23f9c52f0a4e14a4a1f8c27096a1ac460a8a1d0c8630aa3b4c4891906149c96392b5081613540e581830161192e71980870a2238e42ec864b258e4ad4204852d0a521da461a8c59296e1884321874b18b91da629685410a7e145466086211a6e118461b464b8a5e14b429485610b9a192c1e483af18361454715464b8a5614b42948c511066314a288c481099a35542b48444885f0fc430c842f0312336469b887908c25312217c0d10a5e14a4288881b101e10ba288c43908c21442320c5b1094e01fc06f864107620fd41fc92a31a21190603f83f11c820fd403f45b180fe0fc42d8864107ea3902320c07f0b62037c319c3f507f24a1c0258d108b6301fc1f880df0b6238b41fc86328b6301fc30c83df08760fc42bc80df0a5e14a41b6859d2996200c40092850ffe21b43b4881110c210bc2d883f901a219043198e391c6633f4043864a8c8315e43198e3319fa1334a64863b1ca616ec6ed864103ea2162319d24d18821fca253c43b00fe0fc431984a7105e0fd440b44a78a5a14a471e8e390d06114c40984a6905f18cc03f861901be10ec297852907be20bc74a8e7f270635242308439103620644078879085e3ae41fc80d11c2e34340c6804b010e02b2417c0df087620bc235845327063512417c43b0d0601fc30c85791062388240bceaf1d32114c40b463380fe186431983df08761a0c1f8857907ea0fe43c08e331c8233f4a648569105e20c641a88650b711e0603f83f90c3210ec2bc80df0f0231046fc83848f03037c926463380fe0fc406f8e3d07f2493468643c7809202aa03fc43b0af2037c03f83c70c661e049438c412832543c0188ce31a1a3374647868308d64a64039800d294d1e0603f8c4100fe0f1ca878780903f171c2e484dc902f3abc74c8e211027581421c478180fe0f1c319878107ee025406f843b250e4ea400a83e11026205c06a809f198a324c64c8e2110ea1e7c41c48178a5a14a440b8399186a566c51048178a5e14a460a8a130cba53ac73f8683182d204e1f080151026035440b865d1cfe11ac6a04817901a025429685290732205c51792df03ba2a8c0518b08902f14ac296959b145a14b42898a350a5a190c0858a32902733142358c92901b35342358eae901311942388d48900b17242b947818c66037c34bc3bb070918ce06f843b0c664a1c62093a92832543c01883b10fe61e0423084710d2d1fce6478d0119c62014a7b4697a7520ec406f9287002a543ca0c8c410d2e10ea3c0c52d192634f406a92b08d2f1e043f983e12996201c400879f102220246a68d452c023502319c0df08761a5c94380150062012c027805127520ec431984390f02532c40388010ef21e7c40887f310123374a638c92901314bc29494f710ea3324647809f04b210bc30a8ca88fe7338c6c38d8d07c258046c047819cce340472f83e12c023962319c82110361e7c3ff94cb0c6653dc6bd469781be4a1c025805107ee338c64794f70f2a4ea494283b129963402319c385076232d2255c3f71a350f1e03f80df087614b429493831ab20f1c759868308d6129c41c879f250e310401882071b2d0f1e6208385249a365c7688d1f1a3501fe03f83f300fe0f1c21d85790956367401c8cd2895712ac1ed8e8c89570fbc1df8ea51d82357c2668569266a3aac6ac43c7887615e406f852707e60fbc1ed86330d2e3a0464284ab0ad2171c2e285cb1b960f1c4068e130f021fcc4048e7b08ce11cc3758e7f1a821cc424190da901b14bc29486f71c2a17d40688615085d0f1e2bc880d1026203c9428819106a1fd4a658817087238841c08043078d205e233847308ba0f1a404cdcb0ad215e43c08e7b0fe6119c2398e7f1a82062486d84b30a491fce2bc8dcb0f0239ec40488171dae0e0473f87f3250a1124a6584811cb1205e02280431b020aec6a04809862e372c2bc8de3252a189c17d88091cfe1a0c7108647106221ea404c52d0a522e3c5bf84af17191e0622e8d9d0872011402188211b0235043e382bb24ee378a255cc850af2149c2f985f70e961b0c36f84ab0c46187493388091cf512ae2f9861d0bee17cc3a58c850af2149c39884ab1cf6367401c8cba895717dc29783790f0212ac24684830ce60ecc4a38572895714bc2968529183612ac5ed478186f214ac296852908224a2c2d3848d037615cc4bf8ecd12f51a5e2bc852706ee1724a6b92c70be617dc303874b087a00640188049008e36747358cf10a3e1a5ca6492671b1a15cc2d392928d2f14b42948e991a8a144c2398c348c67149c6828c771a2217242f985f70e961b0c37b86df19ee1e0434b86331017187439846338c4618cc684880988ba10e4324881f10fd1e063a58c770a4e14b429486050e62169c3398781082e022c1eb8d550a26342422e8c348f0314bc296852907a2144c60d469786ee4d142b98ce9004e07dc0fe8d5519c633b46848045049a564221ec0871ced0f1e2b485c91cf6396473f949d1a8101fe726843d00fe33f464180df0a56149c2968781101a4a1440c94cb1c5a0dd41e38d7503ee0f841fb8e331c8217242f985f70c3a187c36f87310b4e1a5c2b943c78f02205c3cf83c70875) (ReplayFast.packedGroup 6 0x5344410482f80fe14a42c8858b0c42129c4178e470c322054602482f80fe16442c583f1094f3934759845108c63a942668ec0888701fc2948607094e110c2c8858b10121334204854507663014407c80d26f63932406c3f11cdd110e03f84a70c5e1c9ca2c86090c1a110c2b9480980fe162c2c88803872619be74683db1c99129e3938b8b0925110e303872700324a1c221854528de552c94e85132a9206c4a71849908123fca221c5292802254221dc8bf117a037c21c87271a32110c24b44398d6e1cc4945866f079215ca217c1a90e0e21ea03fc42f0f5201fa1c9c3df07e238ca077c7190e2e571a06fc5630ace0e8c5c0407f885e129c1c980df087614bc296807f08721c643a987570e9a30746318c5f0856177c51981e9082a151c26687ab1d4a03bc759443987262054217407f885e129c1c980df087614bc296843900fe190c4018545253a144c0d98c1f10124a2a401c43b00fe190c21c842f094e0e4c06f852f0a5a1d5c3a68c1f10061054404c809171901fe297852d182210bc21c839300fe037c29688150eae1d3461b8c3b0856177c51084150f563b2a21cc67b085e129c1c9843b0a5a1c642a2946f0a2610e4303882f100719ec32188030c9710ac630442f872601fc21d880d0c96203c217852d0a52304c60b880f072614b42948c22982f203c253839301be14b42948379182e203c217852d0a52304a60bcc35088625cc5c0480d8726203c217880d182d308e2498c34982f14b429483bb18270e6461a480d8876037c1c9807f18252026943804f101220342668c1708d6118474a4c179a92114c6a2480f8a5e14a406f807f0726203c60a843b18273ac423593831aa52eee0ac802e971b2e34233846508a639042668e38971b38f422e846d1d2a1334757480f87260ef4217469b8e921a6a325c64b1d6110be294852f17be129c1c980df0876149c294842f06f2203c221895117d634645c0848d07461adc2b983c92516071c061873114162e345c7c42b18092e3629385290d621d446048643180d2e0668c8411082e0f240e095df0ae510be2968529170201fc06f843b085e30d25c0c4a70726124c5c0872717171c842049481092d2e06094839309260e8c1ba84a701be14a424b871f0cde2ca494583c912a215ca594c1bb08161392249c4950926070439384168a9b079c2a64641820a19aca79435da7ea0d722d8d5bb0ae5129e295852d094e16c43208b29280e315a594c4a70a5a14ac32085b108764e1c3a98c550c8630ca320c393094e16c421d8b2907322e04085864097030e4c2538b7f8e9a2052594c1e7020a4a7438b87190e9a1264ae2864093230e6c306841690f70ca4418c09d053516c6295843b0726129c40a87530b6120560f3929c8b631d342d846418a5e14ac3208c128c97119c72344a78a5214ac5fe85290a5630f4294852b0a5e308440a83930a5a314421d84a718ca10ac51b80c3082e1c9caa9956b0931129e40a852f0a5614a4610852d18a2181c97a84112b92070404583d718ce4b342e885c90c861c5c63492f70df60d0c28e43938a5614b429484a70726192c62848118822104c39387698382126a1c9c39300fe10ec43d88310ed2204420884130e4206ec272476990f60e4c3b48411072621ec3b4953506f2129c06f85290c0e2ca422188c59a32264421588c4965314b42948b2918b11da6418876900fe10ec1d88e4708da3a4475d4b298a5a14a4a9a8a95885628ba516c6b309c920c61c9807f01be0e14418497b8e3e1c5434c494789ba137c390942690ff057c9e1487b8a5e14a425388658a5a306c25b8bde90b314ac2948c3c8ed3037c1c984a710b21da4297852b0a5230544b98c3d12ea0e6440b93a10886346242cc4a7107314b42948c34894f042c25e84a6887314bc296843890371d3440d48359c660fbc740483387b60f7472048319d0e0f6c723482f944210ac61b44a7896614b425387ff0a262f9c418843b0c8620ba418c52d17f120be2968bfa894f12cc295852d17e60e4c25394291a15129e259807f01be10ec297852d094d1906297852b0c81206e289954d1d99205e208928b09020e8c0dd86b709c91aee9d084108d6f1adc35d85729027181c94548018bbe3b021c9c39300fe037c75d83ef07ee391c9c08d16894f129c60847818186105a253cebb08da11c472381991aa50e4e03f80df0876200425384cd072510e66088c1d0c86307a1c9ce9f102239b4297852d076e333c3c0805b087253a41c948118762333c7238e9f007216146ce44a79002129c295852d0a5212f46284801894e14ac296880117e5203e296852917e9200626684a701be0e144004803946a190c519480180fe10ec2968e9f1c8e11745f347ff8a5614b45f947f38e4e102424d44a7894e14ac29484b30c9712dc5fe45b197d2300c3218c008a3f122420581ca894f12cc21d807f0c96133425387f301be01fc2d8864b06f60ddc293852912e60fc41f987ff0a3e3b2a3ffc52906a231dc6458e5d00de31ec63e8b8f1b220bec64047f380fe16c432592c707e6345a325c43b01be01fc266864b1c8e1e069c18e9f08c2354a325c64b096e1da62948bea8c9701fc06f84af070a391a2d8c5c90b6201fc76545b180fe037c2d8924d07f2345a320cc230c8630922d8c07f07e2391a253c45d1d3d10be74f838508ba))) (q (q (ReplayFast.packedGroup 6 0x1c1c296849d0cde19041558b51152a2ea497983170da222743c7816f17170fe41f98e4c952b0bbc448466fa70e05da26cc07f02ee13649c3864089b304b403f82890cf6103c32d862b0c5a15a429384d90c0e1cc40e38c23190619bca6b83f318ed1366295852d00fe314c6bc85df1c9a0fcc1ed8d1b256a3a32207c177025a01fc295852d0ab216442c592eb081e360c62b8c530bbe202472692b50749103e24d807f0b164bac144867b130e05dc096852d09b24e1c0f38bfb0a5a20241e584cd09aa103c2ef8bf6881f01fc2c8858b184615742078c1324d634aa26cc177025a4e1c3ff449ba79a05de144867b025a01fc295852d0a5231440bb84d909362a8c400865b0b22162c40748018c5a18bc6a5449b8a5a14a462e85270a1a322440086072bba126c32d48018a5a14a462e8c591af2200226cc177051219ec03f84d91d1615a460b44d9825a14b4294817718ba25fc4c0852b18a201fc2938a950b224bac62c85251dea2024611842b0bbe0f2c2668a2f1826030c26c449982be21fc2248498952b01fc0bb82890cf6196c317862d09ce14ac294852d025a31442928ef51ba22a549c0941d145e10ac9758c58952b14ac294852d025a314403f862f0c5a37441e5862b02ee31744bf89810a4e308c5c58607081a316421585df145e304c26cc1dd251105de29585290a5a04b4628807f0a4e1acc61684d90a2e1bc454a880902ee4a2c20881c701862ca4aee9329002e3afc5c7d2871fe505de296852900fe1bc4616897f130205da54ac12d00fe30b426c86f1152a16442c98ed8952b14ac294852d025a31441e4807f185a1364378897f130219440bb8573152a4e045c7862118b12a5629585290a5a314461285a70c42105c62c80c31529227e03f8d5907f20fc466e94c11a6d136629585290a5a3144359897f1302149c44f83c918622a8c2858e1b09b251d45c944d99c3614ac294852d18a21acc22484d906222e4e5c9831b1ad22f1a618c6b30dfe162c0aa8d630c5e4fc42b98d19032606cc0da95b5082d30b629585290a5a3144359807f0dea1bcc44f880f0b224e044a3c633095712ac760489f9da618bc4a3482f82be126635f831085131264296812d0a5220bc5518c5b00fe195462e850d0512227c1948bc7166f07941b3489f825a126462d85290a5a20bc551807f0caa317428682890a4a386a144c52d0a5201fc32a8c5d0c7e1c340d48707062e1b4444e8893113e1e3c3ec87ef1afa2f1c1988b091726576c9ee8a2f05122cda417c4990a5204b42968c5b00fe18fc38681a30e0e195462e95cb178e20bc462c8c5113e2fe63f7835e971f14b4294842b25c228ba5c6cea508be3932462c5090da120be296852918ba0c9c5844499a70e04b4296810b17f1050e33584b5259904b6294852b00fe04b40a1849917fa0e640d984b709265244a3e45f9896e0eca24dc58b0c41126609681b32ac5050e09681b32ac6050a207cc131c9a02b41d2c3f31a35050e09681c70a4e01fc0a195dd0a5205641c9841106ee0e94241840f12a220bc5c0440f825a050c0ac83a509060e4c20884cd0ce6071c293807f2bba103c00c855f08734a1c1d9440f86ee01fc2fc8b80881301fc75783ef07ee38f4686859127010e960a1812d02b20e4c335871f038e149c03f95dd018606ec24984e11d1612dc294862107472e3c50543938e3e12345944159838e0704293873102b20dd41d1840b073214a44a888090d6d056624d84d70821050e393812d0382103c24d807f0c5e0de424c840d018612cc303852910122312096c439117a04b403f84b70c8204a45c681430826105c3f9862f099a110c4074143971a01fc320843902861acc09683750902121c1d28c2d08120e4c272894702ba05643788c13005d30b6359807f0a4e4a2c61287310de206f42704b8d985a14a44a845f9888616444074143985a10e4096807f028612d41cc944d08264bd420b8d79130e17e42c8938126fe196c317958f0fe6135429281b12ad6063c19e82948bf30f2c1bb8529101e13343f985f925ca304a4c3c55f0ae2196a407cb8d130d050e6168439117a04b403f86410cde0f2440786930286309460bc58b0bed050e1e583c906ee01fc32085290c0e25440a18c05171a203460b480f80fe19043378c2d087214a40948c310c0e1fcc6bc8c05099a203a618c4390cde0f2c1bb8c2d025a01fc29384170902121c1d28c250b16196c2b8862d2bba06f46438c8309c2117c29293af18f130b6259812c984b2e345c58c2399060fc46454c179d8213343f985f918273a94726845f07e635640238d1a8cdf4a2c1c988090c0e538c3374887910e1a2a5c6c3ef07ea39325c5c5270e62134c4c3d3f31c8110e609684b7025a12cc21c48bd8c1a0e8c20b44398a5614a45fe412d80fe10e445e8727025a20163179306825b1c9ca2c812d081220144048d18917b10e42958529082e0e6440a8bfc900b14ac2948815130d19062c8838488870ddc2c58804887301fc293852908864a2c20b837707920e641d1882f070a10e425388bd0ae625442a284cd0c823a2a45ed5dd0c5e22f221cc4432516105c1cc882f00fe0fc421c48bd8c56070c24b4439a516105c1cc838507460ddc2938c832bba10e49a281f703fa370c6ba8ddb04a2160c45e8e39091a135c39848bd8a5614b431480e70882) (ReplayFast.packedGroup 6 0x14b4294852f0511124e29480df0a5e14b42fc8c1a832f14a406f852f032e124c1de8bde892714bc29480df10c90a2625b8c1a82b30fe40ac419781be14bc29585291842065c28b816d0a5a306c03f8641250e005414484b50cb615a4316862f07aa3742144c0df0a5e14a403f937f0a5a306c0e3c12903b604ea0cbc28902da493403f828926fe14bc29480df0a5630840b68947100205544b38965038e15840cb428980fe037c297852b0a523084400815502da259c4b2852d1836149c144880f038e15843398409032a49840da81dd143250fc2159107184e12d49a984930996196a0cbc19708131bcc2fb428980fe037c297852b0a523084400815505110e8e15e8310851305b4297852901be259c4b2852b184201fc4078833038e15849638834838f1adc22184e282db202403f858b0b22156406f92c702da01fc2c58591171505b668d815987e233f2096d4250da103be06f852f0a522f7a06fc0df101201fc06f858b02b204b40e3859108121c5c40784cd260d037e0ac812d0e2e071ca2c80ef02da102414487190a52037c24d89510ae60f2494580c30745126e0968289092601fa0e3c1c70a5a05b4294897f13021024144812d0e3201fc2498c59085628bc5fa80c328fd124e3a8874b0cb5071e0b6852d0a5204b403f858b0b2210240ac880f0dce31744048c350926129a0acc07f025a1a540b684090512149c2968529038e1d2c32d85910b16202440784cd09aa14940ac8115186a317444f8b8d0927179c58441c780fe04b434a816d08120a24293852d0a52124c37385251dea3a2c4c3865b0aba164440484cd079604540ac8c3518b2317421585df145e304c9e441598e321c5c0ac81c689271024096807f2852124c407858b0dca1eaa249c12d081250a4144807f0b224e04319865b0dca12aa0b6c409051204b403f87530eae1d340b6853f28520f24217880f0877164432d416d8f521024096875b0e9a1d5c3a9828900fe14b432d8d790b222024407851502da30ec63081a9901a129a0b6c07f1af2203c266863f0e1a06a40d187070a5a10ec25385df07e22a945e48e391c7a0ca422a816c887714b41de8be6881304b424d874d081219ec144871700fe196c249843b097a1ffa249c07f0b2204b424d828909260ef43ff449b8a5214ac0968bfd0a5614a42968c510e2e5082249c717087712cc09481e71d9e04f2204c12d08761c5c295840902165084600443b8a5614b42948c510ea63152204c12d0e3201fc295852918ce1a54ae48bfc851304b403f863f0c620a2420487530e9a1d6c21d849d09661c5c388852b03461c1c2968c57178a31542498d950a5a14ac24d8bc4887704b4204875b0e9a1d4c144807f0c621c5c31f870d0a56068c383852d0876315c5e28c552bce139c249844109370bbc9de8b62892714ac296831706520c7455092571721110636893d32a7910ee096807f0c5e1c5c98344098a520a24295812d0e2e1c6403f862f0a5a31440e3839917f90a2603f862f025a1c6438a87170a5a14a421d828909c2352c0dc84410926125c2048c351546142c74c845508a235349bf8e40892704b438a871900fe18bc14484e10376105c2b48393101e1b9430f842e888304b438a871900fe18bc21d828909c206bc0dd84170ab61d5c3a685470f56203c1c9c3b10c810a26096807f0dce1c5438c862f08760f2c2b8856f0e1a068c383852d0a520a241c985250926105c2208c59085628bc5fa81dd25c20e7405494fc8883317461a863f08810e4e096853f0725124e0618289025a01fc373863f0e1a068c383852d0a5230d462e8525145e10ac62c84418eb22f1c6f095d1118910ee2088b2925150e4e144812d00fe1b9c273862f0ab615a438c81a90e0e14b43ab875b0a2a17bc21d8411082e030c220839317922a9443d8a30872701fc296842b0bbe0e4c51044418c9628d221dc12d00fe150c31785710ade1c7438c87150a4e2ca494584d50796072c9358117027d0e4e2538eb31d4a4dfc22a8d58851304b403f862f0e321c5438b8527038e2ca494584d5260e0566373871d0a7e056429241c78ed2105a0acc1db0a3d04b603f8529025a0a2421d81590c5e071c2208810838f01fc0ac862f08760a2409681c702521fca0e3c6310a4e14a4aee8353072231f454a8b5c82b310ec144812d0a52124c1c981c712e6126c68c8817079215cc33981591179126e2948289025a01fc21d859117d60e641db41c788760a24096807f0a52071c2c8940117d5071e21d849307260a2409685270a5225cc0e3439386f20ddc1ba86ba838f346406f8b810d6e15cc1e4928b038e0e4c3984493851204b442c444187322faa21dc289025a20e2217c58b0bdd0a26144812d0a5a4e1c5f3428989664a740d881b3272e552c9718289279a139c096852b15022fa45d38513085e2fc2144d3cd025a14ac29384b3253a51bc0d881b3036a288c21d8809099a281c1cc849282ef144c9e6412d851205dc096852b0a5a126c289938717e50a262968289025a05dc9c38bfa851305dc096852d09b2360c14493871505103e444946c851301fc144867b081e196c315862f0c5a188c67c852b0a4e14b433787310722321c63e80e7088220843e382a3152b0b5463f466f82ee20540bb8607081e538c286807f051219ec32d812d0c7e1c4438681a90346)) (q (ReplayFast.packedGroup 6 0x251e1f8918a9247030c05f83d491df0fcc7dd48c5a1621a0c85a48a387b6228a45ec58b19f1228e1f98fec913f1154a4c43cd879a4a2a447c5891929222e303953882cb0e1c0b28384892f04a433584b9092d07be31381ee90f7079494648658b3e377a42cc5ab256e089241ed355138120e62e884d307ad175604885d5048d20d6933844a90674a146e74827899a112a411c4c1027d205e0f3925e901f19b49d6480d8eaa2cda404c243018e57aa21ec5c9087a17ca29ac53527d520169f382b29007028c14d42fd82920bf2400c62501ca52ea3ffc491075d10560f48087082a1c64397860d1d1251ba3f9c1b9062111d629e84751046212a3e3c6b928e11f1605185e704cd1eae8e5825722411e8e12180892a311dee32a869c8ed3412422f91708e533ce47a446bb8d7640441f88fde8e230dcc28f8ff28e1b0fdc1fa8fdc8e0f039caf946bb87e60fe48fc469b87e60fe48fa466fa01a1a14808465d8d0a3fa2325c5c907ad18ce2b6855f0bed18ae3158faf07b63eca315c3f307c2459a2fccf81049a3e7a226c3f1089917be12f8f6e8b7715ecac540a5807a08143bd80a48a870fe41f88fd68a5f178c2f38c4c8a4f517c58c85e718e9147e2b5855d0bdd132e0fd939085430aa4173429f829e063a14ec4bd027d01be7c99125219a093c7ee403b838606d40a040119cd60e4401d8dd91c8a32b46fb859f00b20b5410c87a30f8a004414f82a101c6189c69a82c71ca1004600894bf1b820e44722859f007637646fb82d5195a016410c87a30f8a0a7417d8e0b058611e47284011872239142cf803b1bb237dc16a8cad00b208643d2806f03e20d4c67d8c8d199a132c14e801106de23bc718822d1bca370214ec3911c8a00ec6ec8df7053a038c69a82c71ca21a142bc81ee899733ec6668c8d072239142cf803b1bb237dc16a8cad00b208643d281f106a21c741a9872b124600440718d35058e394434c8685169101be1c8835306aa0d3c6fb84cb0076376416a8b2115760c6470582c1297100ee1c8835106a6368403782bd057638dc6668e511a6a0dc40728461007632b40f880592905132e6fb839103860d440da835306aa2c7c16a93131bb111361f983ef20110a8e32a869a83df167c16a85b510c21f0c3e08219001a0a8a02ac0550ff2363a0b4c0512b65017e0f8805e80ab1dcc0f78169199611342be80550856285a0b4c7730afa05a43628e8303de14c429b8055080a0a962138af880ab07bc02a85b310d21e7c32f8cca82d3344c0b483e11d0507be1528e8303de0f6c72142a5854a540c6e682510a3e359476141ef854a16440f78ec304b6097470e8d130096132c73482c50e5113664348eb689970a940f78ec304b638742c184cb058a353a265cccb0607016c66841ef854a537474d837103de5064689803d049e09646e68e1d2a06172c6878e830c2a1dcc02681c900fa15f402a85b309962184181875e854b0a946e68251049e3b0c6898dcd0a66535c74185c306de3b1c26c858703de332c01b85f8854b3b1ca818e830a4e14bc2a18d1304ba01f476185cb0082132c26c858703de4af4a818e8306de1f043af82a5114636cc181c05919950a9617c8303054a379a2a1cec70a5e132c29395031d060dbc26c8587010a16ec6f3862b0a8631b2315c0410b0e4af22ddc0850082540c741836f09b2161c0f78303049216ec2fcc88b0a8701543b9452f8a4e353c0e48d13010a011c0c380b28a4f3b1c2c38e1d04b2096c6898ec3010a511c44782691b661dcc02a8e050d0a4a049f2451f84a209348db8ec28997039407184ca89b3189c31284cb9bce534c74d44c98de21bcc7e544ab8e724cc224dc0e508c2189421f4441888240dc22e9034888311cc22f914c874b141c0e9943285131b3c385861a835305540f085150325068e27988a882db13d42644159907a209a077c1d32719037e19e92f280ff03bc03f84b30a5a14bc06f80ef00fe12f45ed4105851216442a38545035e1d4c6da81a880ff03bc0ac8493051201fc082859125c6037c0b6415981de2dfc082807f074a14ac29780df0a5a30649bf81c70a45041607780df0a5e14ac29681a318322f741d2844103ce04149a5807f1af2200c06f83d125b217240ac444181be01fc378880325b205621d2d5e701dd068e0d1807f0b16156406f8809258e05620d1c0ef09260a2497180df00fe05b6386852f03461c1c296816d074a2ed42208a8e892714546a34441983e304431f850d0652042c60e82ab08820bbc5ad43a580fe18ac402416d81de01fc0f3816c85131d3428985448353138438a854482db4a742a381050dce196a077c4930a5a14a429780df183603bc1d0896712ca14ac610816d035e129c144811728f9065e25b930682db05b406f852f0a5614a4610896712ca14b460d849301de0e7c35b84ab09ca13841d28015182a065c03f85250cba1b9c0d48289093512ae1d284930a5a14a429780df18361204077849b07790e96297852901be05b42968c1b092603bc94383a509020ef21d2c07f01be14bc2958529184214b460d896512ce05b424980ef073e1adc9438c15032e138427285250de21b9c0d4808702b305641d28e4c835314bc29480df01de14ac61095270c420a240d48c26894f05745dd44938a5e14a406f8bdf01be05b42498289250e126e027813e8513) (q (ReplayFast.packedGroup 6 0xdcc00d837725e213240598ff2899313242ae856b0be513264b884eb119a23dc61a896306e60dd41bb92f111c6052418f94630a16028c7f984c92642245c19f86f7116e521c3a08c671181245e1b983791f8211747e344eb92b613ac4c489170852230248bc3751aee106c4b144eb922e256c4a284eb076641cc424883b1b3e30d446683b312be36ac4cb491792b631e4466874112ea13c42b7855d0ad6159461a89671b3e266c42186010fde245c47d95d318fd31e645b8c8718f1323e219931e932f24941778dea924f1984331892692d70dcc1ba83b692b7265c466837506ee0de44b5895b191e25dc4ca898b1b5620444c14c8f884e10ac464496b883a25aa63ec37506f219843318c7c932f250c4ad8c21132e266c4c484271315266e20d8349119a3094aad8974932f17f44b5c41b1329256e4b3842712d12336466895b132e0dd44cd8d77083625aa466c8cd12b610a44cb4c8d86ee0de42728ef509b9322e2398feb031241aa4adc99b281e256a4cdc99b06ea0ddc6459535083a25aa645c99b085623324a4c37706f2522a45cc8b9084610b44a48c3512b128b61ba83790cc228b2644c293116d321e61a8c1a984b0dd41bc86610cc63092642c337285925f6296852b12f9320e2ae856b06e60ddc2fb8c3699030c8c9b0492586ea0de449293d712c128b63318a2c91b30dd41bc86610cc6236263ec97d27ae24aa63cc293119131b61ba8377084254d44a44a239446119c22891849297076c981818e876b17ec20843b3876a12741b9837512960ecc4a9494b98da127c63c43b5893a0ed4636894b0942042c4ad471186ee1c42636c49d18da31f263fc28b119131f624e83b5129931ee19388f498f3252c24e83b498ef533c91a4c6d86ea0de4a5247db8fb60bfa633c09b053506fe0df873098b7097485d4c5781ca04024a3d4d1110124ce00d8029015d241e1b9837718ae47b2451c94722d50fae7ff88a323aa0fac7eb48a387c60ff47f647f38e724b0a036c37506ee241c63b87f300da0f6c8fe406d8b1200a400d837700b601b406888a28fe7241c62d83b506ee1fcc1ed90d28fe700a40168023003623c42b58377044e24cc63687f318ce09241f2912904aa46aa3f9c2a705d20b9c38f87f298ef0ddc1ed8f4098cf0ddc6334c5b876a316c01680230aba00a42b58565003608a41128287050a09cc47885f3015e3e6262dc90718da316a499c2c3058224ca636c0290ad6006c1bb8b950522228e05788a298b700a4016802300360ed4478890706ee316c4ac85e318cf0f6c90c4c5b805200b4011801b076a23c44838291117200a400d8377013e02bc62d9002926731444a5490786e60ed40168023005215ac00d8c67182622dc483828f051a23c412389591172448c116893306624bcc216895298cf0ed4016802300520dcc00d8c6d218e23c409f81150582319a636c3b5005a008c014801b11e20dcc79d8375239a016c1da947b027e47b408a82c518cf492446d4c638cda44d2630c45d111d316e1f28fec98af40141f3921a98ab0dcc1bb837923aa11749054c538b42557a628c37306f2409c8f6907d08be48b261dc69918671c7c37d4a2d92624f5c4c24945851e22da4a1c37506ee54d249ec37706f228b245bc8b7128a24f461d493f8bee3fca0d5c321035522de49e8943116e0dd41bb8421186522de21688b6927b24fca07893c927f0dd41bb8945083a24fca9a842b116d12560948494987b141c0e98739093e36649fc853c98770dd41bb8bfd2a1130dea318ff2986b0dd41bb8bfc986754d449f4c318a263072609c285182530b62f98ff2892b0dd41bc84b30929253e1bb8379126621fc4a74c25925a4f5c4c046d38bc21b4a611c1af06cd308661089970e86266a610c73d0e7e265260fc96d08362662609c2831825236646c93d711c130761bb83791de5306e214841f12cd306660c850d0a0e25d260cc8df09fe239260bc55d0ad617dc3104c13850e22dc600893f084a251221bc51517e5047e08f843708f930461ba8379025212dc24a4c018c220dd41bb80cd08312fee917845f20fd2fd691491e908ba48ea5f9c15528612e4628484f11319064e0c988de92df0c8447a49418aba15ac1b983771721064e0c98153126e0dcc1bb8bf3128225bc47a4bf397e625d41ba837717ea22fc5fd842312be2ff6303841097f72fd445f8bf312ea10b44bb4bf597e625d4149842712ed2fce0c98153126e23d45f9889512812fce1b9837712df0c648d64703819a1c0a0c9c1db022a064a493c92727ae25ba5f3c287048d2f7e3548d990e6a190c41d94b097bb076ca0f4bdb83b2487a5e4c31d243d2f162c585f297771a543ae4bb58dd61b7c3984ba9a08e45bc22f91809727195c34e4b918be6229a5c6c1490a0a0c7c05180ee971714040774b81863a1b4a5b1c4eb0a0a13f454b4b5b8b8a171c3984b51aa464f3a5a4c325136d2c86a978b2114da0ca45d04b218636559258fc9cd1bde2c4a55dcabb219a0f6c86c4abb87e20f7c86140f981f24aa2551c7532a952a86234888e952b022404585d6879b031c1e645819e7e1604866857721952a3e86f868521c52a0e6ff923c944745a422991729443002c11a4a17858e1a7234dc69b142e40324b9c3f112e5285e34d83f11fb525fe9bc864892e70f7c8ec4965883e2eda4a8ccf90591) (ReplayFast.packedGroup 6 0x15ac0f085f30dfd07860b689790e9a066c0a689370d6a15742b581e10be61bea0f0c16d12f20dcc1bb86f1186d066e47a88cd03361d040b6897906f20ddc0a6893710fe25c4014856b0346237c5f393ee8347052c27c83251005066e45b8293117e30d420f895e82db0ddc014837300361b0c0b6819b116e0a4c0d180af1fe5066e0a68937124e233439a819b02da30d44af81e1083e22fa0f0c347186a257c1bc837710fe25c427b86a90a560a2c487860110b6224c63d943482db25dc1ba8377083a245a0a6c1e1029a066c0f0814d0f22092c466873502da237c21b897109ee0c041b4837d0aba15ac1b985f711ea0c848d1437d8aba15ac1b98377031a24fa1b4c55d0ad60dcc2fb91f08603237c21b897109ee1aac1ed93b11076224c4b79434849705343c888df119a078439a816d076625d4281819b049622dc19e81930a36323438a8ca284972e0498e90728337179c47a414d83c215bc2ae816d0cb60be4466802d004600a42b5836906e615941ba837706f2190c284819b056605341be8c130496089418088cd03c214240cd814d06fa22dc0b6851b0a4a210c646437d876a309439a83b3076a505c496889905de103a0d1c55d0ad617da0a6c8cd02da07840cd8c83086e15bc2ae865b029a068a180d221246247cc90291512262442c31480e706fa0dfc2d085c31df9053628486430e6a1aac1b9837506ee0de4330866318fa24a40a687e323a2204449241a3886e068c06f88b68347142432187350766505c44c888928da0bbc4958495034624a20cdc791060214b45f994310372066c9b888da8a5b2284180837506f24f5c0f08509119a190c39a86ab0f2215bc2ae816d0cb60d241d980290036232421b88e10a5a1ab442d85fd0166241a2fec5fb0a7e17f460b88e6919305b429288c1824e553a450c30106f20784466879106ee236421b8dd1184a0ed445b88438e2a5682180c2d303c2142446686430e6a1aac2b7855d02da196c1b983770602198463e814d0fc647741e08925186a0f7c28f91f88fc70f6c9ce883b11260fc4366430183c2142446686430ade15740b6865b0ad60dcc1bb8301244247cc1f285f724890c061ba837927ae078446686430ade15740b6865b07660dcc291851b06021c440c6818918a2416429f831d194622da180c97d0a121cd43558349186a0c044b186ad10b61804489828b083e2302356c6430e6a1aac44994170da222dc18b92f28603142432187350692068c4b08d9f1142180441d89111126505c60941a38a121aac1b9837706f210cc0d191e7242620ec1f288930d99066e3c888cd03c2239446f864318321cd435586ad11a60c8490f86d103360c02356c791119a078447288df076a304c46b822d11a511062209144876b1aac0ec8bc883c305b41ba837903c24f5c4c2852d0f2223a435688cd145a25e41a48377107e23244c68dab115226643f18843133a1cf4471885f076a25b2464c16d0f2223a421b88ed183d20fe2738bf3172107863c8816d11d225e446e8999086e2e440b6879111d223744cc8437131a23341a489790d5a24c4464896d03c228b41d98d9f107e20a4647898511c626749a5895c91c70d2439e88e2919314ac51683b306ea0ddc1bc8c01186a24844ce88c90e7a217c4158c8f1022261246ec16d119a25e447b88dd131923de0b688ed083625b2476c16d0f2223a41bb83791ba21c841ba841091bb36ac4c28c1112b91ab61bb83790d461ab46e8898c919318042ff896d186a267226ec4dd035e22ee38a854a9167016c84248b1895e2612421d40f12b920c6287850b12f11e460b1816d1905132629694b282db1e44264816d183a139c49e814518620ecc2b7855d0ad61594148828d184222dc18d829b268e028c47d479182da24f41bc8d63186223940dd837506ee106c20988dc899305b41bc8d6318621324472842911611d8e3b1807289d7306c464841b117513260b68c31119a13243a08945184113266b488b7063605b460e84e7127a051461883b3099223245c688b2899315bc2ae856b0aca10a463388fa880f0dcc1bb837923ae47841e0843312c105b6275874d279a23dc27384eb09921ab42958349119a0dd41bb83790f223004609874102da25a424a83c11b3e260cacf87e30cc247ec203885e82db1e44600895b09ce13ac97884c90ade00a41b9801b06ee0a2c0568ff30dee3a2c0b688dd083e22c20b6c8cd18261d040e8831b02da1fb41af479191ee139c27592f1099220c448d88d7186a242c6cf88430f2231e445b943711d920c647b84e709d64bc42648349119a0dcc1bb883111ce236461a88dd0c0222843a0899b116d20c64ad88f709ce13ac264874d119a31e445b81d1063620c424a8bf9281e25325fcc74111522fe44214831916e0c6c3a0814d06920dd41bb883128de54d44b48601114219844ac84af130520c645b8831119531e6978837306ee266ea318ff30dee4bca4cbc48b0cf1256e47b84e709d64bc426486ad0a560d24466897711be249c61a895f1b3e210c3f1879112b6243c300885f083e1d0464488be92b7304ca1b88f4924f23341ba8379124d245e4af9535085622fa2fec37506ee17ec2fe841111b923de30a84eb25e215742b5837306ee518c616416d86361ab41b983790f1e1f8c9b1816d01f6118482c48e38bfa2282264c4eb0052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10de3198433880e23ac0fb81fb2886578c20381f70866430447585e3086d10ce219840703f623ac0fb95e3288510ce219843785222462219c40711d610cc12881fb03ee510c17f8615052a31ac2138915120a4bc4a75891f121a261c48e8643239510ce20381fb11d6447c2f181fb080e23ac0fb944312320a44af1440791d60bfc4818319064e2404203891e881f1acc37e42ff83fa07e417f935111fd0bfe0f2844f0866103c48082ff1ad2140c48f88d511d61aac0a4828d116a10dc3c7889d092a13ae39b85e10d9d10de04d95db1b5e139c2a4891485ff140c46a840f120235a448f86ab123a0a3c48c873d089e10cc0fb855f0ada07e447585f10bc21b3c44987d905fe10dc84582d5216510de227891d051e246439e8433081e24046b4891f0d5623ac2f086cf11261f642af856d0be2140c21b84ea8a0707f40fb8115067a0b2221bc8eb081e240401381f90032235417f93db05aa093c21b8f8a89d735a44c39198889f0c5c207890103fa07dc1658d69123e0c8c46a95cb130d10ce0fe81f70c7e10cc18b82ca886710cc46a863f03fa07dc19e82ca8157058c0fb8027003222d4055809b1ee110de14680aa886710cc48f863f03fa07dc19f82ca886710cc2078901029218fc0fe81f7121a143416788eb01f610dc3c7889d089e12561478918889f1cdc36944379936042c48a4433923a190c486440f83fa07ec198830d035e0c3c38a8366880f07f40fd833920350fae305828087cf1b5c38286d4878308b42ff935b0c350ed638f87170662308c18843b380720b5462985db0f490dfe240926e86fb1a4c34a87308207062404393ba8087010c08143798cd216b2081c1030701017e2d0805e86ef119c22991e086eb1194231844f23cd0dce27a850d0a0231a21b4c1d303a2073c4ff430189ca137c359852480db1994647401b92d60c0400d83b300da12fc4a9829118da2562180c96b003622e4085895285271bc42fb428b8ea21a62125c7492ae5078676f906e83371f443cb41938e7214f20b6c333194505360f2874f066a0d9a014c2bb0451008e38c9386803705340c981e100361314a07894e803705b40c9856f0aba008c32d819b03c2006c3ab88cd06ee0de4291954b0052092c1f9828b24260c047fa428b86ee0de422e8c8a84970dcc1bb837923a64774321898d086622c44ae4029804605b40c9856f0aba196c61a88cd0ad60dcc1ed83df0496190c2fb91f8803700a41b9801b06ee4c34149948728360f6c0568fd883c305b4011819b0ade157432d8193186a0534466837306ee0de41b4887f0a36307c149864307b647ca011c193186a05341bb837903c2008c1b4887f0a3a4fbc27580290ad60a2c12343699272106c49a402d87e611747fa4023a5e2064c0a688cd005a008c014801b281e35a445b874111e2253c0d188da83c307840c9802906e6006c1bb930d06d24bc4a4380ad1fde0f6c7ec4369983a07840c98c3502da55141b4841b12c60dd41ed8c11080d0dd660e8193186a0da420d89632a8a07840b6837706f248342198c1112c10da60c98c352a8a30740b6898912ce2524608898083c305b427384fd09e2078460e89888603117c0c4907085270dcc1bb837923ae483422e9220849726341e0896c83c3064c2739410839b198c177868e832705341bb837903c224ec43f8293132a064cacf837506ee0de40e6419383c20a4c4ca837906ee0dd40c98983039b20441254193919a05b40f0814d12760de41bb887f131613c40c98293132a07341b9830123c2474c8f3851b0de20f7c8f24301919a05b40f0814d12760de41bb887f131613c40c98293132a073433081530ade1574180865b2412432415f892f2892048445b8dbf05de41020e6c66106f20ddc43f898b0766190c4ce86b50676536c4978c8f104a21248398d8b116e0734995430186ee0de41ed92128527064c1bc8377029a078449d887f02da23342b7855d06e60a4cacf92f10cb6267428f8643246e0fc48f3429383c20a4c1b489688527064c0f0837906ee053449d887f131605b41d9856f0aba0f04149959f06024e8c62a865b24350a4e0c9816d03c20de41bb814d127621fc4c584f1119a15bc2ae8373241a474c28c865b133a147c1f88643244d064e014801b016607841bc8377029a24ec43f898b06fa25a41e08293132a0dcc0c984952b3e0fcc8e9419383c20de41bb814d127621fc4c5837d12d20f04149899502da15bc1b9837503263fac7e98ff308ba3a2c990437d83c20de41bb814d127621fc4a188e700520dcc00d837706f202b4465809d06d2567c7ea83db1fd50da61ba837706f220420c9c98b09e20ecc1b9837707d6064cacf8301895e2562149c1e1083625a44a184291195092e20d896883c307842ae856b06e60ddc61641e18052006c059814d03c224cc1ba83772a6a00a42b5824b28124fba125c41d126907860b688cd0ade15741b983770cb6147c0f086430bbe489c1ed91f883c300a400d837506ee1c4420e896d2a6a02ba0cdc8310a1220fc474419386e60ddc1bc920d23c20f9c7fb416d833625dc0b68979029a24dc0f0833b02c6064c28c842712e90786466819b12ee1cf40b6897906f20ddc0a6893710fe237c12581e10a3a518c4a0424b86f20ddc43f8971066a22dc0d188f483c305b44bc874d0336053449b86b50aba) (ReplayFast.packedGroup 6 0x26fc4dd82ef139d244e73082ce89c71c9427149118b0e340a487cbab05de2d4a486c5cb26ad2416482890d1fce093c893490d84a209747ca490b93be108c5a6490984b6241e12c9002920b3dd486882572129240e84d8f7d04ae4392480c15b02ae00ba248c491282523fe04783d691f708342fb48f783664f1a47ac353024e0722136c5ff04d918ee965863a82a304a40ed8151027123c608781170a5910ce1538331086523b61d8837e91d714340e248e98c8614341f348e783ce04a4aaa48e586624bca441c52d05011d8613985d480cb019403081c88a8f415c79a91a900b616643b887790ec24a1443487971106151c86088e51882468a472c57b083a36f2471c57924e123868e388e111c6219c43487770fae458c79a82f5044e43fc02c82d50b46450415d905691c7458c47088e5239615e42da859f11c5239647082c7057a415c8a088e50faa1ddc79a80351d3a238a472c2f505aa238e11390fe91c31a248b142a5883a0a9246fc8df11c241ec236905a91c3115c22c906491bf417c84148dd811a072246cc66d0d310e963558323074922d60ef81530666063a440c88115e6177c57b48818bc6179c60647938b0e524c3c98880907719ac25a869e809b013441d40ab809a02aa405c04d10150df6026837c914301345a84835809a2d6a402c04d10691ff60268bb48f4701343d147f9809a20123b9c04d2765054602681508e630134a9146cb809a499a362c04d2bb91ac602695308d4301349274645809a57a22fec04d0d41168602693e68b130134a2d4537809a17f2079c04d01e514ce02693e88a6301343584437809a4cba1ecc04d0b410d7602687fc81d3013407441cb809a1cc20e4c04d0395071639a93de825b0524355812c836f074418d835d26c50296904865a80ab059c12c80a4809b013402a8cb1193a324436283db19790156026853700aa336c1ec404d8a6e015429885330a36147402694e52675013602681b7006e07246d2879d0eee071424788d8838b06dc44785330a6214dc02a851b0d8607142398da50f3a1ddc2c48037098e123c5e541c98a6614c429b80550a361b0c0268437036e00dc72a88b50b0e218c3cd886d0c8a1a143b941c58c4a2282026c04d036f07140db81390ff203ec0e48ce50a6e1b2c02a48db8f2e49e46de48d99b7639542c484c691af00dc9f24437838a06dc21b80fb0271235606a9596886f1fe46b68ca71a6210dc6fd88d51c1201363b9804d0ecb1d94a7b44378a6e015466d843691ab51ac6308e0291a71f1c2b7438d80a20e323b2c765006e3a721b5ccb306d5000e17d8002919b26dc4d784ed1361232e54c8a9b085a26aa464c423176522fe2be8100886f072467940bd817a180421b48b9852250fa458c5690ab617ca29bc53707ba22c229bd4a30a6d22c645883ef1c6922c645883f72832341a45bc013258922d631286271c76534c6ee48b187ea0f7474745378a6614dc96c94f91162393c2008cfe91630fec1fe8d1c915f12949a646658cca4c7a219c3b52a1a0bac38a84328a531ce429493091132224c444885b0c2e1a2a405c61f101522a6808824f226d0e8e16183a28c9f195c327856e91431624022845d12fd21de15982b925952166137870b27a1215e08a813e9087095c875483f82da0a5241dc0671a6520c60a78190904b1c549fe4811a9ae0f5c2e886fe9007076c9a0818e8ed7032c01746b783ae487a054c0a7015215c224ac587128e36da083c58d0b921252000c001001a041a1cac76b072905d635986fa8107020c0ba45b9a58e21fa2dbc7270e321a622a7c5b90a9e16da2d1c03500e502ae2d195b480db02ac036401b80361ada253c01b094d0a7e00d829e8fff006c96b414f8036053a3f9c01b23191f8e00d95cc82a3006c0a847d1803654923d2c01b27911e4600d957e8e5b006c731471180364c3a36bc01b29cd1b5600d95828da7006ca3346ad803653f2319c01b1a3118a600d8d428c13006c9d745fd8036410a2edc01b2629170e00d936e8b77006c9a945b180364a5a2d0c01b25d102d600d80b48ae7006c9364571803649aa017c01b005d15be00d85728adb0e4467781ca837f06f40df452b83a614aa2b5c1d30fe50dde23283768acf01a442c45658b4e1ffa2aec4bd102d15262c485ba8a8f15f468142a1824a4b02095c12b054114f619c9598879b18241e6452d803609a401593648a571ce49c5451f8a1655ba281c5a50e59132e0659546889f0f6c7e24437a71e4b5413840038c52000c6c2443383620d9a203c1e526550d860fe81f926a10bfe252926884631cecaeb4215aaee21dca6c415983aa0d82015c02b050e05620f4c7452acd056614281590ada157c2f995e3004e0f5400c8b8e82b3033430884ca81570564454402b8036101c6358231122a02ac17f8215052a36b438c871503d206342a380d9123215c4015855f0ada159c20e8909120a4a2c25785b12652352a203c2ff042a0a54118891512321074acd8908846308542138918842b241410a940f122908562148291116907b63a592ea815710dc63588eb086e2354203844f015622d404d843305fe0a547e6857d03f23e1c2cf81fd1f4607ec7c88615115e15b40f6863329e216cc480886104621f0c10a8856892b0a442f94437886e113e14884330abe15b42f94437916a10dc97884291229)) (q (ReplayFast.packedGroup 6 0x13d45ef47dd86461f72396d5690e5933b68b583db22f133a62848ab299cb517464d8a9899c73edc1f0917891df23bc8b74cdf94a22b922a1c54323d60fcc8014cdd87e20f6c8be4cdb99ba336a2b9c2eb29aa15ca5a4c3f707de3f021eec3dd1691265622d899523cd33761f783f522e1334e86d84e498f731ec66983f71f5d0f961f2917a99b746441f8916c81eb03d40e44cd9855e0c3a669cc7b22d91d9e3b38baa9937142c2878c48931b4d244c6935f11bd2d2664d930d1691333e57a8adb05de2b0a2e1c731155114d62f6874b0b8602d429a4bcb8e96083c1c881f9179519ce33981ca8a570c8c2954cc199822b82666c047022a02ca665c2cf06720aca664c08f07a53316267851a94a329441948b1c95b30c6c56c4be78d6a2f9a37fc7210dfd33069c28b16995f2bdc1948a48961b1d041ad4aff95fe2c3458a84a116112c36657849f16192bfe5828aff160132f608b810f005d32ee1f883f91f8132d640588350b161b642fb4cb38aae4a1a054c139015255aa3f9c7f30cd2092a658c6030c0a193c2db4437872210da657c4a515ff128c57f435d8ac215a433c835c995b05e448d4ca98156229a653c4d30a3513f627e8ea0993b15e44964b7396e60c7c53a4c9ba61a3f62271c1bd09c532668ae90af04b23eda64ac2a70619324eaff83ae98fb31f44ad430b861603d41594c918b16196a647c58b18fd0f761fb83dd07de3f4a646c34519170a9c9de4c898e82559a643c3b70156546a641d305288a314600e83ae93370d144cd8c5098ff1b1432d4c7d81064432255c507095531ee1f783f31f7131e6049814f02b60d125dac5770b3e2ed2610cc211e19277e0c389de98db1c74397862089d313a4556413b98d614dc09d83ae98d7019c09483ae9843308478a4c63a22242b4128916298c31c5c7b04c558ac20eba629c34518a30a9c18a4c4f87be3fc261bc25104ba3e72616c57d185930d661a8f0304aa3c1a61ac25104b63c4a618c93102a62dc2616c0371c01277e15b89de8bf3510c2fc825304b2427a484cf7b12123f22612cf8f04aa3eb2611c5570ac6196a5c0cb810fa1200601a88009843093479a4c1fa9de44b25bed115049a458a53ec571005e03a409e4a718ba60912532cb7d14e229941908a7c80bf0db402f4c1d9f020f8486c4c1b8ba6072a483d1bd120e438260ccee11e0a09747924c1784b23ef2609c25b04ba3eb2608cf7f04ae4272497c04d125e0722600cc0104be094c88a4c01a2c6095c88841758a3a05d42924bf9ab2a2fe412b95a497f33dbc1288f8e97e704a433c4a7186320c9c5384b7d864a0cac18f8b7c9797088c5e44b7197962ec41908b7097cf1d2c37d4bcb864e0c645c44bc98bd617b405a899c97871b842e385f68ecf301c5a98767150d2ed66f480748d5b07dc10586ac976719c49de4b91aa2a0d125c7c08d1c492e3624681ca9703011c09f46918e7a1a425adc73f0e6a31c25a8c0e322951af618a86b90d792aa608b86ac8107011c0414a15854e0d12276ca150a0e13b455440f981f24ada541c71f15050c1e18387a296930f6c7f746b38d661be23ffd3730d3219b411240a7814e1ffa184c5d306112a0e2eb8670945b1afc72d4157856a0c540ad81570da928a639880b2914305e439888a1002602ba4f3d4df256e49ba184c3090489278e365932893bf0c541a249bba0021a1480248d98eaa2362453c04d07591ace37186b32b5a229a4d7c4370d411bbe37186ee933b19c40e5499b8e3e0c1417541c7896e071a09dc4b702752666336824a932b11bc46f498d91be11cc9a446738a6a19cc2b7498b93ce0bbc4ff4987930e27f24c4ccdf00e5261e51482ef13c526160248dd4930737b42eb46bd8d7a15ba158c2b1062a1afc2224981a8ca2a0a22fc45f08e63ff2079c0f3265125fe7ae8f6908ba3d8a377c6ef039525f67db86831f7525e6a26950092ef311c6278507153919d655c84ff156119c633a86710add25d6243936a92df109c4b749718ba2072a4b7c429143525b633c81ca92d7072c18a85a10cf10c1e18381c88ddb1b8437681ca92d306cc0e088f10271092630585db1bc209224b3c11129c51246033849092b325644b391c90d0e46ea4b3c6850d1246fa4b1c68523491abe2fb86af0add25863a8864f12bf1f8c34c495d8146027c4d3495b826a04dc0e44959a2ca4584341915c83df1a142bc81ee8ffb20d43fe85f692a70edc24483bc929f19e43fe48d386261af4469494392861c7c125494da0364a5447d49499046130450b493ba9be45622d1c5a3127524a64948fcc928f083c1c885a105c220d42b745478a8e471a470c8e1237925161078391039215cc35049438caa1d2437d4941847a234eab4820d11a524c649f893114e524fe1938325151924f60c1817b0391122e24585a905ca1fee260867888d311a41938325153d168e1938b4888d32f0c1958a74808711a46ad80430ff600343bc85a2927726941958a028527162c149493988e6223a1ecc7e307b124de37286c4926b012c0574933934e0cac508493186562ec2497c489075124b602c859f1bf924ae7e284051f8524a63428fd0924f1cc405749258ea24c2c6318921886e089248fd1350d3a162c3f1491d81da00ba48dc0db01b2072248cc9191f0215dc7bf49198afa160c806491793be283c17789f8922b) (ReplayFast.packedGroup 6 0x129e31488c9076e0a446558077051e503cab485ed0bd6364c27386f70de20a1c1de849d096e1874641853d0d660e6c678822904161474a0184a70e9627841f980111a4a1684205895a93c30dac67a86ca8d67259450e82ef0d660e3c214841b13c11ace17793471252365c0518a608c5323243a58cab25d608a466086290e960b0c3594629877a12dc4648cc10dea1b8c114874b1956494416082b5297218a2643c2450baa090c2b48025274d18a697595690c42321c314801f1a163fca660c8c918a31d2c396862091df2a1c2118a7e80ef32ac148861511de20f4a07807691df3eec7d78ee11f0a15ec01c85b380b2167c2d94077919235b42f5861d19560a3c143874b0c2a0ef425b83b7190601dc4778c7b0c5624dc37b8ceb18a24c6c2bc8cc107e63c74878803301aa24b2660c5791f5e3b847c28fad007224b4214838e91930a3c464861f19560a44ab48ca51982503c9e6883d0a4608a42c785f70036172c2e48d9d25963a4c2274cc199562324114858f1925113e2278d249977367c660492fa68223dc409892e94bb29741778a8a9263204ca1f48c99ada2324a0781e712620a3c1148ccf26a20aec946493199562324a078291107a0a3c4988229050e3fcc2ea8cbb104a367265dccbb1f9d232665588c89b4b1a1c344900e9b3f367c5e8832b14ed367e1938325156536761609341172135b66b6822896bb2efc5ae82ef188d296e1778a5a93d727ac18f89a49b331cfc34546498bce19226cbcae1162a0bbc5634d9583ce4a3205ac0b50df5364e33893ac9b230b4416783370ff12b7e1a282b714592b165628b0505de2b7a6c7c115100525a62b8932c91bb14046f5408981122372299c96905010fae29983ea9b1b04d46c5c731277520063428579100117f602485fc82c30eb40b088a69b0f121c69e4161803a0582682d31b1d263eb2628cfbf07e645ca1e6c3cd18a125764988d04907b257441e4d6d852235b26c0c4490e5135eeab487f29a8319a46a04d659f4a3e2480381ef201533569458d3701960eb261ac9851aca3752610ccb1296904c661a8c2080d704c4065806a983752fc60d8cd49aef1c64aff4c938bee172429283dc86d70dacace8fc08bfb02bc00e8c928a7b17f429e86b90b4e19e2641c5eb0c3a091464185a70bf916862d086c5059924de49b86d9015633c20abc157068935d67e0911704ae468a631d2591f82468c200919e96b30b3407a86d49193149422643e99192108ca2982ef16b10f9663183e907f60f926b8c71f0b59318e8b8919107c645f260bc621076e01344454ba3863e2e8a537c32b064229ba3b4c76923052df65be8c1718c50dae7e08fcd1f0e0dac7714d6dab4e33740248cb89997332c16845b3a64a16ca1f4d16d07d2459a511ca2322fd111636584449467498c5198a2f094228fa663c2cb198e0b426b2c04705a1358e00983ac97d7281c5f5842317b128ce252849f146508de11b820499bb337490a917080cb007c032419b85ee066c43149ab8146027c4d54d5f8e9a1bdc2a24d5ba32a3eea6acc1890161355602787d09aa707943ac83669a9f16446da4d4d8dea14926a4c3650612072a6a3d0971ef2095c86e423f847e0a026a2c6190a9d019e174806705cd350e3088d429a8319ac1d64c1f9a82307c12d8251223535066a090e09a87033414043eba7c215ba11ec23d07d534f60e580ab0cf1019600e816100c9309633882e890873e0c42190a0982f095412d908e980330046128fbc96fb2df485945ef8bde34f460b90b284fb0d941b183090bba541413e81cb05ca0c1a609c0f5056517be69e8c130bdd25f64be8fbe9a83426412a90ba946f13ec51b47558eaa328a69ecfad215a09748b14d378c66104268fcf8102ce407a274ce3f18dd0dce1b984ff09d133f612c900c98b755c48e349098ad233f2483cd1f07591c364838c5b12111136226870c985710acaab496592ca10a420d89fa92cb25944ff470d8e1a47c41fc8fd8943f176c14043eb8a5a0faa464c9fd11922efa4cac995143e29042128c2a943f10842168a1e8a3f147c54c4c5b84be316a69ac587248d17e684885f89a673d6c1f0904e9a63222c3104d2b81ea16c2525c469160e2b7c1948a4a9a4b466c1f08fc09a3f1b040554d1d87864a4267bc1b919ed346e948936a9a3306140be81c89a2f109ca9d4c2f8036138257dc18102f20722541c727150526565228c71084630ba4c6c41b15f503d607880f48dcb1b942fa48df931a237c23889949a271cac38e86989a23189c0f94d0f92e20f42413cd550ad2209a686c97107ad31162148c4492e317344b84d0b899a111a684c3530cda20d2683c3f907be3fba681cd030ba934166578ada933b0d4c4ce4d03a89a4a6a50ac2d1142a0b3a680c3c3105e374a1ecc45724590de6088837907b133fe8cb8a8699fb156c2f848bd85a222f41644a93952626cc2118aae99f718cc20b46e58b161b9441a85f299ef06c40c744ed8a7213b2400c461100133660d99332853f55a414f4c9b8a0a326a5adc5a72505259e1488966839b1d040e648778c6221da3e2c32b0f891ae635c8cd8915f1cf45ad463983a64afa2b2c73f115d0c2e31c830a80cf019c2b24cf3899a15641eb80250ab6112a678c5ed0bd633beab4856e886f083c21b4c77839e31da016c3db0059319e1928c6697bf))) (q (q (ReplayFast.packedGroup 6 0x109c4e64b6388524df2553c3b7154e0a5250cd56914312d1ea3b85c9168d2d6e1148b4d84360a52207c74d0a26103a13fc27f27692d264e5842b1625238e34288e28c771c5c31d4b47a51624c254ecc4b084e311a53ac1d72789297e52f8a9d05de29d2590c22504511b5e09386710dad2bf68c991870d06463a56ecb47029605241778b74959f41c4562c3e11ed12ab61db8aaba9be08a24bbc50f12ed0ab635c82ad14310c6eab0955913ee0c6c4db42158e1e0852553d2db26d60a0254cc39b0c1a1042548d4571a45286e94584130c1a0eb250cc76b0c664a2a2a4c41108260184a8b45198a3215248678579219522be45784270852291250bc76b082d00b60168d248c6b169c31a4421884228024fdcdb9040527ae28b94d693c31d349cd497789f231a2210c42113fd19d64bb86750a02143463949aba4a626a621584271415222e365888a9343346c1db497f9556109caa047fda4de4aa4a6f451f96c61ff428f496f89024daa498c96f126125860dd81b3031d1086210842d13f525362128bb6926330ac50c841d143524be68b8b2089db10b427648af948210ac6384739915e1ce43a18c748ed7031c3b5490f80c2105a325c417018e192a47fc0f50ff123ee21089a891e7198c67048c9a7ee192a016c3f307b600b245ecefb09224be4812488ba66a133c5c68376805b00b47f5445188a2222a28cc5490b0e15f48fb44fb942210ac60644f197e22a0427d8be888c703547b843778d96436a1bac37506ed0f66284850b09e22ab21bac37507b211b428c43d986ea0f648f6445188a2118c23291a488a346fc236919c86ef2fd41bb91f308a248c2445d1b9238a119c8cf47fd89e2142c55344f3956613cc55346bb885a2efa339ca9313621094548463b8e3e1c9c39586728c53172447f451988b2477a253c63b1b410c7657e8add063a2b3a0bfc17f124d1246479935d20ee117483040778c5201dc3a882912ad232c42538d7b0d760a3c1a2954f0a32070425f84c116f21a642488417287d1aee03b8629094e35ec28c84bf098212e4148956919621d4440786bb021e1d9c68986990ff2199c33482cb0b1e17dc2e48cd5287d1aee03b8629094e35ec28c84bf052255a46588751101e52e435d82d1059a163c3fc812325fe4cb464946bb80ee52e43a884a70a321a4c65a46298d7601dc31484a71af62de44bd87fd10070b0411447fd866e4d04114858f1db62e4235dc4a700ee35ec35d8229057623ec2e5894c8ecf0b1c11446bb894e01dc3a8956926821aec34c897b05a219a4189858f0b96258235dc0770a320d443a88693094e20d42c58077094e35ec2fb4629866220322feca990136289228cc5190451139600d84e48a33285c09f44a7aad2308403b43e99b020b320bdc74b104a1bea03bc17b0e9601dc14883432a9e230408a93371006070c09183e90de21b7c1668c352b7218743fc43e980ee045409f817b06864cdcaa781290a32130c0e181db03721d2c60b417b80ee04540bd8629297201dc0ed934111ee2074996812307d205ec0c88ea9194a04949469337190a0acc47b8291076e546c44588130bfa35fc16743e980ee04540bd84a707d218a603b932d03b64d040c8812511ee08a435680870c511ace4878c068c530a44a0d893087d301dc99b833d03b6503c148932d2682064409294b911ee207494683b7111608a416185fd0ac60e6c07988df130e0fa45ae44a799b605ee03b811502f652e403b81db268223dc40e84a71d524a346528679265a048c3148c29056656047458757059e20d447d46299d5201dc0ed928d2682329499681230522063474588bd186a0b3446982b2894f01dc99681252972076c9a088f7103a0edc4458123251a05ec7548e8b16b6187c6c8858f0ff9117e22f897e82f701dc08a817b00ee129c3ab8d830c424bac8ed8ff2894f01dc0bd880318da076c9a088f7103a4cb425382870452076c148851b024a2094ab48c2904160b0c3568c870e220f2c34d86bb0d0a287222fc45f2b263f7a253d5a702f708a414780772ad206240bd818d00924cb42b88087010a129c9968125024652e40ed88f7103a4a3409f8291104a204ca2b8629281e24bc6678b710a8f151c1f883df233518a6a1f951b0a36158c9d344a7aad201dc0c4932d045201242b8808719b90dae88e8257238501de253828f00ee23243a58cab052255a441e836b062e18a42f685eb0dee1bcc6c9891704520b0415a813f1aca4f3424e842907de301c93a87668c5323242538cab089a1d2c148862125d63fcc8ed8513287d0dae6558077051e129c148883d11921d2cab48cc10bda17ac30e8d93122e08a4143836b0c523a4c35a94f1057a1bf2314cfc107de3f2a1b5c6f10dbe0dac7498351287253c415786731a7a105c20f8ba50a7b2f8c1778b4c86d733d47e0836b13c219cc1ed8ded1f89129e46486290bda14f45e184a7052255a42f58d93281e0a3c03b874b195618741db83bd096e1bcc11482c1056a4d04a5c8d3d0d964a8446f8ac51356359428fcb630a3d14f64d082912ad2232431485ed0bd6364ca07828f00ee18741db83bd096e0a1c641853d0d6526862538cab1692467c1f98fca894f232431483bd096e1bdc30e83b7050e320c29e82912ad217b42f58d93281e0a3c03b84a70d670e3c5bd8429122a27ac17783251341) (ReplayFast.packedGroup 6 0x78c9468285051a006c25f84bd096602fc06c813926824f2c091812501de089c36a8087082a34fc156811105860af46238546822308340f18139024a12f4ab494b9268212cc0688157059a0fa4224849111be3bec812853f00ea1de443488e320b225740888bc882af0ad4220877301e63b3431b8156855b2e9c5a78bef05de3372077c1e30272049409193cb29724a341148ab9186a321ca9980f30aae15843c080ef0cb627843a686db124103be14880d1059e332c15988810b72148c46f84f106f1020e93e82d08037020ca0280ef017e020c0fb80d90b1e259c02493892516506415683b706320b1c14684c1096e0c041488353037a1c7439286fd0a3a22c46b5801a86a702fc04180ef01b2163c4b3804927124a2ca0c82ad076e31f418c41efa2be44f487d91c503de470218cc1e3052204e46b58c6a8603163c0f1829105824a34a5c84f2855b02fc04180ef0b1e03644b3804927124a2c55440ef817e020ca0c81e3050a08a40fc820f072203bc1db8aad196601a409385c2854b078c94681390252334a077c229041e0e4414280bf01b232d425c8c7d03c64a342b64083851a02fc1a98049010612dc260849d03c60a4407782c7058204d45148ccd0e3a0d4439280870df61494271851f125e3862077cc41076e03bc0f1928d03ee01243d28087188252e49a0813901b20a1410682a5055a14946208291125e46b2156c52505221d749a081e30d720c34156865b235a31e4234898c854b021c0f1829102224c6caff8c6b0ac603cc180851d235a336c5bd8bb906320a9483a40ef83c64a3411381f700921e940438c4129724d0409c80d9012a0a44068831705860ad420095ff18d6158c07984410602147c28e80ef2afa336c5ae8a5f0b9e4d1ca348bbc81df147428f8a9d1c7e336c5ae8a5f15ba03ba1a9c0bf0106250c1a983b701b2078c6598047026a1cc40748229198307e4034802e86a70d541a98aac9967078c94682851559296e58b850d1499250e05f80d9050a08a4107839118fa012c0f18cb3190d0de67a690e52406565c9204083817e078c041837906a6049c94691030cda34bc398804712390de604184b9050a02fc06c8cd306f20b1c6604379817e03641468285010612e41bc894319a603ecab48095052208a4107926f0722256c0a2895d14b6105ca308e290c65334e0f182910272049466980870d5a15b2669ca1b12fd0de604184b9017e03641bc82c51983344c63e4a5baa5233fc0e8816b0f1a1f9c9c78d7d272a31c21bcc285051a078c09c93412972048c092856d03ee089c161820d08021b544bd80872bfe2e442eb83a906f115b6114926f03c60a4409c95330f0225fa041c28d017e03640f19581098604d465a8227058e0b0415d8083103a15b46238e1f1be6296c7134cb583c65604657c0bf01b208a4107839118f906662c8819895530a444bf40dda79602fe0f180dd018202fcab590c50d5a08a40fc8aa8993f163c7514c79827252e446f812318f1324e12f8f06990f083c1c8928d26821a82641cd6b11624a349a094b90cf21a8441a8b950451136e26d83d698f303cca7d89e2917b15a41ea4441a04a1ca477d849100ea1dc43bc87c310d222f447182d50881296e0f78dd686330c9418c8a5a80db2b345758ac315da01b45774c69a64601d2623ce93203a25725dac8811c4628a226ac61917691006390811117210ff626a8cc887f70ff47ed900d07f6401a1fec40123ea0ff4920440188020ffc8f74c378d12541a61ac56316412ae6937822894a329441938325157130ae2be85790aee43aa001c5c10005304612f8f7e929b44cc4a68c1098431634751494d986e44ca279c94d09e5305e7398074982b218ca768d34931b0a944c68b1289e7538c64f84f293cb198c4f24bf584a23e825d1c5a7075d29be5378ba315712fc6128911697d30fc47784bc98df635c405a494d9ad622c4a3b86790dd910862108e4b085a25320bfc0b1008e05fa040c081019d2ede04d8ab896b7171c6c38834968f04542924093a5fa33640494a13886e0892366c7350d991416620950f05910dce282837292ef25dc512841f182925de20d8429142525464a882d08d3f1d4c25d869e863754ec214831a92d70e6c67d445b811633ea084c0e508b604221e2c777078910be6bc842f0d2a1a4c41a493f86a624fa124c1fb0491000e12680028a0b14144bb45498e0615224a3c3f51a0d03de22480f68e73032ca0645cf8a721ce211fc73b2ba90316062823e84ff173c13f491d83fa24724a2c01d18f104ee09d83aa92830d444b5401b8036334a1cac36d072924fe3a58bc884930924a8e490983f22512469c94111a520460fe89468b7f021c40842b1927e32ba07bc0f7056113ce48495ab0eba25b21b9c5bf06e613ca58fc22929be0eea1cec39d142d2a4e2838b0094d32c7c96e89cb084a2be247dc31914d119ce5498673085a2a4c47d86728503087c1404aa78436220a464c8c9143304fca8783bc919312dc25e85f51ad235ac4588b47022e043ca8788c90b1e2e54a3b8ea30b92286455348c9897a12dc5a3950f021e17d46b488c916b62eda464c8b10bea2d6c11488c915592d1e16888f70b1e2d1c5ca4bb7955a2684114496392c64682464c2730596331c9b492cb11912e3697f80b127de0aca5bacd1d1a852d265a48b718852)) (q (ReplayFast.packedGroup 6 0x1a46938607133a0a1c4904589a56e204409945178a0e28da266c1f51b890ba69b582e8825f04bc173441b8ea21ffa1e5c1890e010d461a883918022527a1a8c391041e31b419dd41900ed04360868856831f063c4e5841b1385063e20f842915f1044eab487d0821b12fc00884c12ad2063c086815306a2256c089876b287d063e25f86f903b6259c1e5818f0a361afc00884c10972133443f8d032b71063e0a9833b0a2e4fbc0c795d904fd0f2e37c84b9097e13040a9835103b60f2c28d87490d6a32a21e5c9670972054c0ed83510982229c3068011097e1334ab486bf10fe2ca41be83cb0b1215c419b8c2900920b4237cc1db190913360a98351089250f426686f9088e4ca435f8a2d274a158c4538d02899b11241a88cc50a36133418a929104fe229c0268561276a286a13fc41104fe104a4c4c2730451259e25f8011098250fa4b1c0d5182d253e114816900ed0c1e00889c4837b06e40de830690df258c8ab41018b920402340c6192161186e480931a878301fc2f0873d0bfe0c84355861b0d020f020d5c5ff0bc206aa30dc6ab0e7a523c43788930c361a143674943a94219c2497c625196d248e37882931d5232942e2872b1d15243e168876580223562395c58b0d5e0df238dca07083e2f62325c64b29351abe2e386ae8b6b1534ac34567804a005411d888282cf059c2a343e38b0e1c6a11ac42b00e901ee1f190ab22a601ec87787651e3104062c685f280f7454c2b38273221e09a41f190ab0afa3c6489c8283050a086c0808fab00f6093c72487950f2e49fc93c82350aa216d433d872a8203159c78c8285020240dc1f18805059504067628100916704dc45948db8afa236c32f449180b612422b3cf1922a60f8c85594f70f3a1ddc89c82cb0ace243c0688074921f248c14a4567a2a60f8c85594f70f2e49e44878fab0afa1854af8914f01aa565c8a383f30ace49bc1d891449247243c7d5833f051e17d41fc9154921f454c462903700fa058c78c810187c642ac020857d29ee04041e2c3c50f39231600887e2916700446c64805830e01f600880b080f701f403d91490ec2443a3edc05913121e0a26ac01105290f8e8a98f1907c6455426a8fab044e43bc150c0330aee035415044d5844e43bc3ed83e301a245548a984d51e311f6e3f187db206d1f8e08a80b08fb70f8c8aa8f19006a089c8a990ef0b3e016403993231d6d1e96113872f988201da1f1c72f1f561f6c3978fab0f4a0b340088049197245241f18d5922a11e963978fab0f4a1f6ea0c91448f4b1cbc7d5873122a201243ed85f5052232e43d247db8e5e3eac398915100920d0c9c487a587c64522398ce150dee5012397c38d07e64512395c0d512291c96686802510091c763a586208dff1c5c61942378b0608da37cd569002e007c97f88308ddf0e141c385571ac51a7e10e82948c6f0a542e9c2790451170e0fb8295044e287a2dcc2190391069e4bd86f881a7069c069816e8b5b2314344868721d1046608c80528adb12ec34f8b930fc5151e2a38a4d0ada293ca078a488adb0044215899e8a8f109c2148a4f0522267a29bcc051bd62eb228fc5c9178913de7ab8f6704a23d52279c7db1af913c62c389fa89c71c6437f44db827e079c6aa4491806e3b52242c22700ed11a6507809b15151146a6f890f0449110657989c1082b10b4578440186f22a321f4cbed17b2109450340c38bce030a1d9c5d3048d0de628784f715090dd627b8c43152d0d4e5d58325150d0c365d3832515010c065288bd7065629ea156c3ab095e0eba152c56925690a8630c892c8187178c5ea40c18182030c62a89228433121407941e995962b9a0f1c36d116500ee2cf82188023004408a956900750506643822881bb1c6439086fa815322c46b5894e807700440f180a880230374008803a82771c2434640dd8022078c0a0956b06024f2c008830103c60504ab58cd9027e0a1414682a10a6e02540238127259e4bf414882ad2ad229f40438a1b1a7e04ec11486a11ad603742ba897e81bb0a44068888112ba0374860413b858e089c15d869d0276311c18684e7054a2564a958b87151607a460542ad80220c040f18141050a0a34ab58cd9027e011c09392cf25fa0a8414882c1058a08a434e81f90d42545c61a8a7d0b5235ac86d8087055a48ac1ba86ef11010c060f1801102820a1409383bd18822c7a152d1a71e5e44ec8ae919d076643e20dfc74d0df504ee34e8c4712b211445f7411181560eb2077c08f09b606fa05fc5c11441006e52d850109fe294a008c0bf01b20044a5f8c7d0035037679a91c72b2e46a205ac0690451006e00d81292189006e00d84c1097e02fc06c82850549006e05f8011010a07ec3d28049003612f406c8285288e03ba00dc0bf002202140fd87a500962e5c05f801101b2078ca858285297e021461c94150ac204ea008c111017e006c06c828d016a50140239389283212f44f086df0dee31f46e380111d260f6c70840b5851a044409a80bf008e006c25e81e30522037405a895d06020b045da4319974e2d3c1778bee860332bc0884157981e2ec41778b56816b12f4ab480bf008e12cc06c874d02ae31f4395872f0722494410782290b5a0b1c16080b482af4e24a858a1b0751037600d84bd01b9044600d84bf0966078c1488285022250143a68c828223) (q (ReplayFast.packedGroup 6 0x532419d90510d0a189422e92ec80e3082480b9055044e408c02c90390066035403887710ef21f0c43492f911c60b5419d82bd206508262549055012a131419d8209205a12146998797020249e430a854f0d0a40e2104c4c5067612a401980951a6630842ea861504e60822266c58929bd1316254809507ee34cc389884089530fcc826425f802220f2129c25f226e094c8084247836a091a073c0e70d9d126e51585df144d11862d68a8f215d03e607c8cc0872306d4378842e83871a1419d41a98b0e06a20dac4610722070c0da950f027112162be824f1c9111860088dc8872339ac242839088ab18bca4e44538db61b9c21b443f8b16247c2dd837c878b1a14a61425584aa096c126902e84ab407c12a901283bb0774a9b43818ed6104a181c4810605097e12a825f1f410cbe25195a2865b0e043fa92790fee21b43238553262d0c0e68580250a2109c60e88c9684133d6c82a86bf2045081698c85d5105e25e20eec1dd04b62fc20eed09304aa42da0bad50503b904ee76e8c931e1903ce2ff827081cf1c1409d40ad87f2000e0018c411efd000e00083f5200e000c7fc8cf3250e005400b88268007000c7b2858301ca02b480780e720021154a5340e79dde160c1c983031fc902b60018f6500820fd4803858303fe00042ec849b08c213141e1894d10ea1e743cd878710da4ab47a2958880074dfc80780031fca3bbc02d947a80070fd480380012b5e4dfc807804f270633cc7fc81750006062c7d380e70c4a0ec47779001006e114c056843f098a14745bf8522815b160c41088190f3e21e4079820480073e9c2c18fcd0d8e000c7ce8d01253651341d890011dde02b4a4a82088007160c0014175856e3f3412d85d907ea401c2ac855f056e403c076832d022a14940ba80110e962d22196c00101163eec1fa900719d615b468a895b281e40045bf86870a4d063e4c68291031d022e045876b07a90c763b0894c8353010448883c5294d03ce2f3958880030f7c00040ad88a65622000c973099a4f2c4b984cd07ea487405694c1244a15fc079876520da00040b191af0d8e012c62092af21ae010412d8b61040a483c3cd87990fc24b24197832d06ae0be4254921707620c740d488af0c2a17a46ea85c1225506a60d493fe863b0a44a9a831d083a2c6a254c4cd015a11ac58340f3899a0fd490e800580223852000c973099a5304912857f015a03cc90b846b000a0344148852f1882435c02082051e861e743c380010ed903ce4b984cd07ea4874a609225015a012c742838718824abc292852321ae12bc2a084c50936483c26880f32652070448d8ebe893715fc31284610936208440c879f10f2192443a400587be25cc30d897300960f7c1fa921d000a094412d8e151baa4462002c04107be25cc1fa921d2982489423580ad0afe08143ce8787106e1b5c90792af000a3afc29293290a7211dc25446d78f3a010444f40ad802202b230dcc4121ad02b61ef897307ea4874a6085d9015a385406e40ad80961c7405692f10df102b602580ad2bfe24c43a69387279513361fc8c4e873b55a430d437186e213320dec1bb03790d461a888b286c30d8436b417f86a205fa010c02107390ece1d993b8938b00446ea45cb8b964dda062c60b018907660ec801114e9270e5ac82d086ab0d546954945802a25121f5c63319a90d3eab483ea83bb0d3c6a440a783ba029a1cec0130739267e1a88d8a926f1d2c49b496d8856107c5f047138de61bc482946d18d0e1b42354c6a91411116e1a587350cc61c4a123c089048d0f461eb845b07a1259e39e8737181d24b697392f292431d34257896c90cb004446441ab8e6e06aa423c5c50c25006e2a3801b15262c1a418c1db106121062c68d288e7f210439f8741175521066038747175d18365d5842d175913663ab8d3086770cec84484d907e2419219dc01109b2419419d83f307b60fbc2fa8f6920e2420c4f580b089b33c04306908906761364080907089b31364562460da10e15dc26c8f6900660cec06a86191c0204fc496906920520ec430689208f4f21949918e9c89b313644e190868df302bc29ad5ff12611366620908709b204fc81082290afa012c29a83b120d230b46de80d110c202bc94280871b9e101483845358e46422495181690ab2408442082512061136619d8af309b241a41d8813e89b30044843899f11b64084113902920960cec2bb8dbd09b21e8443087a704d24a1497c82951b9e0b54201884725e629a219dc53520ca0cec1f890888a6b1be47b4853520620cec84482870baa0fb483846f98a6a40c4148804b1ba914d619d90891e020a44ab486150a6a089c810908704a2236c1ef83f920d241c47b48069010e012c97f802e8a6b14d44b390208a6b14d47b4833b211216541ef938120e114d619d83f921110cee29a8f69067614d47b48287210e187c30e8227204215f437c90690b56537c168873121060b3c408858d07de419237cd0871e0214d47b486151b7a21849428dcf0806101437c45358a6a40841f9838d20c914d68438f010c2a259c06a8c2d20d216ac29a460d8c32097457945359aba0fcc8328535012a2b3a29ac58d03f2172408085f70c3a14d430644d9a052167c26c49c38c32267ea0c908892cf40a40ff8e649243089c81046f9a4b641c235fc0d5193918363a5956926d6) (ReplayFast.packedGroup 6 0xfe01f8039008a3b7206dc58d02021abc2ec40c1850e0402053c04b010e01a42d581f91ac202bc053814f01b603041428908848307a40ad87c70ade09049f042e9a56e0ebc2d382e88e4b163c64f85c28e1f1b6c37381ca825f0884097468d829208b442c428989ae1c92073c73705122224073868d11361c3c43942898e6e21c444c8288907f1c541b283108e271914389472f8e5e08a2040c061010120c67788edd04b63b8a3ffc1db2b011dbe16783370b5913be27788cc8a2f4f3426144ef8a2e28ec2778a408e0b121c38245bb802e49ca205c229050e284a171c8ef134d07f61a186590c6207f417185bb0e390b8ea8986e70f024aec3b786db0396512414a840b0c620af43c082e313122e32171c1fd12860b8417180c50f0e09d406683d31505102e15f840b2a9d1dbe31887190ede176c651829481b30044a2540a781b2029a3c0c6f10de6544a3b7d5690b751b9600889308d83004c00e81128ca71e0436045db84d200ac2ed445b84ee54120c8c1bb12c21bd40c8407f80fe116a326c07f10b918ce03f948e835b01fc0d645c180fe22922b9c07f10bd122e03f885a88371ba436e81ca881733dc37a8d388813194432c863287970d0c16843a7923a15ca172c1db074d069e3a481a682f3061c1e54053908217246528ea908120edc1de807700d2187c0bc805319d60b942ec84d3270e146a172c077090e25d433c840b05ca072437285410a4905e6143841a80a755a430e8841076e01dc034861f051e05e442085c9077a0edc2fb858f194a102426084b72a36102c029864924ba18a45c78ade80a74d040298831068a244c1678a15060a25020bcc291108217241db80770c3a3aa42fb861f077a163c20480b129ae496c0c094cd02f2102c0e4848b07120b3c093879e8813162c20445878022272a21fc43f0ea255a432686530b76188221fd5690b0e170432685eb0db210fa2e0c5870b160a44ab485c1226a247c33386690cd6172405894190ede0ef41f5476f95464ae423245c18b0e162c3a886930b8217da2c3d41900ee0a1c3a88291116e1ffa2c2c3b127a91456128865e865b161419642e585ca01da0bac24502ea16e42b08569024e2fca223cf2507f23b821d4c8250edd0e9e9a0819082ab076c1d481150321037e22b9078809b0e9c026811510ae12cc00880df0a2a05546c18bdd112a1c54aae84e1010e4bfc14a9329289a22f206fc8570966076c1d38115088e037c47b8586888f4bc42fa40df90ae4bc425f80df022a365425984bd009a0e9c223801111020a54a26871b0ed225b448b46c1a89a0a52223c16927960e1c1c281652752492c00a80170ab20f5c22388811ff648cc7a3921124020354202c40510690e9e08a81db251a0a1c42b84bd0eae1b0441283a7070e31040098713942608a21d3c7570c4218141d346c183b64bc46528857097a4ea408a86a1850e0e9e643807684330704aa7404d90ae12f40ed84b307521a842ab8385043214fc9788515009a1c4c93783a716ea004403b883e8753076c08a933e874f0ea41d3855f02a61b02459c011116d08660ed854b0e2a045442b84bd096604e447b9341024a38bc69c8d3f0ac2158c50d821909c24ad2453cc4107790ea602683a8914312fc2a6489f83b64b3a445c949045121e643c8b270022275ca078429166521e626a8b2728162cd45998011085a275a43ac1ff04c120de1ab8ad1064a23ea41acdcf00b62d9a417c27b0529209e27b825704ba404a410c2071829207614a82818c1e0a0240cc54703a2073c4df480fa9ee00dc6f847e18de61f820dac1b5124110fe0da843e901706d46094089836a02223fcc1b511411fde0da89228e5706d4395427d836a09f2392c1b50e4904460da8110815306d40544219836a08623fac1b516b51f860da8c8e885f06d42174377836a0dda3d1c1b511151e7e0da88fe888b06d42224799836a24da0b0c1b502c11e1e0da893c8ee706d44934765836a270a2d0c1b50b411c4e0da89068e0b06d469e46f9836a278a032c1b500c91bb60da8d0c81eb06d407a46e5836a3462053c1b5014d1b5e0da8afa8d9f06d44b846cb836a343a363c1b50dc91b160da86ec8d7f06d463f46b1836a32b2350c1b5114d19260da895a8c3706d44d745e9836a2492026c1b5009902ae0da80aa8bb306d4405437d836a0df22e0c1b5106916e60da87a28b5b06d43fc4587836a1dca2c1c1b50d9515b60da86c48abf06d43584531836a1a82124c1b5103907ee0da853081d306d407441cb836a072a0e4c1b5039105060da85b8821b021400880b103b607ec5c08141021a1a5434986570492306a0a0c011010a22dc0fd80b10c12076c611898513120502268caf301362a22145c12722060a2c0f2880d05570adc09c428b8cda440c2af82ab057a0a2a155c80f04461344881855f101e15b416887512ad20aac32b85bb102218822b6c66d0abe440c15f828a8abf203c288c011169907a653281e889a3440c15c866d101e00441458b4c890b04544a541e98a8e2b640f44465917225fa0dbc465036d0a7e32886590add09fe0ed829e841351342ea827e80e301c482b820907f23d6a104c485209e082482684c5802212a60258cb8890b01c41ef9056841301c41f8905680e33be40388f5b283240e4826803900e23d6c82a83ef07b6414c82785c90526))))) (q (q (q (ReplayFast.packedGroup 6 0x171c9438c410026102a21bcc4100ca13e430f861d0a0a15b49bf858d12a233c436c84370451141627c950f05a113e60328385870a310411443858b1a2f0c2ec861f0c3a0a1c2d482270b1a2f0ca8792870026089438982e10fc20b3a032c58d270604fc2fa858d070a00442c6947700ca1b1c36288c880cb04042c680112ad205944588d371ad631041148065169a029a27bc0852a4104ee418813b04ba096479a44e986be4e4c1c944df86be4e4c27444c7993633a4672424fa012093c89744798a1a1f72018c71f056e0baa004c031007e49cc0048037006600fc92584792a1e3e0223cc009006e00cc7bf867b0c32137c0048479006e00cc7bf803f08064a146e784f71ee9002601f924b098e56bca878e75007a100c33d8eef0c32137c94280091dce13de1d8869c89bf21842a744c7807e492c76e950f0aa911e601f95af24950e06ab48380807f00fc6c48f0900663dca017c76b005e11e494544b58f6a1f64346448587de3c8a23cc08f03910eae1d584b5075d03e609980f9289d114e4d58bfd287d0f8e22095bd14d10b763a0873d15c500ee68185f8800f3f342bc8fad0c7e24a40038f7105960a5c77183e3006e235ca3d84c70f3a1e6c3cb819b0b36015c3bb87d324f201d417a95f103aa0b743e49392800f001c77180711f5a3f342bc803508a5001e7d682bb1f463b8c003927a801b1f043e182d508f2003401d44538f4e49ea21ccc5b087233f4873443984b63042149c1e506ce55a414984530e32354c979801108721f42229c01517010a4e2428292887357fca46429388720a4c00880b1107a3f2221cc1e5259e4bcc40695868527354c979840700220a4c6a992f305d300442204293852624cc2168a8706563022149cc0d06562a22003c68705aa0bd43e787d50f821ddc0038e9c851b1a14756422385262b42110c685065907e62298c2280cb0a3414180650b4a211a032c283044e07e4032858d155a137a032c4df050607e4a6f94490e9e101c19a86f70dc21b141b184371426004c03282210be622c440f8679090610e2110c6c50dc21bdc41d866726d907e63a78221044607e42ac858910220ebc26f82e90a0a0eda174c22304420ebc26f8363251a543c1db41f9908e07e4370840683f307e43a781cb133a0b842c682e9076e137e496948c8937027404f8546887b187449f442185c2284a207c67314d20c9421042a185421bc4207869d093610f4008883d016225f4507842b1815103e15084e7093a103c9789449087a14dc00889a889bb3dbc4078fb0881f103c21ec2a10dee1bc4432440fa75210f4150840f098700444d5440f881e01f4315440f8dee4bcc378840f0b924ad467583c31a0910f615086f70de210f424dc01125e20a8437b86f1119226aa21ec011119220f2150c2a10bd617b437b95690dbe176431d86710de21fcc3d282d10596543c31a83b6861b1c141db42a18bd617b4ab486df0bb218ec3f982a10b6a0302150c5eb0bda1bdcab486df0bb218ec30e86f10fe60a4437593a9054210f4058883d061910f697884c2861b3efc7d68faf1f6a117426192f125e60c3457542a18b0611146f6881b0985041e0ec836914ed03060608f2081d7042ca4640c1a31203048c583f91f6e126c1ef917881830a8487980eb020e0ef41dd8ce303f20302083c0eb1f6e035401982a121e6089c857810722261d844c4801122f227042028c9922ea24344f341079f6e03541f9824f22d6338c08389c081d70a8487980eb044e1374391916b19da0fbc2e4843d29ae461c2fb85f30026134c3a5861d1796102a26ed41907790a8615084dd077e03ac9268cec89bb137c73242a1841e08a48bc80eb0542137426fcfb707e631048b544dd809210f2150d17923160a847db849b898a228a200c18b0a49052e61f814b18cd0eb64298cc907a6476c54a81c887271d0439d8c74871b209c27b901f049e40ba1bccba5083e27e2159c4dd09bd070638c854a81eb0004920404b988201f402580f524e655e207acc4100fa012c0c3818106f2070492692730ab60cdc16780f505660b3c16f8228870f22bc24d85df18890de635881810ee50c0618084f908010c061bc8c0282cb0ec49e583b1070e0c040b4816527523fec86e92330f123d1a1c3c3b109021bba180c3b102d20e4c9e58385070e05942ab8013075a120418083f91ef10c06180838d07f23baa1c6c61907f23ff4a7b879724f2153c3428fb486030fe47fc4293906e2dca126c30119bd053e2a6824d029e57b42a2874d0be909362fa874d0de215120a7c8c90aea501206dc09b04c21dfc3d940d18f7e1702022c0db1eb2034481d941901a2011481d40db9dee411c06a80d1207655a41fc9049029e4054114824d185a40f406083e1207d03062d5858d0b92030406d867129bd0936068903b07f2412430a83e1020240fa0a7c0d120760fe41c6904881a30dec068814f20560fcc7ac837b16de01dc1ed83ef00fa17d481f8d212089053e1f98f59029e40541498251049a412481c873107de4112149c14f07e63d6414983f120910a4e80a837b07b60fbc81f90450b92532414987291ae5053e1f98f5900920fc41ed9049207e163c21e40d1a0920fc481d40a7896e1fea022d04918823bdc8238619202a0fe47ac804b008a40f411480a707be40fa022c8db185a09440688dd52055) (ReplayFast.packedGroup 6 0x45c09b802e80a7014c10c881280a70a2414c956907361abc2c580f9076201dc14394df044e014c16582df2a9d0a6607c83b100ee0a1ca6f8607260a089c14782892806072c38982e10532162c1c29569102606ec063831505960b3c3048344870b0a24754805309990a6607c83b100ee0a1ca6f82890bee172440981b307320a64a019569197a4a32144c0f902ca0a243038077179615ca144c0f902ca01dc07c85ed12ea349c2ec40f9943203e208cd36b0e5d03e607c926f00ee1bbc07cc94f050e187c30e8385051e55a42d5822709625784a6f87fd087a16342c586770bb20b443d1854501f2031c144881281f30b4433b82912ad203e475a933902320c6c41e8006870b0e142db8169050e0e1424682288b6f0a1c1c28077091b49bc24687fc870b0e141de448d891a578430386c5051e227c6468573850e537a266cc91059512c62d5861d0c3e0a1c26644ad83d20d144954101820217d40a7858d126251dc620928b03664bec31b414f8b1a1d349d4814f28ee22c42f98d6b2a1e31042e381b50566204411442b3859e0accad485f485674ea415995a909821ac2159c2870c3e1874ab4858d0d2e4a1c3cc8013194a1ac411482250d5e1912082c2b3020a36d42588d5087970b2c0cc82c8835300440d4410382060f2c7b683f307c2428c08090a4879700442fa85df016204541e54103820612b4853410382060194851410385220f6c1f990a51eda040c39882c8895b01941f790a288cf119c25640eb802203aa29bc537150e13cc5c1440b8816130434e937f1046102e20585732b5e23dc2db8165082d16de32085b68ae712fc23241ad829206b226cc6630ae50b763a282dd15c912be25784d8846f15dc94782368d6316347644681822a0d42338c27904490dde2db95e506ed19b62bb87a08cd7025406a81e08cbb17bc344843887db435487283ed1ef9191e6de8e0110c2107c41945538afa235c2a986468c7b06340c482c88c77337404395a684ab0954038462b837606cc45d84e08a5f016c3b1450f912a1bd497942fd8dae1e1c380423186722f9a0d4ca250856034a0a5c22b05f9007e00f816081a718ec08580d30c562f02069c14b0c7a2a6c287814b0022289c09482310fce21f43d787ed0f1e312c31e8a9b06561cd4361809b02e2034c06b852f0f8a06a41f3414b989a18ec0948c4b0c562f043a093fb0c7a2a6c0088a2709ce144c0a5463d809a18ea315c011144e18ac622463b80223114513462ba8162fb22f3c4b50fc909fe08a827e8bbf17d43c080b08b7312f40a745b592162d4a2cdc7491875071e08a81c684a7166c1298fd086bb16e41ae82468b531d64975459b84a61eaa099c133275a145e38b866d0a2d162608a9342863316245ae8011130e10ac18c940f16bd16260088429130d15d607d813e8adf199c31e456382922e2a2abc50d0259150e48982d08937210c12e8bf4888332540f4437598860dd21f1c4b70891000e001900c85472fa47724143a5a63202094cb0302862c4c0858b1905462c6c3218129161612840268011139a126c05885f515e612f480285430b224e0c14e42a382862c4c3a6938715e5050e0088b70825304a43d48b12827b12cc5bf412982522c0c09e85470a020f8c2208ae305462c64252814320ba2b24a888ad4854712e415144419ad204a21f1c501025219dc3358ac91632050c6b48ae282870bbc2ab413d802214e409483e301b104a65818b1b027a151c2208129163212942b141298a7204a4008814314d1158e25b863910aa1fbc6be92d115c511060088539088104f60ed8115002214e4094813d096e11022abcdeb0aae2c2c24f8b028aaf37ac2ab8b19094a2c0a2abc5390cd62bcc008942114d1155637d82a10df9131e1b1829488df517426341f78aaa07ac09c812325e6004402680b1112a4b8c25e8169097e12cc0fb828f05060cc4161820b02ea1c44685883d08be11ba2aac2c125e511be0088a0708562fb20b9cd7d02e64e7a1e6c011035e06e44cf9340838b045447b804d038a2eaa057c011015d0716026801113fe0f340e281152ad2012c0e381db0e5e1a842378ebc879b10ac5e642e580960eda0e2c11505ca01340e2885709822eaa0e2cd8f09ce01341a18bd1066e2ddc3558bbf062e2f3c0e28899113620a444487b11b1e0d0c0269543177e2f44321833716ee2b8418b801113fe027c2f3826504ce08b45928857093a2eac25b8bc70cc21a2caa78287023617d423f880f1de10b660088964853315841e6411d8532047416c42518c62202a127c903049e094412e8f9a8a6f2844604842d181914162fc818e89f351944c080c0800f3f440038fc889cb16649918dbc897719747f2419183660642092c12502710f162bc83c484fb09cc13e40ef8d9e03ba237c55708dd0e4e3a2839283fb1e040fe41bd835e06f2010c01f00410cee16082c3067506d625d81b4899f06043fc40a9815217d2013c027128911f62b487f481a7073c069446f8ac625aa173c2a705cd0c1618283448897187c30e8583089611f437c4305860a0b3a22bc46f20fe418422b907688df478c2378bfa88fb133c24185d888e31a0485943d98936273c05189b486eb0f641ba8a9e82d711c422c816b034a11f2048c091102510de2b086cf09c9102e320869c80cb10dc032861f0b1a55a43f985f71a12)) (q (ReplayFast.packedGroup 6 0x2a24070809d175903860298a8901c2004450684d1039e4bcc18b83571816034c6b488e5181a05845c286430aad03860698c0b00a62a246028565109e1df4425887d0f1a21243da81d30a0212944aa8957002228346b48c0d0c860e945c2843316aa198c932828315e61344596832b071202dc90f83e702e203840a388ab0e1616f4352857701fe508c44b4053809a014a1c4cc0d15120cac1c443998e92257c0d3897b2bca160c4c14389980a2a242b58c0c870b17849554379890e2e8a1b7cfbd0c323eea1b0c7690c322ea2178cca706f907c616994de82d33f241fc91bc820305a40f880010aee040485d8f0708c618648568c692be107c60f882f086530044a1d42f187ea42f20f8d4c1121d0406080804b1ee105a603290c08203059403280951e0e118c00090b9006643042bb8e0e80f300444db4073a7320ecc538942a800301e400880e50002471c08091a100e642fc0b494cd07b646ba0b4c01100e224e41bc407980020ca48e3400180f20d84262800081cb00c48e38361002200c48e380ad09520002039c7a500220e141ae91c700e601e61fc8fcc80e70e1400880730fc60a740b44073870a00442548073052a4a444984073870a00443f180512ad201cc65187190a6a25a2039c3851e66004411390fd00b207c425491af0fc601c401a929f078e01e4039835706de3ccc8b080350ee21dd43af87d301ca038c17891b5227e0b4c253438586c2471c2c7803123420f6c2f985c9235d0de62ef91c886c30fc48d0435d80620402194cfcd0062004408083f323410c06008858885d700c438e40f9806203e20fdc24503f60d12155c0310f4a2fe2154c03110490a6601892eb08c90a1601892ea847b09cc2ee4219806217d2099c0310be1027600889ab2a5a302c1ab813303a2325c3f488890022283404e87a901a62fdc285866109423224448868f170a303431f86b506721d342aa416192ce058439a8baf051e302a0b0cbb1051e30320a0c6ab11d504be014826b09a900ae17381608053032c10d8029045208341b040298196086c09580c5005208a436a82bb025d00a6065821b018a182c095828504d20504015826b0452082c10c86d50512220c11e812f1cf20a5c15e86ff00522eac4b48536805300a406542898daa0ad4097402984364d440148d94828309ac00881410a7218344fc426b84d600b40a0815684d70a440a089f8805b00b4afc829102820de20d1c14115b5055e2148baa828304cc26180cb024e0044099873f005a0a1c63093ad277a083c14b954f028210c40d1826b14162e0c5438af11656055c91a426b88624e3c3f287d904d627b44ea89a716962702135c431005a108c135854715d22b3427986070e3a2bda135d38f0fce21f43f287b50fda21441358a550aca21e2135c02d112e02dc38585fb04d61c741168b8914ce141c3688638834710c46038b87141e2bd45978a8b271e055e05b85e68283032c0168c61191504ce00881330346283a099c0cb028204cc0268011134e28446be87e710fa0ca45038ea7138104ce0268157051201340f3812709ce0c049e693d92bce04cc38b871912da12cc93782eb082e112431541578856107c544815714fd0a26026895d03aa1d04026801106be1fb43c7883d02e203ec6ca41a38856107c6058be302af00b4afc414182824bc43a68011279a283c4d385130e8228240d189c082834bc43a68141279a144c215952d15122ffc0d181288283032c016871d18c200b409393bd03ce0aac39640cb8022245c14480cb02821acc3a6842b083e29ac29e802d25d50506216842314d614f401681ec81970a240ab814114ba032c28683188197004448b828902ae032c14c86b303ce050452e8d7d0fda1e3c194842b291229ac0a2802d104a1d5c30d872e85330a240a08a5d1afa1fb43c783290022245c2839347093a333c04d857502e1050602681410d65032e1448287019629aa144c01101962eb401681411756057eafc837882830044214891681f30d0c62840cb802210ac48b4031805a00c403283b6805b032c30f802d102902f65058a05017a275207bc1cf03aa29ca01cc6a9142100b6065828f0eae00c41489569279a0134085825f0fee02c401c8bfd0c3a00b42898ea912ba03dc1a284ad1f5a24a45f1402d81961d5c9e6804d0a461bdc36f82a10bd617b40328031052200e45fe871b016255a43fb825f0966079c085828f0c3a11144ce845f199e04d414387a5005a0d747cb4039807203e4a4d403981961d5c9e685c919d600c46818291009a02c4032825f0966042c14786150a26134c7548ca512ba176433c8c5300723f0a07bc7572732057c1c4887f0a82120c0a0844b0b9603da01cd2cb1d263f347718fc1007215ec32340f98062181c3258bfc819755a401884650c0e105c06580c7197a23da029c1150ffd00c6144805301f200c465283b100ee01a4a8d4053806203e4af08052837712dc9b5403181f200c4029c0770d9208a2018c22701f2014c937848705120a1c30f828f0962176498294df0b1a162c01881bb11820c120ddc2d1006316ac7178291006205fc14c881303760454220883d089d0a662d5926f090e181c42280ef0c91014e30f80528433082c369405381f20ec403b8607051e0e6ca0182892ad20a1c11394df05321c7c357858b00a64ef409382a9142a) (q (ReplayFast.packedGroup 6 0xec20e45eb80ca004c37a83f721c900ee1d8806526fe040401d8d1f0a8e179e00983b126fe4bc40c8855725ea063a20ecabb298230741fc83df1eed0f1e0ea826a873325b420e83c6807355a41cc4011802200e22efc01110391776ab48c2e8637004418d429faad20a7a263c011098d1766008898a88a700442294437aad210da1ecc01107b100beab4802e89ef004427b41078022041a207c011081d0e1e008838689df0044277408180220202120d569048107f600881fc8b97004439245c7802220622e1c011105d16f600885fc881355a420445b7aad225a22dad5690c11022eab4808a8b4755a465843d1aad20f422c6d5691201162600886368b0755a465e457baad21caa2bac0110d3d15ce00885c287d300441f444dbaad2136a234c01108d105fe008817e8ae300444f2456baad230922abc0111691155600889768a9b00445b14545aad2285a2a1c011115d1506ab4876a89f7004427d453daad21af21f5d56907d514de00889148a6b55a469b450b80224c42279c01114391376008899489a3004446544cf802219ca266c011253d12c6008898482a355a40a844ad8022168a254d5690c9d0da60088368888755a4221449b80224bfa246c0112b7d1226ab48790890755a42b840cf8022033a240c01113a5118e00888c688bf0044461444f80222342225c011119d112600889d0888b00444df443f8022273a21ec01113e510c600889f4885f00444f84423802226f220fc01113ed105e00889b8880b00444ee43ef802227621f6c011147d0f9e0088a0687b700444fc43d7802228421eac01113810f1e0088a04876700444ea43af8022282a1d4c011145d0e960088a2a873f00444fe439b802227ba1c8c01114650e260088a3086bb004451e4353802228021a8c01113910b8e0088a0e8563004451242ad8022271a155c01113d10a660088a46852b00444d24291802226ca146c011134509c600889b484d700444d842478022269a103c011148507ee0088a44838300444ed41ad802227fa0c4c011135905ee0088a4082d3004451a41618022280a0afc0111471041630c80ac81eb39d44314019a6d657841cf82ac802f0d240d640138c82130432084bd002e164432d862d184633e44568db524e6006400a80131882059477483d5289a2ecc5904017820a1904260801724e6006400a80e51882012c2c8816526fe36d44568c2301ea0f5c9a08c2e81eb0fb407a89472406402446a8f4c820b012c0aa4017a4e6006400b801502ca19042c8846f06ea56dc0828db5115a308c1ea862b185e105c0d781c081cb00c421740958bc2010605e8052801b003478380411e6a31041f88f26808300441ae8f270062003478383db172a1724795400d80823c9c78d83f307de0f6c7718f311e5657d400640418082019479a404187f2012c771403d87f201942be8f3501aa3a5c0328f3501aa00f404a81ff00820ec48d48405007646c2020c09503fe0194020877910d217e400883bb02d208a432e898901ca0a5443594de8083019469d8f34801b07fc038800d1e5e0b4455094c11e4d00360208001040e1e5c93c879b10da1e542be815f02c23cdc342892f1e5a12042248f170f2600342398f0f11da3c9a0b0d4c11e4e0fc479a80310721057e00095691e5236a41468f350fee3cda072c6150a9e03920abc685021b210c24d88a8816332ac058818d021a4bc40c481832b020a1c3d288c100962ab2086c031087e05ea058c0310162138c38e40b1821a1b743a5829101624bc40ab815f052222dc018828701560a6497583bd099e12241d7415f8e960a4405892f105ca0a620abd4c1021b00c41d440f98c8619842508d9a817b1e9405e40e18afa15dc86040bd81f202f40b08031050e03840ab835704d6057a07cc0bd01f2055c0b083270062209414380e106ae09ac086800104523c6c5be90ad29ee1754a57879522b6536c9428cd71275043605e818d283600c4070815706ae09ac148943f0c0e57fc49a8cda817b07ec07c815702c20c9c0188c61050e1b0c070835704d60a44114820f048e04342f78d5b18323234a6f820905c602f404d84dc821b0a449a1810d0a85091e0b08229041e07ec070815706ae09ac07c873b064e0d6c3f487cb0062318441282870d860a445fc8b7d1c560f344ef8345191a23dc18a94df2a2e105c14b944105ae16d20fdc16100620a1c070815706ae09ac3ab86210c0a180c0f3854d04525544643824706a22fe20b0c291138200c4214841f15e257e4574415f822a076c460822917f230a42ee40f9806203e4afc829102be270420f8ae882bf03e40af829102c200c438e95690f22330c3968e1518c20a1c0ab8357046207ec070826b0555058607c815f00620a1cafc80e102ae0d5c1358291056228445988be50c023994696415f806257e414892f11422107c5f240f9852203e40af8a11085230220afc28701c2055c1ab826b2ad200c4148815f15e22a1c1a98c0714162cac13880b70fca12d45c1871d0f2208c20afc74b01c2055c1ab826b00620a4495387ed10a24baca2082e30aca2faa07cc0f901c2055c1ab826b181e3024953811503b61fa494681390f9608a45ab811b041e0b6a0abc28f052227e40ab828f052200c40af40f783ae03dc0268baa81c31d444508298813b00c4630405380a6042c261405380a6) (ReplayFast.packedGroup 6 0x104038872f00ee01f406781c726d501de03b940f00e200c400187a507f2063c1f0831d244501de018869b034e01dc0388031077a22cc067896f050e4dac257808112a615540bf878708ad069e018807d0d3504e625b8ebc819f185417280408153215c083406581523c740328f2507be111c2628f1e815302a4792848505420862054c37b07e23c72045c127005604e2016c6831aae5384233402b8f52079c0268117021e02a425f8135005a14fc0d4808b0b9a15842ac85690d9e0bdc33c802b07fa096c32483cf11e2033c03081a6805715842e68545079249bc01541a981521a04ad781a900623fca0d4c10f022e1ea40298381252249bc0d3412f821a093c236806e805b06a405484bf005a4bcc097402d815212fc0d4802d0f5201340ec82191ad204ba016c28f00590766ad782c505821a0401f8519056e07640658517277907661ab833f1102097c7c0866f033506a605486812b5e31ea054d5e703ce045c089810b102e56bc3d492e3102a1c6406580a90c75069e11481f709a903ae1dd95ae807313041bc95750071018e0ec806e8073130405e865512f6019c0e883390e92072caf28669081600e416088f7034e4c6403180ea834f0744928865512f61d240e58667067e15ca075c1d106724c6420c80ea8073130432a874900ce069caf281d1157200140d4865500ce102c92889990cf608f401c806f021a2534482845d1942351a11ec1d1067208f411441a9898206a21bcc2e90b460baa0d4c0bd01a6109c0d441d18caa07442cd43698b12177a1a5c40b07790c8e14385e882830c8c0a042dd8c2a0b7217ec2a305f9075625b92d081ef075407b401980d200620a7c14f00cd0c6e2dc8066846300c41184179854605e2188c92d00cd0c3615192ba8207040c85442f780621882155c0311ad50a9e15183410e9e4aea151d2f100cd05aeae7816a84db1dbc168425b8b920eb206dc1cf01b5096638281ca825b0c8c0964241862e0902054c031015108de18f84b48403156421b41ed822a16da0ecc38d08e604320e8c10b00cd070e1a584d8836f21a43eb82f6820f0da408341b38e821d1c637410783b20f1c083411d89da13ba064c42b07b5014e1cc8052816b00c4458406780ca06dc10c81ed0de6070c01881d100ce06cc99584d501921622033c1b7043207b4018858b0be604740e18d6b0af6147c0e88717076e4a2c23e848706f23af403382bd016907b60db811d098200c40db886500ca08640e181d103da080414180c98062327c2c788b1023a15cc06480cd06f20eda0f6c1b70062047403282190386074438f8717116208a40f68219036e00c44328201867e13520f6c21b0619074601886c70d8a21920e1c1b700621c9c36385c5043221945ca8229067e170a0dbc031098505d64be8da51375059e57e8c3724861a1c91c411d80622864261410587220302074c46915e901ce2ea80728167102c1dc409183860112038c071006207b2038d40f012200c43038c61104a16a409f88f726824bd44098991076201dc3b086a10362076c29282870f4a11442c0899b277a11041f1807109c20dcc8cf8cbf236502463038115022e02cc3038021050a1d5c3a58b4701d21d640488117022a1c5423793831882156c082831b0b1a0c4418980ed054e16c42ea8541251504167e590bd007a0002074c2850eae1d2c08b81150c0e2d1c07480b3abfe02ca074c0310899024614287590e961c543038021022a0d140878583022e0adc2c6854101220c52017c0e9005d017602e82a307f23cf2045cceb0116192202ec3f30545015612b8f6c8077041401d805510aa0a640bd83a50aca0cf403c403b87ae04140bd829902c21d0402a888d105a0aac01d8663062e017424e84b71c0e1a3c0b483a508b2199202ec10502f60a6402e82ab00760302082c2ab00760a641eb84bd0182079c25e83a5259e12840b440bb88d606da02ac2ab00760a6418b87ef00aa0584a9e87f103a205ec026807880bb12941d24055820a05ec19e807908920cc420f8149055600ec14c87cd023a07943ef87bf062e0a3c14181fb080a05d4116868d04da01741d28f1126b203fc227844b0506101405d908480770a64177816100760a6419e807910aa01540bd8105a8160f5a02ac565074900ee198841f067a01e40a4828f03f6112418b803b0506101201dc7df0f7e08b4a3c826c80170194025816518820414005891900763dfc7f28eef0872124201dd37f00ca012c0b28c41020a002c01d924b0026015409d8ee707063b7202ac91900aa3dd430c864680ab186448c86c300aa096c3238fc280ab197c9f182368077246492583f51f01002e0828c410c82012c032937f07f2002c09d800d1dfe179c0b3400b84020fe40828c410c820594032937f01aa00ec01e857d04b21db473e800b00aa419a100c3f9020a31040b2804b00ca3d3c21c90e7240e035402d8200820b04141fc81051882107400986f526fe012c925864102ca01942f685eb07ee49022f6c10500261bd403283f71e9917ae06a85eb07ee480a2f5cc2d106a185420184bd0dc90416620841d26fe012c925816500ca246408283f59fce40347788e5701e904160328c410096246400986f526fe492c0b283f5000604147f186471dd9107600986f50096019420e8f7d07ea3e0220ec3f9007717ac32080652982)))) (q (q (ReplayFast.packedGroup 6 0x236417983d9086e1f4c7c0879b01e906de3b08283037e2534a6f8905021a2fe41e2868506ae06da031c1bf0ec225345fc924b00c602040b2813e837f019c0dac01f0431018e9258761063a0434037806304410186030867082db186409440dfa102037c8314153850630d2042c085066601f2042c1bf02a605b438a8313010a06d402481ec836b06fc0a9816d0e2a0c4c18081bf0506054c0b68715062630e43aa81b5115a0b420dfc1bf0e2a2cda0fecab3085a04ea0dfc2832a1607f426681bf04521c5c21083b483fb0f3418941bfaa16133461c82290ac2543411241b5803e1d3c19a86b500ce1bec03e81fd287906c633e84ea832b18e424f80d282f30bfc0694017839e005a0bbc8851126366430c86cc829f18fc23a413d86ae0c8a066c27b06a502d603e8c6281574d449d682b925ed007e09e874d003e4bc403e80ab06220c8c05a82ab02ee4a44066944d16ea18441e1862928a20fc41eb957d198e1b841e886c504b206d46a0413d8e9a4e1c02940ab816a0aac0a786f108860f72012c04108560f5200fd3fb0e9a079c9c3802b004a007c39086e30d6a0b346ca88f70f3d007e012874d270e35a409e81e702ee4bc40df833900a60f4c055801f022100963a69387027a4fec0bb86510cb2009436d81790a6a014a0bcc0ab07d6157a0bbc74d02ed03be2c6831481bb04e404d820680434bcc0028894802b0a8c0bc83410e9e0a9c07786ff01ba1b2c3768021002a021c13f40ef82f20074151834127da138c153874f03be16fc077819482f305e4978838282f305e41a18d8e82f305e404383230c2200840fe943d06f2089c1a185b5059105e60438323019a1844010817905fa06c41a187648813021c05743d3a89a0c8a1e8cd5f00cd0f3e2b68678812b02541d043c98bc6034a1cbc13f0227045c089430d84d20c8a170c09b04c10a7e0948417085a2afa0c8c3810a1a0e5a0c1d0cd228636148f2411d882a0f5200ec6e70dea0094186807d004a007408e8c41075a0e0c20483c90e1e0a7c2d383b6823b1bc437a86e70db6007432c8651023a340c0559344823b17e41dd4025803a147408a8025003a14740fe83c30dce1bd40c894bd0ca2196465183ce804b007428e81fd07861bd436d8a910dce4b64afa8183297a0d9c1138378803b144c36d86e70cb2194400e829f01560f4200ec6510a1e144c36d86e70dea19542e686cf023a0afc1e18323003a0f4ca268b7505c2239c31a401d802a00740128aa70b610476373850f0a260f0c37a901b023a52f49c3802a823b089c1918379018a0f4a018c03102390da60188368836700c40d9443b806211ea0a7c031029d10e60188bba81a700c406944378062149a20ec031098d04a60188128883300c426f440f806213a21c9c03107250ff6018840e87ef00c42a1438780620e1a06cc03101b10fd6018865287e300c42e543e98062170a174c03105d1014e018805287c700c428843df806216221ebc0310ae90f3e0188572878f00c41f443bb8062155a1dcc0310a990eb601884c2874300c427d43998062173a061c03101850e5e01884dc871300c4268438380621b921c0c031099d0de6018848c86bb00c4972432980620ca21a9c0310c250c8e01884d485ef00c43ae42eb806210f2172c03114d90aa60188b9e854300c4613429180623162147c031155d0a1e0188c64850b00c45b4425f80622ce212ec0310711096e018835c849f00c41a9424b80620a42122c03114f1090e0188bd2847b00c45e6423180622d02103c031040d07ee01881fa838300c40e041f380622c8a0ecc03118bd071e0188b98837700c459d41a9806229620d3c03114c5065e018899282ff00c44c7415f806231ba0abc031154904ee0188ab6827300c455a411980622f52070c03118e1033e0188ba0817b00c45a140b1806231d204ec03102bd022e58e8bb7053100e601c877a80ef15b421d4071838a29da01ec1e7011500c614780bd281e1e9405e813907760ef406780b1013a0a1c08c81c7032e0e8409d807109ee00c40f48c8b29be1cba018c7a500ee00c430a80e1020200dc01e85b31f0e0c8c6a7800680e30a1c04e87a5016204e405e83bb0232071c09d807d00e21e940188504827732345554119817a04e41dd8071023104e605e80710e5e04e402587a5019e01dc30a81570afa00dc323817f02ae1e9405e813b076e02c401882871f623f9c0d385d507be3f820d3c0311fce01dc30a8f950a2a1e5c93c854f002612ea0bfc07702ae15f43d2813b00620a1c30a80d507f230b40bf85d5120a3a5a0bfc03107c247fa0abc7a5017a04ec1db8031050e055c0bf83f921a105fe01882870f4a02f409d83b702ae035401980770c2a38040058c2a82af01dc018861512323e047ba836d1b7a167402d84e510c23d549428cd7072e3ddc23b85d51ed607cc31190db1ef218949bf8f8282771cbc05e80710375033e0bf80bd019e055c0d3813b066e01c40c78031050e0784121801529ea091209dc071006204ec0c741a78096033a0bfc157017a01c405882a900620a1c03e818f03c204ec2ea81bd27820dcc2908eed1e9a09747854157a81e02f2067c72f017a0ef403881388163185402082eb091208c422d809d04961d2c14280b100ee00c4a07818f09e6055c5fc408198562fe408681e1120a1a1499340778c2a) (ReplayFast.packedGroup 6 0x222443e808728da0f1a040c041008e119400f809507420c9c040406b800a350c02083790192011c33d802900821cf4035831706b61f9c3d7808c812714e41d6408d80d60c5c1158989067207fc04a8262807f001401f80470cf600a4020822b00d6262418b81ff04c61ec43f58b0d06b1021e38481b081031cf41ad87e911120854348406b808e19ec0358283005101f6195811880f7091417781a680d70eb403580050452082c1418275037e007c02681e70392120c11d81e900f501ae0028229050606bc04686ad00d6007c0df8c3100f501ae023867b000a5614035846480f702548b1406f82f6178412d4063800a1d9a030c5e10115015604288b4808f0eb408582e3008b10ac020403f9a861192016c32304d2167c10b4027858e1dc43bc87c310d24be447182d5057601ea00cc0050451003e1168265046e1eb2005c73d0c86221c6d84005801e007c10c803f0032089c007801f0a72002c00285f903c2011c1918279129a009c0228f99005a136c0374045801e12f40224047808a003c25e8046808b002c1138bf9003218fc00780450d3a205c97180ca808b0064113800b129a18fc002804506460154925808701010156113800b0bf2003c00f8005008a0f7c01383d70b0501161ab8045001e0a0c0858019044e002c5fc894d0d0a17e419e82b701d20182022c019044e002c5fc894d0d0a18fc61581e1071a492c400808103360dfc6a3401980fa002c022807d0016089c00c803f021a2464007801f03c20154482805b00c602540cc8f8119a23d9a031c063001d0156007805500c7018c14e405580aa0014043d2912bc10156007801f0432003c19192f3003200fc113800b021a0b1415c805500c300fc005822703c22534007801f13ce241440780951f010066113800b003201f401f806080fb06d4007406380fa0c6c031407d801e09cc191875b03d64bcc18481bd0aba186a031c2270016018608682c50bf1015614e800e803300fc113800b003206fc0864019803204fc02a803f801e09cc01f92f306450156113800f003e002c07282b90bf1014e030879e803304fc1138019059e003c00f80e5001601160028ff28033089c16482cf001e007c00c841d0216308c6434019827e003c11382b30016492c0028273071a01149488018808b002c11381e1129a24141b6805b0b32203c3ba80450f0a07d40718d6f01321d8a023d2e3001d011684680550205010e0498582803b3e047f38e751d59003e00e800f007f09cc191833104f9003e00e800f0b56019c005800507064a44113841d29be25345fc8c8705160ca434282c502190076033800b003a09cc191800f29be0e0c2198808801f003c1048382801f003c033800b003b089c2fc400f800a0e0c22987030a92104c2088a990e7210740638727190e0edc02783a68017002c007801c80170074005822700fa077c462808511ee544c43d82510c790076025800506460f5c03e8151009a4a444d084648017089c00588c505a1002e113800500160c8c1f483e307be087c139807d030e063436b82cf01e209b438a804b037e0b3c2eb859711fa237c1e483e51bea223c00e400b918a23dc005401da3ca3cf48fa9063100247e2005c227118a0b3c1b18365010a0a0c00581c905be140c3cf400b918a4d02002c005001600fc9bf8053003a0ef201fc00b027e00761c184bd00a5002e1138005037e1d84021807d17f2007401f828304360b1409f804700160112023c10b097a032a022c07d037e3534226403f844e1d84021807d037e001400e8403007e24142d5841d058a321a01fc1bf03c225346e788070ef216641c6937f007e123a021c04307d217342d2827b019a077c92e8531081a23d2021c01d044e010c19e83de8087010c0b1801d062e089c00281bf0ec2011c043849b098a061c36b858100c60f8c1b480b50e3e1a8c38a86dd0ba21bb426b88770952013419480ef008a0c6422b901901be315c5a888be81df0fdc061835d17b60e1a022c045216646440849182816b0da405a86e9027e013421c40b58ada072c09f8693132d018e19e801c808f0554021c01d000a1bd40c5817d030a215c47b804d049223d417881f90a360cf42698439016900761138005037e1d8409885f9010e02bc03e84c5008e058c2c081dd04aa010c60f954f11ee544c02681db268209240938063003a20e421c83e906d20df405ac3cf0395018e0df85f900fa231404281df059223041284005844e0012004c0b507f61a1453740058012021c057804700fa126c3b082d1000a060403183e907c60f7c13687152b720b3c6d0880b1a960a92031c009010e02bc02382d1001f0cf403e4009837e1d842fc810d17f2018c4a6868503c20adc004890506da016c2ce83c511ae21844338777001e19acaf7400f9f023dac6888f6c8013018c3b081bf0bf20adc0db832317f209a4086894d0d0a30ac0048329003e045421b81bf07b20d147d48f811f3e0be431380f51cea4f943ca855124fe1f04007823880131d840df8bf900c606dc1eb83e30646087c00485f9056e1a741bb95e50d3225ec2b780a7022100260df810d129a1a142fc80ef0ea61d2434e83ab02ca0024037832d080204ba077c715037e17e415b810d0d0a0ca400f8117022a03bc1a241b78ec20d5c0df810d17f225343428c2b0bf20cf419f81b705a6)) (q (ReplayFast.packedGroup 6 0x1e629c8021001d01be29c8021093a017c0378389085a13fc146827103120d2435583210c861984294406f8bc20cac0e9842d0a5612ac1cd86430861017e06980570c72212c43e8429040e0504175405785ca04e412586ab06421ada007c1fd00f1002e25e80051116015c0058283096e127402f831f029235a459f8c5d02f6038463986610136073c05b942f0e7a08dc00787b90f16221430c882902de1a2c0b58c4880bf017c0e3842b085d017e0a6800b02f610ac070400b801612f402bc02104d610ac14740498bfe0d3439b86ab01a250ba005c4bd06561b0c14184b7000a127402b819f033a06840e7804907de0ea412d806f0e6a17fc33082b10a1a23a400588991126226c2d788290f6a122c3d88229023e11fc079826f0d4e1a940ff822f04ce028402f405786560a0c25b807d00ae057c148825b0e6a026c069850d0c862f7c0968287038e0cc4043d2cb0baa126202bc0052952021c25b842b0752198422f84630bc20cac01081bf000a12740468099014216f432188e9113220a4114811f00ae00341618f52811b021c21585e10656099c3d8889b11d20ac2043c07d08560fb203ec005111501260e784c107d900560aa8021064600444a4804d00420c8c00280151a860e0a00ac4e7002a08ac08a8048802b008400a849d01860d749a383171b1d012600a802109ce01240ff81db1b1e071494683170726098c3d887eb06b648d42ec83ec8093008424e8d8f062e4d1c1dc4021867a363c00c8049004202bcad08d770705005606c8011002a4a4400f838280f700149524071820e01441918011093a001403e808d010e024c0d684c1096e1d141af83ed07521fa43f687e50cc220a43c787d900f605ac0388d9a80f706b41af87ed0f1e0fb414d8171028e03fc03d40938856021e0288107011a01f41918011093a06fc002819704b608f40bf84c1096e10640d9815f05221fa43f687e70cc220a4444878f0f5e021c15080b901ae024c273819102d6073414293ad01564fb2049c11f18ce05c40d2814701fe14bc23f408d80fa0c8c008849d26ce140404984c104860234ad14093893a4d9c3a1934d011b212c3d7808705b101f6069807d0aaa021e19180051a8608ac43a898880fb1ec43f593930d760e7a028c0a300a101ee3308323000a096c0d6846308be4e4c3f487e510521f6408f805700ca01c62ec93ad0e4e4d4414b812705ce14cc0a5842e80af1d8c0f1805708fd0146191801100a2027c25e826a80a3027c213824a806701ac13481bf000a00040068071006601443ed90fe80a30034035800100e200cc13487db00a201ac000800d00e200141ff90f480a30004035800d00e2095c019806103a209a400287db21da014430c80dc80a3014400080050d121a1487c91010b0a0af410283e121ed01c613481bf000a3f3c7c385770c321e82030c08700d6004413481bf000a01c4030807b0002003403e808d03f6026c7e7866d1f0d0236006800100d609a40df8005011a093c04d8fcf1f0e17943d0408d801a0004083800900d600441348005047e1fb43f388510f5e02342a788610f861e0c7c3894901b902360ff80050d1218e4299825b04560b8203ec07b020e0914147813b271e1fb4428894902f204e203dc07b048a0c9c09d407b864a01f2030c08700c232ec21684ac80c301c40068001041a021c004806b002209a4002894905ee1afc0308fd112c64402030c1bf000a1a142bc802d21fe01847c34071802200144018823011a0cec002820d056a00fc4018b79062e021c004806b03fe14cc09f831904561274038807b0486190c08c407186320c5c0838070811b001410682b5007e200c5bc8317010e041c004806b03fe00444118533027e0c64115849d012601c6038840f0fce1ebc1308263011a1784216803a80e3025414a842d00e102560df809517a22f3c0d685e1013619ba04ac399269a10b4425838502c1024e043806b03fe09a4002807b047a090c08c8245049e190c27f80ff01b6026c80787db1f1901ee0838393081e1fb43f388510f5e098404680dd269a01ea043c00900d600440df8005053a252425e81e7058e0b04089856703d2001c4ac808b01ba178447040098022008c04385250011023628582ef0bb2026c5304087803e18441c1400984ee1c8403581bf001216542ed94ff010e36746004087801216542ed946104ee183c38c806b002206fc04986b9267a07a4000800d010e094c031862f011a4d042ee8372811b06fc1b58fca810f00142bc8685005a19d487d400984ee1c8438c872700d606fc0438699198602340498253012a0c4c0044095837e094c00281b905da4d0415d8319061e07a40f7846d1ae9024e13b87211b3902360df8087198609dc30887210e3201ac6008b91035e152c1c1408784ee01ac2c985db0ca206fc040930103d2318a040c00516f101ae03592910092012c008849b138a22cc29682812a3501ae0248408808b0b0409f403f82560a24062856a80230a0c022806b007e011c33d802900820f6c04983af003e0e8419380c10022039c32183e680232c343f3887d0fde007c1d0834700821cf433f86170b820044249824711d20f9a035c095003e0eb201fc0470cf600a424e806b007e020421d403f80821864023867b00521274035803f0876007c1d0804700820c9c58687e90fce) (q (ReplayFast.packedGroup 6 0x80c3cd886d1ae6000408b811504460e745254001801a00048d2886f0aa5005e0ff8229000a04a409f8aeb097a005a031c067003e3242007c323001e0a4a02bc05506464bcc0ff8229000a015a02fc32300b34bcc02bc129001e047202ac2b7009304fc023c1ff045200140358024808304a401dc537006710b46cb403180ca03541b7402d800a08a41d68009114d009e141800a8043161c6b48ae103a22c54094820f00420c8c1f18ac71b2e05643f487cb05ae0b6c14b811b04e6553c80d838e804335a40e8812900ce0f8c6cb9254801f003c191401b888a161c29b88dd060d003e6b4800e802f2c042168306801f011c0ea940b0016003c0948009027e215c07d8017003600840698501004e017c0fd80cf063e01e2013c4a5093e076200dc28f0276015c0694017801e04a4004813f118a4bf442b81d503ca502c033801b051e04e40ab84a30662005a00dc00f0252002409f8063118a008401380b1003607ea013c129001204fc07d885703aa0cac283802701ba07640b8878d10960652013c50702520cac0e98009027e018c46280fb03aa009c12e832f10961e34abd8331010e0272013c009003500860078129001204fc03188c52816096c0af801b813605d2007d40b001e021400d805500422acc0bd8c73162e026c004813f00c605d2010c021001204fc03183290bc2002403384f8804301542a38b1503aa2c243308737001617fc0ea8b0900160d341988b01010e52b4587401b801e502c00d8021085a02140ea8331060e0ab46c780870a8e30f41a8402183aa019c00280090bc204fc0318021085a03048848f4b247e016403a947b21c2009c91e4021885a0e4200dc1d503ca019c0198009027e21ac97e801b085a05a4251829880370214216803b002f0d9c38682bb107d003e005940b002e006c0198021001204fc42b886b00c600b4216800f00760c7c4ac402d885a0a62010c42d083d006e005940b002e006c010842d0845008600d80670012178409f8063085a13e4218401b80ce002c00d80090bc206ac116885709ce14ec01880732259006e00d81d509fa2bfc35587430bfe01040eb802d060e0084321863302ed01063a185ff03262124319842d004315c421f401b83ca049c946886b2a9e03ec24e806f0a8e006c31c81d30285005e2ff81d5002e049c435954f00de151c00d8b01162e2c545698b090c861cdc264401783aa019c00b802115a62e6c00485e1027e018c27c4021802e01040108ac716d62d940244021816e1aac39b85ff069a008458a88f916122d940e1807f10561eec07992ef16022bfc10982110466190c32693bf0cca16bc21a842507290086004822d0092215c01086631561010600b83ed0b0e00241e08104802f05ec62e8b6d173a2c5c05b8121285e00243de8857002e2aca010d2ef0f6e4f6a005c02106462394005402186460104010829e808f0a2c2608949155602ca020c095027a2c9402380890142101c0204089827a2c940058abf011a0cac044408d808e04f4592800b07de06ec03385e1010a3f3c04d808994ae015608a8054808f04f45928331001501060488b3e8017002c020810b053d0106005804101222afca058abc8083007c14f400b9ad2002a010c0050cf6024a005c0210016001404480471116010459e40898016026433d8095011a2cfc1f781bb14ae073c04d85e101124eda005c04d0a720264971800b166214e40058879013e011c0a481410a1a22743c795db0765028633d810b167e195455f804700161a7204fc5390a8e002c52a4099890210ac0f940939116011a020c0411689024604880410125025604880411ad2024e21680bc812301042028d69064501060208427038101060208091064600845604091864601040eb811500aa10b409481f30d560c8490f88788083010421681a880830c8c0488093085a026c02081d500de097c43c813f0946190c46280632009024e29c829e812310b4118408d8e7a1cd405e40898a1a21e2040d44d031d01f625f82e880f700ac1d64071801201ae25e83ba802300441914051864600441744033885a112200ac01505a100b658a81d7087d006658e8ae502e62c4200ad5b1059100260378019002a00b40288009058200ca004c02d026e04d403783230032005400484bd000a14cc087808900d61b52028c06f002a0142035c4cb07f900d617b86be805b0064016934100e21c541d1806f003200540168081006a0c8c25e806a80e301bc00c8015098200b404080350b260c8c0049341097a168415e80a500d701ec1fe403580a200ce191806b00663eb2016c06f003200b447b9341002a12f4002831706460ff41bc899111a500b601a801900de0c8c00a806b097a0144038802d00660ce403d8380805b06fc002802d00c900d600c806f0646005403581bf000a01840328051005b3efc7dd8f85005a15fc7de401580de0064191806b002900b61918269005a1f6c01a809080df01bc0a6800b0a720084292806f010a06fc002822918821132037cd6900dd01e60e9809b016e05c43c5878d046e212cad182a880df002c25b8021093a13041cc806f00f204ec0fd80d3019e026c18f856280f312dc00584c100de0e6424e8079085a112c14c8169083e0e942b28661063e05244268b8b26b220a404c80a101f603f46d1887b023600ec23f81e30019) (ReplayFast.packedGroup 6 0x800325c60004013800303d6042c00f84bd03ee00ac01e81251b46054c0918083184600541144003805a0eea000c00d061a001400f81e7009a1b0400e8001044e0834356813f0f52200c00788c50266000c0118017000e07a4005801a800f001402685c70a8e0004106801f044e0c3400681e70d821ab40078133003a04fc40188c5058e03ec40b8013002e08ac0f4801b000e256418c808b08f22b5a001c011005d000600e8005009a079c00f830d001a008450c8003072e08a400483bd0002093412085910031008600e8005009a007c00887a9005d0076085800580a20014620800d0779001600e800d00a204fc07d80a910ae4bf40338003061a08a401480050252151c16e80312afa0084012837b0002088c5bd8501003212940a7403180a2003411483e9003a215c033800305ee009403b800100320932012c00d077a014200ec00d06960142006c01d097a00341dd401d803a0034012801f09660134017c5c703462b6c57a83a115d62bb44ae80f8804b0034174401d801a01f200dcfad07f2458a005c0610015000600081008033000423040178ace002a00ac269190d004e299800a801f03140054009843e002a001c00f00260024094849d044e0c8c001801f068600e410682b50a8e00fc00d8033001204a400a84b100610056191801f0012089c6a1818e80270114007c00f093a08a400281290646086c001801f068600e42a3801b006600042388128801f08a4191821b00061dec11480050252007c01d8229000a0d0c2a383390ef600040608229000a04a416e813f058a118485a8ae515ae02ec582400380e2011400184c100061a741628822800708a40078003058a04fa001c2290006004c19b832307c60fa425e821f05ee045416781db00a5004e0018323097a0bdc114821f13120fa41eb834507c600140098597002a0adc29e81170b1900561a282cf060a0abc05381ca802712f41d883f5031d000e000846104520014094842b087d00060008003008e0ef2007c00500d5000e0ff8229000a0092000c0012982000a000c003000207fc1658805059d000e0df8017002607fc114800500060194007801526fe1a7409483bb25c60f8c2158536802b004c09f800f83fe08a42d58069000223b41d889e72bc249bc717828304f609e4007804f026e00ba007c1ff00020f2c114800300ca0b3c2c88015092e003a009c00300ba004c075813f0027004c00bc00300b9004e00b937f0025005619f86550029005e0ff8229000a0004167806b2b5d000e0df8003003201243408037000607fc2c088630f2a1f04114801d0092005c01a82c508aa010c1f9800500023ea47e78ffb0082361416982fb29be09cc7cf404383fe160443187950f8208a400280012286468c0c191e505f61c1c89282d31312537a01ac037000600740248017000200d444795a707e63ea4808866f0c4e563422e90091ff60c0c7f9403583fe00041658229000a45c48a191f51fba47e43138685092a13c4361850923e2062c29284bf07b1007602486810092005c001803703fe16044318795003a00d41f98017000600dc0ff858110c61e743bb848f1fcd00d69428037000247d47ee91cf00b6565ca55809708ee4fc4021401d806e000c0ff858110c61e5c93c8017006a012c1f981ff003a4032025d1f523f20f148e74035806e000c0ff858110c61e743bb801719ce45da001c017009200dc0ff937f04522084002804b0f3a1e5c3bb9279006a13e434e800301aa10fa001c003046a153a01ac03700924dfc410879724f21e743bb8795250a07fc025801702ca34ec01a404b918a0122021d14306e24792020cfa90e0e3fea01ad00d1fce24646b3401d8cde007200bc047002e006602483bd00f5005e0248017000207fc9bf82ca802f006400b8049058a23141fc81ff0452001401b94ed0f2a49fc01a900f04d22624a3d80bf1f3900d63cd87d30f3a1ddc7dd8175091e3f940f882f4803307fc114800502d9005e00b8018805326240054019809602b200bc04b006e53b43cb927900924dfc0b283f91b52351425d8fb0802707fc00082cf05921904009833f0caa07fc00082cf0b2208a4164832307c612f41f4821f006a106c32880a6802b001400f83e30081003e3d48034801b002400840018002012c000800d0b2218c415f81ff0452015402b8989043e086c677934127c216ec00a400d80aa363c02a81ff05a2000411480050a8e102c00692fd002e003c1418989043a010c1df93830ab6331cabe92cb0032148c1ba8166802f21ac1f1400d800201540ff82d1045200140278137002e017c2e9821d0c920c2c1aa855b071651540064017800a086c02c83e2801b0ec4040400180ae07fc114821b04f608744c4828300aa0004253800d057e160c00b869d14460ef4014401783fe08a4002811501da03ec02b821b07be19240a2815d02b6023c2d68733002e12dc4d040178a8e0f5456d8e9315de13d463b400d83fe015c4c480550452086c00084a705060014094827b043e0b44318813f26820034411829d00c601041b0400d893a18fc1ea8ac315b603dc006802911e62bd2006c49d03a21a5432b84a90d2612e425f83a1069e080457884ff00d9000602b81ff0452087400289890506015400b82bf0a32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33898 : (runProg 6 (evenMask 217) (s33898,get4 s33898 0) p33898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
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
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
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
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h68 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u90 (R u84 (R u76 Z1434 76) 84) 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33898 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7028 u116 116),(R u1 Z3 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4856,Z7785,(R (R Z885 u20 20) u26 26)⟩,⟨(R u38 Z1944 38),(R Z5781 u36 36),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2826 63),(R Z6464 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,Z7168,(R u65 Z221 65)⟩,⟨Z1181,(R (R Z5150 u36 36) u106 106),Z1181,Z1181⟩,⟨Z2217,Z5911,Z2217,Z2217⟩,⟨Z3080,Z6615,Z3080,Z3080⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4322,Z7352,(R (R Z480 u12 12) u26 26)⟩,⟨Z1471,(R (R Z5399 u86 86) u106 106),Z1471,Z1471⟩,⟨Z2361,Z6067,Z2361,Z2361⟩,⟨Z3228,(R Z6747 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z711,Z4680,(R (R Z7675 u92 92) u116 116),Z711⟩,⟨(R Z1736 u36 36),(R Z5667 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2547 49),Z6203,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,Z6915,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3706,Z7052,(R u65 Z26 65)⟩,⟨(R u84 Z951 84),(R Z4883 u106 106),Z7814,(R u84 Z951 84)⟩,⟨(R u40 Z2038 40),Z5828,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6523 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z264,Z3880,Z7201,Z264⟩,⟨(R Z1257 u26 26),Z5178,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2245,(R Z5978 u68 68),Z2245,Z2245⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6664 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4368,Z7443,(R u15 Z531 15)⟩,⟨Z1509,Z5432,Z1509,Z1509⟩,⟨(R Z2398 u102 102),Z6100,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3254 127),(R (R Z6824 u68 68) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4755,(R Z7694 u116 116),(R u15 Z729 15)⟩,⟨Z1800,Z5706,Z1800,Z1800⟩,⟨(R u49 Z2610 49),(R Z6246 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z6945,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7112 u92 92),(R u1 Z43 1)⟩,⟨Z1069,Z4900,(R Z7849 u116 116),Z1069⟩,⟨Z2109,(R Z5845 u106 106),Z2109,Z2109⟩,⟨Z2968,Z6555,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z331 79),Z4032,Z7246,(R u79 Z331 79)⟩,⟨(R u90 Z1331 90),(R Z5325 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u76 Z2288 76),(R Z6007 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3175,Z6695,Z3175,Z3175⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z4528 u106 106),Z7586,(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1542,Z5506,Z1542,Z1542⟩,⟨Z2493,Z6139,Z2493,Z2493⟩,⟨(R u63 Z3271 63),(R Z6858 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4789 u36 36) u86 86),(R Z7727 u116 116),(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),(R Z5735 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2707 49),Z6310,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,Z6982,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R Z7134 u116 116),(R u65 Z126 65)⟩,⟨(R Z1097 u24 24),Z5123,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2146,Z5861,Z2146,Z2146⟩,⟨(R u63 Z3024 63),Z6580,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4168,Z7285,(R u1 Z411 1)⟩,⟨Z1382,(R Z5369 u86 86),Z1382,Z1382⟩,⟨Z2344,Z6034,Z2344,Z2344⟩,⟨Z3212,(R (R Z6719 u68 68) u92 92),Z3212,Z3212⟩⟩,⟨⟨Z669,Z4628,(R (R Z7640 u92 92) u116 116),Z669⟩,⟨(R Z1631 u24 24),(R Z5636 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2530 113),Z6168,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z788 79),Z4830,Z7755,(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5765 u36 36),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2768,Z6416,Z2768,Z2768⟩,⟨Z3602,Z7001,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,Z7032,(R u1 Z7 1)⟩,⟨(R Z889 u26 26),(R Z4863 u36 36),(R Z7795 u116 116),(R Z889 u26 26)⟩,⟨Z2015,(R Z5785 u36 36),Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R Z6492 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,Z7172,(R u65 Z232 65)⟩,⟨(R u88 Z1216 88),(R Z5154 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2224,Z5939,Z2224,Z2224⟩,⟨Z3091,(R Z6620 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R Z484 u26 26),Z4338,Z7390,(R Z484 u26 26)⟩,⟨Z1482,(R Z5404 u86 86),Z1482,Z1482⟩,⟨(R u38 Z2365 38),Z6079,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3237 63),(R Z6754 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,Z4696,(R (R Z7679 u92 92) u116 116),Z715⟩,⟨(R Z1761 u102 102),(R Z5671 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2551 49),Z6212,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,Z6928,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7067,(R u65 Z30 65)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R Z4887 u106 106),Z7833,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5833,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u49 Z2932 49),Z6532,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z284,Z3884,Z7225,Z284⟩,⟨(R u90 Z1264 90),Z5184,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5987 u68 68),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u63 Z3127 63),Z6670,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4448,Z7463,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1516,(R Z5468 u36 36),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6106,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6830 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4760,Z7703,(R u15 Z734 15)⟩,⟨Z1813,(R Z5711 u36 36),Z1813,Z1813⟩,⟨(R u113 Z2635 113),Z6256,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,Z6969,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R Z7116 u92 92),(R u65 Z67 65)⟩,⟨(R Z1074 u86 86),(R (R Z5078 u36 36) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2133 u106 106),(R Z5849 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2990 u26 26),(R Z6560 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4036,Z7253,(R u79 Z343 79)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5349 u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2318,(R Z6015 u68 68),Z2318,Z2318⟩,⟨Z3196,(R Z6702 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),(R Z4560 u36 36),Z7611,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5596,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,Z6151,Z2503,Z2503⟩,⟨(R u127 Z3291 127),(R Z6873 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4794 u86 86),(R Z7731 u116 116),(R u79 Z755 79)⟩,⟨Z1911,Z5740,Z1911,Z1911⟩,⟨(R u113 Z2732 113),Z6318,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,Z6987,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,Z7144,(R u65 Z130 65)⟩,⟨Z1129,(R Z5131 u106 106),Z1129,Z1129⟩,⟨Z2151,Z5865,Z2151,Z2151⟩,⟨(R u127 Z3049 127),Z6588,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4188,(R Z7291 u116 116),(R u65 Z434 65)⟩,⟨(R Z1389 u92 92),(R (R Z5374 u36 36) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2349,Z6043,Z2349,Z2349⟩,⟨Z3216,(R Z6723 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z689,Z4640,(R Z7646 u92 92),Z689⟩,⟨Z1659,Z5647,Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z6184,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z6900,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z793 79),Z4837,Z7759,(R u79 Z793 79)⟩,⟨(R u38 Z1932 38),(R (R Z5769 u36 36) u106 106),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2775,(R Z6438 u116 116),Z2775,Z2775⟩,⟨Z3616,Z7008,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7036,(R u1 Z18 1)⟩,⟨Z934,(R Z4867 u36 36),Z7806,Z934⟩,⟨(R Z2024 u104 104),(R Z5817 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),Z6502,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,Z7191,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5168,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2235,(R Z5956 u68 68),Z2235,Z2235⟩,⟨Z3096,Z6627,Z3096,Z3096⟩⟩,⟨⟨(R u90 Z491 90),Z4348,(R Z7423 u92 92),(R u90 Z491 90)⟩,⟨Z1496,(R Z5410 u86 86),Z1496,Z1496⟩,⟨Z2371,Z6087,Z2371,Z2371⟩,⟨(R u63 Z3242 63),(R (R Z6781 u68 68) u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z719,Z4710,(R Z7683 u92 92),Z719⟩,⟨(R Z1786 u36 36),Z5693,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),(R Z6222 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,Z6935,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3726,Z7081,Z35⟩,⟨Z1032,Z4891,Z7839,Z1032⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6538,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3980,(R (R Z7235 u92 92) u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1280,Z5188,Z1280,Z1280⟩,⟨Z2274,(R Z5992 u68 68),Z2274,Z2274⟩,⟨(R u127 Z3152 127),(R Z6679 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4468,Z7485,(R u79 Z556 79)⟩,⟨(R u90 Z1527 90),(R Z5472 u36 36),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6124 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6835 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4764,Z7710,(R u79 Z743 79)⟩,⟨Z1846,(R Z5716 u36 36),Z1846,Z1846⟩,⟨(R Z2668 u36 36),Z6276,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3531,(R Z6973 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7122,(R u65 Z71 65)⟩,⟨Z1083,(R Z5086 u86 86),Z1083,Z1083⟩,⟨Z2138,Z5853,Z2138,Z2138⟩,⟨(R u90 Z2998 90),Z6566,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z353,Z4047,Z7263,Z353⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R Z5356 u86 86) u106 106),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2328,(R Z6022 u68 68),Z2328,Z2328⟩,⟨Z3200,(R Z6707 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R Z4574 u36 36),Z7629,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5611 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6158 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4798 u86 86),Z7740,(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),Z5749,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z6342,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3582,Z6991,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3828,Z7151,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),Z5137,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,Z5870,Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z6595,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4274 u36 36) u86 86),(R Z7333 u92 92),(R u65 Z446 65)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R Z5378 u36 36) u86 86),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨(R u38 Z2353 38),(R Z6054 u92 92),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3220,(R Z6729 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z696,(R Z4656 u106 106),(R Z7650 u92 92),Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5653 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6191,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4845,Z7764,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R (R Z5773 u36 36) u106 106),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R Z2801 u86 86),Z6446,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3620,(R Z7013 u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,Z7043,(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z4879,Z7810,(R Z941 u20 20)⟩,⟨Z2029,Z5823,Z2029,Z2029⟩,⟨(R u40 Z2871 40),Z6518,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z255,Z3876,Z7197,Z255⟩,⟨Z1247,(R Z5174 u106 106),Z1247,Z1247⟩,⟨Z2240,(R Z5963 u68 68),Z2240,Z2240⟩,⟨(R (R Z3119 u92 92) u116 116),Z6659,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u90 Z502 90),Z4358,Z7436,(R u90 Z502 90)⟩,⟨Z1502,(R Z5415 u86 86),Z1502,Z1502⟩,⟨Z2390,(R Z6092 u116 116),Z2390,Z2390⟩,⟨(R u127 Z3250 127),(R Z6817 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,Z4720,(R Z7687 u92 92),Z723⟩,⟨Z1796,Z5702,Z1796,Z1796⟩,⟨Z2594,Z6228,Z2594,Z2594⟩,⟨Z3491,Z6941,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,(R Z7107 u92 92),(R u1 Z39 1)⟩,⟨Z1049,Z4895,(R Z7843 u116 116),Z1049⟩,⟨Z2104,(R Z5841 u106 106),Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6547,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4012 u36 36),Z7239,(R u15 Z309 15)⟩,⟨(R u90 Z1321 90),Z5192,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u76 Z2278 76),(R Z5998 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3163 127),(R Z6690 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4500,(R Z7577 u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R u90 Z1533 90),Z5496,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2454,Z6132,Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z6842 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4784 u86 86),Z7723,(R u79 Z747 79)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5729,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6290,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3539,(R Z6978 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,Z7127,(R u1 Z91 1)⟩,⟨Z1093,Z5099,Z1093,Z1093⟩,⟨Z2142,Z5857,Z2142,Z2142⟩,⟨(R u90 Z3009 90),Z6571,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u88 Z382 88),Z4140,Z7270,(R u88 Z382 88)⟩,⟨Z1364,(R Z5362 u86 86),Z1364,Z1364⟩,⟨Z2339,(R Z6027 u68 68),Z2339,Z2339⟩,⟨Z3208,Z6712,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),(R Z4580 u36 36),(R Z7634 u92 92),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R Z5625 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),Z6163,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R Z6889 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4809,(R Z7745 u116 116),(R u15 Z768 15)⟩,⟨Z1923,(R (R Z5761 u36 36) u106 106),Z1923,Z1923⟩,⟨Z2753,Z6410,Z2753,Z2753⟩,⟨Z3589,Z6997,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3842,Z7161,Z194⟩,⟨(R u88 Z1161 88),Z5145,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2191,Z5883,Z2191,Z2191⟩,⟨Z3068,Z6600,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R Z4297 u86 86),Z7348,(R u65 Z452 65)⟩,⟨Z1447,(R Z5393 u86 86),Z1447,Z1447⟩,⟨(R u38 Z2357 38),Z6060,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3224,(R Z6737 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z705,(R Z4672 u106 106),(R Z7662 u92 92),Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5660,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6198,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z6911,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4849 u36 36),Z7768,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5777 u36 36),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6455 u92 92),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3639,(R Z7024 u116 116),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7029,(R u1 Z4 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z4858,Z7792,(R (R Z886 u20 20) u26 26)⟩,⟨Z1977,(R Z5782 u36 36),Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R Z6472 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,Z7169,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5151 u36 36),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2218,Z5915,Z2218,Z2218⟩,⟨Z3085,Z6616,Z3085,Z3085⟩⟩,⟨⟨(R Z481 u12 12),Z4326,Z7356,(R Z481 u12 12)⟩,⟨Z1478,(R (R Z5400 u86 86) u106 106),Z1478,Z1478⟩,⟨(R u38 Z2362 38),Z6068,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3229,(R Z6749 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z712,Z4684,(R Z7676 u92 92),Z712⟩,⟨Z1754,(R Z5668 u36 36),Z1754,Z1754⟩,⟨(R u49 Z2548 49),Z6204,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3413,Z6916,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,Z7057,(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R Z4884 u106 106),(R Z7815 u116 116),(R u84 Z952 84)⟩,⟨(R u40 Z2039 40),Z5830,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2912,Z6526,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z267 38),Z3881,Z7217,(R u38 Z267 38)⟩,⟨(R Z1259 u26 26),Z5179,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2248,(R Z5980 u68 68),Z2248,Z2248⟩,⟨Z3124,Z6666,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4423,Z7448,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1510,Z5451,Z1510,Z1510⟩,⟨(R (R Z2399 u102 102) u106 106),Z6102,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4756,Z7695,(R u15 Z730 15)⟩,⟨Z1808,Z5707,Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R Z6248 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3503,Z6960,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7113 u92 92),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),Z4901,(R Z7850 u116 116),(R Z1070 u86 86)⟩,⟨Z2121,(R Z5846 u106 106),Z2121,Z2121⟩,⟨Z2977,Z6556,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),Z4033,Z7249,(R u79 Z335 79)⟩,⟨(R u90 Z1332 90),(R (R Z5342 u36 36) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2289 u106 106),(R Z6008 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3177,Z6696,Z3177,Z3177⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4540,Z7595,(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R u90 Z1545 90),Z5507,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2496,Z6140,Z2496,Z2496⟩,⟨(R u63 Z3272 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4791 u86 86),Z7728,(R u79 Z752 79)⟩,⟨(R u38 Z1874 38),(R Z5737 u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2719 49),Z6311,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3557,Z6983,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7135,(R u65 Z127 65)⟩,⟨(R Z1098 u24 24),Z5124,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2147,Z5862,Z2147,Z2147⟩,⟨(R u63 Z3025 63),Z6584,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4172,Z7286,(R u1 Z414 1)⟩,⟨Z1383,(R Z5370 u86 86),Z1383,Z1383⟩,⟨Z2345,Z6035,Z2345,Z2345⟩,⟨Z3213,(R Z6720 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z671,Z4632,(R Z7641 u92 92),Z671⟩,⟨(R u88 Z1646 88),Z5638,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2531 113),Z6172,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4831 u106 106),(R Z7756 u116 116),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1929 38),(R Z5766 u36 36),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2769 38),Z6419,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3613,Z7005,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3663,Z7033,(R u1 Z8 1)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4864 u36 36),Z7803,(R u90 (R u84 Z904 84) 90)⟩,⟨Z2016,(R Z5786 u36 36),Z2016,Z2016⟩,⟨(R u127 Z2847 127),Z6494,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,Z7186,(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R Z5155 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2225,Z5947,Z2225,Z2225⟩,⟨Z3092,Z6622,Z3092,Z3092⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4340,Z7394,(R (R Z485 u12 12) u26 26)⟩,⟨Z1492,(R Z5405 u86 86),Z1492,Z1492⟩,⟨(R u38 Z2366 38),Z6080,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3238 63),(R Z6760 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,Z4700,(R Z7680 u92 92),Z716⟩,⟨(R Z1762 u106 106),Z5683,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2572 113),Z6218,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,Z6930,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7070 u92 92),(R u65 Z31 65)⟩,⟨Z1023,(R Z4888 u106 106),Z7835,Z1023⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5834,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u113 Z2940 113),Z6534,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3885,Z7226,(R Z294 u86 86)⟩,⟨(R u90 Z1265 90),Z5185,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5988 u68 68),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3128 63),Z6671,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4452,(R Z7465 u116 116),(R u79 Z550 79)⟩,⟨Z1520,(R Z5469 u36 36),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6108,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6831 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4761 u106 106),Z7707,(R u15 Z738 15)⟩,⟨Z1814,(R Z5713 u36 36),Z1814,Z1814⟩,⟨(R u113 Z2636 113),Z6260,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z6970,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7117 u92 92),(R u65 Z68 65)⟩,⟨Z1075,(R (R Z5081 u86 86) u106 106),Z1075,Z1075⟩,⟨(R Z2134 u106 106),(R Z5850 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2991 u26 26),Z6562,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4040,(R Z7254 u116 116),(R u79 Z344 79)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5352 u86 86),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2319,(R Z6016 u68 68),Z2319,Z2319⟩,⟨Z3197,(R Z6703 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4564 u36 36) u106 106),Z7621,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5604,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2504 u104 104),Z6152,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3292 127),(R Z6876 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4795 u86 86),Z7732,(R u79 Z757 79)⟩,⟨Z1912,Z5746,Z1912,Z1912⟩,⟨(R u113 Z2733 113),Z6319,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,Z6988,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3813,Z7146,(R Z139 u68 68)⟩,⟨(R Z1150 u24 24),Z5134,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2152,Z5867,Z2152,Z2152⟩,⟨(R u127 Z3050 127),(R Z6590 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4254 u86 86),Z7292,(R u65 Z437 65)⟩,⟨(R Z1390 u92 92),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u38 Z2350 38),Z6044,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3217,(R Z6725 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z692,Z4644,(R Z7647 u92 92),Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5648,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6186 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z6902,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z794 79),Z4838,Z7761,(R u79 Z794 79)⟩,⟨(R u38 Z1933 38),(R (R Z5770 u36 36) u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2781,(R Z6440 u116 116),Z2781,Z2781⟩,⟨Z3617,Z7010,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3692,Z7038,(R u65 Z19 65)⟩,⟨Z935,(R Z4876 u106 106),Z7807,Z935⟩,⟨(R Z2025 u104 104),(R Z5818 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,Z6503,Z2855,Z2855⟩⟩,⟨⟨Z244,Z3873,Z7192,Z244⟩,⟨(R u88 Z1228 88),Z5169,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2236,(R Z5959 u68 68),Z2236,Z2236⟩,⟨Z3100,Z6628,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z496 76),Z4352,(R Z7429 u92 92),(R u76 Z496 76)⟩,⟨Z1497,(R Z5412 u86 86),Z1497,Z1497⟩,⟨Z2377,Z6088,Z2377,Z2377⟩,⟨(R u63 Z3247 63),(R Z6782 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,Z4711,(R Z7684 u92 92),Z720⟩,⟨(R Z1787 u36 36),Z5694,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2576 113),(R Z6223 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3465,Z6936,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3727,Z7096,(R u1 Z36 1)⟩,⟨Z1038,Z4892,(R Z7840 u116 116),Z1038⟩,⟨Z2084,(R Z5838 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6539,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z3988 u86 86),(R Z7236 u92 92),(R (R Z298 u86 86) u102 102)⟩,⟨Z1287,Z5189,Z1287,Z1287⟩,⟨(R u76 Z2275 76),(R Z5994 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3153 127),Z6683,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4476 u36 36),(R Z7486 u116 116),(R u79 Z557 79)⟩,⟨Z1529,(R Z5490 u106 106),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6128,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R (R Z6836 u68 68) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),Z4765,Z7719,(R u79 Z744 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5725 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6280,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3533,(R Z6974 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3763,Z7124,(R Z87 u68 68)⟩,⟨Z1084,(R Z5087 u86 86),Z1084,Z1084⟩,⟨Z2139,Z5854,Z2139,Z2139⟩,⟨Z3002,Z6567,Z3002,Z3002⟩⟩,⟨⟨(R u40 Z357 40),(R Z4128 u86 86),Z7267,(R u40 Z357 40)⟩,⟨Z1341,(R Z5359 u86 86),Z1341,Z1341⟩,⟨Z2329,(R Z6023 u68 68),Z2329,Z2329⟩,⟨Z3201,(R Z6708 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R Z4576 u36 36),(R Z7631 u116 116),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5613 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6159 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z6883 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4801,Z7742,(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),Z5750,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),Z6346,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3585,Z6993,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3829,Z7158,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u88 Z1156 88),(R Z5138 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2156,Z5871,Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z6596,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4276 u36 36) u86 86),(R Z7338 u92 92),(R u65 Z447 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5379 u36 36) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2354,(R Z6056 u92 92),Z2354,Z2354⟩,⟨Z3221,(R Z6730 u68 68),Z3221,Z3221⟩⟩,⟨⟨Z697,(R Z4658 u106 106),(R Z7651 u92 92),Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5656 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z6194,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z6907,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4846,Z7765,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5774 u36 36),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6450 u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3632,Z7014,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3699,Z7047,(R u65 Z23 65)⟩,⟨(R u84 Z948 84),Z4880,Z7811,(R u84 Z948 84)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5824,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R Z2881 u24 24),Z6519,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z261,Z3877,Z7198,Z261⟩,⟨Z1248,(R Z5175 u106 106),Z1248,Z1248⟩,⟨Z2241,(R Z5964 u68 68),Z2241,Z2241⟩,⟨(R Z3120 u92 92),Z6660,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z512,Z4360,Z7439,Z512⟩,⟨Z1503,(R Z5416 u86 86),Z1503,Z1503⟩,⟨(R (R Z2395 u102 102) u106 106),Z6095,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4724,Z7689,(R u15 Z726 15)⟩,⟨Z1797,Z5703,Z1797,Z1797⟩,⟨(R u49 Z2596 49),Z6230,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3493,Z6942,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7108 u92 92),(R u1 Z40 1)⟩,⟨Z1063,Z4897,Z7845,Z1063⟩,⟨Z2105,(R Z5842 u106 106),Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6548,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4020,Z7243,(R u15 Z314 15)⟩,⟨(R u90 Z1322 90),(R Z5314 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2285,(R Z5999 u68 68),Z2285,Z2285⟩,⟨(R u127 Z3164 127),(R Z6691 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4504,Z7583,(R u76 (R Z613 u68 68) 76)⟩,⟨Z1536,Z5503,Z1536,Z1536⟩,⟨(R u40 Z2465 40),Z6134,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3268 63),(R Z6843 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4786 u86 86),(R Z7724 u116 116),(R u79 Z748 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5730,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2700,Z6292,Z2700,Z2700⟩,⟨Z3540,(R (R Z6979 u92 92) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,Z7131,(R u1 Z92 1)⟩,⟨Z1094,Z5115,Z1094,Z1094⟩,⟨Z2143,Z5858,Z2143,Z2143⟩,⟨(R Z3012 u106 106),Z6572,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4152 u36 36),Z7279,(R u88 Z393 88)⟩,⟨Z1366,(R (R Z5363 u36 36) u86 86),Z1366,Z1366⟩,⟨Z2341,(R Z6028 u68 68),Z2341,Z2341⟩,⟨Z3209,(R Z6713 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R Z4584 u36 36),(R Z7635 u92 92),(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),Z5626,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2527 113),Z6164,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),Z6890,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4810,Z7746,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5762 u36 36),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u38 Z2756 38),Z6411,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3591,(R Z6998 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3843,Z7162,(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),Z5146,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2210,Z5895,Z2210,Z2210⟩,⟨Z3071,Z6607,Z3071,Z3071⟩⟩,⟨⟨Z459,(R Z4298 u86 86),Z7349,Z459⟩,⟨Z1452,(R Z5394 u86 86),Z1452,Z1452⟩,⟨Z2358,Z6062,Z2358,Z2358⟩,⟨Z3225,(R Z6738 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z706,Z4674,(R Z7663 u92 92),Z706⟩,⟨Z1712,Z5661,Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6199,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z6912,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4851,Z7770,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1941 38),(R Z5778 u36 36),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2806,(R Z6456 u92 92),Z2806,Z2806⟩,⟨Z3641,Z7025,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7030,(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z4860 u36 36),Z7793,(R Z887 u20 20)⟩,⟨(R u40 Z1978 40),(R Z5783 u36 36),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2837 127),(R Z6480 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7170 u116 116),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5152 u36 36),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2219,Z5923,Z2219,Z2219⟩,⟨Z3086,(R Z6618 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4330 u36 36),Z7361,(R (R Z482 u12 12) u26 26)⟩,⟨Z1480,(R (R Z5401 u86 86) u106 106),Z1480,Z1480⟩,⟨(R u38 Z2363 38),Z6071,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3232 63),(R (R Z6752 u68 68) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z713,Z4692,(R Z7677 u92 92),Z713⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5669 u36 36),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2549 49),Z6210,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R Z6920 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z7058,(R u65 Z28 65)⟩,⟨Z969,(R Z4885 u106 106),(R Z7816 u116 116),Z969⟩,⟨(R u40 Z2040 40),Z5831,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2920 49),Z6528,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z268,Z3882,Z7219,Z268⟩,⟨(R Z1260 u26 26),Z5180,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2254,(R (R Z5982 u68 68) u92 92),Z2254,Z2254⟩,⟨(R u63 Z3125 63),Z6667,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4440,Z7451,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1514,Z5460,Z1514,Z1514⟩,⟨(R (R Z2400 u102 102) u106 106),Z6103,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4757,Z7696,(R u15 Z731 15)⟩,⟨Z1809,(R Z5709 u36 36),Z1809,Z1809⟩,⟨(R u113 Z2633 113),Z6250,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z6967,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,(R Z7114 u92 92),(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),Z4902,Z7851,(R Z1071 u86 86)⟩,⟨(R Z2130 u106 106),(R Z5847 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2987 u26 26),(R Z6558 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4034,Z7251,(R u79 Z340 79)⟩,⟨(R u90 Z1333 90),(R (R Z5345 u86 86) u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2295,(R Z6011 u68 68),Z2295,Z2295⟩,⟨Z3194,Z6699,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4544,Z7596,Z618⟩,⟨(R Z1550 u86 86),Z5508,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2501 u104 104),Z6147,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3273 63),(R Z6861 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4792 u86 86) u106 106),Z7729,(R u79 Z753 79)⟩,⟨(R u38 Z1880 38),Z5738,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2727 113),Z6314,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3559,Z6984,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,Z7136,(R u65 Z128 65)⟩,⟨(R Z1100 u24 24),Z5127,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2148,Z5863,Z2148,Z2148⟩,⟨(R u63 Z3037 63),Z6586,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4176,Z7288,(R u1 Z415 1)⟩,⟨Z1387,(R Z5371 u86 86),Z1387,Z1387⟩,⟨Z2347,Z6036,Z2347,Z2347⟩,⟨Z3214,(R Z6721 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z676,Z4634,(R Z7642 u92 92),Z676⟩,⟨(R u88 Z1647 88),Z5639,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2532 113),Z6174,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z6898 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4832,Z7757,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u38 Z1930 38),(R Z5767 u36 36),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2771,Z6426,Z2771,Z2771⟩,⟨Z3614,(R Z7006 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R Z7034 u116 116),(R u1 Z9 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z4865 u36 36),Z7804,(R u90 (R u84 Z905 84) 90)⟩,⟨Z2019,(R Z5787 u36 36),Z2019,Z2019⟩,⟨(R u127 Z2849 127),Z6495,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,Z7189,(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5156 u36 36),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2229,(R Z5954 u68 68),Z2229,Z2229⟩,⟨Z3093,Z6623,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z486 76),(R Z4342 u106 106),(R Z7396 u116 116),(R u76 Z486 76)⟩,⟨Z1494,(R Z5406 u86 86),Z1494,Z1494⟩,⟨Z2367,Z6083,Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R Z6762 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z717,Z4708,(R Z7681 u92 92),Z717⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5687 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2573 113),Z6219,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,Z6931,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,Z7071,(R u65 Z32 65)⟩,⟨Z1025,Z4889,Z7836,Z1025⟩,⟨(R u40 Z2050 40),Z5835,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2943 113),Z6535,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3886,(R Z7227 u92 92),(R Z295 u102 102)⟩,⟨(R u90 Z1267 90),Z5186,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5990 u68 68),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u63 Z3140 63),Z6672,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4456,Z7481,(R u79 Z551 79)⟩,⟨(R Z1525 u26 26),(R Z5470 u36 36),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6112,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6833 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4762,Z7708,(R u15 Z741 15)⟩,⟨Z1815,(R Z5714 u36 36),Z1815,Z1815⟩,⟨(R Z2645 u116 116),Z6264,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3527,(R Z6971 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7118,(R u65 Z69 65)⟩,⟨Z1081,(R Z5084 u86 86),Z1081,Z1081⟩,⟨Z2135,(R Z5851 u106 106),Z2135,Z2135⟩,⟨Z2992,Z6563,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z4044,Z7255,(R u79 Z346 79)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5353 u36 36) u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2326,(R (R Z6018 u68 68) u116 116),Z2326,Z2326⟩,⟨Z3198,(R Z6704 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),(R Z4568 u36 36),Z7622,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5609 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u104 104),Z6155,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3293 127),(R Z6879 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z758,(R Z4796 u86 86),Z7736,Z758⟩,⟨Z1913,Z5747,Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z6336,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,(R Z6989 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3823,(R Z7149 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1151 u24 24),Z5135,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,Z5868,Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R Z6591 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4256 u86 86),Z7296,(R u65 Z440 65)⟩,⟨(R Z1392 u92 92),(R (R Z5376 u36 36) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2351,Z6051,Z2351,Z2351⟩,⟨Z3218,(R Z6727 u68 68),Z3218,Z3218⟩⟩,⟨⟨Z694,Z4648,(R Z7648 u92 92),Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5649,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6188 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,Z6904,Z3326,Z3326⟩⟩,⟨⟨Z811,(R Z4839 u36 36),Z7762,Z811⟩,⟨(R u38 Z1934 38),(R (R Z5771 u36 36) u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2790,Z6442,Z2790,Z2790⟩,⟨Z3618,Z7011,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R Z7041 u92 92),(R u65 Z20 65)⟩,⟨(R Z939 u20 20),Z4877,Z7808,(R Z939 u20 20)⟩,⟨(R Z2027 u104 104),(R Z5819 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,Z6504,Z2859,Z2859⟩⟩,⟨⟨Z247,Z3874,Z7193,Z247⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5170,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2237,(R Z5960 u68 68),Z2237,Z2237⟩,⟨Z3109,Z6655,Z3109,Z3109⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4354,(R Z7432 u92 92),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1499,(R Z5413 u86 86),Z1499,Z1499⟩,⟨Z2378,(R Z6090 u116 116),Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R Z6791 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,Z4712,(R (R Z7685 u92 92) u116 116),Z721⟩,⟨(R Z1788 u36 36),Z5700,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2577 113),Z6226,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3488,Z6937,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z7101,(R u1 Z37 1)⟩,⟨Z1046,Z4893,(R Z7841 u116 116),Z1046⟩,⟨Z2086,(R Z5839 u106 106),Z2086,Z2086⟩,⟨(R u113 Z2953 113),Z6540,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3990,(R Z7237 u92 92),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1319 90),Z5190,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2276,(R Z5995 u68 68),Z2276,Z2276⟩,⟨(R u127 Z3154 127),Z6687,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4484,(R Z7487 u116 116),(R u76 Z595 76)⟩,⟨Z1530,(R Z5491 u106 106),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6130,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6837 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4766,(R Z7720 u116 116),(R u79 Z745 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5726,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6282 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3536,(R Z6976 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7125 u116 116),Z88⟩,⟨Z1085,(R Z5092 u36 36),Z1085,Z1085⟩,⟨Z2140,Z5855,Z2140,Z2140⟩,⟨(R u90 Z3004 90),Z6568,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u40 Z366 40),Z4130,Z7268,(R u40 Z366 40)⟩,⟨Z1343,(R Z5360 u86 86),Z1343,Z1343⟩,⟨Z2330,(R Z6024 u68 68),Z2330,Z2330⟩,⟨Z3202,Z6710,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z648 79),(R Z4577 u36 36),Z7632,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5614 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6160 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z6884,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4803 u36 36),Z7743,(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),Z5751,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6348,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3586,Z6995,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3830,Z7159,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u88 Z1158 88),(R Z5141 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2162,Z5872,Z2162,Z2162⟩,⟨(R u127 Z3062 127),Z6598,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4288 u86 86) u106 106),Z7343,(R u65 Z449 65)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R Z5380 u36 36) u86 86),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨Z2355,Z6058,Z2355,Z2355⟩,⟨Z3222,(R Z6731 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z702,(R Z4660 u106 106),(R Z7655 u92 92),Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5658,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6195,Z2541,Z2541⟩,⟨Z3355,Z6908,Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4847,(R Z7766 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5775 u36 36),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6452 u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3633,Z7015,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,Z7049,(R u65 Z24 65)⟩,⟨(R u84 Z949 84),Z4881,(R Z7812 u116 116),(R u84 Z949 84)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5826,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u88 Z2889 88),Z6520,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u38 Z262 38),Z3878,(R Z7199 u116 116),(R u38 Z262 38)⟩,⟨Z1254,(R Z5176 u106 106),Z1254,Z1254⟩,⟨Z2242,(R Z5968 u68 68),Z2242,Z2242⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6662 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4362,Z7440,(R u15 Z524 15)⟩,⟨Z1504,(R Z5417 u86 86),Z1504,Z1504⟩,⟨(R (R Z2396 u102 102) u106 106),Z6096,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4728,Z7692,(R u15 Z727 15)⟩,⟨Z1798,Z5704,Z1798,Z1798⟩,⟨(R u49 Z2597 49),Z6231,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z6943 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7109 u92 92),(R u1 Z41 1)⟩,⟨Z1064,Z4898,(R Z7846 u116 116),Z1064⟩,⟨Z2107,(R Z5843 u106 106),Z2107,Z2107⟩,⟨Z2961,Z6551,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R Z4022 u106 106),Z7244,(R u15 Z320 15)⟩,⟨(R u90 Z1323 90),(R (R Z5317 u36 36) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u76 Z2286 76),(R Z6000 u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3165 127),(R Z6692 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4516 u36 36),Z7584,(R (R u76 Z614 76) u92 92)⟩,⟨(R u90 Z1538 90),Z5504,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2477,Z6135,Z2477,Z2477⟩,⟨(R u63 Z3269 63),(R Z6846 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4787 u86 86),Z7725,(R u79 Z749 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5733 u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2705 49),Z6298,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3542,(R Z6980 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7132,(R u1 Z100 1)⟩,⟨Z1095,(R Z5117 u36 36),Z1095,Z1095⟩,⟨Z2144,Z5859,Z2144,Z2144⟩,⟨(R u63 Z3019 63),Z6578,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4160,Z7281,(R (R Z401 u68 68) u104 104)⟩,⟨Z1367,(R Z5365 u86 86),Z1367,Z1367⟩,⟨Z2342,Z6031,Z2342,Z2342⟩,⟨Z3210,(R Z6714 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),(R Z4588 u36 36),(R Z7638 u92 92),(R u79 Z659 79)⟩,⟨Z1629,(R Z5634 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2528 113),Z6166,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3316,Z6891,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z786 79),Z4812,Z7747,(R u79 Z786 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5763 u36 36),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u38 Z2761 38),Z6412,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3595,Z6999,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3847,Z7166,(R u1 Z201 1)⟩,⟨Z1167,Z5147,Z1167,Z1167⟩,⟨Z2212,Z5903,Z2212,Z2212⟩,⟨Z3073,Z6608,Z3073,Z3073⟩⟩,⟨⟨Z466,(R Z4300 u86 86),(R Z7350 u116 116),Z466⟩,⟨Z1468,(R Z5396 u86 86),Z1468,Z1468⟩,⟨(R u38 Z2359 38),Z6063,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3226,(R Z6742 u68 68),Z3226,Z3226⟩⟩,⟨⟨Z707,Z4676,(R Z7665 u92 92),Z707⟩,⟨(R u38 Z1729 38),Z5662,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2545 49),Z6200,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,Z6913,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4852 u106 106),Z7771,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1942 38),(R Z5779 u36 36),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2814 63),(R Z6458 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,Z7026,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z7031 u116 116),(R u1 Z6 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4861 u36 36) u106 106),(R Z7794 u116 116),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 Z1983 40),(R Z5784 u36 36),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2840 127),(R Z6488 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,(R Z7171 u116 116),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5153 u36 36),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2223,Z5931,Z2223,Z2223⟩,⟨Z3087,(R Z6619 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4332 u36 36),Z7387,(R (R Z483 u12 12) u26 26)⟩,⟨Z1481,(R (R Z5402 u86 86) u106 106),Z1481,Z1481⟩,⟨Z2364,Z6072,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R Z6753 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z714,Z4694,(R Z7678 u92 92),Z714⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5670 u36 36),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2550 49),Z6211,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,Z6921,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z7062,(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4886 u106 106),Z7817,(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5832,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u49 Z2921 49),Z6530,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z275,Z3883,Z7223,Z275⟩,⟨(R u90 Z1262 90),Z5183,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2263 u36 36),(R (R Z5984 u68 68) u92 92),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3126 63),Z6668,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4444 u106 106),Z7459,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1515,(R (R Z5466 u36 36) u106 106),Z1515,Z1515⟩,⟨Z2401,Z6104,Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z6829 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4758 u36 36),Z7700,(R u15 Z732 15)⟩,⟨Z1812,(R (R Z5710 u36 36) u106 106),Z1812,Z1812⟩,⟨(R u113 Z2634 113),Z6255,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3506,(R Z6968 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R (R Z7115 u92 92) u116 116),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),Z4903,(R Z7852 u116 116),(R Z1072 u86 86)⟩,⟨(R Z2131 u106 106),(R Z5848 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2989 u26 26),(R Z6559 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4035,Z7252,(R u79 Z341 79)⟩,⟨(R u90 Z1334 90),(R Z5348 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2300,(R Z6014 u68 68),Z2300,Z2300⟩,⟨Z3195,Z6700,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z620 15),(R Z4558 u36 36),Z7604,(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5593,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u104 104),Z6148,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3274 63),(R Z6872 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4793 u86 86),(R Z7730 u116 116),(R u79 Z754 79)⟩,⟨Z1897,Z5739,Z1897,Z1897⟩,⟨(R u113 Z2731 113),Z6316,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3561,Z6986,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z7143,(R u65 Z129 65)⟩,⟨(R Z1102 u24 24),(R Z5128 u36 36),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2150,Z5864,Z2150,Z2150⟩,⟨(R u127 Z3045 127),Z6587,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4180,(R Z7290 u116 116),(R u1 Z426 1)⟩,⟨(R Z1388 u92 92),(R Z5372 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2348,Z6040,Z2348,Z2348⟩,⟨Z3215,(R Z6722 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z688,Z4636,(R Z7644 u92 92),Z688⟩,⟨(R Z1655 u92 92),Z5646,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2533 113),Z6182,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3322,Z6899,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4834,Z7758,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 Z1931 38),(R (R Z5768 u36 36) u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2773 38),Z6436,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3615,Z7007,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R Z7035 u116 116),(R u1 Z12 1)⟩,⟨Z917,(R Z4866 u36 36),(R Z7805 u116 116),Z917⟩,⟨Z2022,(R Z5788 u36 36),Z2022,Z2022⟩,⟨(R u127 Z2850 127),Z6498,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R Z7190 u92 92),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5166,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2230,(R Z5955 u68 68),Z2230,Z2230⟩,⟨Z3094,Z6624,Z3094,Z3094⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4344 u106 106),Z7422,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1495,(R Z5408 u86 86),Z1495,Z1495⟩,⟨(R u38 Z2368 38),Z6084,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3241 63),(R Z6768 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z718,Z4709,(R (R Z7682 u92 92) u116 116),Z718⟩,⟨Z1765,(R Z5689 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2574 113),Z6220,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3456,(R Z6934 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z7080,(R u65 Z34 65)⟩,⟨Z1026,Z4890,(R Z7837 u116 116),Z1026⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5836,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u113 Z2946 113),Z6536,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3915,(R Z7233 u92 92),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1268 90),Z5187,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2273,(R Z5991 u68 68),Z2273,Z2273⟩,⟨(R u127 Z3151 127),Z6675,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4460,Z7484,(R u79 Z555 79)⟩,⟨(R Z1526 u26 26),(R Z5471 u36 36),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6120,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6834 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4763,(R Z7709 u116 116),(R u79 Z742 79)⟩,⟨Z1817,(R Z5715 u36 36),Z1817,Z1817⟩,⟨Z2658,Z6272,Z2658,Z2658⟩,⟨Z3528,(R Z6972 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7120,(R u65 Z70 65)⟩,⟨Z1082,(R Z5085 u86 86),Z1082,Z1082⟩,⟨Z2137,(R Z5852 u106 106),Z2137,Z2137⟩,⟨(R u90 Z2995 90),Z6564,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z349,Z4045,Z7256,Z349⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5355 u86 86),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2327,(R (R Z6019 u68 68) u116 116),Z2327,Z2327⟩,⟨Z3199,(R Z6706 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),(R Z4572 u36 36),Z7626,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5610 u36 36) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z6156,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4797 u86 86),Z7739,(R u15 Z760 15)⟩,⟨Z1917,Z5748,Z1917,Z1917⟩,⟨(R u113 Z2739 113),(R Z6338 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3581,Z6990,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3826,Z7150,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),Z5136,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,Z5869,Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z6594,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4263 u86 86),Z7331,(R u65 Z441 65)⟩,⟨Z1401,(R (R Z5377 u36 36) u86 86),Z1401,Z1401⟩,⟨Z2352,Z6052,Z2352,Z2352⟩,⟨Z3219,(R (R Z6728 u68 68) u116 116),Z3219,Z3219⟩⟩,⟨⟨Z695,(R Z4652 u106 106),(R (R Z7649 u92 92) u116 116),Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5652,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6190,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R Z6905 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4842 u106 106),(R Z7763 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R Z5772 u36 36) u106 106),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R Z2800 u102 102),Z6444,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3619,Z7012,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7042,(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z4878,(R Z7809 u116 116),(R Z940 u20 20)⟩,⟨(R Z2028 u104 104),(R Z5821 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u40 Z2865 40),Z6515,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u38 Z251 38),Z3875,Z7196,(R u38 Z251 38)⟩,⟨Z1235,(R Z5173 u106 106),Z1235,Z1235⟩,⟨Z2238,(R Z5962 u68 68),Z2238,Z2238⟩,⟨(R Z3118 u116 116),Z6656,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4356,Z7434,(R u90 (R u76 Z499 76) 90)⟩,⟨Z1500,(R Z5414 u86 86),Z1500,Z1500⟩,⟨Z2384,(R Z6091 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R Z6807 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,Z4716,(R (R Z7686 u92 92) u116 116),Z722⟩,⟨(R Z1789 u36 36),Z5701,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2593 u116 116),Z6227,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3489,Z6940,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3730,Z7106,(R u1 Z38 1)⟩,⟨Z1048,Z4894,Z7842,Z1048⟩,⟨Z2087,(R Z5840 u106 106),Z2087,Z2087⟩,⟨(R u113 Z2955 113),Z6546,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4008,Z7238,(R u15 Z308 15)⟩,⟨(R u90 Z1320 90),Z5191,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u76 Z2277 76),(R Z5996 u68 68),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3162 127),Z6688,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4488 u106 106),Z7488,(R u76 Z604 76)⟩,⟨(R u90 Z1532 90),Z5495,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6131,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6838 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4767,Z7722,(R u79 Z746 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5728,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6288,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3538,(R Z6977 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,Z7126,(R u1 Z90 1)⟩,⟨Z1086,Z5098,Z1086,Z1086⟩,⟨Z2141,Z5856,Z2141,Z2141⟩,⟨(R u90 Z3006 90),Z6570,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z374 u24 24),Z4132,(R Z7269 u116 116),(R Z374 u24 24)⟩,⟨Z1363,(R Z5361 u86 86),Z1363,Z1363⟩,⟨Z2338,(R Z6026 u68 68),Z2338,Z2338⟩,⟨Z3203,Z6711,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),(R Z4579 u36 36),(R Z7633 u92 92),(R u79 Z656 79)⟩,⟨Z1606,(R Z5616 u36 36),Z1606,Z1606⟩,⟨(R u113 Z2525 113),Z6162,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z6886,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4806 u106 106),Z7744,(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),Z5752,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2750,Z6406,Z2750,Z2750⟩,⟨Z3587,Z6996,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3832,(R Z7160 u116 116),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u88 Z1159 88),Z5144,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,Z5879,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6599,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4296 u86 86),Z7345,(R u65 Z450 65)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R Z5381 u36 36) u86 86),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R u38 Z2356 38),Z6059,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3223,(R (R Z6736 u68 68) u92 92),Z3223,Z3223⟩⟩,⟨⟨Z704,(R Z4664 u106 106),(R Z7658 u92 92),Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5659,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z6196,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z6909,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4848,(R Z7767 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5776 u36 36),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6454 u92 92),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3637,Z7023,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,Z7051,(R u65 Z25 65)⟩,⟨(R u84 Z950 84),Z4882,Z7813,(R u84 Z950 84)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5827,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u88 Z2900 88),(R Z6522 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u38 Z263 38),Z3879,Z7200,(R u38 Z263 38)⟩,⟨(R Z1256 u26 26),(R Z5177 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2243,(R Z5970 u68 68),Z2243,Z2243⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6663 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z525 15),Z4366,Z7442,(R u15 Z525 15)⟩,⟨Z1508,Z5431,Z1508,Z1508⟩,⟨(R Z2397 u106 106),Z6099,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3253 127),(R (R Z6821 u68 68) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4752 u86 86),Z7693,(R u15 Z728 15)⟩,⟨Z1799,Z5705,Z1799,Z1799⟩,⟨(R u49 Z2598 49),Z6244,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z6944,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z7110 u92 92),(R u1 Z42 1)⟩,⟨Z1065,Z4899,Z7848,Z1065⟩,⟨Z2108,(R Z5844 u106 106),Z2108,Z2108⟩,⟨Z2965,Z6552,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R Z4024 u106 106),(R Z7245 u116 116),(R u79 Z328 79)⟩,⟨(R u90 Z1324 90),(R Z5323 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u76 Z2287 76),(R Z6006 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3166 127),Z6694,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4524,(R Z7585 u116 116),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u90 Z1539 90),Z5505,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2492,Z6136,Z2492,Z2492⟩,⟨(R u63 Z3270 63),(R Z6847 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4788 u86 86),Z7726,(R u79 Z750 79)⟩,⟨Z1871,(R Z5734 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6304 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,(R Z6981 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,Z7133,(R u1 Z104 1)⟩,⟨Z1096,(R Z5120 u106 106),Z1096,Z1096⟩,⟨Z2145,Z5860,Z2145,Z2145⟩,⟨(R u63 Z3023 63),Z6579,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,(R Z4164 u106 106),(R Z7284 u116 116),Z406⟩,⟨Z1381,(R (R Z5366 u86 86) u106 106),Z1381,Z1381⟩,⟨Z2343,Z6032,Z2343,Z2343⟩,⟨Z3211,(R Z6716 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R Z4624 u106 106),(R Z7639 u92 92),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R Z5635 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2529 113),Z6167,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z787 79),(R Z4828 u36 36),Z7754,(R u79 Z787 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5764 u36 36),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u38 Z2767 38),Z6414,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3596,Z7000,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3848,(R Z7167 u116 116),(R u1 Z213 1)⟩,⟨Z1171,(R Z5149 u36 36),Z1171,Z1171⟩,⟨Z2214,(R Z5907 u92 92),Z2214,Z2214⟩,⟨Z3079,Z6611,Z3079,Z3079⟩⟩,⟨⟨Z477,Z4318,Z7351,Z477⟩,⟨Z1470,(R (R Z5397 u86 86) u106 106),Z1470,Z1470⟩,⟨Z2360,Z6064,Z2360,Z2360⟩,⟨Z3227,(R Z6746 u68 68),Z3227,Z3227⟩⟩,⟨⟨Z708,Z4678,(R Z7673 u92 92),Z708⟩,⟨(R u38 Z1730 38),(R (R Z5665 u36 36) u106 106),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2546 49),Z6202,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R Z6914 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z864,Z4855,Z7774,Z864⟩,⟨(R u38 Z1943 38),(R Z5780 u36 36),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2815 63),(R Z6460 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,Z7027,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33898 ok33898)
