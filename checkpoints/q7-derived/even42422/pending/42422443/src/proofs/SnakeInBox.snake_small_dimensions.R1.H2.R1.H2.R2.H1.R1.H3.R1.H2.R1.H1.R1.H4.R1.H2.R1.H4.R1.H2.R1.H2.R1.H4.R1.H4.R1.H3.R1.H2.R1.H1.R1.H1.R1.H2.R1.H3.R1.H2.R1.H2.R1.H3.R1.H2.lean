import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s30776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 7231970447087142141994) (lf 57349)) (node (lf 31338833158153) (lf 1135039055815114776) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194667) (lf 108858631249990) (lf 7584194667) (lf 7584194667))) (node (node (lf 1663115) (lf 3539325) (lf 120953259130928) (lf 1663115)) (node (lf 4362477609) (lf 1116985074618105896) (lf 4362477609) (lf 4362477609)) (node (lf 133605092909203) (lf 945860935041040404) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 747672311913824264) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642887) (lf 123156241842228) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 9298023799943902789678) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 1004413778718703654) (lf 51133398278171) (lf 51133398278171)) (node (lf 68726792364093) (lf 1098959680724140052) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191210140627507527822) (lf 963862685005709336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4362575901) (lf 8265096208204882935862) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 1004410480989077554) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 8707755005684329529380) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 1062942977796407338) (lf 7158066364012550996100)) (node (lf 101166412497032) (lf 8855220867485170778140) (lf 101166412497032) (lf 101166412497032)) (node (lf 1053962173398212802) (lf 107764958093380) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584210991) (lf 1098989367538212938) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695887) (lf 117660831105048) (lf 846777890384609336) (lf 1695887)) (node (lf 1089973376620322978) (lf 8265006128515753967656) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852499029) (lf 860280998322323492) (lf 7852499029) (lf 7852499029)) (node (lf 8121147447) (lf 8707709954294892953608) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 1080966176089964602) (lf 10537361547) (lf 10537361547)) (node (lf 66524279119897) (lf 9298167915131978907694) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321755) (lf 1004406082405629994) (lf 6510321755) (lf 6510321755)) (node (lf 1139548161054572732) (lf 8707610890496253411364) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 417827) (lf 1116988373152940056) (lf 417827) (lf 417827)) (node (lf 138551351550108) (lf 9150593969139103825978) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876069) (lf 1004411580903374904) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 765703199339659302) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 101162049536048) (lf 13221666949)) (node (lf 7315267627) (lf 7822284264148849655836) (lf 7315267627) (lf 7315267627)) (node (lf 1495254456089575492) (lf 945830694914506760) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 62129722499121) (lf 1099000918718709842) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161191059) (lf 927833893154439208) (lf 891816085681651772) (lf 14161191059)) (node (lf 64325524332597) (lf 9298122875837170237480) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330671253) (lf 1004413778584485924) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121032761) (lf 6936723450620822208532) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537361557) (lf 1117009263874179107) (lf 10537361557) (lf 10537361557)) (node (lf 136352328261800) (lf 1008911876090232884) (lf 136352328261800) (lf 136352328261800)) (node (lf 123709890977949) (lf 122607894986800) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 909817289648767012) (lf 2023615) (lf 2023615))) (node (node (lf 1368103) (lf 954865381221548056) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 8855446067257749012544) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008066820014244) (lf 122608163815484) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506487) (lf 828753596270444582) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3178869) (lf 1098986069003108400) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 9298239962830412316700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7584096337) (lf 122605479002132) (lf 7584096337) (lf 7584096337)) (node (lf 16846332147) (lf 6051198663690790535176) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840616371454885892) (lf 927837191689322542) (lf 111057654382666) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 1008901980485484590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1098968476817285156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 6936777493816350752788) (lf 16980599003) (lf 16980599003))) (node (node (lf 778263) (lf 756690501989793816) (lf 778263) (lf 778263)) (node (lf 9224227824150619963546) (lf 1080983764853276724) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 120952655151152) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 828752496758816804) (lf 3187075) (lf 3187075))) (node (node (lf 8486322021408760414342) (lf 1008922871206674456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369674949) (lf 9298167932724164952142) (lf 15369674949) (lf 15369674949)) (node (lf 13282196226605860044840) (lf 1004423676336767044) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522881) (lf 1098969576328986662) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 846770195413827626) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 7895963154052764991516) (lf 57728186064937) (lf 57728186064937)) (node (lf 13289160840) (lf 8855446081551400173658) (lf 13289160840) (lf 13289160840)) (node (lf 925805) (lf 1098987168514957382) (lf 925805) (lf 925805))) (node (node (lf 13624369291) (lf 3473791) (lf 134148204068912) (lf 13624369291)) (node (lf 11216124835161333678120) (lf 8264961092519480180776) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8929206032956583854226) (lf 990873288258060308) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028069) (lf 8707628889501600137224) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759285257) (lf 136347495456820) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136309) (lf 9298086850338686091310) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 1004418176765280294) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 9003074038853966594068) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362346521) (lf 1116985074618007576) (lf 4362346521) (lf 4362346521)) (node (lf 8389107765) (lf 9150666024534118629430) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 122607492530226) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 990882084149657636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 97861903990832) (lf 4630585349)) (node (lf 7181131819) (lf 981870486713958428) (lf 7181131819) (lf 7181131819)) (node (lf 8634058124478159274122) (lf 1004384089891045384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 14966128720) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 131954482479128) (lf 882806689014251576) (lf 13892706439)) (node (lf 33538930286643) (lf 8265069178910537269288) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852433429) (lf 1004400584444756004) (lf 7852433429) (lf 7852433429)) (node (lf 16712130775) (lf 6272631656766815633428) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 981890282822516800) (lf 14698111123) (lf 14698111123)) (node (lf 66524279021593) (lf 864791188308672564) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241869853) (lf 1004411579963850794) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 6936741473815424745508) (lf 1007735) (lf 1007735))) (node (node (lf 1466531) (lf 113254932578328) (lf 1466531) (lf 1466531)) (node (lf 516143) (lf 8855365002464456196160) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 1004423675531460664) (lf 7047258149) (lf 7047258149)) (node (lf 3309873) (lf 828753594659766310) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 891816085010481200) (lf 4764803079)) (node (lf 4094042149) (lf 9298023790048298139676) (lf 4094042149) (lf 4094042149)) (node (lf 131405532717255) (lf 122604674154504) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991998988336) (lf 1062972122370768988) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161240211) (lf 1008898686447255592) (lf 1062952873400860732) (lf 14161240211)) (node (lf 33538661720085) (lf 9298140890235679752232) (lf 33538661720085) (lf 33538661720085)) (node (lf 990909030104334484) (lf 945846088077295652) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708437688) (lf 8117333085738890510356) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12684861589) (lf 1117010366271782998) (lf 12684861589) (lf 12684861589)) (node (lf 94905178124558541550665770) (lf 981897974504865844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218709) (lf 107758515421232) (lf 139103322218709) (lf 139103322218709)) (node (lf 1126035162746568894) (lf 90166933192740) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 30239724199943) (lf 963875879145439256) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115624304800) (lf 9298239982621621616704) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274567) (lf 1099000917242314812) (lf 7047274567) (lf 7047274567)) (node (lf 3309881) (lf 8707709970787567370278) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1188972293469052934) (lf 3342709) (lf 1062958370958917680) (lf 1188972293469052934)) (node (lf 131403384971407) (lf 7822203205952626606120) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 828743701672427540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 6125057697579801018376) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 1008913530592428078) (lf 1062960569982451786) (lf 954848892909928580)) (node (lf 101717107957911) (lf 7822239238048180518958) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967255) (lf 122606686961702) (lf 8120967255) (lf 8120967255)) (node (lf 16846250203) (lf 9002812830075578630164) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319055) (lf 981870486713761816) (lf 1319055) (lf 1319055)) (node (lf 4362575931) (lf 1117015860944044084) (lf 4362575931) (lf 4362575931)) (node (lf 1827031) (lf 14966128688) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 7231970443788607258660) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174565) (lf 981902372551442456) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 8855401042256591503444) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1062957277017636932) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 891806189405732906) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 9002893906963499352106) (lf 1335429)) (node (lf 92919941079177) (lf 9150341751067296202780) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107553867) (lf 9298276025712291807322) (lf 6107553867) (lf 6107553867)) (node (lf 1135039063399416036) (lf 990902975072010314) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10470113412) (lf 95668450738200) (lf 8707691962986127622194) (lf 10470113412)) (node (lf 63225878454323) (lf 7084387486198430908456) (lf 63225878454323) (lf 63225878454323)) (node (lf 5704933445) (lf 122605479460884) (lf 5704933445) (lf 5704933445)) (node (lf 9298276040563618513108) (lf 74772159791112) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3825410057) (lf 954863187500105782) (lf 3825410057) (lf 3825410057)) (node (lf 31339772715033) (lf 9150539919346505515054) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 91266445205542) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180221) (lf 6789149506826970382372) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12953329821) (lf 837765192095219736) (lf 12953329821) (lf 12953329821)) (node (lf 139101174472891) (lf 8265006138411358617658) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 1062954527366152242) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 945846088681275428) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122437) (lf 3375457) (lf 1098976173398310960) (lf 1122437)) (node (lf 129205167022219) (lf 1134992876326256668) (lf 129205167022219) (lf 129205167022219)) (node (lf 6241738821) (lf 1004393985495842824) (lf 6241738821) (lf 6241738821)) (node (lf 16040911055) (lf 1004423677276291154) (lf 16040911055) (lf 16040911055))) (node (node (lf 10738581640) (lf 819744752848519196) (lf 1098979471933440056) (lf 10738581640)) (node (lf 33538661834789) (lf 7896161319033439420456) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135043605) (lf 1004406082002976804) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 7231862348601457147924) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 1116999922857476160) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 864793387331960884) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 122606955855914) (lf 6510321693) (lf 6510321693)) (node (lf 909407) (lf 765702101975515172) (lf 909407) (lf 909407))) (node (node (lf 6778331173) (lf 123151745187864) (lf 6778331173) (lf 6778331173)) (node (lf 1564847) (lf 8855392024062220468288) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 882810542942093372) (lf 7852564517) (lf 7852564517)) (node (lf 3309875) (lf 91264834207782) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 103361072824368) (lf 10134560903)) (node (lf 1351112876781551652) (lf 8265096193911231774748) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 1071978770998051014) (lf 860277698713649172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974510) (lf 129749620686943) (lf 1974510) (lf 1974510))) (node (node (lf 15944596496403) (lf 1080956277062393896) (lf 1062952873401057340) (lf 15944596496403)) (node (lf 93089501971846011145191444) (lf 9150666016837537234984) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653250196) (lf 1004423674189283364) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056315) (lf 828743699055116308) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939732) (lf 1135026963804553306) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399648923) (lf 963886874261880884) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520916) (lf 122609103093808) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067521) (lf 6936777502612443775012) (lf 8658067521) (lf 8658067521))) (node (node (lf 100617059377319) (lf 1116998268757737496) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 9150539936938691559502) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 909834883244310596) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 909818391173873702) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11342520453) (lf 3449251) (lf 115454224498736) (lf 11342520453)) (node (lf 1071961176664260750) (lf 9150368779262130241576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953392339) (lf 882810540257738772) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329415253) (lf 6789140484234552836104) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 116558702747780) (lf 1135002774548742190) (lf 1099008059235991632) (lf 116558702747780)) (node (lf 135802102669463) (lf 7822257252446690033710) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510256153) (lf 1004403883113906214) (lf 6510256153) (lf 6510256153)) (node (lf 2072701) (lf 7231970434992514236436) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 1134992876326060056) (lf 1269903) (lf 1269903)) (node (lf 33539064504349) (lf 1135043453861691444) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838173) (lf 134153237332016) (lf 8657838173) (lf 8657838173)) (node (lf 3293449) (lf 846766896878944292) (lf 3293449) (lf 3293449))) (node (node (lf 26940786663433) (lf 1008926169741606936) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736546106338197510) (lf 9150566961834990714964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 1099000917779185732) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 1062942977795948586) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3293523) (lf 1062942977796210730) (lf 1204363)) (node (lf 101166412513444) (lf 7600842270470639566876) (lf 101166412513444) (lf 101166412513444)) (node (lf 99740291233317385788735498) (lf 9298276037806919712880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 1062960575552520266) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301985295) (lf 105564055535640) (lf 1098976173398556722) (lf 5301985295)) (node (lf 133603213631667) (lf 7600923341861002149928) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 1098959680724262932) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 828737105206640648) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3959660571) (lf 927843788759089210) (lf 3959660571) (lf 3959660571)) (node (lf 35737953542169) (lf 9150566940944269787182) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029609626) (lf 1098983323579875366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 747687703466000420) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15101075617) (lf 963865983540641816) (lf 15101075617) (lf 15101075617)) (node (lf 138551351550138) (lf 8043735281518988918842) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925283) (lf 1004406083345154104) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 9003001990056021557284) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1220741) (lf 3490145) (lf 909828284765110320) (lf 1220741)) (node (lf 1053944578863022218) (lf 8855274910680699322396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315529797) (lf 882780300131205128) (lf 7315529797) (lf 7315529797)) (node (lf 1974385) (lf 1062964968028889170) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 783718705078321192) (lf 9003074058645175894072) (lf 5570453523)) (node (lf 64324987412517) (lf 9298113868637915480104) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 891802892548751396) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393785) (lf 738671709728833556) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1116998273120780456) (lf 1116994970222805044) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718556701) (lf 1099000916034355242) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 828752495148138532) (lf 2056415) (lf 2056415))) (node (node (lf 92370051022980) (lf 864791188308672536) (lf 92370051022980) (lf 92370051022980)) (node (lf 96718788228421268288241712) (lf 8855401031261475225664) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676901) (lf 1004413780195098684) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 1098969576328527910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 107757508788272) (lf 13355835527)) (node (lf 26941189349415) (lf 8855446047466539712540) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 1004393986301149204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 134155384815720) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465157) (lf 95668450787374) (lf 107759119499332) (lf 29139004465157)) (node (lf 1499191) (lf 837765192095268910) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1062954526426628132) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 990873288056373268) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 1117015865977405536) (lf 221207) (lf 221207)) (node (lf 138001260109995) (lf 1008923970718318644) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232471708) (lf 14965932080) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8657969249) (lf 9002812838871671652388) (lf 8657969249) (lf 8657969249))) (node (node (lf 127005875314855) (lf 1080977167783411736) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 8265123242996786741326) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 945863680263340100) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 1098969576328790054) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033517067) (lf 3391869) (lf 134148203872304) (lf 5033517067)) (node (lf 4362477615) (lf 954855485616848936) (lf 4362477615) (lf 4362477615)) (node (lf 120410819158163) (lf 1004411578487455764) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329300565) (lf 738665112659066888) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5838921751) (lf 113260637044788) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 7600923345159537033262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054145634328) (lf 882796792805621798) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 70926889558077) (lf 8707745989688981749780) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1564823) (lf 837761893560287256) (lf 1564823) (lf 1564823)) (node (lf 68723570860061) (lf 8265006136212335362102) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709958095008) (lf 860290894866645042) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277077) (lf 8117450188125295378468) (lf 3277077) (lf 3277077))) (node (node (lf 57727112241161) (lf 1080987063388209176) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 9150666041026793046100) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 945864779774967878) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 6936804527508742930474) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 7305757423382114566186) (lf 155653)) (node (lf 57728185999397) (lf 6420223628153316507676) (lf 57728185999397) (lf 57728185999397)) (node (lf 13356277897) (lf 9150593984532266614870) (lf 13356277897) (lf 13356277897)) (node (lf 7584194661) (lf 122608834904134) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 3359103) (lf 1062970465587003440) (lf 11476787339)) (node (lf 7583703081) (lf 1134999473396023336) (lf 7583703081) (lf 7583703081)) (node (lf 8929206034056162730178) (lf 945837291984273428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028083) (lf 8707610875103090622472) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 131952334995508) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558581) (lf 8265069182209072152622) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961242) (lf 105014501179430) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 8117513229723985657876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2214830105) (lf 981877083783626776) (lf 2214830105) (lf 2214830105)) (node (lf 8389140541) (lf 8265105215404137693238) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 891810589130145842) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 8117477209723059650596) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3342681) (lf 9003074050948594499626) (lf 1089541)) (node (lf 1400875) (lf 9150368772665060474908) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 122608834625599) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 1099000918181838922) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 119857706909720) (lf 846777891995222072) (lf 11745222795)) (node (lf 1089971177395601554) (lf 8855301938875533361192) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820693) (lf 105014366699556) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 74773770665992) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 1135009371618508858) (lf 12550643867) (lf 12550643867)) (node (lf 35737953443865) (lf 9150666020136072118318) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057755) (lf 882810541734133802) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548160517701820) (lf 9002758795676143108132) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351843) (lf 1135002771930857496) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 9298167921729048674362) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 1004413779926663224) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 6936741474914936373286) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 1062950674377408560) (lf 13221798021)) (node (lf 4093992997) (lf 8265006121918684200988) (lf 4093992997) (lf 4093992997)) (node (lf 44535523139655) (lf 990866691188293640) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129454063665) (lf 120953259155548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 954855490918711336) (lf 8707755018878469062716) (lf 12013723795)) (node (lf 31339638464533) (lf 8265123222106065813544) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 105014366961700) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950943288) (lf 6936741465019331723284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386186389) (lf 1008923975214694486) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 1080969471201902644) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 105015977410608) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 90165322580004) (lf 1958111) (lf 1958111))) (node (node (lf 30239724216359) (lf 1080966172666970136) (lf 30239724216359) (lf 30239724216359)) (node (lf 869299194305118368) (lf 9150593972437638709312) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 1062954528037240892) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 828753597881057318) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188963496369373188) (lf 3195253) (lf 108857020432432) (lf 1188963496369373188)) (node (lf 91277957943849737030778894) (lf 783718697629237288) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513271053890756686) (lf 860285395295158292) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443662547) (lf 666607514862911496) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 963865988708352046) (lf 1062960569982255178) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 1080959575597154350) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272597) (lf 1099000915631702052) (lf 6510272597) (lf 6510272597)) (node (lf 16980598971) (lf 801722102901522452) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614215221262) (lf 783712100156669976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9224227823600260169882) (lf 1117012562409111604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 122610311200816) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 8117396144929766834212) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 1080980466318344216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295801989) (lf 9150666037728258162766) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860028456) (lf 107764958167108) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3547567) (lf 828755793683021866) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 8707709972986590625834) (lf 1106053)) (node (lf 57727649128457) (lf 8043537106642709839900) (lf 57727649128457) (lf 57727649128457)) (node (lf 1622152) (lf 9150593986731289870426) (lf 1622152) (lf 1622152)) (node (lf 1024109) (lf 1099000917913403462) (lf 1024109) (lf 1024109))) (node (node (lf 13624500363) (lf 3539327) (lf 1099008059235991600) (lf 13624500363)) (node (lf 1466419) (lf 8855256902879259574312) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 1004423673115541524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 828737101985349640) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1677893641) (lf 136352529055796) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558569) (lf 8043735274921919152174) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 990896932522786854) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 6272640672762163413028) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6509830169) (lf 1134999473395925016) (lf 6509830169) (lf 6509830169)) (node (lf 68723570810909) (lf 7600923351756606799930) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 1004418177570586674) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 90166933454884) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 990889780730806320) (lf 2483200005)) (node (lf 102816082649227) (lf 1008892084880834588) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436432453) (lf 738665112055087112) (lf 5436432453) (lf 5436432453)) (node (lf 16175194287) (lf 129757338239056) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892968591) (lf 136350381572120) (lf 8707746009480191049784) (lf 13892968591)) (node (lf 31339638579237) (lf 8855364989270316662824) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045637) (lf 860288694903832612) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 738671705970737172) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 1008911880586788928) (lf 12550627467) (lf 12550627467)) (node (lf 94298575369917379513745432) (lf 954863182198259764) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 68725718605853) (lf 1004413778987139114) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 7231889378995314442276) (lf 1007727) (lf 1007727))) (node (node (lf 1351717) (lf 116553870114840) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 9150512907644345892928) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 101162049855544) (lf 7315693637) (lf 7315693637)) (node (lf 3326257) (lf 846767993437683750) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617368583) (lf 3228009) (lf 909830483788398640) (lf 2617368583)) (node (lf 7315267621) (lf 8265069172313467502620) (lf 7315267621) (lf 7315267621)) (node (lf 113813078204559) (lf 1062924286098661384) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175186156) (lf 1098999263142862940) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161436819) (lf 1008898681950724136) (lf 1098981670956695612) (lf 14161436819)) (node (lf 64325524299813) (lf 8855446054063609479208) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269653364884) (lf 1004418176631062564) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905708437688) (lf 8707628896098669903892) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14832345237) (lf 1135024764781297750) (lf 14832345237) (lf 14832345237)) (node (lf 94905178124558541550665754) (lf 1008919572671742004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 122608700391472) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067577) (lf 1062939679261065252) (lf 8658067577) (lf 8658067577))) (node (node (lf 88859811120685952419553314) (lf 981890277923356696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115624272032) (lf 9298276011418640646208) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047274535) (lf 891820484734795844) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 882796793409601574) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972293469052932) (lf 3252619) (lf 111056043720752) (lf 1188972293469052932)) (node (lf 131403384938639) (lf 7895990182247599030312) (lf 131403384938639) (lf 131403384938639)) (node (lf 102157552558725185994768402) (lf 1004403881905946644) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 6272631650169745866760) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747794) (lf 1080959579020197934) (lf 1098999263142838352) (lf 116558702747794)) (node (lf 135802102669491) (lf 8264961095818015064110) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510272537) (lf 860285396503117862) (lf 6510272537) (lf 6510272537)) (node (lf 16846250171) (lf 828743700665794580) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564833) (lf 1008892084880637976) (lf 1564833) (lf 1564833)) (node (lf 35738222026781) (lf 1135030259721961524) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 129755190755376) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 7305757420083579682852) (lf 3178761) (lf 3178761))) (node (node (lf 22542605918217) (lf 1008923970718318616) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630151012359) (lf 9150548947436481200212) (lf 56630151012359) (lf 56630151012359)) (node (lf 7181262891) (lf 1062957271447494724) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 93463857463338) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 909820588586516522) (lf 1597573)) (node (lf 101716168335497) (lf 9297915703657241051164) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181295691) (lf 9150666047623862812768) (lf 7181295691) (lf 7181295691)) (node (lf 1135039063399416036) (lf 1004423676739420234) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 10939170840) (lf 846774591849726002) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 8264979106917989695528) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433491) (lf 1062930883168428052) (lf 7852433491) (lf 7852433491)) (node (lf 1135043461982863588) (lf 74773770403848) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 1080963977066709046) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 8265105211006091182126) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 122606687420454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 6936723459416915230756) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15100813469) (lf 864786790262095896) (lf 15100813469) (lf 15100813469)) (node (lf 139100906021021) (lf 8855301948771138011194) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 1062972119552196658) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 8707809048879858073636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 846777889042399280) (lf 10000343173)) (node (lf 837765199679471754) (lf 7084387479601361141788) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315480645) (lf 122604673695752) (lf 7315480645) (lf 7315480645)) (node (lf 16040911023) (lf 115461539561554) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 864780749122306076) (lf 8707809059874974351416) (lf 1204243)) (node (lf 33538661834773) (lf 8265096200508301541416) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510330785989) (lf 882810541331480612) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 738671708118220820) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569877) (lf 1135012670153392192) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614297257) (lf 954865381221548084) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057693) (lf 1062954526829281322) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 765702103586127908) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3557072901) (lf 131948911951896) (lf 3557072901) (lf 3557072901)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 882808887433527356) (lf 6778560549) (lf 6778560549)) (node (lf 3326259) (lf 990883183661023270) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 1062952873400696880) (lf 11208302727)) (node (lf 1351139265865973802) (lf 9150539909450900865052) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 999912930287337614) (lf 738671709124853780) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974508) (lf 129757338239080) (lf 1974508) (lf 1974508))) (node (node (lf 29139004497941) (lf 1116985077504344104) (lf 1098981670956892220) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 9298239969427482083368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 105014367158308) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 846758097833033748) (lf 8389615731) (lf 8389615731))) (node (node (lf 270363) (lf 1080987066810892384) (lf 270363) (lf 270363)) (node (lf 138001394393267) (lf 1008922871206674484) (lf 138001394393267) (lf 138001394393267)) (node (lf 1008927827197329564) (lf 5369225264) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034801) (lf 801730898994544676) (lf 8658034801) (lf 8658034801))) (node (node (lf 96218610196615) (lf 1135012667535654936) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 8265105228598277226574) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1004413780731969604) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 8707773021182350671910) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122437) (lf 3187075) (lf 120952453726256) (lf 1122437)) (node (lf 1071961176664227982) (lf 9297942731852075089960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092925651) (lf 882786897200971796) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 7231862342004387381256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 100066497314868) (lf 1099008059235991656) (lf 1237015)) (node (lf 135801968418983) (lf 8264979110216524578862) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120868889) (lf 860290894061338662) (lf 8120868889) (lf 8120868889)) (node (lf 68727732084829) (lf 846758099175309332) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1564827) (lf 783718697226534936) (lf 1564827) (lf 1564827)) (node (lf 68723570860085) (lf 7822257256844736544822) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095471648) (lf 134148203995184) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326217) (lf 8707709969688055742500) (lf 3326217) (lf 3326217))) (node (node (lf 57727649128487) (lf 1080983764853276696) (lf 57727649128487) (lf 57727649128487)) (node (lf 12027736550504384708614) (lf 8855446078252865290324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 909835982755938374) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 6936777505910978658346) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335435) (lf 3178841) (lf 1098971775352045610) (lf 1335435)) (node (lf 92919873962120) (lf 7822203199355556839452) (lf 92919873962120) (lf 92919873962120)) (node (lf 129207314800843) (lf 105013293342740) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 1062960569982378058) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1171595) (lf 107215269134360) (lf 8707854092572713254962) (lf 1171595)) (node (lf 133602945163411) (lf 7822284270745919422504) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 1099000914557960212) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748884) (lf 8707691939896383438856) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107144219) (lf 963872585778118714) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023605) (lf 9298140893534214635566) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 7748380198661611896868) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 303139) (lf 981880382318559256) (lf 303139) (lf 303139)) (node (lf 1135012671898730652) (lf 8265096210403906191418) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 882810542673657912) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 1062939679261524004) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3514795) (lf 101160438923312) (lf 1351813)) (node (lf 8633913991695749628042) (lf 9150422815860589019164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315628113) (lf 1004410478170505224) (lf 7315628113) (lf 7315628113)) (node (lf 62129856946281) (lf 1062972121699680338) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 92369915904040) (lf 882808886426894396) (lf 10134659219)) (node (lf 64324987412501) (lf 8265105207707556298792) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 1004411579561197604) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131113) (lf 8707601874500905631764) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478164998020239958042) (lf 963886874261880867) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 136352328261814) (lf 1135009369000722484) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389369885) (lf 105015306240048) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 846766893926055972) (lf 2056383) (lf 2056383))) (node (node (lf 125355601207458) (lf 1080963973643681816) (lf 125355601207458) (lf 125355601207458)) (node (lf 96718788228421268288241696) (lf 9150548936441364922432) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 1004418178241675324) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 801732000116785190) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 990899676335603760) (lf 11208417415)) (node (lf 25841409253391) (lf 9150593952646429409308) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223439) (lf 860280997248581652) (lf 6510223439) (lf 6510223439)) (node (lf 8255332403) (lf 1099008064269221996) (lf 8255332403) (lf 8255332403))) (node (node (lf 46732801187861) (lf 819750800632234030) (lf 1062957271447371844) (lf 46732801187861)) (node (lf 31339772796967) (lf 864786790262145070) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 1062939679261450276) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 81370840170516) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 1135030262339436640) (lf 221199) (lf 221199)) (node (lf 7010609527555859234970) (lf 1080981565829988404) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 115461539381296) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 6936804524210208047140) (lf 8657969217) (lf 8657969217))) (node (node (lf 100617059360903) (lf 1117005965339246616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 9150566958536455831630) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 1004418178778546244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440961) (lf 945847188192903206) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171595) (lf 3416479) (lf 990907372917112880) (lf 1171595)) (node (lf 7583703087) (lf 963862685005807656) (lf 7583703087) (lf 7583703087)) (node (lf 133604958691475) (lf 909808494965243924) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727329169461) (lf 8707601867903835865096) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 116559171977268) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 8265006131814288850990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248285167640) (lf 1004410480183771174) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 68727329366109) (lf 8707773011286746021908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826967) (lf 864783491727163416) (lf 1826967) (lf 1826967)) (node (lf 4362575925) (lf 8855301946572114755638) (lf 4362575925) (lf 4362575925)) (node (lf 15101313184) (lf 1004406082942500914) (lf 15101313184) (lf 15101313184)) (node (lf 3293461) (lf 882795693897973796) (lf 3293461) (lf 3293461))) (node (node (lf 31339370061861) (lf 1117015860944044056) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503909063) (lf 8265123247394833252438) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 1004418178912763974) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 7231952432688632627242) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 7453331375972059414570) (lf 286725)) (node (lf 57727112224777) (lf 7084306414808068325404) (lf 57727112224777) (lf 57727112224777)) (node (lf 1622212) (lf 9298167937122211463254) (lf 1622212) (lf 1622212)) (node (lf 8389533805) (lf 1062958370959122502) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3383707) (lf 1098999263142838320) (lf 13624270987)) (node (lf 7583834161) (lf 7084369471799921393704) (lf 7583834161) (lf 7583834161)) (node (lf 8043744303020015894674) (lf 1004418175557320724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320661) (lf 765686706665242632) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 963870385950048390) (lf 136347495333923) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772813353) (lf 8855364992568851546158) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 122606687223846) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 1062930883168501780) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346525) (lf 1008898681950502936) (lf 4362346525) (lf 4362346525)) (node (lf 68723839311901) (lf 8855446061760190873654) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 1004411580500721714) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 909817291662245924) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 828760191729549360) (lf 1409359877)) (node (lf 3959808043) (lf 837755296490618908) (lf 3959808043) (lf 3959808043)) (node (lf 1053955576127045770) (lf 14966128703) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 122609640030288) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 123156241842200) (lf 8707709980683172020280) (lf 13892706443)) (node (lf 1089973376418857106) (lf 9150449844055423057960) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7852433477) (lf 122606552743972) (lf 7852433477) (lf 7852433477)) (node (lf 16712130803) (lf 1062924286098538504) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 927847087293972544) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023593) (lf 9298239972726016966702) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555816989) (lf 882798991828877354) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 765702099828031524) (lf 1056891) (lf 1056891))) (node (node (lf 1368227) (lf 100059182432280) (lf 1368227) (lf 1368227)) (node (lf 516155) (lf 9150666026733141884986) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 122607895183416) (lf 7852597349) (lf 7852597349)) (node (lf 3408175) (lf 8707628905994274553894) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3342691) (lf 1098979471933243440) (lf 1105927)) (node (lf 7315218469) (lf 8855301932278463594524) (lf 7315218469) (lf 7315218469)) (node (lf 100949364644900102929465358) (lf 1004423672310235144) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991999184976) (lf 122610311299164) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161207443) (lf 963862690173468712) (lf 8707773033276978577468) (lf 14161207443)) (node (lf 64325255864357) (lf 8855419032465845207080) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 122606553006116) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554745) (lf 7453250299084138692628) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12684861595) (lf 1008923977362178134) (lf 12684861595) (lf 12684861595)) (node (lf 33539064487979) (lf 1116998268757737524) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 122608163455024) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 945846087204601892) (lf 1958079) (lf 1958079))) (node (node (lf 30239321546759) (lf 927847081589604376) (lf 30239321546759) (lf 30239321546759)) (node (lf 106115624304824) (lf 9298167925027583557696) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 1062952873400983612) (lf 7449944167) (lf 7449944167)) (node (lf 3178809) (lf 8707691956389057855526) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1188972292462395396) (lf 3277173) (lf 945864778902454320) (lf 1188972292462395396)) (node (lf 96218744414351) (lf 7084333443002902364200) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 1004400583371014164) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 6567707497755597504520) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670533) (lf 981880387217866798) (lf 8707809069770579001418) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 1116988373152989230) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120885333) (lf 1004396186532397094) (lf 8120885333) (lf 8120885333)) (node (lf 16846315739) (lf 801722104512135188) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319067) (lf 85765396856856) (lf 1319067) (lf 1319067)) (node (lf 1548349) (lf 1135026961187029044) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 12818645040) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 828752498369429540) (lf 3285391) (lf 3285391))) (node (node (lf 1384489) (lf 1117009263874179096) (lf 1384489) (lf 1384489)) (node (lf 15369543813) (lf 8043744303011894837332) (lf 15369543813) (lf 15369543813)) (node (lf 1925227) (lf 107759119622212) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 846770192460939306) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 9002857878166480322602) (lf 1138821)) (node (lf 57728185999369) (lf 8264898035527627112476) (lf 57728185999369) (lf 57728185999369)) (node (lf 1605768) (lf 9150666044325327929434) (lf 1605768) (lf 1605768)) (node (lf 139104396091627) (lf 122609103142986) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1286283) (lf 92369915805720) (lf 6936804531906789441586) (lf 1286283)) (node (lf 32439284441139) (lf 9150404808059149271080) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 105013293416468) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 846751500763267080) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3825410069) (lf 138549404860468) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 8265096203806836424750) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733373595) (lf 1004423674323501094) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245757) (lf 747687701318516772) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6510092321) (lf 95661001654296) (lf 6510092321) (lf 6510092321)) (node (lf 8389107741) (lf 7822284280641524072506) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 1004423675128807474) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 1062939679261327396) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 97863514603568) (lf 4630683653)) (node (lf 129205167055019) (lf 1080949679992504348) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241787979) (lf 1004392885984198664) (lf 6241787979) (lf 6241787979)) (node (lf 16040943823) (lf 134155384815696) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171593) (lf 138549404860440) (lf 101162049732664) (lf 1171593)) (node (lf 31339638579221) (lf 9150512894450206359592) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 1004403882979688484) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 6567779561946705330196) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 1008913531800387648) (lf 14698111115) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 1080963973643681844) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510321749) (lf 945860936517435434) (lf 6510321749) (lf 6510321749)) (node (lf 1007711) (lf 7305676355290286866468) (lf 1007711) (lf 1007711))) (node (node (lf 3557105701) (lf 117653515960344) (lf 3557105701) (lf 3557105701)) (node (lf 1564859) (lf 7896161332227578953792) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 1062972119954849848) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 882796790993518630) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 103359462211632) (lf 4765048839)) (node (lf 7315365937) (lf 8855364982673246896156) (lf 7315365937) (lf 7315365937)) (node (lf 131405532717199) (lf 1098953083654496264) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175186156) (lf 1099000919389798492) (lf 16175186156) (lf 16175186156))) (node (node (lf 7748434236364146507923) (lf 1008913530189774888) (lf 8707809062073997606972) (lf 7748434236364146507923)) (node (lf 64325524299797) (lf 9150593959243499175976) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098995421161226388) (lf 990896932388569124) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712122552) (lf 9002776801278559600660) (lf 16712122552) (lf 16712122552))) (node (node (lf 121508719730837) (lf 1008926174237950042) (lf 121508719730837) (lf 121508719730837)) (node (lf 94905178124558541550600218) (lf 1080977167783411764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 122608834625584) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 1098968476816900132) (lf 8658067569) (lf 8658067569))) (node (node (lf 88859811084653856798556166) (lf 1008911876090232856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 7896161339924160348238) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 8707745999584586399782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342520455) (lf 3375481) (lf 990902974870536240) (lf 11342520455)) (node (lf 855780147877691534) (lf 8264925063722461151272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 860290892853379092) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 738665108900970504) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558232961156) (lf 1116988376039227438) (lf 129749620686928) (lf 116558232961156)) (node (lf 101717107859607) (lf 8855256906177794457646) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885273) (lf 1004400584578973734) (lf 8120885273) (lf 8120885273)) (node (lf 16846119099) (lf 828743702276407316) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826977) (lf 1080949679992307736) (lf 1826977) (lf 1826977)) (node (lf 68723839311931) (lf 1117024657037197364) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 129749620613168) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 7453331372673524531236) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241189) (lf 1080981565829988376) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504854511682) (lf 9298122900026426048596) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 1098986074036666436) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 990885382684278826) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 8707773023381373927466) (lf 1138823)) (node (lf 101716168319113) (lf 783712100559470620) (lf 101716168319113) (lf 101716168319113)) (node (lf 7181393995) (lf 9298240000213807661152) (lf 7181393995) (lf 7181393995)) (node (lf 131957302051044) (lf 111057654505546) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301723147) (lf 100066497314840) (lf 8707709977384637136946) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 8855274917277769089064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5704933397) (lf 1062972117538930708) (lf 5704933397) (lf 5704933397)) (node (lf 1135043461982863572) (lf 1062924286098276360) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1946378259) (lf 1135007172595253302) (lf 1946378259) (lf 1946378259)) (node (lf 66524279136281) (lf 9150548926545760272430) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 1062954526560845862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 7231871364596804927524) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1581217) (lf 927837185984806936) (lf 1581217) (lf 1581217)) (node (lf 139101174472861) (lf 9150449853951027707962) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892515) (lf 1098983324385181746) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 990882084955062308) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 882806686598234160) (lf 11074084997)) (node (lf 1053944579064422562) (lf 7600896313666168111132) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315628107) (lf 1004400582565707784) (lf 7315628107) (lf 7315628107)) (node (lf 16040714415) (lf 115455701016658) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 1080953531236483100) (lf 8707854095871248138296) (lf 3422724115)) (node (lf 64325524299827) (lf 8855392010868080934952) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206611) (lf 882795693293994020) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 7748371182666264117268) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478020867438799962132) (lf 981897979403911246) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 136902151184553) (lf 1008908577555300404) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389369941) (lf 1062942977796333610) (lf 8389369941) (lf 8389369941)) (node (lf 2056439) (lf 8707628904894762926116) (lf 2056439) (lf 2056439))) (node (node (lf 88255274414891845003001860) (lf 136347495333912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222010417) (lf 9298113881832055013440) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 1004410481660166204) (lf 16443613413) (lf 16443613413)) (node (lf 3375413) (lf 91266444820518) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 1098981670956531760) (lf 13355786375)) (node (lf 1351139265865924644) (lf 8043744272225569259548) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1071978770998050958) (lf 1004392886789505044) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 134153237332072) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 1116999921246863400) (lf 9003074060844199149628) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 9298275998224501112872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151175) (lf 90166933577764) (lf 5839151175) (lf 5839151175)) (node (lf 8389615723) (lf 882786895388868628) (lf 8389615723) (lf 8389615723))) (node (node (lf 270359) (lf 1080987068958376032) (lf 270359) (lf 270359)) (node (lf 103916399583387) (lf 1117009263874179124) (lf 103916399583387) (lf 103916399583387)) (node (lf 9298167940976811344028) (lf 12818448432) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034785) (lf 8117369123332002562084) (lf 8658034785) (lf 8658034785))) (node (node (lf 127005338443943) (lf 963883575726948376) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 8855401038958056620110) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 122608700489796) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 91266445082662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384585) (lf 3219847) (lf 6979977264) (lf 1384585)) (node (lf 8781505959233624260750) (lf 819747494782468136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211795902611) (lf 1004410478975811604) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867061) (lf 738665111048454152) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691192343) (lf 102265520603188) (lf 3691192343) (lf 3691192343)) (node (lf 135801968320663) (lf 8855274920576303972398) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967193) (lf 1004406082137194534) (lf 8120967193) (lf 8120967193)) (node (lf 68727732084797) (lf 8707709960891962720276) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1826971) (lf 92362466721816) (lf 1826971) (lf 1826971)) (node (lf 4094124061) (lf 7600923349557583544374) (lf 4094124061) (lf 4094124061)) (node (lf 15101313244) (lf 134155384815664) (lf 15101313244) (lf 15101313244)) (node (lf 3178773) (lf 9002857874867945439268) (lf 3178773) (lf 3178773))) (node (node (lf 31338833174537) (lf 1117012562409111576) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430101703) (lf 9150593983432754987092) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 1004413780866187334) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 8117369126630537445418) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3211609) (lf 8707854088174666743850) (lf 1597579)) (node (lf 828755251310133384) (lf 8043564128240474112028) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410416439435) (lf 105014367084580) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 1062972121162809418) (lf 1957999) (lf 1957999))) (node (node (lf 1171591) (lf 116559171977240) (lf 1098976173398753330) (lf 1171591)) (node (lf 133603213598867) (lf 7896071247040891846696) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 860278799299035172) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 846751502105542664) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 981886984287633466) (lf 6107389979) (lf 6107389979)) (node (lf 31339638497305) (lf 8855446057362144362542) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 105014769352746) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 8117315080136474017828) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 319523) (lf 1008901980485435416) (lf 319523) (lf 319523)) (node (lf 1135012671898730652) (lf 8265105217603160948794) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 882806688410271800) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 1098968476817358884) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3539297) (lf 945857082320945200) (lf 1613957)) (node (lf 3288686629) (lf 9297996768450533867548) (lf 3288686629) (lf 3288686629)) (node (lf 7315628101) (lf 1004411577682149384) (lf 7315628101) (lf 7315628101)) (node (lf 62129722695761) (lf 1098993770618060882) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 864783498371137576) (lf 882808888037507132) (lf 10403094675)) (node (lf 33538930286629) (lf 8855401018067335692328) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470319253) (lf 909832139095752740) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 9002749779680795328532) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020038606868) (lf 963886879429279828) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 136351858475176) (lf 954868679756480564) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890978005) (lf 122607492284464) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 882795691481890852) (lf 2023663) (lf 2023663))) (node (node (lf 1026913085091496068) (lf 1116992771199516696) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 96718788228421268288176160) (lf 8265123235300205346880) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16443547813) (lf 990895278490615868) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 9002812839971183280166) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 107759119401008) (lf 13355901063)) (node (lf 91276186993368266130636814) (lf 9298167905236374257692) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583965263) (lf 1004396185324437524) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 1099008059235991647) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980732527781374738436) (lf 837765199141748782) (lf 1062957271447568452) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 927837185984856110) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 1062972118612672548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 1062930883168043028) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 1117024662070427760) (lf 778267) (lf 778267)) (node (lf 9224227824150620029098) (lf 1117010363385823284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 115455096930352) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 7231952429390097743908) (lf 8657838145) (lf 8657838145))) (node (node (lf 6715398561535624495238) (lf 1135020364117164056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 8855446074954330406990) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 990899682979577924) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473729) (lf 990883184466690086) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1269899) (lf 3441021) (lf 115455700910128) (lf 1269899)) (node (lf 35737416622121) (lf 1008898681950601256) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361377491) (lf 1004413777510744084) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 9002749773083725561864) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 117658683621428) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 8855301942174068244526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 891817740720455718) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 81370840432660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564815) (lf 927833887449874456) (lf 1564815) (lf 1564815)) (node (lf 35738221977629) (lf 9150449851752004452406) (lf 35738221977629) (lf 35738221977629)) (node (lf 843877) (lf 882810542271004722) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 8707745998485074772004) (lf 3326229) (lf 3326229))) (node (node (lf 26940786647049) (lf 1135030259721961496) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430036103) (lf 9150566962934502342742) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 990900776048754758) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 828755795293700138) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 846770193803214890) (lf 155655)) (node (lf 31339370061833) (lf 7822176177757792567324) (lf 31339370061833) (lf 31339370061833)) (node (lf 13289160840) (lf 9150666042126304673878) (lf 13289160840) (lf 13289160840)) (node (lf 8389533805) (lf 1062972120894373958) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 3408255) (lf 129749620686896) (lf 11476885643)) (node (lf 62126769446953) (lf 7896026211044618059816) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929188018558074372242) (lf 990896931314827284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 6936741458422261956616) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677910037) (lf 136350381572148) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 9150512897748741242926) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825607806998102042) (lf 945860936248999974) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658288700) (lf 1098959680724336660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830173) (lf 1080956277062172696) (lf 6509830173) (lf 6509830173)) (node (lf 4094074909) (lf 9150593966940080570422) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 1004413779524010034) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 8707773020082839044132) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 846774590507466800) (lf 2483101701)) (node (lf 3959775243) (lf 864776894657495068) (lf 3959775243) (lf 3959775243)) (node (lf 1053962173196812426) (lf 129755190755423) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 122610311200848) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 131952334995480) (lf 9002857885863061717048) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 9298023796645367906344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704818709) (lf 860285396368900132) (lf 5704818709) (lf 5704818709)) (node (lf 16712130791) (lf 6125057704176870785044) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 963875884313002048) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023577) (lf 9298276001523035996206) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369947) (lf 1004410480452206634) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 6789167521225479897124) (lf 1056863) (lf 1056863))) (node (node (lf 1400995) (lf 105557411659800) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 8265069192104676802624) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 1004418177973239864) (lf 7047258181) (lf 7047258181)) (node (lf 3440943) (lf 801731996492890150) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 882808885621522480) (lf 2617319431)) (node (lf 7315365931) (lf 9150449837458353291292) (lf 7315365931) (lf 7315365931)) (node (lf 100949364644900102929432590) (lf 74773770788872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184944) (lf 1062970465587028060) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013756563) (lf 1008898681950502947) (lf 103361072988220) (lf 12013756563)) (node (lf 64325255864341) (lf 9150566937645734903848) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 945860936114782244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712122612) (lf 765693305882492948) (lf 16712122612) (lf 16712122612))) (node (node (lf 12684894365) (lf 1080981569252753494) (lf 12684894365) (lf 12684894365)) (node (lf 94902964506261946789871642) (lf 1135012667535654964) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766813) (lf 107764957872176) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 990882084149395492) (lf 1827007) (lf 1827007))) (node (node (lf 56628540153895) (lf 954868679756480536) (lf 56628540153895) (lf 56628540153895)) (node (lf 869299194305118368) (lf 9150666030031676768320) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986815079) (lf 1062972120223285308) (lf 7986815079) (lf 7986815079)) (node (lf 3277113) (lf 9002839861568947552294) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740061028098481635332) (lf 3309941) (lf 108858631045168) (lf 9740061028098481635332)) (node (lf 131403384971431) (lf 7600842277067709333544) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026216531) (lf 860288693830090772) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 9002677715489687502856) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771907383428) (lf 1008901984982138926) (lf 8707854105766852788298) (lf 85771907383428)) (node (lf 101717107957927) (lf 1135002771930906670) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167513) (lf 105014500917286) (lf 5839167513) (lf 5839167513)) (node (lf 16846315707) (lf 8707664924895688933396) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319063) (lf 864776894657298456) (lf 1319063) (lf 1319063)) (node (lf 35738222026805) (lf 1080987063388209204) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 6980100144) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 8707691955289546227748) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663461) (lf 1135023662652096536) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276495052932) (lf 8265105231896812109908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 122608700686404) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 882798990016774186) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 8707746001783609655338) (lf 1204357)) (node (lf 101716168335525) (lf 8855193845887406506012) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 9298239996915272777818) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1004418179181199434) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1286277) (lf 107213658325016) (lf 828760193340211250) (lf 1286277)) (node (lf 63225610018867) (lf 9297978760649094119464) (lf 63225610018867) (lf 63225610018867)) (node (lf 6241820755) (lf 81370840555540) (lf 6241820755) (lf 6241820755)) (node (lf 139104664461525) (lf 909801896485978120) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825475609) (lf 837769597188259894) (lf 3825475609) (lf 3825475609)) (node (lf 66524816023607) (lf 8855392014166615818286) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 105014501376038) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 6567788577942053109796) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319069) (lf 819750793317302296) (lf 1319069) (lf 1319069)) (node (lf 106115557187741) (lf 8043645209526441345082) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 122607492726834) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 1098968476817162276) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1062947375842476080) (lf 4630814725)) (node (lf 129204361715851) (lf 1116978477548339228) (lf 129204361715851) (lf 129204361715851)) (node (lf 7315529803) (lf 860278797419986952) (lf 7315529803) (lf 7315529803)) (node (lf 16040943791) (lf 990907373118521426) (lf 16040943791) (lf 16040943791))) (node (node (lf 1319049) (lf 783715955829489692) (lf 1062950674377605176) (lf 1319049)) (node (lf 64325255864371) (lf 9298086847040151207976) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 860290893927120932) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 6936714443421567451156) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 1116998271643877440) (lf 14698373275) (lf 14698373275)) (node (lf 106115288719529) (lf 1116992771199516724) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 1004423674591936554) (lf 8389402717) (lf 8389402717)) (node (lf 974943) (lf 7453250307880231714852) (lf 974943) (lf 974943))) (node (node (lf 2751766533) (lf 119852807651352) (lf 2751766533) (lf 2751766533)) (node (lf 1564855) (lf 8265096213702441074752) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 1099000916973879352) (lf 7852564549) (lf 7852564549)) (node (lf 3195187) (lf 909818389160394790) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 990895278289027120) (lf 9597689991)) (node (lf 7315365925) (lf 7896161312436369653788) (lf 7315365925) (lf 7315365925)) (node (lf 131405532684431) (lf 1099000913752653832) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175186156) (lf 129749620686911) (lf 16175186156) (lf 16175186156))) (node (node (lf 1220629) (lf 1080956280485314600) (lf 8707854098070271393852) (lf 1220629)) (node (lf 64324987297813) (lf 9298167911833444024360) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 990882084351082532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712106168) (lf 801722100888240148) (lf 16712106168) (lf 16712106168))) (node (node (lf 14832607389) (lf 1008926176385433690) (lf 14832607389) (lf 14832607389)) (node (lf 103916399648939) (lf 1117005965339246644) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 111057050353712) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 6789203550022498926628) (lf 8658067553) (lf 8658067553))) (node (node (lf 88859811120682653817520134) (lf 1080969471201902616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 8265096221399022469198) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 909834889686761540) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 909818389563260966) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122439) (lf 3424633) (lf 1062960569982206000) (lf 1122439)) (node (lf 1071961176664260774) (lf 8855220874082240544808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020455122562727954) (lf 1004406080929234964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 6567779555349635563528) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 1116999921649516590) (lf 134148204068944) (lf 954848892909928580)) (node (lf 135802102669479) (lf 9150404811357684154414) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967253) (lf 860288695038050342) (lf 8120967253) (lf 8120967253)) (node (lf 9298289549712696230074) (lf 8707691946493453205524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269911) (lf 1116978477548142616) (lf 1269911) (lf 1269911)) (node (lf 4094124085) (lf 1135039055815114804) (lf 4094124085) (lf 4094124085)) (node (lf 6510321745) (lf 129757338239024) (lf 6510321745) (lf 6510321745)) (node (lf 3260681) (lf 846766895268331556) (lf 3260681) (lf 3260681))) (node (node (lf 31339370061863) (lf 1117010363385823256) (lf 31339370061863) (lf 31339370061863)) (node (lf 12027664488512300269574) (lf 8265123246295321624660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 1098986069003329604) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 93465468076074) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 990885382684540970) (lf 1204359)) (node (lf 828755251310133384) (lf 7084333436405832597532) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 58829979639883) (lf 9298276029010826690656) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554573168874) (lf 122609103339594) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301723143) (lf 102265520603160) (lf 9002857882564526833714) (lf 5301723143)) (node (lf 102816619585683) (lf 9150422822457658785832) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 1098983322371915796) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498644) (lf 9002812823478508863496) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946378251) (lf 864793393975787578) (lf 1946378251) (lf 1946378251)) (node (lf 35737953542185) (lf 8265123225404600696878) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675162) (lf 1062972118746890278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 7453232293481722200100) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1843361) (lf 954858784151683096) (lf 1843361) (lf 1843361)) (node (lf 105565801365660) (lf 9298023806540972556346) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990891) (lf 1099000916571226162) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 8707854084876131860516) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 891813885987192880) (lf 13221568645)) (node (lf 1053937981793255562) (lf 8264979100320919928860) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241787973) (lf 1004406080123928584) (lf 6241787973) (lf 6241787973)) (node (lf 8855513644349823500462) (lf 122609640210514) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 1062950674377801784) (lf 5570207763)) (node (lf 29140480991253) (lf 9150539916047970631720) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785941) (lf 1004410480049553444) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 8117306064141126238228) (lf 2039929) (lf 2039929))) (node (node (lf 10478164982626875818004) (lf 1008919577168183374) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105565532897448) (lf 1080966172666970164) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241820701) (lf 1098983323848310826) (lf 6241820701) (lf 6241820701)) (node (lf 2056431) (lf 801730896981262372) (lf 2056431) (lf 2056431))) (node (node (lf 125905424130181) (lf 138546787024920) (lf 125905424130181) (lf 125905424130181)) (node (lf 96716463925156082222497824) (lf 8265105220901695832128) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676933) (lf 1004411581171810364) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 1062940778772693030) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 909834881834975280) (lf 11208351879)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 860278798225293332) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 134148204068959) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801155093) (lf 1134999476013858856) (lf 909834883848290372) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 819750793317351470) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164807) (lf 122606553202724) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 81369229557780) (lf 8389615707) (lf 8389615707))) (node (node (lf 778273) (lf 1117015863829921888) (lf 778273) (lf 778273)) (node (lf 138001394393259) (lf 981902372551442484) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 6375997488) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034753) (lf 801730900605157412) (lf 8658034753) (lf 8658034753))) (node (node (lf 100616656707719) (lf 1008919572671741976) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 9150548944137946316878) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 945863686705791044) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 1062940778772955174) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885804043) (lf 3375485) (lf 129749620490288) (lf 2885804043)) (node (lf 3288719401) (lf 864783491727261736) (lf 3288719401) (lf 3288719401)) (node (lf 133605361361107) (lf 891794096455729172) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528305913909) (lf 8117306057544056471560) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691175955) (lf 105564055535668) (lf 3691175955) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 9150422825756193669166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956272724) (lf 882810541465698342) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 70926889558109) (lf 9002857866071852417044) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1237135) (lf 819747494782369816) (lf 1237135) (lf 1237135)) (node (lf 8389107771) (lf 7822284278442500816950) (lf 8389107771) (lf 8389107771)) (node (lf 123709958095008) (lf 1004403883919212594) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195157) (lf 7453367401470543560740) (lf 3195157) (lf 3195157))) (node (node (lf 57728185999399) (lf 1135026961187029016) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 9298167936022699835476) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 122608834707526) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 8707664936990316838954) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335443) (lf 3227993) (lf 9003001993354556440618) (lf 1335443)) (node (lf 101166412513416) (lf 8264925057125391384604) (lf 101166412513416) (lf 101166412513416)) (node (lf 129207314768011) (lf 105015977697340) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211023) (lf 1098989372571549770) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433743) (lf 117658683621400) (lf 9003074055346641010738) (lf 1433743)) (node (lf 837769598262853778) (lf 8043645199630836695080) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820741) (lf 1004393987374891044) (lf 6241820741) (lf 6241820741)) (node (lf 8121147479) (lf 846751503716155400) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 1008908582051905594) (lf 10537361555) (lf 10537361555)) (node (lf 66524279119913) (lf 9150593962542034059310) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555817045) (lf 860285396771553322) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548161054703804) (lf 747687705076613156) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 352291) (lf 1080959575597105176) (lf 352291) (lf 352291)) (node (lf 138551150198940) (lf 8855446063959214129210) (lf 138551150198940) (lf 138551150198940)) (node (lf 8929278100447367282850) (lf 1004410481391730744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 9003074047650059616292) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 990893079265738800) (lf 11074183301)) (node (lf 4094042155) (lf 7600923335263932383260) (lf 4094042155) (lf 4094042155)) (node (lf 1495254456089575498) (lf 1004413776705437704) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 62129722695729) (lf 1098993765584724050) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 878307491728326696) (lf 8707746011679214305340) (lf 12013707411)) (node (lf 33538930286613) (lf 9150548923247225389096) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206597) (lf 909817291058266148) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131065) (lf 747678905225494548) (lf 8121131065) (lf 8121131065))) (node (node (lf 10478164998020239958036) (lf 1008922875703066708) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1116998273120780456) (lf 963875879145439284) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103322218715) (lf 105015708942384) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 891802890870849572) (lf 2023647) (lf 2023647))) (node (node (lf 125355399856260) (lf 1135007169977434136) (lf 125355399856260) (lf 125355399856260)) (node (lf 96718788228421268019740704) (lf 9150566950839874437184) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15369543845) (lf 1004423675799896124) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 6936804525309719674918) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 1062957271447273520) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 9150666010240467468316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 105013292957716) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 1099008066416705644) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840614172431630340) (lf 864786796906020910) (lf 990902974870585418) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 954858784151732270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 1098983323445657636) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 1098959680723877908) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 1135043456478969976) (lf 188431) (lf 188431)) (node (lf 9224227824150620029082) (lf 1008926169741606964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 122609640030256) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 7305739405685070168100) (lf 3162371) (lf 3162371))) (node (node (lf 8486285992611741450374) (lf 963886874261880856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 9150593980134220103758) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 990899676537126980) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506497) (lf 1062940778773151782) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1400971) (lf 3506557) (lf 1062964968028782640) (lf 1400971)) (node (lf 62126769446959) (lf 1080956277062271016) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953375891) (lf 122605479264276) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 747672308155727880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 119857706909748) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 9150449847353957941294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 1004411579695415334) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 1062930883168305172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826959) (lf 954855485616750616) (lf 1826959) (lf 1826959)) (node (lf 68723839311925) (lf 9298023804341949300790) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 882803389875388466) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 9002893903664964468772) (lf 3375389) (lf 3375389))) (node (node (lf 57727649128485) (lf 1117024657037197336) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023109831) (lf 9298140915524447191126) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1004423676470984774) (lf 1941613) (lf 1941613)) (node (lf 3375437) (lf 8707691958588081111082) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p30776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb642468f131d5e0b9c7a880b505261ec441787eb1f8e3da4911c02d07bd3f1e25f84b91f8d46b607091b107bd0f1e34a8b71098612f43d683ab24460f1c8d68f6303222da42998a2ea44726d419e920b1f8f32c489e8b5d09d62da40cc85768f5b488c5b841bb800a241c2de81ba800b2dc47e3920d000a488c1d583c5244626d419e82d905ce482c7ba8eaf1ea202d414987ad10e6218433f80d52449001691183ab000a06541e34005a446482c0025225a41228ba002c33d05ce0b649118f751ea24824075848d0cfe21844338873105e1eb43f58293000a0f7c0598f690082039a911cb4506820e0c7ad47bf90e21efa910c0570301487e2998b68a43b2124149521b894a486a906c907236d3f1e5b8920d24263f1c7df86fd24223f1290dc029243319fc90bc3df2376219a90ac0b523e1484e8d18340a42316e48c8520da41a3c42907c4eb16d148365b88f130682482e904838d145d48260c883c8a40f015c05381dea40b16dc1f352038c1a183c2cf51df80a6477a5becb7d0041480609680f0a3ff1d241358180a3fb017c2eb8400814f029c051802087bf0f341ef51fb8a9215da243c3db090d47e61d8809f226547de0d1803523c6161488e51f5813606023c4c7e30f1147ce371835c937313cc27784e513d521be31386250b3d0c4e438886e861f0c4c4dc897b061e25da4dcc327062a2a12189c32906260c944dc51af8b7e46ba068c3cd005a03441ef829323361f928f8c3cd005a037c8d883de890f19ac24351df8042063c5bec09b024206024decb7d137928ee8ef8a4706d228ea8f7c5690d620fec26f51ed9936390424d8df0890f032c243435f875a0d7a5becb7d06460c345464b7d954a0c445be51eb80860f9a4dec9bd13120c2c4e851e9818212228f3d1e123c547961538021045604ac1b051e380a60782241c5670ad2120a8f0c5d50ba21d22149c1a10525477e1ba838117294776371835ea3b70f6c24351d98b9201248ebc5df00ce47564278771905e1dc21b0c3ad06c1474e1d686e306c147462fe808b047109ce1d88272a39f0eac0c883c2837f068c2de81bea39b169c2ef51cb8c6618bc2cf51c989aa13ea8e3c5a707bd4716768810b1d15269688189a5238a2ca41938b2ea38b0c3418a8b44934b440c4da89a5061e269a8e1c03f01cd470639a86cca37f0eb4330866506c546f61d686610cca0d728dac1a3236946ee41787eaa37316f4349477b905e1dea8dbc03b037146d601d81bea36716d438b8692a3631fb43bec7d50ef946be021911c8ddf163c2c886eea21b175c88651ad875606641e351ab83320f228d4c39507910ef63a783a3031a0e0c1de51a78c42181c32451a58ea20eea8d1c1950791468632c84a9016a037c149919b0ee9467e36e8748a33b0f5c2b585690801460e0cb9182a33721cc3d641bd834600fc0de51998aca06642bd51978196122a170c3a705c146563b687e6a2d70e8c8b5405987ae01640558400a3270b9c8865191807644728c7c081084546362b481010042047c0c0518b8fae1e8e44287a2a313042c75581eb1d7d04de2ae8573026e461e419878190f61e0236ec6df0dba167a8c2c1952307027c05851818bea18da0efc1a503bd45fe0408424a21b0694886517da0ee10cc835517b87560cc41e5517987560f2a8bbc11b0a09449e2b580ab224d45d6040842688ab0f5c139845500be10028b9c6e508ee145a8b8c55d031a45ac2b9916f8fbe20e641d8838a2db0654058516b831a0efa8b4c039225600828b3c6db023a0d2a8b2c6250e91152e2b2854b0aed458e0cc83caa2c319ac06582a2a2bf0aec25880b501c145762d481b4a2b7173402683f2a2b301948abc7930edb21d43b651558c56193a8a9c03901cd454605f914ca29f065c898514d8072452e0a480e6a293053c04851478ec21f928a2c3550301450e35a810305f545060a580e8a27f127405b80e0a27b1ad408184dca277038489cc7950ef3214c3bc51378c52193a89ac16902ce09cc39e82fca26718ac13940f18dc2145a075c0f1001e03aa898c5650af544b61ec912ca25f44ac073512d8bfa022c2125121a14a083c7e44005800a000c8904ffb9ff61af4808512b817a02ec0c051298346083c0dc48498f5a21cc430479b90921e6a893c63508a944961d8863504e5448e1d88270a1ff06a487f51218cb20a4a88fc10103011fee2b584548fef20bc3fb47ef90e61fea3b0c7610fdd44760d181bca2371aec2ef5119800a00042e581cc909321cc42348038f0a216c401481787aa44623b2c765102d1d8e3b188488fe3177c2c0867c8f5f1d8c3f8479d8f3a21d43d751198b7613141f3426d876209b288bc8730f3544560d181be8c37172c2ef410181fa040401046178c36161c30b511381fe03ec01051118ace028404e802108f2145c28a85f908490f261d583c8a21f1b840928516a21b017c0f0510b871e06441e451098f96221443b510787460ef2882c0bf05451a6e036807100411a5634d85890d29440e881910506420c244dc5105a2062df418389d0a2070c6c181831913792e3e27884ef09c627ba28fc37b22060dbc5c8851f171d440e1b78b8ca203190c32090b6a1ff02fc33282a2a1fb0b9c19d50fb80ae016c0c050f9807a0f9a87bc03901dd3c0e248849f1e05091e123824d049e3c9287ac18d0775) (ReplayFast.packedGroup 6 0x46440a1457b96e21a545aa86791e99050e0a18a2f16e226d42bd869501d62d5433c80d51d7915ee4da920f067a28bc1e083ab16e22a044458e73037744c4913857b16d211cc0dd4e7395022dc451789b5067a39cc44549bd90ca1c2a445c3c1241622269078e6d02163aac898922716d212dc2998f46910f06a48f2445587621152442c09b2221220e1d891fe8fe316943f84271834a09c243dc1a523cd21e60d091a0826f061c09b48758e9a469a1d1c3a322e121ce2b291fa90e300a48e346df8dbe45921f3c3d907cd0c3e18789bc90d70e8c8d2485b8abe45da41dc16b226920be0cd915c905700b48af43bf87460efa12fc3a904bd10661e884188ae715742b943ed879e0fb21f9c3cf07e50b8e1d382e2839f06740e741cb833a072a0e6c19d039909861d4826084bb0ea412e42e5874e0b9216fc3a705bd0d261d2834884c70ea413141b5833606d214ac1a105291f8e1d190f487770e8c1dd43b987460ee21dbc3a3076d11b61e9846c87df0f3c1f743f1879e0fc2234c3d308d111ae1e9846a8a0b157c28244458ac611123c5c7e30f151f863f187e08fa71f8c3e947c38fc61f0a0b1c83b02c51e1e41d87868fab20ec41540098faa00223d5c7d50f551e663ea87988ee71f543b947b38faa1eca3b3c82f0ecd203e417880e903320bc40c485990b621623d0c85b0f411ee643887b890cb21ec43c482790f6209a400c87b10011f3643d87cc8f6f21ec3db479f90f61e7a420c88510811da64428768904b22144124805910a20123e5c8850f951eee44287ba90a7214c432482190a620823e3c8530f8d2036435880c903b21d440e480b90ea202a41fc873107d1d7e439875e902721cc409473391121cca422c88b0e65210e44387329083220c39945839082160a41fc83f0b051e3e42285828f1b210c2c141638f1a058a3c5c78f02c51da63c5816280131da400447678ece00223afc75f001147ae02084c122150d1e1d2834686970e941a5434d874a0d32283c55f0a0d140e2af8502888f158c223446f87a611ba781c4a71e0547a61ea9204a3c7159c90051df842247da8eec3ad23e503c62b380f0a3a306948f150f987aa43e28dbc3d523d546a61d691dca32f0f6c8f451938bae464a8c7c1a3236d45ae3ae916aa2ff0f648c751758cd6465a8b9c3d922e9152e0c9854aa2cf0e948b3516187b245fa8adc3cf22b5450e2b39172a2670ec4899510f8a8e443a894c03f225109be1d8826e84eb0ec413a41b9834606e222cc56b08b108ce0d38232846f069c11b4235834e08d289ec3d921f1144e2b38512a2170f541f3442987b210a2211c3d9084510861ec8420a20b06a488244538ad6114a228c56b08a1115e2b5845685f30ebc17c42fd875e0bf217fc3af05fd0d8e1d6836286bb0eb41ae435b875a0d6a0f0c1a503c1078e0d281e28473069c11c429f83520a7a151c1a90545122e1ed848a890b0f6c24241dd834a0772270c56909c1137e2b484de89bb15a426e42f7875e0bda17dc3af05f53ade1d6910a854f06a415342a183520a82152c1a9054908ee0d3823a88030f5c200442587b21092213c3d9084d12261ed848889b315a426c44db8ad2136a1e2c3ab07890f0e1d583c28a37159c28d45178ace145a28ac5670a2914662b385188aeb15942ba45798aca15e275ac3d723f9120e1ed84829d63069c8e841bd8b7a06f2753c191235139de2b4913c96fb06a48b04817875e450a3f5c041102d15de2bb8143878226d490d89b5241e0cf41e083ab1216241c540854b16fa2da490592251e1a038c072814305da13ac0c08b5d23de481a2bbc9b50aee19c65178b710d2a2d5407580d50ce23af22bbd20f067a28bc1e083ab0caa15dc3f58e770af7241c2bd806f244e477c5b484eb16ba1ad40818475245939de19e8e738782483c02983ab23be0e7a3f5c0cf07822dc473982e7241e15ec5b48533241e042c9138e6f1cee19647584577a41e0cf45178b710fd63a9c1738ead0cb2197475e8eb5096a15dc90f8eb68fd70cf4517920f0af62da42999227097a12dc78e8f9905ce19647aa40058fd60014906c19522f1477e03991de879718ac32840d18162015c0ef40058fd600141e0833d16e248341e589b507562a04068922516fa486e5aa920f24352df6907807300de152c5b4890b120e13ac9138b5d08ea040c5be5225a4163aac0858e6c81a326d490783c101a22d5490dc4f12449034651783c1067a26d41d5839f16e20344907807300de477e2bd8b691216241c91384eb16ba11d40818021025647d2068ce7305ce0342758c4b51cf939ce753810b1cd10346246920f05b23ac47308e6f01a2489c73984b30a7639da758d20f1d6215dc5b4853302163ada758d20f0216489c25a84b31d7a486c75843cb8756477c0ca83caa3bf0f0419e89b50756242c4838a81245200cc907922b01ce03b41c7854b16d206ec01980ed01ce44f435a810308e6477c916c2a505fd48ae4da920f0182489a907c5690aca483c5ae5229a41605247e3ca2f1f8e03aa913d13d16ba13ac912c57b16d13f1e6528e6d1f8e3d1c2bb921ea41709dc8c28ae484e307740f085d104e13f1e26184c11e9a486c79e47eba41a2a045a2828106823ce23d6c0c101dd0f1e04f826c837713ac5ae400583761eb41d583c5000a06ec1e387ad136a1a545b8833d2416)) (q (ReplayFast.packedGroup 6 0xe541c78b71167226d436c814f0af22da40c5922c921321943ec41af80e206bc0c9c193029e15e20d7cb6d00e20d945b4875908c206bc1ca8393168a0634142917723f61f7428e88590c1214843248b630c3a187c31086e1024a489c28c41af96e22da45b6852f121201c41b2838f035d24265a2818d06ca0a148fd407180e21b9e8a78b688127070410d407180e2024c9178b6c81271184038ca2f030e01c4002836512122db40498b450eba14c48f2857304f220f457287e1013e44cc37387e2812701c451781870aba00141b28391032a2ce44da9179074a04641978b2f01ea14c409d877f0ed2024c5aec07501612426517818700e20d943ac8909050a2d141c88b39023214c48f74b4f84da09cc317823892131d6451791e500e124163cc87ec888f14fc2bc41158db61044282407196e228bc002844716d20e841cf8b5d16da06548bc832f022a116c3298b4f014201c208ac5330e9e061c1b28909120a15cc4198781100221943058441027e1c2c01685af0229482e376851a96bb00140ca8b5d08be458e5a7915580ea06c25aec3650a66181c3a78187000a15cc419883710ca2164384872b0c9209ec5728b5580ea46123c4c51b0a3211c42ac46e783a22692223c005088e0e841cf83ab0332458c197865300e2027c04e86510c4a189c30c81e30b7202b410d4071816201c40488651003204ac03f87370c4a0d8c30c858905451b563738127053a0d8a223cb7116da181422380050742185c1cf819922f241dc13d8ae52306027c0388213012208ac13646d390be1922327c7891101111e00283a1088e2db432983ab22c60cbc0cb80750ca2460c05886250c4e027430c81e30b72086a223c45d169e01d41f5c197036302840584117a0ee455432782450c4a08d47f54005a462045c8a78b6915020d940028a2f072a2d140c6828116a900169188005229e2da45408365030e14c40d88b450eba47ec2b981fb107a1f843f141b1a29e2da4298818724622d7408b836507222ce408c813b0efe1e043e588330ae61c941a68223044a222c5724117a462453c5b48117168a06345b88a8106ca14bc14091fa822f2dc49188117071e453c5b48365035f2ce436c920b2459045e482890906ca453c5b48b71246228bc0028a81036206bc08ac74f030e14cc2b9883310ca20043c08831100a182c9168441027604fc21f870b0e561b5436b86d302b6045408b84b10cfe21843f7883f0ebe10641f58446a46f014c0ef5235846e0d8a919c2451f4148c65ae914f16d248be22d857b169d48b63a7852f0c1639ce7398572a457054c1a65229824a1462913ceb1169e2b9405591229ec71b6443a8621044a21543d187cb1ec6097a912c12f0dda146290fc3f508a5486e06a8138a41f061c2b95207830a45da5aecb6d000a2a041b2914f16d21d64230920716e20a0c8f28a2f072a2d140c68b55a3f614842968b6316aa159c887847116ba13ac4da51e586ca061c298857323f64794419520788c21d641b286050a5e481c2b9920b831626d2903c833106e219442c87090e5619240ff8644a2ef1d6c8834f89831a1d7488387d904a31e7c1284005800a3e241ca854d16d2063c8bb51c78ad211c4887517795022d1414091c700e626d41a081b922ed481604f91228a9b15348c452018eba441a8ffc035223947f6347871c9117027c44551fb8eba441c8b7d16f0ae547965a2878107222ce48d3c11902753e268a78b69145e14c48f28f89231e3d1a7c4d14f16d200145408283234e2db430791911f1209dc140845b15ca2d145a79185224e47de01891f3810202428f2c9b5000a2a0438d91a723ca06545a283410646463c79c51ef8276479e8c38572a3cb00148a78b6915021c6c8d391c700e606e47a58f43085e02440408f40a38f02c4050918f169e116c7a151a785062db48aa827715c94696370851890bf1f8442f51a18a3a15d28c4c1930af13d8e0ad834c90bb15cc41c885c911718ac89145778c6a448a0ddc7650fd100164da8577168a00147b181ba8aef00148b281ba800b0d048c781bb000a222c2bb41bb874206ec9064e738e1222264328832837706ec4da467183f23d220ddd18f1ce60d041e083ab067a28bc00285770ce207045b881bb111139ce1a08e73150206e401a920a9ce70d040028e730aed45de1918f38a2bf0eac8b14005936a45dc8af8b45000a3d8e8c48b6916e214bc5408323231e053c7b15189832644c28bbd15f074145c68dd878ca2cb06448bc404f809e01440c047678ece1e328afc005241945763148456a26b16bc90c4005800a0d0242dc3f509bd19e636b885a8af718a4328400596e200142bd86792222222e54081c111160e3c8ae89b5226a0cf28aec69516aa3d3425084a91e8e053475551358a962da42758b5d02061ad473b847305fe032c1524679a31e2a040e0888b078226d47369189029a44c47a3852f16d115ee00286790b42464451781c107820eac54089b5067a44d473981bb0af544d65b8888b111215ea33cd18f0cf1444601a81b8837744c45b481bb09d615a45ae50f5a35e10327e3c8590c9119e619e89b5145e00140e083c107562dc4540920f0cf23f1c0dd80eb16aa03547554fc7800a39ce0e08a81111709dc1418ae523f22db233cc9b50382482c7368fc72311050e065866b0549001618080050b42) (ReplayFast.packedGroup 6 0x33be13e8c9d19d716e48da4b3b86d62cea62bc03f037d0ce6261814b01d509f619c8ceb04fa0adc15882b918ae33cc68c8cef02920eb41d592cb01d533be6778c2f875e0eac19d427d84fa079468785a9185e33dc017882f0f2e46ec1ef848d094e124424f8c571a0e342c0608d03829643da67ec6630e2a1a62617c27d19fa01d46174cfd99fa345468785a919de09f40f283af0756009c41787930ec64b4c2f1863d1a0533f667e81ab04fa086c2db92e299fb343c2d48cef04fa07941d783ab091a4ba462b92db005620bc3cb87930ef61d8c06f833b0d6e177c2e4810b19fa100c61752eb944e28941b68a30a5d3343c3a084c51a324b9e36392e58d76001296ec07f046544e606f9139105d4b4e35b833a87e7172402483f2a59f00ac966c0df227206d2964c7410d994b0e32e80b908d926de4d889af0a4626da677c1ab043209f219cc27d03ca0eb41d783ab05422df492e86651a0e315c68c849d059e00ac2d881b50f2a214c96e86b706762694677427d867233ac961827c86730ce464e83af07564b3413ec3af259e0eac5948a75076209f2963c6f102620e6a19cd2cf075e0ec41d592c925ce33ac8d78cf725ca4b3c1d783ab1a320ce462b92db005a12c49698b290cb20a4c3d8919b0ef6218406f867f064e4b1a973c3ad075e0a8414f8589001e4472969d2c3057633aa19ccd19075a0ebc1d5925d25a633ac1578cef25a20ce2964d2c9165229d413ec27d15ad4b9668785a90b4e32748d78cf6a59f0ebc1d58337259d4b8e01b910aa5c3196433f52df8e2e0e6296ec3ad075e0a8432a86650cfe346296dc3ad075e02cc05a829f19d54b663319196a59f4b3c1d58cef25af4b5c1858311134d4b5e4ba830d14ed4b561d783ab066d4b4e68c83af0756343c968800506721af467752d18e821b1a967c3af0e820eac9618ceb259e32749648d19055e33bc3638338a59f4b0c67583af07564b3615592c6a5971a2c1cd52c9a58633ac1d783ab037a315c15692c7866e33ba13ec27d19cd4b1601a85bd22394b0e1d683af05420a7c92e85890cca003c62b911d1a320b3c64e52c1875e0ec495fc05303b94af61bf886aa5770e9436c8840a5731eec3eb52b7834e069413746678cd2199a384c6d90e114ad6343868f2395455e033915703694ace09786ed0a2d4ac604d809d00414abe08c86d9069506660cc8578a1bf1484208845b21bd4ab60ca833522f14aae75b8b4ea5531efc3e748438f9a210a953c98b0c0e261a952c2011e914a8e2d983dea54322243854e999d3208240fd8f9a9d333d2c10190869ce339c474c8f6503fa410274cc20b040a3ce2738ce8b1d3207fc738529f801602428b4c07f034e45a294ec31501ea1a84171529b8c12182c60a5299896a146a94bc4ed09e62f9a94ac6070e154a4e08184e092e3148c4b84e738dae39ca064c0c9018a0602948c60b0c122802947c47109b14a36506828314b14a2e005801501214a260c4837f0ea20c641dd5287875a048c0c0524d815218a4926528582460d82941c7590c0e1b5c2918708945f08dc3168a2ea50311745ef5279a4f2304a93fc6350156115a93ec07f0be608da12fd18b04bd49ee03f8236a4030634900527988b62f8a93bc123235149d63328696906f14ec302874d030e118408b88371ce521564208854a4e711c426e5265a4ca04a414f527185ce086a937c5b50d2549b602381cea47f18d491f526596fa4994150526b8bf608e2934c1590699499e0c38461022d2dc636b870882732dc409c52658cd2145a931c26d0456444a930c297014d497e1469166a4b303e492c525d817e0a7a92dc10309bd49662b083a50d460a3417092578f862112739c74f1ce548fe0558272a45f19948d95127a24e3ac42bb51fb802e039a850c5191f8f05c43fd4d55865e45e25b8c7870fa120de41b872b1f8d2db63278706968b05c428c4b3988e239da2bbc0ab0aed2b963b187e6950300f48f446e78066013c0104005800a1b9a483c17101610016002890716d9001600284610dcd28be2fe87fa920f48bc002c005145e063c4839257168a0a045408279050a2b945b6809f226602c40e882130422269485082491ec1242e0c691fa920f28bc0c780051216241c6ac8d55209a495c5a2838306d22dc459c81230dc60d7c8e9808d011e48fc11b809f0162060402780c30041495e00291a2945f001451791a3168a09e41428ae507962db292ac075230545f68be9058a4a7161c928c5970d2d493e2de9190945f28bc00291a3209a0e045a2524d87f2115a925d113067949261fa8404a48f209c4195245a20e490e09d92418f0e1f7a482c90507bd48fe2c385f3236a48f683b824f1e8548ee0ed8297004148e6047918ca463047c0908020a44f049c0c04807904e201a42ac8550c9147be30b9052a2c708947f244458822188c22246678cce1d225b4c62304bd2d8e01f9114965f177c4dac7630f2506be32f8696822f14cc3a7857280e3046436c834c800b01c40c7814f035e045c038818f000a116c8b1411780e2063c5978117035f15e45b44117936a2d1403881af06ca2d8c5b8839316720f2c5728279044a3e247f5811723cb17cc11a4b63936a2d140c6875d165e01c41b286f1245a14bc30583990da21b5c2b9812316c620cc28c8801081e10fa597c14f00e126d6038818f06ca))) (q (q (ReplayFast.packedGroup 6 0x1cee39d8b33048a3862599c3ad07564b7a39dc2450e762cae11e8d6a965300c4048473b8e2e1cea573c0b915cd0e6e1d683ab029e1c641cd4ae78cba11ba148c07704760a446bc8db118da00bc2d982b70f661e5c8dd83df094e31b256cc71510cf16d434c47b384fa06d40f38d42852301dc11d829126491cee2da85f10c310d1613e81b503ce090c6778d1c85230eb439d87b318c60ac4599834505211ece1d683ab05922ccc1b48b3c8e77090c253829086db16d467e429199de316a03bc23b194e01dc1488c51195e0acc13e83ad076233bc65083450f650a4611d8cb306da01dc6578cab194e1cec1d783ab10ce0ad466f8ad905220dcc1a2828d06ce32845bb8b7f19ce130c3914291996632bc15a8cdf15b20a440b58ae7097a130c6638ccd0af202e4659827d075a0ebc1d583370676079435b868b19a6172c8e68847102611bc293852117452b9e65783ad07560dec5c64ad980721234248849f198e33340609140852300e41d683af0cba0a3c1488cc7097a03045b980ef093e052c6664867875a01dc657823b194e33bc650834504fa0ec43d9cae715b10e7614a87b30f1d01de11d8ca719660eb41d58077193a314203bcb2b016a0e744338b2919be196415d807696530eb41d58b28873b0eb41d5877b073a337c594c3990e321c5c666843d19b10e761d683ab105604c41cb40778b5e00b41d683ab0d021bc41ce81312359012e0ce8077009600221b6c36d194e2cac65782a904fa0b6c1d783ab16520ed46514b2b875a0eac24f8ccd029e0e5a585d19b05250db6653827d05b60ebc1b68c5117322cac1b68c5106020ebc3a083ab16161b2c4d24b0b9616330a5ccc3ad07560aa464e8cae9617130c21b8ccc95af072c2c0829286db328c661836d087233621b6cca7055a09f416d83af0762339c650825915ad08ee6338c8d1a160eb41d783b107560a7c92e82a10032165c332823b19420db41cc8cc71966314424d873b075a1d1c1d883ab072e053c8878ccd099e1c7496d8cbd09fe2e641128b0a86db0eb42cb83b10476328466f8cc71966314424d827d195e0b341b68ae784b2328a1b6c3ad07620eac56f8ad915b6133c1b6836b15ce153c50a4d2d8b9645c2646c3ad075e0a842c491b498cf0a2c63385b30b624c42640c3df037611b2633d341005e38f4685827d191a0c040f48e3319024c0c64b8c670932195c0da879510a634b2719cc8d2682129c13e802f03d20b0c98c4d2d8cfe1adc99b4c8da68238f46969361191a00bc68593031c663954167936303694d8613e81e703ca0ebc1d583371a7d4d0671e8d0b051609f46eb8c7100564d849a09363036a351e0f38d46a6c7195c24e80b70f221e5c3ca88130ef6214c23680df09da19fa9b0c2cf26214d7e276846ca6830a2c9884e3d875a0ebc92e4d2d875a0ebc92e8d2c9c3f1af433f4d2d9a5a0eb41d783b1053e0a8400c85970476316c6e7c23d18bd34de482882e9a5b373c017827d03da34dc417879723764d04017827d03da20bc3cb91bb1c3e34b41d683af076201fc11d8597054134b66858d2d09360f7a70fc02f04fa07b44178d0b075a0ebc70f8cf71c79387e13e85cb075a0ebc05b849b054219543328e1e9a6f0eb41d783b1059e0a7c15080190b2e199411d8d371cb708f46b84e1f879a09f40ce8791102620fc23785e90bd613f472d92db1c3d373e14583ad075e373c92e9311059e31c26e7cd0b1bae0f4c13e85cb03da0a2c0ce83ad075e0ec414f925d05424c44059801918e219542cb802b093a08ec4178d230f22204c41f846f0bd217ac27e8de925b6373a9aecd2326b709646a3534b80924d2a9acc5c926af18f42ee53558b924d329a9c24b048a34729a8c06523aa17729a7c6c10bbd4d3632185dca697110c1f85349821a037a9a3c5c90bb9319e16282cf18cd4d160a48090a657044499553438d6e19fa9a0c4b107bd4cfe16281b4a67b00a498783dea67716bc1629339805e4c623c6c7f70f194cde1d783ab13494cd62c78618a5d30eb41d783b1046a4ba41195333a66616a42d38cb2a667378c2d98cd2a663163c308532f829a03a2996c6390bb94b5e2f891608d2316d438a869094eb4b5c53a521589624852995c04900cd4ca636493278d7a00128abc02b021208048ab53258492351a991c6cd0d254c86308931f8b2e1a4a98ec6632637030425e91daa63324140da531780920424033531585420a7c2c89313802e078a988c3ad075e37b467b8d7ca61f1fb43b98064a61b18fc2ee530b804e0ae441753098bd220fa983c10b22714bbe3af8791036909f6977827ca60b13d45fd5303875a0ebc67b52f58b4a0aec97a53018eca1fd2597c5a9165e20ba97fc4eb18154bf626a89eea5f71b344d252f98ac602640b152f78216019a89cc0b5056e44e297ac6591a294bce1d783b125e3175c02f81e2a5df0ebc977910d2582102a977c17d02d62d72976c02b0586042489c52e98b1e00540f152db8be245ca969c6bb0cfd4b2e2e483eca3cb14248b94d198e36053c1ce4d158d7612a433f4d0f8b7612fc87c4d0b875a0ebc065866b054d33ce2f8861099df0eb41d892dc99cf0eb41d891e4993b05241cb427d99de345413e8cf3049a339a13eccef04fa3274685873b075a0eac8da83970b7a053c38e4d0b875a0eac1cc4d0788862d3267bc6650541) (ReplayFast.packedGroup 6 0x2f5a038c75f098201c2242c4850906005c2c8919c80e3042c648404b8cb21df42d783cd057620ac05a86810cfe060c08d865b052a0a4c295850306f203d4414882d0f7e1f4c3c5929d009601c2881c75f0aca15a439f85670d8e39bc97f8bfc9cdf15942b4856709da4c12732c0552339398639c85650ace15442a9814f0e3d335e25c8cc6837b07940f581bd19ad37b632886109bc7161499a4ccd8aca159c6664dcf8e2a15942b384c30aa137062db91ea9ad312ec6614d2380864452653c5650ace1542650c4c10aa527762b3856b011617f421449718e3215524b4c66505491d7e2b389690aca2774378855702621544246875f1942385c4b884bf098612d46f38c911c6e00b405b80dd0ef21fa467592a319ad26de2b28567136e10446f649b78aca15ac4db49dd93ba1d7e3af8e2893cf15942b385510aa6394c39c89e71bce053c687871e93eb159c2b58423084200342c3910a93cf35ac2198e168ebf1d0c2b2864b0ebe116c22e89f88ebf15942b589d7012f11844ec4095812a025c3af49dd8ace15ac6508e1713ce27dc20889dc93cf328470b89690e2a25c669185650e7e15ac3638971082226de4eb84e913b525c62b2856713e2348c39f86c713e925a62b285671c8a25a465389711b820e246f1497193ce39142b2856712d225c44db8dcf1ad2394c0a48c911b36335c12282b71a620d3c6c74e5b98ae335a6b4ce450aca159c4b4897113ce373c4db8ceb19ae35a411e8d3102920d3c64882b71b1d373e6b48dcf1ca63964698823d1b29373e1258dce9cb317cc6eec07f0471279e72285650ace25a44b889e7192205246ee4e5584b235a26eece4512d239642b285671b821bfc653c9f70a4227f24f3ce4512d2033c72c84af136e0b3c15d8cd71b1e33ac8da8e191ca616fc37d84cf13cd26de2b28567136d25a639c8ca719ae25a4675871c994f25a46538c911c8a159472c82cf1bb938662b48567197925a64b487171ca6391421d8e28994f25a47228e1901d6329c38b84c51ca610f46f34ca79c32329c66b8e450e72159c72c871d00724b6c0738e17018202fc71b8d8f09fe0ae44d74e3d869e0e5a653c739194e38ce62b871c9c3305244b4ce451a461ce42b285690ace370439087231bc625a401c8ceb25b6335c70b82b11b1e199405f931b01da38dc34584ff1bdb27c44fac4e913e925a66e08e450aca05b40ba856719220544099896b0a4225a26f4c52713f925c64b88de913e214cc4fb4de98a4a14ac4fe4de39c8a15946eec567136214844d74dd78cca4c8a6e7cd9b19ad36c68bc91029b3716f48da4d9599d6335a6c8cd6b1c2d2da604c8b689a3f15a42b3856517f615ac68f8bd29afb20743f34d7983d6335a12fc0990c46097a6b5c5670ad645fa6a3c6db1086497a699c75b0771348e2b5856913aa159c4f48d1fa2fe104470b4d19831a1d7436b852306fe4af4484870699fb08540de4ce78182122a66fc8531099334e2768b58999b1c542a84cc38ad2159c6614cc78cc6120a661c0c1090932f61ed9174996716e48ff4caf85b20a4a655c2cf0369329e2dc8b629943159c2b58c9d8be2108264bc6ed025e0d8232dc65b0db20a524b8c96912e225aa646c6c103ee177a643c20b261931c61a1823890331dec40c935f01bd31b602681cc98cf1f341a54c6398c60ae415d8e6098c739941678e6e98b71aec27b4c518dc2144a5ccc5f30c312e362f9861496ef17c42124b738d76176a599c2370b1e077a595c1250a352bc63ca88531a292ba62e4934a95af0b9c0f049058b9649b23d9c5c90bbd1e76980846a8e770b9c151439b8d6a4a4a1a2c40100aa1032148c019012108a62849196839300bc95141c580ee08ec0e281c904520d1414882b1056e31b2148c5b3005e123414889050f650a462d9802f091a0a421a2c5b3005e12346318d7905920a464828344845301dc0e28229166613441d683ab1a3108a61148cef165634ca114ccef26a507260e2848d00ee08ec6be8c71045233bc69181c9048a37a20e4c0b5056e09f45998ded0cb2351c0e442299afa09f4638822905b6366c15b802b1b620a441a285ad1bd2339c1218d22852336c46be8c71016a0adc015848d075e0eac3c887970f2a1e4c409877b10a61d8c07080df0266377496a82911bda0cec2d8865926850a460f280b5091a09f425a8dd70cba11b427693330c36378a114c27d1a8e00ac15b80b504fa0e6c39d41c580ee0a440e282288ecf16c432c81b50526466c3c8473b8e761e440da857f0afa0a4c3ce81ca8e77445c8cd8ad6873733bc9ae4229847635f463882b7076208a456f8cef1a464d6c13e41c9805616c40e481b4845331c425484a31bda0e6c6ee41c5852201dc11d81c4844f1da43eb41c5838a127c0e284a7190e0e6c2528c96838f061492241c599de071462d8cef1a3e0adc0e341c9875a0eac3cb87950ef6214c07092c70d01071e1d883ab167a2b7c13c8d1c838b07140e48c631b2a0b3c69d827d0762096456f41c58392373c39d81c50392396a0e2c0b50b6600bc1e6827d033a0eb41d88659120a06d457481c5038e070c578822704521d9a39dc2b9056e325a0e4c73b03920e6c2188c86839301e413e83b108662ddc15b80b515d22b7c2d9802f079a06740e181c925dd2ba61d683af07622dcc1128ae896ef0eb41d592df1b21)) (q (ReplayFast.packedGroup 6 0x16d438b8d51047a2e6469551b797da16a410182ab057a177c6c38db90d6e48ba64ac56725b6147463e8c951bb546b60f681cb84ae072a87bc0bf029243da6f6cc61169237b4414512989aa15bc6fb4ded8ad215ac202840d07ae0d1402a8595225237b42188db5056236026f6c58f0b6a1d0c38b8deca25300e439c8175017e1e2c010807f22960d82693cd2705560af46bd4d279b320ac46bb4b738ee61fe25a4c829169216d43f58d4b049208f46da85011a4d2d265b986b7105201c42b392db225207fc0f68dcf1ac6159c96d8c7d0aca159c5a48d091a0234142b784ff16bd2d262b585691d6a2d246a68d5908863542894c02f0b5206d43c987630bbe2fb46e784311055334e2b28569135b26b466989b0935b13a427a89ac9c8b13545fe4c959c6210c47074b7396e601c42d4882918fa16d42b3800518c24b6c64a83cd005e06d43c8879723760f7c2468dcf0d2e19547228431092e383a722c5a9033620ac7098d07a25220fa64ac56725b631f42b285691ba6376c6e78de109fe2d7c2748b5698fb12f46614b498aca159c2b58b490a422d2a630c7eb10512dce03881ff03da33a42b392db00e200142ec856b0ad23ad43a18d4d1ab219446838d509053470c0388c5516e632544148e4498bb0b9c15048298b5246b463a802f18fa1f9c3b185b51052317411e8c6098fb159c96d8c7d07be10c42468ccd191546b62b392db1a1e46b463f51298ace15ac20a84131691391664d8e450ace2dcc64a92db18fa0f4403891c318aa16a40cd8c4918fe44a463a85b7236e160c3b18c61248b16a40ff934c905316a462485f310524cb430a51b796e632543a185e50ca21852894c56725b610ac63e4b738ace15ac92291c318aa066c89480710b5231fc8db8c49193639141e885830ec618f45b9525d8ace15ac21051b78bce17a463e89dd18b944a68948c751a1e322c6b591b6a48b45fc63e51c38df6470c6758c94a3871bec91a91c318e948d62df91b4a3871bec894c56b0ace45fc2198c7c9c8b15a42b386570cb2321465e8c649c6739140484c11908e176a37dc6fb029615942b385530df6052c01d8c11236a02442c280152339304626084049637179c41f47018ec2456a37ec19f0b464c2237dc73919d64914719924519d62c6c37e8c11007e05b40df870107921bea608c7430e7205fc0ba8149236a463c894827307420e7c2c38589065e470c882801924691c0672f8e4d0e02372237ecd9b0dfa05b472f8e4d0e0237240a4917907411bf60b691790df71bf437d86ff1822371a37ece490dfa36fc608c1490741303e15183629637491467587430c9a00fc03885650e7e159c0df8b1b0d9249746078d751a821af46088c16981f05b48bc8c0f0c7e397c6d686bd050a2f2a607d25d0aca159c6078521182949767248d631c9a36a431f86bd18312c6e01f81bf22522d8c0dc85a10b0e16242df81e5042a293c58d8e4d1a1a37846228e31008e126499e4b1b82fe1d0c13985650ace15ac210925d16364a4c290929aa527387427f8e3a9637303c13d8b1aa4bb354421a8d6ea48b33ac2b3856b192a322c8bf91b7886a31f2608c521182146b6645842d18f90e7605c865d073945060f291aea20712d46634e5b829a155a72acae52399394e2b4856b0b9617246c74e458032039a71bc0bf01cd089e11389e49c5316fc8db4e178e36155a083c443020d382e57283de9c07100c65d4de782621bc42aa4d958b96011c0fc81cc9b2315a42b58049008e363e7038eb51a2d25c60a685650ace130c4b84d798be608e2698c4b71985347e2f5883e99cf172c2e48ca7993e3ad465d4c918cca130c56c4c498ad215ac2e585c918b23ad463c4c258d761b046d74bed8ad215ac2e585c91a023ad46fa4be58ad215ac2e585c9179b33ec75a8dcc975b15a42b58d1b1d6a382a527c5690ace339a4f3c5690ace15ac49dcbfd08222f5a416c04123d120ae2b4856b0b9617246868eb51bfd20a60ff8c608f1719943afc0bf0549196e87f8d928ae336e41588d011b46361c295c2e721fd140638b8b9880e301c42954095842a47fa038c09500e212e471b875f098a32440858c490806380c26a84bf1c8a38a42b78d1e812b01c404a8de707e316ec87c4227844e15942b48beb09d62fd2113c5650ad206f627a9296812b01c46638e37092201c40de8095005a00bc72d8c90837b16ac2d98d951ca5041e02685cd07e102561ef80950aca15a40388cc71c6e159c5f78be709aa041c0de8e450e2a279a0dec4ff1b21041e2b280710ad615a47018eb51a26159c5f78cc71c6e1d0c0bf8ca71c8a13fc70b89dd1a6209d472a8b0c812b1f943af85650ad21cfc2b384eb09ea2f945f586cd012a2fb429185511c890256180875f09d615a427a8beb0ace2f9449d856b179a062c4098071198e38dc1e98c250ab62d4432d846d012a19746c781bd1922041c0698a4f0f160d9438c83951c8a2eb42808571044e0eea3c5c07102da05d40a88ccd13cd06f6038856921fe02fc19982e701da2ac46898033037a312232dc071198e38dc2b480b3016e02e46488d8f21fe03b41738333006600fc6898ab11af23122038c0710a57379c6b58e17085638a2038ce290ebe15a439f85670ad645fc70b842f085a394c7228a81096601c436391031c6e312420884031c06135468f850389ea) (ReplayFast.packedGroup 6 0x34a403f8021016602fc5cc8cec95e3160c65d8bad059e00ac2d28d4d03fe2bc40da4b51908e2d442d28003223526de15c82c519da33c417391048b0733fc2378585042247fa237c73f1cca33fc2c18ced136e33c42378cbb238637845d686c90ae30b1c993446f8b0633b44db8cf11cca33fc5ab846f058a0af44148bad1b6e19945f689710ae237346ff843d1c0d2d5e2c18ced136e33c4732873f17ca37345ab882917da4ca45d64bed8e7e16ec26286cd24e92f9673285670ad645fc6fa842b1bed2d5e2c18ced1c324a5c4db8cf10056080c2d481b50f2e1dec05b8495269126d624e867e8b07399467f805300061d0c0bf817b0e7e0684145858319e20bec0f081e303ca084465d91230b520aac4ee8df507a226d45d68b57016a00ac0da87910f2e1dec5f292970cba341a5ccc9dd1bea0f4403f8b9897cb331c24693489733466c0d0883f052a17946384b5793ba37d467f8211197635342b285690ace20a463e9297173225c46ff84ff16be44a45ab4b99849236da4daccf10e7e19bc99445839cca33fc6f68213246e160c4da8cbb1bc22eb415d8cff1bc22eb42d28cff0cb22fb48cd88611a2926d62c1802b056e000c4da4b5183fe35324dacdf71a9a20ae2d481ff248a26d40da45838e8605fc8918df70b062774703842f1be9000e2e185cb0b92000c0308c311cca34dc8e18829173220ac67682b905622eb46db814901d61314202482b8b86172c2e480611862399469b91c3173220a400189b719e22d4465082bd175a13142618db70cca2f944158571087a394a4dbce65136d34de2e585c900c230c400185c319fe11bc5cc821123fe37842c48bad058e0b3415d8cf11a6e33b2237c2b7058633b42378cf09bc30844962406180c236860bf816d016134de3a1817f19fe36dc17382a30542005c1a7912303c533b62b4856b19d9328600185c9238620a45cc82ab057a361487b8db696a3000c16282c716a1318610791ae989308140da4c3d975a331c94b4bed85b20b9c6c280b505252d468e18b98936f33fc237c21300a62b5a001c5cb0b92000c6d08bac800711bc00185c90b9615f42c085c30ad2159c4db929707b645d463e8cc70972198c6248be5091600b4059801707be47c48ce87e5021633fc61e8d85233632824dbc46f000617242e585c30aca15a44db8c6117da20a42628b5309d62d425f6c46502f605d4067810b1862100c67f8ded05ce03345f64caf8d160e82630c9b70b7611bc00185c90b96170c6578c3118c22e648e18043223a083c05b802503ca33fc06f92930eda1dda630c5cb0b9230c4237857d004e08140da87970ef61dc4033800718c132be00185c90b9616042e1840319fe37b4109805315ae0b648d78d85173202e414987b10ef63186630802b01bd32866578dec97db0f543a1817f021630c4201803719fe06941098053246e008403f9122936f11bc2be858117ca26dc5f684c3189202dc01691f107be1f943f688130efa11b407084ed0262328267acdb71d6a33d2650c5650ace0014345855697db26dc5f28465000613240678bec936f2f942378003136e2fb66f0922f1ca526de2be85810aca02dc01691f107be1f94409846d09d62d4a247c14b0aa511be2e485cb091a123c5d68cc708de4a5c2488be4891f17242e58493094212a494b882b1a6220a2237c48d0b92172c6639297091e343c41540038b92172c8d692970006123c248849310562f946878bac8007172c2e491ad252e33c44db91c31732080c41486c10e7e1b342be85810aca159c69b8be51ad62fb495e8bad1c3e218443488130f3206d4001846f09fe20ac0a58ca0a57b13141134d37805e34da8d6c9b723862e6441485cb0b9233c4360857d0b0231f46b48cc3175a2f94246802f243133b66c28eb519d926de2e485cb19e2043439f86cd0d8215a44f785670ad626dc8d652978ad215ac6848eb51bf5387e2be85811c3d4a4e8ce804500cd30c62b4856b187a3ad4618522f8ace15ac21991ada2fe2fb26d0c66f0e7e4b9a678c5690ad6368475a8cf08b07159c96d8829007237845a481cb0e7205d48d68071175a16948e185690ad648bc75a8cbb1bea3614694819b07a219642f585830ec635349228df6a45f01c48e18bad0e7e327c67682b925cd46de102930a9bc32d240e58829238601c42e185cb0b922e645d68de119fe33b48ce804500aa339c618802722b24c2a6f0c03900e21ce42b481750ad63ad46f091ad8be601fc11c934506bd37862e48d290b9208f46a64b4990522d2417391050b2237846f6c21323a137862b585691b9f3ad42054da9839a34ae88b876a99cf07b41028c3096932d2441481cb24fa02fc39c81750072039c0a5814906c21c841528c958b2e162430c4b998ad215ac67341cb9052470c2b381cb25b61fac6e78cc1196e10c46684b498e8605fc13945718e7e2e620e5c82900e21cfc5a481cb1b9e15c46d482ab057a36346df866517331b348d945718fd6373c6f0802f18fa38c42d485b509220f7c3f291170ae21c5c6b1823d173234ba2b8cdcf10561ce40ba8dbf056236343c590ff06c20b6417385f300fe08dc8d68d0c83972d2403885a91052159c63092db192a37b45f68dd3005e125c1ef87e50fce445c3b191b7245e15c46dc81ed0562361c12190ff1a560b642f9807f039608da917c56725b6)))) (q (q (q (ReplayFast.packedGroup 6 0x45608e81148327064c8d5487584f621d21b6c4b506d9329e07f8ca697e30e045f8490583f22412438c379255d045e0c38116879b0f3443847e38eba1f8a37dc0cf0df5353625e92d89a6f02848ae4d138ace443a4a0c9411a2534a6124823d200d22f613c82771179348e0d481a71a3f0e6468bc3a102460d8a68ac03d23e5343673881fb041239e2684c4a707bd341e2d783de9a0b14242134d01969e08ca01fc03f265d33fe89580ee99f71ad492d4ce98a8a33a267ac6a105c133c62a0918899db01fc03d912299d311c46634ce58eb218149509266998f049428b4cc38e7a1cdc336886e994f075c17e4ca1840e08349524b3d831e02740c041cd8b960732529ca53056e0b3c84c4a539e020ae4771495792ae42741678ee492af0ae415b8f06914315ac0508180913f227c450859e929325242758956948315742b08c0292df25bc06b8a52938f29046508b3d01a6271a650c0db01aa269a520c967144e035c5204c8786ce0dac5154b8f971e27ec5c784e718050b5614682d49903194410d862703c531f6675865298e318b42cf4c3d8e6e1fea1d1c75d07452ffe303874d0c912fc6142920697db1cdc38e4be582362f560c3813a93bb388c4ee8d3897a319641494a55859e0aec65449f593ea335c0218d6b1a1e2f4452a8e0f085a389252accd71a1e1fac5e88d6b0aca15a40b681750ace13545ea8e0d09fe2fec29884350a5e29547158bff0e2e05425eac7430aca15a42b5856f17a611743288c0097a335ac7188e1309aa1d0c2b285690ad6389c2218bd308c219445ea4bcd805e32025ccce5507bd2d86331848a96af19943494b51805644ec0da40e1a36203825a4cccb03fe357a578c2c30369293e5278ca9059235ea527c2b7056632c24a0c94113eb010c4f3c3e9080925066b58d0100861cfc4fa8d0d1a1e1b1c4a089e7150239824facd6b13ea34024f3c4b313ce135468449f5885a34124dbc0b50cb2487497a49418d76346a241c2e715ae1644578446f88ba2aa220bc41708cf119c25384a91be1119e24a8417091a331c2538dda882f105c2468589090616dc4fa84951c1e38942178e3a882f123487c4227804a4c5a021c0430b4e2d5c2d084671a46164a021c4670b2648d4233859319d611bc2b58569082e3ad45ab83cd008612341138c3110e21f9c3b18003190e33a2021c4670b2638a40218417844e1022021c4670b26089c20b80430819105e2338593082e2eb42de8227090b442c2064417890a4a5c23385932386127424292970ad615a475a82271862105c1058ce8890b15a42b38484882f0f4c35d83d7136e19bc2b585691d6a1cfc36380030bbe15ac5e8856717e225041138c310006211c427883f2376105c4388d0113ea2d5a2c9c5690ad6329a233c467175a164c1138c31004e16a4125846f149e31248db82cf058a33b45a48cf0949f119c5d68227186208142d480030f261d8c88d446f8ad215ac6c744678b262e6494b83d3044e30c401382050b52000c233882916a2072c23784c516ae21c43f687e70ee61d8c6438d9100c9164e2b4856b1a9a3ad4674446f88ce089c618820510522d440e581ab0ad215ac2378eb50fd61022237c7430c9a086c68b863f1569119e2378227186208142c992ed19e22e6494b83d3004e16a40d5819b000615942b485670ad6042c89c92cd19da0b243328a4f1d6a086c4c1897d130a260427484670bbe211c41f85e5082e2d82527ca4f19fe353417382a1069e08f46944b99844e30c401382050ad2159c1ed917519da2e645d68cc718fa12349838828973315a42b383db22ea33b41138c31040a4c2c3ca885325ea089c61882050ad2159c1ed917519da4c2c3ca8853057219642d48b5125a52d8692e8d0096af15a42b58bcc96a320a42b285690ace15ac2468cc3252e2d4475a8b571b9a125c2478dfe96af20a42468cc3252e1fac5ab4b5190521234661929716a22d5e2498bac96a320a42468cc3252e15942b38b5119f6125c2478d0c96a312341f84593816e02d42c992970cd633b2527c5690ad633d22c1c2050b520b0c976800722ad11be24684a9092a30f2113c5831bee160c2378db71a9a33fc1138de1049232ea237c5831a9a190c3a1865119fe089c237858f0ace378465d81ff149e20a463e897124ba4a5c6ff8df509fe2b145b081d9042643fc67882ab19d9293e2c1822719fe378465d8d4d00a611bc2c8874702fe00ac52782b7058633b467882e704262bc6150834f04e1293e001882a8b2715a42b380b3016e122c94b45838ad215ac75a8d050b06190c67445838ad615a475a8593193e100c67d85831052129c2d3802d07be1f9c3b1846f0b0a000c2ee81e523fd164e2b585691d6a100c67d85831052129c2d3802d07be1f9c3b18d050006491467445838ad615a475a8d05080633ec11380cf039610e468b422788de16542c9858f000615a439f856b175a16944db85831d6a100c02a86c719f61aec252822715e2033c8e18a4f193e33b401782b924312bc65d684a5136e15a42b38829099a00b48ba9219057633b2527c3cd238620a464f8033017e49740cd802f004234041ef807f0fca347c67249b78ad2159c32b8659252e45d467645838b0632ec0cd8cff00a62eb42d2846f0b2a164c2c8858f00062d4457888290066293c4db925d252e37d41e9883f0bd6) (ReplayFast.packedGroup 6 0xf840c786c7012201fc94b929315a110f621e8f871efa10c47cb5297a52e082c94ed29d1f3545d68ba8aa304f229ba73cc05f03bd39a673481f31cf1455e02d9156a55f00f404852a59d7218fc75d529d84823cca7b1c0a31ec51e6e2e58d950f36177294bce7b1cd709047354e7d98c639f2879c757031243ca94acf8d04823cc2949d26313f213bc4f1526389ea13cc5f94f8396ce13d44d9426d82e23e0c13642a586a20a92930d26102ee498a930c7450e861cf40c0926105fd4a165e082791639499e5a1827915c5496e591899f247713d458e5175850209dc57e4f0589ea001202cc6350e8a1d0c2008059002a45d277fc4f515f53bf677f8efc9b5336a40324eff8c8619047824efd9dfe18fc77e522f81ae19dc16b52238e7a1b3290ec7450e7a492c01082ff018e228290cc1e30016016c89488a0a40f0d3c6ee51b785763c3a530c5870b0a29828bac05d169e4514136515785da0782896c6890675051e2c48146a25301f40a28090a1ef44a432090f6a25345d47cd50f78c7e3e2a879d29d25720eea37cc1970b0e16148c186f89f070d540438b4e9ef31d143a182a305420d4406181809eef05340754f6380fe09b2730c3910549393e2e585dc9a5716fc2064c0f8e8a1d0c0a4912e94c3461437c475fa3aa0192399c03500ea06e237fc73703a2099c0a3871d029e0e5c04886f5803201f4607414784ce1cdc3a1873d07320e8409181470dea220a37cc1b10c6d1bd68ab83628d73104487346458e7a1b1a0dbc1b70c8a093435c443d887a3de421a8f76887b10cc21e8f828d733dc42df824d217a10e48634645836e43443af86ff078a1cdc38f858b0e8a1d0c87990b705820ed43228a61168e08fc13d8377071a40847308b31144e01fc133818f04d2048c10f818106be030c34d4645a16e0ed439e86c921e6393c72883c50e6e1c7c2c3861d047e408403f8e73046e3f7c31a81ef15322a9c5528aa30df21bd435c873308ba19123afc5bd1f351bfe0db90d10dfe3e6c39b871f0b0e085411f8a6120420a1403f823704d2468c3af8b47070e4004524475f871a0e248008a268dff1cdc38f81b721a2162c2c3823f231e3e7c79a807f1bba08dc31a826914c208fc79a807f0e8a1cdc3a1828505063d8c9048123225a2a9c54c835f1f0e023c0c786ff082206047cb8a9f0202146c2a284868c8b216432241b78b0e34ac0db863f049a09043af85bd1eb63ca403f8209046e099c10c91288ebf06dc69587370e3e1cf4364863f078a1d7c87b91b706360c644ff51b7800a0c9c4d950f7978e2d0c19089ce8ebf1d7c120824d0b0e3fe403f90f7046d46c65e48bc70cea2d0a3afc73d0d9218fc1e2875f0412329e5518ad1064e261a3afc241049a18fc7fc8e731f7e07cc88741b79a560f142c381b70b7a3dcc7b3823f04120ed479a807f046e099c10c9175154506de69583c50e7a1b240db8f731ece3e7c11f8209076a1af479a8aa5178e086413391ac836f1cf436487370e3e0f140db823f0ebe2984142827b194e398487bc2671fff01d410f4e6195b60e245804ca79ffe408c16093268ebf06dc11f87370e3e0f143af8b6f041239847398ffe8ebf1cdc38f83c5050a0a0c87b41b78e7a1b241e2858b0b121cdc86a90a50d7a082489c81b7000a0abc16390951dea02fc3af82a3194e00840958361045646b45e38279164546b6142827b15fd44e656882851549441613386369cc307cc1048fc49a57161c695824d04823984794807f046e18d48968f6d085e3dba730cd2b220a161c39b85bf042a06dc730913b00fe024411b9121813e40060c780b09cc309041268587200210e473050019bba4002783c215081934ae88285871a5616f47b9823f1e6a01fc11b82671d4b01d410d4d2ba20a162c2c387370e861c7c6958f730b8208fc01e8f351bba01fc7838091043602b434d80af02464a1c061835e9a570c041078215235a16fc0f2873722422984321827b21b63a946958fd6a24306dc2df81e50b0e42fc89091391d4146b62c38e61042a16fc0f283010b0e190c53090bf22423a846ee900b04b234aa730cddd1cc145d63218f8c9e0f1cdc01e8f07227544e689c913aa2af030c151513b86c24a140958090a27301fc11b82571a5544168c791050c7e44a40f9824d04823c4c7398f28a2531cdc887871f049a16ec7b484391edd44168c785870e6e3dcc89c9129047e441479a871f00fe16ec11b8f7d0c6a10ac8968f86a2733dcc0f98f211ce608fc79a5129a31e3e32695c029008e36546958064a20b463c8828f72a21f182c569510594c20a147b1920921ef2a9c1c48a76a13b1aec2f15007a3360a525b7cad307062a8a530ca6107120e0c1c68a2d24122d0a530cb6f070e0dec5309209179139ce2c385851ce53d8e14291a3154e0e345024bd1816a2f42783c26724f53b96023930e9ce7099c0ef8015046d0a9e2c4858505ce2b5c00b82a69cc33984126823f203139868648241200d115602c8454910b05c4442439d87a60e72729c7370ca138ee0d4923a9c3f168c9ab476785721d9a707c5231ce5381e01591389bff0b0c8ab4df58e9a4a52683c3771ec521ee960887a90f30aec43c4be5894a341a5c7c9b9171d14962928be4989316a46244af180562bc26e6c5a7244526de15d89b69b23168c9ac4d8f87524be2222c0990889)) (q (ReplayFast.packedGroup 6 0x82c0ff8e749fef05bc17f4ee781ea33d2766caa509ea25ea75cc18706ea469a751c5190a2604a48ed4e979f1607f475148878a62221a636c75d110f45bc3f1480192ae3ae23d4cecd047a3af237fc0590b6e10320d9c0d3027901662c681b300ea01620a3c6ff04f60a144c94059828e163402c823d049609240d981e50356162410d81c10f52027c13381d1110e402c810802700d61dcc3b688510f26312440081951ef2303c6364801849606ac10d823d04ce40840e8822103ca168419d88010d6e178a3d4c58d00b206ac0d9821b0442051c11e824b0b0e39cc93d90212032190c37fc9cf04f2267a37cc26d0301051e2c68059047a092c12481b3035601d410d81c10df2027c13388872016051c0ca8c0f0f51051e2c68059049606ac0d98075043608f437c82670492402c0e882210b12051c37f85c08df3163402c81ab036601d410d82210df208f412585870b0a18dc739927b20424064321840d08164a1427883e107ea2fa62758be89d0701243af9346981f00e46074e738b0e161431b819507920cbc3a292189ccf14d43854dff818e06024dec9bd0fb136a608182fc98db209c76548879d12099c7414827856e3fda400c21b04ce406432190208f53042c76546b98b9a31b2152c0c7054911060c2838510d5076e41387d8836701642c2824b047a076c0d981e703fa221c2208ce5261d11062c3858524f648dc7d241b383b646640ed81950792016411e824b0b0e16144008acb036618dc93d80a10d7200c480c84410122020480a84530856100c80744419d4e053c569852f203906ce0ca83c9241a0ecc11e824b0b0e161439b82570c6a0a248b08aab14fe1ea40d9877119ca283c98580391dce11049878da88883283c6ee8355072211042ac92990aad36a67448ecb01a601aa672c195079202340a293089003076c02c823d0496161c13d880124f629b42309018900306541e485850d7200c49879129011a4c2235cc19514c1076e8a781da8883146456285290d71076e532805903b636a42208801050206b45a148879d1239cc741480180b229940ed8da9088218d41248aa315562b2c507818d0eba14c422d857323fa20cc3c0813d058629fa220c635049609240d585870e6e0a141418887154228143ac818722c214c42b988330f022004292813b08822a7c08983dd0a321704337871919ca2a9a6d4ca650c6a08f412582490b42402c739807f1f92079c6d48aab15960244018803908b63a8477a91fd008e37fa6d4d0c9110f0a1498641db94ca027c31a8059047a092c124858b0b0e16143a287370e86063c046808f023e458444381db253a05140a781810a324bfc6d48e6703f6079c7e24e6795562b2c22d92ec9b530a141418aa1153225ec5538a9f08be4ae2443c08f031e027c12b858b0b12161c39b8743201639cc6ee8fc9250e048c0f3835f0186221c022805d00a2430c75085cd004e36a2631c1ab18c6399c15b8e96a61f06541e4920d00624c2e048912900fe220c1e35309832a483404f888325554a7604f858b0b0a1d143a1818f011a023c0a283930302047c97f8b4e827b04f40a9813e96e321fc5b841db813e162c0c7808d011e0cdc08fc7450e86444c9438181169e047c0ed8020a52f152c34a48838e6e1d0c39e91571105427e43b8704911314cc08b88891be93b9e77382cf056e408c903909e9dcf3c2476582b91bba0d3c77351398a66045c8c3813e9ebf304c4ff8d2b89d6301a02cc05900ea34aa1a2c1270d3506de89c8285261101661a2920d036e0d14695918f0062162c2c38a65015a02bc87b80591ebe0f1c1368ddd24c244e40f7c20903de3c7a7afd0f71ce64a74104930a80b3095c018858b0b4216143a287431ece3d941208f271ce601fc1368f11030207cc2e5810100b23d7c2ee804d108e445c0e64d2b868a48341a292971a560882880d101215e18fc856530d9532117c550530b930e2a8c18c8a7ea6132a144bd830714ed4a5e8c78a65013e43dc94b53079556116c56553058652273a97fc05b03c144e64c38aa3061a2a2a896d13905020a0c5e34345a25a01d41a25175a2ea3df297ccb8f17f14bbe0a182fe82430484095839e97f34a4c5fc52ed930e2b4c8878acb158a4ae60c58e0ea497261c56884ed157946364c38ab509e22b2a1a2c1b7225a4b7c2c585870b0a1d1439b918d07820d1431b9237014200c493d806f24960cf490e807d011a0204450845305d2100c1b185c125720e7a925c0310782028496f85890e7a0cc43638f790b761a24202844922521cdc1b1839f029e10f21a2c3c10b161d143a1809f00620d1419e92e703020bb47b1924aa5cf00c489443458062027c31a83c10b1616143a287370e861cf419886c710f616ec13683c7080a060403f8101068946360db912d14ca01cc04f86350b161d143a180af231a0cfc894818105da3d8c889518d815e01bc039858b0b0a1d1439e86c70b761a2420283a1068a02348c652df842a44428bac2411e5529968ba828504f60a0c532512d9a5643dc96f4147a25a051a96fc6f90e7a10342dd83e10d8e4a4c4ff92d997f213c460952d39782116c5d446ff87ca1bfa966c12f06c54b1e01e9128a57b13d456852b98e3210f28fec73715462b2c3f1875d031a1f7c41c85730a3a14b42978ab523fa2b4a94bc6f90e7a103405885bb07ca) (ReplayFast.packedGroup 6 0x8da400c801099e016431586530b6e183c7cc8a7304f209dc5534a7396020a045394801a29e016439e901f1612133c02c86290c56194c2dc860f25f2200413b8acf08b62aba400c801159e13d456a52f9a41a0cbc97c4807822a201c22252ed8a3605bc2704adf84962b7a584c4cf00b2453c314862b0ca6183c5848b2108b64bb49568b2109ea2c9a976c6530c1e18ac4008a728cf7035c06a8a14899f453c26746738ce62c4433d800495bf406411e8f8c8ce719d43398ade9eff1a7c13c845b13891a7e22d8994899f0164315869f099e4bb490e44cf80b23dfc90680590c56133c19786530b724be603a8c80899f1a7c02c862b099e2b764c282771339133e02c91a30d3e18a432985ff0b6a2b7413b898912fa116c29789750cea133c875814f12c12b76314862b12e62b744ca469f80b21cf480f869e9903320494e800b002a4aee0c780908d3f1a7c02c862b25764bb484fd2f904ee427a97ccafb050229b295dc69f00b24aec976c6530b6e3e6295dc0590c5613d47ea52a187060c9c435469f80b21cf434f901f8ca640462da86c695bb116c400469fa41a065402c862b15ba1a7c13b9011254229f2808c05915ba1a7c13b920d032a18ac95091a306ca18ac2c38acd0e9619d432985b50b6e3a945068eb7046a2a4c112901b202210dc0a7901e8d3f18ac570862b0c522c0c2b18b1f0e96483418091a306ca06542c2861d0e7a19d43058ea51102287c1978eb701a229b457981ad0db21c1443e88770f724aec169869f051629445894add80b22b7413b8f0523460d940ca920d0c5218ac95092b989ea062c556845b245a1b6454b8eb70dfe2842950c32f0ca616e403a929d816202746404add80b218ac31491a306ca498c56e845b0ca616dc7cc862b1002298a931c18b09ea2c1c22d922d0db22bdc75b86ff1445495e4ce8279139948a6208901491031bc458f88810e9619d475b8ea5143d487690e828104ee264a90ec97304f225ea84fc27915413f567ea828104ee2bfa7eaca7104f22a927c1c321064e29da400c6530b7218ac2c28f19246e2002740c1ff03ce3a0278ccf191f053e6603a840c9f073e2c0f38fd481a348dc0684f1983fe07cc78c4f1f841607c40fe8f1e9d1308f47444e678e9619cc7334f7f8c8a16d43294f798a8e48a2766c72506993a96069864e8e17034c385488186422bac5798e7301ea33d43e18b210c161b64440874b1d9939ce575828d15e51c2e1c3874b0cea193e305853b027a193c3854c638602088237fc0d30dfd294608182fe900316e473a46ff871644e2267c7550cea39f2135c6a1100103664cf8277130d016637f80590b72483426780d91ce63a9206cc5890dfe06541e4920d099e0cbc04f8f7904d6294402c85b5257227fc0f289b30b6e16e42d080750436099c607861712ae318c75380d912d9133e02c85b50e7a1bfc906826b14a24c244d98987035a16d426789ff032a0f242dc86171d4e1c6c4b68f7f033227e27bfc5311f2a1aec7cc4f558506351e13d897294a31bfc6a3819514a1036635d87a901b2036c03587730fda0f7c7bf823d202122261c388889cfb14cc08b838b2541351e37f8d470dfe06541e4826b050639f475383911ea92d3e7b18b4e9eab26144b089791d7311842988759030e479c75c4e7d8c2e0162444c6751111351e8d5929d00b1298635083a70c3a3adc7538b9f182a0a3436c874b24ae33d2400c6d92576427a3d5c3a71a8d133e39e83310d910a2695e8aca84d71bfc02c819507924a7473e86ff00b216d41358b6705124c2c95c8f04851348341988f83000909ae73e86ff032a0f2490683b300b216dc2dc85b50b12168426781e5065e01d410d8e7304ce09ac607861704ae3de41ca871b05121eac42889570bc6134440044cf8dfe483402c85b50e7a4c2473e86ff032a0f2490680590b6e16d42c6858b0b12161c2c287450e6e1d0c19886170e363d5431b80a114c201bc0399237181e487489480190102060428c81030916133c97c4f55813e016437f81950792185c38d8391072a48341988e7d0b6e16e42da858724c6303c6ee84d1078e0b9c6318f5515a213cc55a52638e8a1d0c039912f09a2498c96c4f55841607f49764e7d8dfe06547aa8a5180ea2982400c4f314a2034c73e880094a313d45284f5580b216d439e86c71ea9255e4ab92ed90024bb47ce4a5394a63e3c75982bb1ea53d5637f81950792483402c85b70b7216d42c385850e8a1d0c19e8617072a1c6c7aa8637014229840398c0f2252060408182e909a24c4498b896f1002190c5298eb2a62f13440de5311850609ec5314f558dfe3d548c2530d89d62afa73ec6bb0f512dce02483f316e60192631cc631cf93d5602c86ff032a0f2430b83950b0a4c3a576c277163a2b8c5768af5144206b414685311ea94c2e02c85b50e7a1bfc90693098d8e0cf2976c2bb059e3d5a95cc73d066a1b2294ec6170e360662766c6750e0925be069896e8dff4ae437f929d1d9a0a044c352b9a53a3b344e7529da29e01642da873d0d8e4a7437f8ecd050244b427a8acaa53b1bfc7668059229e16d439e86c7178213d4896529989ea2f0290cc327061a2e228fec18f1141210e42183489d9b0a1437f80590b6a1cf48a786c705063b3455051a7867608628b7c5490ae93a5e07e84888dff01d437f4e759d2e))) (q (q (ReplayFast.packedGroup 6 0x3ac33d8f088243047c13d82851dfe09ec141819507920d9427a8a6d164231c44408ae0823f18ac090826d023e10fc4e789f9050249544c3443f823e09b40908283050a25ec92a89cc823f453c21f811f04da04843158059178218ac60983270eae062497c862b12aa472c29292b526520d941dd87df0f0e4c9c99b8bed14b214742a1813b02363022292c62b252510fe8a7843e88e713cc5d8443f823e09b4090862b00b2304c4aa8953182a2f048e5838305020c9c565929300ea13b46008adf170a43cc0e0833b043d047e08f843f032e21cc02c862b023e10fc9938285050609b40cb809f24aa460c2a68a05153601cc67f80d51df910fe97c811f050a09b4090862b0c6a01644968ba72396343423992b5266e4ca45f68a4306ca14742a18183177a046c208860908ba04ec401843e88e70a14136812112b1047e142826d02420164292811f0a9609b414287ff08e62f2a3ffc52500b204841368283050a047c31593350c5e18d4303925519e22a648b08a9f08ba1044871411fa5f218d439b8bc3125a2e9c5e287532396181c4ac845d264a2ef436b8527082218d45d38563125a063c97c809f0c3a023c046811f16f20e9c35088410ffe10fa4accbc3107713cc5d74525850a0a0c136812100b24be48a7862b266a1cf4521892d15422f141c691cb0c0e2f0c5a083a1064213b48528bb726460cea239c4f3176909b613681210c5611cc8a789f888e704841368283229e2d544c2426d84da11cc3158121229e304a028c051020911ce090826d08e6064c97c809f241200140c8917906023adc75382830c3a2b344ac8c17174220ec3a686d9170e496488f8c0288e7453c1368005050604845668a5b01a618ac02c9327032a0f2404f805900ea4c648da8c0f0a4909b613684730242064c31586330c6a2f742b1888f180e2e12447cb67032245e418080f514c111ce319847324aa291a239c19507924be413681210c56016439b873d12aa472c447839109da300467292b515be11cc4ae4ce58c5609b4949488f824218ac1368b6714b206541e48365182a1d2c4474c0d8a920662136d20d04da4d843198c0798e23392136d20d26c204843198c7104da291e987918284db31c40ca83c906ca4be404f82830c56016446691cb148e09b456f8bf989da2aea136c62b251a0a0c53e80d300b246443a2874301d62acc33b84ed1576040c0c0826d04ce4a9438b87a8948f4a341418a7d0ea62b3c447c6751d49149613392a4824318ac39e888f013e291c29289ff0242273c140898700ea4d7405847e389d227b2292ca47013e18ac317863300b21cf409084f5178e44b403a8eed243200142b6837b0fc61f7c3c380b102ce063c52f852509e230345fc84eb24e6301a776d3171a55220e1208f288243223c3198195241a0f248c2807500de01cc19e81211d4e4c3a090c09f0b3a166c31786330242220c1e392611bb92ece0c5922d0dfe1b6452f8eb7174904862ce859b04da0484133811f00421b541cf4a4785060a149af8a4713122d544e84a47a6be0a14315862f0c66016439e9363225a4d9c4d29369050a4d8c9af873d00b218cc317888f0c5644b49b38075013e0cec5d99001148d2ece002912d00ea0a1402c80d309e22ecc3439329265e088438d8b631dd94da6142936326be1cf402c86330c5e223c315912d0c6a2eac9b3845f17964cd43038bcb03161cdc19d89a5000a13c41c48bb31c1e42945df932507414d9e98b84eb17754a969529365849608f47655363a41a223c9af936326c1479e0c5853123ce06ca9b1c28318e213c42758ab715be2afa9afd35f09ea4d8c19d8283050a25ec03a8059236a08829b1d35f241a4d865aa833c906b061c2b9883510661efc3c082e302b22f52992c54526494d7e1428283111e18bc31980590e7a13d49af897b262e13a44e4535f98e213bc274897f15be26029aec1670ada13a4949934713d9257633684dd01fa0a7a447c88f00b24be48e583d507ae01d4204488f8c56016497c91cb111e257414188d4911f18ac27a888e91530cf48bc488f91520a0c447535980ea4d6432953538e2e1a6294ed1b52539459e0c2837d077518de2c885970c6d330e02c862526a5141e208811d0db6459c28384650516330a9adc54322854d66540840ca6af11f468940ff85f60be407f81dea6a71864329534d825608da9a5c17701614d26081847305fe39e41cd53438e6e1cf414c934305fd4d1e23984dc81e305bc078439d83420e7288fc7450e86023c0a2808d223d4d0e0b78362a6831a2c36353378e6e153c343871c8af314f42bc53358bda184a999c5f724f54ca639b9328a65f4c9c5f6487187ba102209cc87106f2046409c53298e3e4c9e2f6861498e30cbc906401d8c6231c2009c013003a024267fc7450e8633fa776ceef0c7e3bb2992c477198d4c8e0e881031cee19ac17f531b88ee19b298cd1b504354c5e0e8930aa6230f6c1eb84d8a617040c17f8e771aab06a41ed866b0b3d20ee1978d5503a220ea984c3370d954be60d381a5078d4a56145866ca03f198c34b4e9788e61362686c62b0c5e2c2602c861495bf11cc73b42079a1a081c738488795be4a52400c18d06fa221a267d14f163d016602c86531002133c02c862b0b72183c4d1827904ee274c97c898a96030c640024aaf89be3a5c26c4a738106) (ReplayFast.packedGroup 6 0x3adc21f8a95221e149411286930d2a053c80e93250a4e2b120c9c013022a09dc0908ad115a619d41c4874b1d4a283a09bc013022a09e4090811f026e2f1c933819304da152c94c426d88e62f1a0c9cbc907122f1c3a591b11d4a291209bc19507920d94009812105a2306400291311826455493c8bb28027045413b811f0c5209b400981371faa468c753836515aa00140c992b9159904de009826d0c4a18a408a827900b21cdc6618ea70a9a24c45d5892f178621bc9ac854f264a108486f8bbe802709b4314811504ee047c02c83bb00263f545088aad241a468c002833d06ca034c37f916f07222b3454b85310366116c11281190efe04dc3e58ecc8dff234c46a886f0c4e1cf48a7839f159a0a642759349157d004e1dd811f00b2004a339d28b03c515e63128618877709b4312811504ee047c02c800501d625bc66193591faa284455b9191234649ec1c88a97044a3aa41258ecb0e3614dc764426d823e045466183bb0a9a09b42bc8ea7031e016403a91b50162086c1108f99011e05c40bb81a521fa0f54958886f01c611ec06645798a9e3a9c312862904f209dc02c8737117a2a6445f909f10de4c9421090df153d0eee661826d22de0b4408f80590776004e3148075236a086c6408013034a21bc56f8dce86430c8453b4507899e1c6c44344cf9a523dbc11f8f30877713d484f426d85a2453c08a827909ea20ea08ac121023e0454591826d14420eec75384f50a9a4a121ddc11f022a048402c932704da28845918b250c160eec0798eb7087e2b8c33a92970a490eee3058afd03120e0c95087d910ca399c58784f50a964a12136c121023e0454591826d164a0eec2678c0d01e5133e27a916f25090eee08a8121023e2c8c2798b0e84db048408f811516461c2c5714115823e016439b86290c4a0eec8d183650ce623bc4768b0710de09b475383911446001457b818301a6046409a877f0f96209408a8b110d0e141c58c85430f81045629b8115163213c458f853f0ae909b633983bb23460d943128629023e016459386190c16133c511800504da498c2a58b1e899f19cc08f8b27099e060c2bc467385a20eee08f805919860eec57f84cf11de23b44378629160e18943398a2309d613c458a8b1126ae153c58c842121bd19ce3148b0708b61d740c483810a6215cc4198781036600121ddccc30c52047c02c87370dfe1da43ab8189064e13d43d483bb0ce61f7c3eb916f0faa1f2c4738b0311d2287c437854f264a1a1c58b87210a0e0e4c57947a986f628542a68ae08ce70c9c0c4875707761f6c3dc87a90a9a19ca3d4c6250c52286450f8a1b0aea49ec29f8421143a104450a80d7245e03ac11e8ec48ed31bfc50b84f50a9a2bea37fc05903061da43ab832707020eec3ef878709ea1ea48b788e711d221bc1c086250c521cdc37f851d0a522c5c3e0c47723c6200a3d4d14f0ce51da627a914f15f515e63148b0708b615e237fc1b315c115e637f80048a4b016429242d1a33203ce08f805905a209dc3c1819509ea03cc53e826398e21ea2079c4f5023e15e490681950f060b4402c87c123460e441b286291d4e09dc1d4861d0e7a31c45548a0d1526158c04c818301a6089408c81350efe1e8c3e58263068e0a2c3b481c101e60bfa3c1c5791d4e0b4413b8121241a468c1808365072213d45658a5916ce2e7c638822502322e141468ee725520d1a2bcc783023e0b4427a920d032a01642bc87c1867a1ea603a929c8af3468c314862504ee016439b8c71232229f45678aa91192233433a886f0f523adc21f8a93044a15e4992861908422b0c30592288af329f455986950af11ea6567874b14fa19d41b28ea514191e0e27a82d104ee048408f8059266a2b2c0ca8c7107922e141b28b670f063adc447843f173e089494d8d348f07048460a86750e963a9452c457981ae05243d442d18af23a9c08f84f5143e2b840c18321070e034c1688aeb01ea468c1c88af31ce604643e042d1823e13d40908b1d0c522c0c2bc8ea7143e2b8406983870642060c02c88e90c4e1894473859f0e6e1cf48d18c7107224644536843f15e606b408c88410d0e04d43c1877f0f721f2c41282d10a0e0a2c98d8b1690832b8458680eb0cee3aa43d482410e2e3aea3ffc7ff1d51200e21285128fff090475d467389e62c322bcc121023e016439b861d0af219cc3ff923b0c5213d447388e91642287c5818aeb10de1d2c75b92090ac61a849928af315c20d943d58b168fff13d4590870b15c119ce02c923b09ea239c474886f09da2b7c5894579823e15e2090d14f050a09ec08f81211dfe2bfa090c121023e09ec8d18ea7072219cc0028a2315ee034c08c84cf0eb2118429881368ce7453c090811f23460e441b2920d06023a9c13d867318e213d45708a1f15e62bac73980d30306046407a87c199ea19ee3e08787026919ce08f828304f613d4536457989e613d45864121823e09ec141863900b21cdc30e9335024229c48d68b27032a0f24303874d06ca001433d8b1f04da152c511853b036615e43c38b71163109b6002811f164e2c44339869501ae09b40a48f088cf748340028c7115de06541e4836506022c9c3a684f1162219ec511846123cd19ee3a68eb715ee1b6492c8b1519d22c64941910924bd04868a781208a4b408c11e91b51f3d10fe2fb823484db)) (q (ReplayFast.packedGroup 6 0x3ec24b6cf3b03da3eaa323c647077d217642e89e312a7138c4f6485d89e22fa2324c75910ba1922338c9530ce1259e4b3898909d226024b3c4f52619258e2758abc92bb139c55d49598ba2441242fc5a900922222323c85f0c8d20ce8bb885f1065254e78f8e811cd1251e453894709d6254a4aac88d118a13ac4644931816e126c8f841df8ba2077a497c5cb125b07b4597488f83d6223a477d06109523b523d6c039096e1eb2338c6711d2623bc7364671925a19c4786492d840a07ac7da49079d26080c7364291801e0a42477c20503da39fa474c6570d01235613c8a66919b3a5473682451d0922fe83b82451fd522f67f7905104863d2244fc07d0121226e31691730e51223e0238889804e45640da4881889246023b4c1a90ed1189601684b12269091e123862490e73d247f78245210d2116217843920ad210e7f382451e79209679f82451fd1091e1238ff104863d2a239c82508e518967f29053048a3cea239c62508e52106008801b012120ee0c68835831222921dfc75b077d1d9e05a876690671d6c32446478eb6191a0decbeb09d627920c9c1bd1372064c4f04831a3ba4d348d448258c4a06240c2896a900b118493c480186fe20148b347d38a5e15ca3e1c80119e90e961d286a106120a3442287c30fa60d2e67a815982b20d2a402c53b1379013602681ce900714e490d480198ce1ef23f1d0b509863bba3eac37106e629223e8c77d10a104fe069813e8f830b2478047aba15a1aec85847698ed2008237cc7450e861be491081e28f531d74400479f87ea33ea3c5c1430f1613223c1d17902ce0bf23c0c7370e7a4bb23bfc5b50c211da63a28743018637fa1a2c12b0689166e10a821105f90de65218b9106f22f12292d09905623e3a223cf6f21260ae486543519ebe0d443f189f886a313d42768c00868f111c1a883470fc614921a8c44706a234ac2cd4447888e0d1c29284e9139209fc4cc434789ea13b41a3444786a2166c27584468eab173c20047298142114a1b5c36b16862e4c1b88a448e171d543ab8bc08dff117452546f980b6045a34fc47509b918960c681870316259a2a9c4cd0aa5166e4ff89d104fe2682292c9f9139a09fc4ce436786ce0df41bf8a3c8a0f059c9a5447b990e2e8c51b838b166911ce4e681831485111e58a827f17750d1e1a38b12827f0df48b39241027d1116969846108ba2e9a21fc18506fa490c8b343bb8e6e1cf42cd866d08f600821b5c3bb145a0dac59b43bb86fa0d9c51c41178e8a1cdc3a18116873717d4212435198262f0c13f8b1e868f300413f8bb685a319948dc426d8e8a1d0c135c07d23e909a63a2874304ce09a437c42638e8a1d0c21f8a73228909560638351053d04f67448e7a8243027c532411f810e060208bd1e103c50456125900a81b305040484013823e004c08b81151eaa036208ad14f0026047c08b814718e204840ca83c906ca016430e81151d4e0e4421f813d133e26344ce89631322263c3a9855d0d420a343d584ef1336265c2a19265264e1824298909a827b051c753861d04f626ec4d989f912da270c350828d0aba1d5411287ab09de27cc4f1854324ca14c47fa412193fe09ec4d041158026047c08b814718e206541e483650c3a045475b8121133e26344d1899d1322263c3a986750c0e15741354121875209ec4dd89b313f228044e186a1051a15743aa82250db2210a08ac059022e4cd4009811f028e31c40ca83c906ca48341808115027a165c2fb86930242190413d8525131a19d44d14115822a267c4c689a3133a22244b1411584f626ec4d989f9140204544b6413d80b2045c99a8013023e051c0ca927b04da048413d899d22aa117c4ca41218026047c08b8147032a27e48aa845b13b1045e8a7811f0026045c90e91a300b22b748c88121072210fc90e91a307223a9c314813d032a189c06885071e3225cc4b089790a62089480b4121823e004c314811715ba04f490e80592322189430c81211d6e10fc443413d8d3e09dc22d897c8243004c08f8117243a48340908add067a468c3128627243a0654068927b0279064e27489de827b016439e813d073e040c9a182ff035235542cf83d7073504f602c839f268604de274889e8243268413b8988822f047c00981170242189431480590e6e330c8a792571efe04dc03a8653236a49ec110821b099e141c8b0814921fa1c5c7bc8a531352437c4d741378c523dfc3aa8059026e226c44c8993138a269c4b3886f070e061c2988573106220cc4028781088a2f5409e89cb02264d6c4e341378eaa09e44c6896306362002090c9a104f2274208bc059023e065413141158a5e182c3a78187022e39f489c922d10660b3c394879f04aa096441a40f382ca241a009c013022a09dc090811f026e064c5328a7f15a206541e48ea7072203cc1b28a0f152a060c0698225023204d43bf87cb069a1b6c2238ac484db46d444341938026045413c8121026e064c7538bc72532153409b41938026045413c8121032609b40c98137002604540908195079231c43c1839106ca297c5c48ba5000a060c07a822502320a341a387d122aa363c5f14193832645bc09b41938026045413c8121229e064c136d299178d064e8a7801302421e0c96c41378026045413b8121023e016439b9335026e299453f8ad315a206541e486750326) (q (ReplayFast.packedGroup 6 0x324c0168b108fdf11a440a881d16a9118e0a083ef0856118c2d28b11005e00b465f8b6318f5118e2f886150af6458220ccdeb07de05048a787fd0c2a186420c857b0ac6157c2ae916113c22f6220cc6390ac61574231880910221fbc3cc83cb24fa349420c8dd123e600c401d8039187232d433b8c728833158c2af80790bd610623fec5630abe15742f285f10be63744692807908321ff44058b14901f158c2af85610aba2fec1fa8bd88a831694254802b059e2d5440d8823103a1d843cc886316062bc40da92f51b9636740f281ed161d0fbe1f785b70ca615022c5c5630ac2157489b8bd28a83203c0a083ef16f218f42b185610aba15048a78c01138e2f722a0c1410b42161c1f785bf101e2de45c2863d0b1a162c21d842f1a9e35848b98081007a4794597854123ed2cbe2b0855d1802100c5974b85849618f42b1855d0d76212c615846310121d8458184031971212e2b1855d0416118c42585e296f316dc2df85a119b635b432181ff0d762d842f18b71904221325b0cb550942124c2548e471c721eb46494b558ac2157462d4b378ac2157440d8c5a9633172458186bb0ec2304257dc48d096611a471c480f87de16fc66a85b71ca2092c6b343ef8b0e05042b1855d07de2c644078deb085e37448f28dd915f6205440587f308c5203e2dc8cb51bca16842b1855d166e36cc38d86170c72118c407884f1a9207fc84e4b378b7232d41248d48962b2c542314b3584064cfa597c10109b508a62b0855d0d7613dc24684a9092631cc1148dd896330fbc6f283ef1bbe050421d8deb0b7232d42d085610aba1aec25084f7104221346a4864303fe178a58ac6431a910fbe0a08b1507de2c6421b8b20964f204c2344b218872391a58cc5a10b7210dc667802f162315842ae84a50d762c841ef4677859e278a1f7c677162a05042c6858b0b0e16842ad8b2709322c642348023005200b440a87af160610e42158b2f0b72324c7028c271896386c1f78b10965f16342c585870ab630746158c53197232fc02a8b118102458401080bb16212c9e33b8587164e16e466491e5085632fa593c51d0b0e10e42158b16964335f427b4677962a0504215802f0b42158c2ae8b210c8607fc23188111016203c3cc87e7109e20bc1ef86770bc52c866a785a1005e2c642c391e51ab92c5658a8140896f12dc8cb43ef8ac61584022805507de381258cc49916412c5625285a1086e10ac58a8b1916430f7c0dd84689633161c7218e1523ca38d258bce471c36479471c44698abe158432b8468962b00bc66a85b908723942589c0af11412c468b9844b0a1a02bc0c04afb8cae157c2b08afa961f35fc8c98cf895fb02040104afb892611a2406c07f00411fce3208d488283050464c855f0ac21fcc6f7802d086e10e42158e4b1cba38842f891e51c7e02dc24d846b0eca1fa41ef85b319d633823f9c7f3189a050464c880d1c7e13e62b0855d0216125427c8afd103f204c40d480d901a161c2db8e5d087610bc72591e51c4120363f98c4d1cae050464c85610aba2bec01e910b091a042c27c881f101a2c3a3f9ce570806382458187f3101a2bec587c5630aba118a583c8210fe901ee03d80810ff52c0e2b1856125952bc61018af095fb157c2b080b708d52bee3218d7295ef0304010414195ee05047104af795f637bc217842d15f9050657d8def00820f542b0855d0102050457b8e4b087639744168b7707ea0fe404880e30a962c0a57bcafb1bde010457b4afd9cba3704725414195f637bc02083d50ac215740408afd02960504725843b1cba16dc41692db0be22ddc07184bb1a26145c2a586110e6a493426c8b0392860082425c80d10952bf657d8def0082024257dc4370856392c710803915ef052c8f94af38cba0a4a577c7590ae52bae0c68c6c95c306548aa4add8d061a2400e4abf875e1aac3a44a9580b21942533d0fb03c5298635884de84df0d5c93540a38c5644cc051826e94b7199c15040a3814608e2523c6610cbe1d22522c6e306c51a9e35386a50b3d28f6395870494731aa43634a378d520fd442d817708ad271e1fa840a80d71a0c363406980d6000403442e185c2271c10181f71e1928b62e98748944708548d74a1fa56e0084053805304e528760f381fb1f8526f62688b61099112ae255905b210a12c476c47c38b0a4cc2170d041137a3ce20aad05b20f6126c76c415382aa054c3e141598fb61f5c3df87cb02b20b8250dc10319f639dc4ec92ee93eb1cd4363425f84be4802369c9f500e111ee3ad86d307710de623d8378943300946844a1784f6341a4acc5f712b11eb60a587ac942b1ab49a3470b8ea61c2a502c3151dcd27ce3568e9693cb00a45f249e3804e31224f0c6e11ef1277e35a8da893b3175c73c49cb872649da40cc0b7103125260188948938f3ed40f48f48937b07b47d449498a9a0242455c6bf0d8242220dec1bd17e904de09b8949115504de09b88a509da250a09bc4f5026d26e621b842d20ad26be0f68fb691df23bc25284a71dbd26a622282810959267676e9087205e26dc845496f9e3225ba4cdcacd157613b44c2485d90ba2fca4ccd081210a40ac4db8ed8932f014c0ef49958e6e1cf4270816f0a2d25b64b69050932716e488e44ada60e11be230846e895712b476f84ab1da912b625784ad20c125be7a1907503da) (ReplayFast.packedGroup 6 0x216a270c40525c6102a227c3ed089e137c27084d708a2142435886a902fa156c05e8a470a7115062dd84048a73123405e850f0b1a1a5a287c3d9017a13e441144e1889e0fb426f881b09af1cd426b881e89bf05f40bb855b0e920fd4270850f08a1113e1f681770e7a113c26f44f988c616ec23ec47d09f10fe62ad847d07f21d2428584f99642377a1fccc210872309a0a0c7fb02821074314933507f113de29c8b6d100511f621b843b1bd50ffe31883ff08ad0fb605e83ed08ee11f433184c787ea206a23ec73d091a0fd4557446387b216d423143ed87da11de1fa845688d337ac248849f1c72142472343ed817a0fb42dd841d089210121f7c4390fe50fb605e83ef0cc61cf4988862d0c620fb42cf441d817a16d42dd814107f3386c2158dea87df1cf440d84dd089220821f6c48d0022442c92442878e62055c1928286828310bc21c8dd0827316442ca83ff104502f68a780bd02820fb440783ed0c8e202c1f781410ac21574234847707ae0fd41fc83f712862f9c20c84c7099a207c28e85430a8a033c6028a570272106c20e859f08fa19b435384f7180511f62ae8561128602fc0108033081904e62b0855d1286055c37287fb173a1cf400e9295027111de1f6840488d30fb4323880b07de156c2b0855d07b611f4203846912862f9c23c8477003a114422b841d0a2214240b4817d0dce134223ec3db07da191c40580bd07de15842ae83f507ee250c5f384770b3e106c2a043ed8c8e202c1f785610aba0f543fe83ed08fa0fd41fc894317ce11e423b83e30042007420e80a50ff511f61ea85610aba11a44a18be708f211dc1f184b3003a1e0422b841d102111a623e8471127e208a1f6c64707de02f440587fd02820fb423444f78cea2d62234c3d50ac215742058c471c6a13e41fa83f907ee323c4a18be70832130402085150a2e10744f943ed8ac615842ae840324fe380471a8469102a1ebc40e83ed22b613dc2e18d110d7e48dc1098daa8ffb05041f780bd15f5191e2b1855d07de02f4405856117a624dc49c889b0c8e1ff45788bcf02822bee25084a91c8647ac6474af188e20f8c42583fb0832311c71a851309f2130464747fd8c8e226c2b1855d127224dc2b08bd3101602f41f787fd179e11c41f1884b07fa0fec20c8c471c6a13e464791eb0a2e02244f9c12900411ff6323889b0ac6157449c89370ac22f4c40580bd07de0504205849307fa0fec71a847f08fa14242cf841f0042010425087fc8c8f226c2064287850e191a44dc80b017a0fbc44d8de50a8210e496b8e50926b13cc5ef489b8ac6157449c89370ac22f4c20180372216212e23889f3251e136c39a86b102de04042cf841f0a35208e00e845108ae106c0bb8a610b3d20860b78177187a146a40fc1710896146a40dc4db09b205dc39e84569017453c405480f894a3792405c55d0abe158c5ec880f1013028444d84568fdf1144229873d02ee13823c0c45108a61cdc5a245158a26145439b8fc68dcb04bc90546779ba210dc708466b885610b46ef45419c2a10ac6f244b78f02114220cc6e50dd2167a207c6290ff50f9e050845684531cf422484e0817b050405e84390c7a16941f78229085e103c21d84191632372c6f984b307ce00dc20544198b4a2c646fe440f8452050405e84390a8212dc20c840e896f12845784229828202f421c82290a8212dc21d840e8a8315842ae8dd90d76124c40584f6896f08a420cc3ef02821064254849323d6320a20cc1410d7602f431e85a507de2d5440d8821103a204c426886308d2176c2f1858103ca47ac33f8c83059e46bc664440f9c5e124c3f74229817a18f421781410d7610e42d283ef0876103c6e88ddf0a1247942cb8229096e2084639884d0a82178c65a81e52321103e05e843b02821aec31e85a507de00f48858403096620244258d60817b103c20c8a8102820fbc24680bd0a3a47ac2598af116aa100c4048ceb0ced02f60a0848d017a0fbc201881f006e0f545aa881b103a1d844118863160612ec63b92f51b0606a4065866b126a2c3c23892db085a37ca49ac01d08a2115c04088118152008205ec48d07aa0fbc0a08b55103624d4265882300822c1c4088b1107f20fd41fb8afb0b3e1b948a18513017a02240104b11961e458428985150e6a05bc26e493587de0f5401e840b126a2c1c23c847708e22c3c1fc801d00f60082587c5630ac215742ba8bd2960f15d440749358ac6157c57d83f508e224d257dc5610aba15d44a14af1966e208e3b08813160611a46fc481f9bfa2c0c5838b54902317bc2f885128fdf1fbc717480b903e11a233bc48d1036208c409879908d2202c2598c890cee333a405cc830cee3322404c48d18862d54259881b164e31023fec4a91911118e2f8859e8833118c723840f028215842ae86bb094213dc40d87611606381420c8403189510660a085610aba118c72384a10d7613dc207881b102611a471c83ef10461e643b08b031c0a106425d8c930ee6042c33b8cdb228201a220cd10b1c52100c011804119b6312c20c8c9288c7103c1f781410ac215748f58c930d7612a427b881b10461d84409879916062bec702910b1c52100c0118cdb1896106610282cf105d103e20c84630282103c24c8469102a20745b0440f881e10ac70d440f886e103c71c85a51c8e2c5c2848597096e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f845a5853913ad03562b1855d01ae2f3c2b08bd3001a1aa411483fb0276292c09c8939126e02f4337872d0ab605740ab87270b3e275c06a80eb1836323c06d8be1233e1b7c2f68bdd0c7a324a06dc38d09ed00362b0855d0ac6035c5e98139017a04a4006816f0d2e198c32f84dc801b04e406b85630abe15745ec8939126e15845e9822907f61064074851b01b6003409480bd24a21092074c0bd025204e480f40db8ac6157406b8129179e04e42af8bd9127224dc2b08bd304520fec20c83fd0276292c05e83d90cc611fc2cf8021083e14644eb80e90d22036a1ecc0bd01ae158c2af855d17b215845e98937127204e411483fb083204a48858bcf0276145c28d85590e2a02042b1855d01ae157c5ec839b0c960fbc5ee41298272035c2b1855f0aba2f6449c89370ac22f4c11483fb08320ff405e8471025212fc1f18517025b04b44f941298ac215742b180d717a6157c5ec822907fa24e449b840d07b204b4094803100410f662b0855d0ac6035c5e9855f17b20f6450a8471027224e449b822907f6106405e85170a861a4a1ecc55d0ac6035c2b08bd30abe2f642388139127224dc11483fb08320ff405e816f01fa145c28d84bf081a0c4e0188afc8453035c09c84050ac615742af8bd90ac22f4c49b893906262f3c4eb822912690c4e1f1884a845315742b1856117a6157c5ec86a9251e13820d7c6a90d9904ee09d8591035d04ee09d85630aba035c2af8bd9027224e449b80bd0832167c3319161165504ee2ae80d70ac6157c5ec813b0a8e151409c80bd0b2e1a620d7c5630aba035c05e855f17b204ec2a381390a8a1a6209dc13b0272158c2ae80d7127224dc2b08bd30abe2f6401e910b19d2212c1fd8418828321bc328413b817a035c2b1855f0aba2f6422781250272158c2ae80d7127224dc2af8bd9017a11f4335813b0b1e458433b413b8832118c28c4139883a161c8b080d7817a04ec06b866302720fd43f740d7827602f406b85bb249104e61148141035e04ea06bc13b04520c4c8a780d70ab6157409c893f08e2131a189c3db07b20f5c25b4139803a04e441184190b3e106c3fd817d09ae1d22114c1410276453c06b80bd0abe15741f68bee828304ec1fa813b017a0504331881a8283157c8a7855d0282253c4a6813b01ae2fbc189801d08ae05dc11480bd1036298425c846308f90c4e2a080bc8453453c2ae855f028225344a7813b017a107411487ef08a2198c00e422987ea04ea0a0c13b02820fd43c041418276453c06b80bd0ab615740a0817102fa11342258a4709be1cd4358851708e224fc28741418276050439b8476828304ec1ff83d9229e035c05e855b0aba05041fa8457132a11c4288893f09f20a1a0a0c6630a2e05bc0b98229148d04ee8a780d7017a157c2b0855d17f625144a18be70276050460286870dc21a3c00e90a10836167c18983f708ad0c4e2ae8561229e25144a180d717ce02f40a08c050d1e1a1c2af8bfb02761b8400e90a102e2112c28b84b9080905068a785610aba1bc409d80d717ce157c5fd80bd01420c4c28a84b902810c4e8a780d70aba15845f3813b0af60fe4600860506261bc44a189450abe2fec05e855b083611243bf847d184e16ec523859e87f315742b08c0101421814378855f17f602f4394845708361cdc3bf847d1c8e12e429d8cc714ad0c4e31883f707cd0a1e20c859f0836146209dc57b229e15842ae80d717ce157c5fd854514ae150c60280bd097e14744a189450cde1cb43938c010c0a1c0c43e887f01420c4c3c38141083604ec55d828714821a1434686a7003a33cc1fc42878e5e1c9c2b0855d0bb21b0c1438301241a2eda09dc15d02ae15842ae8ae1176e0e1409d43ed896a131a0d7c509098d036e06a849681af035c0d780db07da157c2b084f30aea14fc4f443ef87de11a2227c6610cc6331a06dc0db07db035c35b848d0d2a02f206dc5610aba06bc2af8bfb017a035c35b848d089e0fb42a38a570e2a2d6406d80eb092f02f464984391a1e31ca1f6c55f0aba15845fd86e112862514246855b0e460fb42da841b092e295c29b8dbd0b164acc5ce837116b1162e246901e892f1b8439185b5024a344c331931d0b3e00740a8816902d628b422b444f8abe15742b08bfb0dc202f438c871707da11f42dd913c87db3a8c331851481af453c0d785610aba27ac0d7914f1482157c2ae856117f602f41f68a5716b2035c24b8c051a264c7460d844e892f15848a7855d035e02f45208b5907da295c24b836506fe48245db44978de215848a7855d035e02f45208b5901ae0fb452b855f17f6123424b86990cc2198c3238cc70c524cd46008605192605346e24497817a15842ae85bb0b6a162c600866d1bd6324c6e2931d029a38e424b8e468cdb190431e8d668c8f156c3308663148e331c60d814d183d0fb62b0855d16b215842ae83ed176e0eac06a8131091a19bc396815d02ae1c9c075844f180a14e61c584f6889f15842ae8943128a157c5fd855b0dc22b7455f874917061b141838c6887db035409885610aba250c4a2855f17f61234396855b02ba055c39383b307da30143708add16b203ac18c8c1b18d21b143a4413f863204fa1f6c66f09ee0e2c1c28b3e835f0fb40b48177089e06bc898855f0aba302c354885a835f0fb40bb848d017a1adc1fa8541035e) (ReplayFast.packedGroup 6 0x3e5c248831301023e4c2cc8d048cbf156c32386430ac6169c225802f0cbe0f7c21b848d094e08f431d901d1a063b2a32fc7e70ec608f42ee85cb0c763e92323c03f0c76221a01fc6470ac610e401f4649a29e46322e9c5d30d52100201fc55b007e192436086bb1f8215747ec4649807e156c323863f0ac6169c22585cb0bba192412086c10d76129c31d8ec7203633f47fe403f9b36158c2ad86470c7e112c2d385e30c92129424f84a7091a43ac780803f049a432a324c84f2376211c88b86470ab6158c2d3844b07be10cc1eb8055034600d4010831300fe3f3c80982592231191e1eb8055034600d4010855b0ac6169c22586471fae172c324865f0bbe211c4279117237601fc80c82592232366c1ef84a521e1197e36086bb2202157487846498ab6191c7eb83d700aa068c01a80210ca6112c03f8f630c9240643608259215e085453746498896191c7eb83d700aa068c01a80210ca601fc7b1901904b229bc5918d9b042a1b3a323c3d700aa068c2b18647062610ac7e946478ab60f5c02a81a3006a00842b1844b062601fc32185a70b96177442791bb108e445c2158437202a439c12c911907be124425390e50f5a3bea2b1c4030c8e158c31d900e8ac7100c3238563047a3df22b1c4030c8e3f3412c855b21b6190c22583d700aa068c01a80210806194c7b18a6f042a267c855810d0d823be42b18b228c8f156c329844b080618fc12582410c7645d46cd92df0d9e3fec03a8ad08c77069c02a83d7006220322aec2152589156e201855d00aa0f5c018855b0042069c11e824b2041156e040855b0c7643622adc6470ab610ac8744647a1da10cc870463b8ab643722aec7330ab9158e62b86ce8ab710e42ad455d88063dec7c584391f35112e201844b0ac63c642ae84390b151846200858f0851162e2c581f303fe3c822c5cf9b03ce3f7a2b9d2170d01158e0f291108ab710bc86b45478d560bfa225c4030896151c2ae8491093e12942ad81f303ce3e447ca836d1f39156e2ad81ff1fb63f741b68fe08ab73c8c78d836d1e39151e0f28cb288970794659844a8a1b191432844fd89863dda041c5f30105112e201855d1e3201541eb84370856156c2a385f1089616cc01781ff03ce0f7c7ee827d0fca4794018808122e6204c7ed84fd0a1a2b9c7dd81a90042030c589444b9e32100c2ae842b0a8e156c2259125086e00c4040927d0ac63c748a48f0b047e3c4a2b1cf190806157421585470ab6112c892927d010200c421b81f31e663e5411f8091029e3dc22aec55d1e2a07cc7bd455d83fe079c7e5455b9e3210ac96b85478a8e07fc0f38fd08a8f3e140f98f1689030f5c1fd80fd09ba12042cf45418a7e3c440f98f648a7f07fc50e453999da024228dc66308c5146639e86508a2b125440c40839af208d404182728a2333b450f450f8b664ce2285c143102d14265be90288a0b41e425290588a03027c139440f8142103a27cc6a909b913de30484610a62192226fc0d51471135e35a8a50898f40c415b8ede896f0fd41f344ab8b9632320aec15d1d69125e8ea85de88ff17e4285842688fb0ae416582cf1dc111ee23d82b70592425a23dcef705623ba223bc1d104e511a626280ea88a3343c0a8444fa5d60d9c3ea8a32889b14246a64449891a03ac255441f8c0a192220ec1030d6a205c17f81d106810ffe25f83fd8b76442a1fcc18f02a10fce0198af6812f025c4fc845d13ad025e22d809687db148420883ec87df0d0417e43ed8ae6491c282434d85763d32171c19507220f220adc1c302b50976009865082bf027c1e39123030218cc97f40e986e603a20adc3770db2089412e815b02be0d3495482e2823f08cc041811e84bb0ddc11286d904ba1e9c3d287bf0f9a49a417143db86620f6635586cc817302e457943a58b32163430c434b864a4c1216fc9ff06462f1a169c27314c906d62cc858d0c21057673b910c82b30ccc366413b875e03ec6ff86ab05f501860308c4500ea05647248e27027633448c8858724ba10bc7094159827633440308c4502af00d403a899282a713541f9413b82ba054c09d85b51ac609242808dbe827704ec0a9cd2f047a358a09dce4d05a60b3c09d815902a601fc1a58d8d02ae466c14a834305bd055e167802b0b621e440ab81b4869701fc1a782df9af20572169c159191608a603f816180724d120aece490496358a0accdbf0492358a09dc0b7016a04ea0abc07103fe358a0a9c6590cae04ee6c68e191c6104e62308aee82531d441428607147a11ea07bc987141e034c53f40e986120a3436c874b0cea03a43da887705a61c1407b87cf048a0d2207bc6750db21d2c146830901d221dc38285ff0e0e1474350886d0d86168c3da82d505a600ac0ac812910d60b6435b87bf05be281467a81ed0b96058407b83a50c3a18ec09d813902a619344fc4153838206ac0cc91a6827304e40cc897a8277128c29980dd0fa2177209cc64d159504a6184828d02a503a63dd87cb0695036e0b3917881af1aa426c40d58d1a1a142cf40bd832a2d72006c00d2262065c006c13901ae158c2af855d17b224e449b856117a608a41fd84190276292c05e800d0d520354238868524e62d2c0b789d701a6146c28b84630986125a06ac5610aba158c06b8bd3001a1aa409d8a4b017a19bc396815d02ae1c9c5e780d500d6)) (q (ReplayFast.packedGroup 6 0x47436d83ec85ab236406d88df0632224206dc8d90e5a036c46d8891060a23b418a83711036204446e828d01d2281447887bd072a1edc45780d305a91cb606d88db06e2204446e81a90346069c46c828d1ea23fcc11e9026860b0c1445c81a3034a1cb2182c0db11b6204446e8819060a236240cc81903ca207c46c4821834a3eaa40cc1e501b6236c40888dd11b20cf418240db912206a40d284d711c6036c19884ed11d9036e0d481a501b60bda1b9c74d0c0e1c12182c28d06090dc640888dd11b20dc41b9881911e1206e46c881b11e219d44768821066a207a410c81522ca22ba182c1a903460c140d68f4e903f22e40d6881111ba06a40d181a50662236c1468f0f1e6e07cc7ab481b902a206675388ae902b04c442048118352069c3a588408f5f04bc3d7480f8c5e09d2406c6ab066d202e1c78c9690070a5c1b147fd87aa023c918439b8c6a0e6a3f9c68b13e91fbe1af835b0bf649ea3eac3d50b76194c0a0868515011f461bd836f15211f3e2e585a903da177a3ddc5b30b4e3d223dac7b5137241b4215905a8f6b41ac839843120b11ebe0d481a70dda0d8a3d3c38f239d1c8639a8720838f046c2948381038d0f5e22d83d68f03034c755477f8b4e37342e4917083670e1c0d9474b871e11f2399cfe31e7209148214731863a0ca40024477813e11da397c6071fe11cb619a82188cf3104433c4729909219fa17cc6ab05f1013688b804c8bdb1b3c002447d82460d6a1b3c5ed06cd0566355815885c3451c1ef404d8b9a01320f7c1ef05c10f5e290880687ab0f541eb840488f711f423d472785de0782344c191072a0f0a17dd02b210a0ae47a3416786621aac17d816722f5107e230841e8d07443491f45ed870a113a1b3c44f06ce2cea2adcef51ee60b3c86a45418a820b2c23d45418a823af415a8eac8a830acc1668f588a7f0cf4906444b8e22378a0f7c53f03de1502144c1f31e650576297852d15710156461852d119100fe01f828900aa194439e86c70b6a17b41eb815d0896488c2ae86190c52189c2f686830e2a1c5c0d388c10aea133c22d88c880ab1a24532855b051200fc02a8ea700e6468c38b86c70e7a174c05091f30ff51a26144855b02ba00fc02a923f0ba61b1c38b91a3007e0a2402a815d247e027c34482728dbf0c641838a848d131cf42f692230eaa1b1c2da8691066d17be2f685ef0e910a260ae80ad0e4e0a248a7909f1faa13d490e428980261a240ae844b23321944144468982ba1b7c3444727802609ca344c63902ba112c7aa827b0d1213d4538448189021d5236fc0130a011a461fd863b8d6a4c2a144c289130d156e30b803e8a37198c34c450b84ca489c6bc4455a396167c2f9912287b313bc31d422fa462063c0c0808d222505768a7822f00ea44341ec8055007e01cc03a822f13b244342eb919d07ae004c902815d1af238ec40b865104570d44141866c82bb44344ec85d70456022c89384550a160572117c03f00ea2764361809f221a01542eb919d25e606941eb919322ae0bbc11780190ab648146bc8127030206540c7869108aa1b7c066851b0aed1b7e4ec910d05de0d041e580eb2682185a348c0550bae467403a915713b2027c979822f007e00641eb81a5221a0bbc361855b240a35e40938181032a1a42361c5ed0be64812348d10d05de069424085b50aed1a061e586168c93261456684f3156518ee4bf84f5156d15de3638340845f01d488682ef13b201cc02a85d7034a00fc1eb8021045e33b42adc62b0026016499a86830d8d09b62c3931e824309bc3a4403f80ea156c1d881210d8601541eb8073013e00fc2eb915704da18d489387fb0aee022c0108127162509b62ad809f007e175c090807522ae01cc361805507ae1924010863b240a02bc136422f845e18bc902464980ea156c04f803f02ba01542eb919d076202bc064403f8ab61b0c02a803f247e09cc39e87550c5e0164240455b8242156c225803f0c9201d432986810d1309ec532919914d91a06340827b1eaa29c427584f114d61b7c534468189ea351a324c1210ab6112c32980750d22194c090855b089601d44c389630242156c225865300ea1a0401f80fd0e4e2b4434486488e4f1adc19e468180ea04842ad803f0896194c340470789ae032c73b4681930e03ec34080cb1cee2af4381c4eb0d211a0617f84d70d56492a2adc21313b1048603a868107ea156c0ae910d102e032c4ec812102861b0c02a83d700e6008411580132409156e3408121241a112c4ef8653061e4404568855b09ea1a42340c07508061ccc34087030e0e3d9c7ae84391ec11c1e0ff90a9215a10e485b47038e66100c74c820903f63dec21c8f8a8d03048432fd14f0cd9048603a8120861b197c340830d060e2d0a373c4f118010b4e16184a70a1d048609092230d9e070436991c1157e4432090c7330432488c906865305a61ccc90682190ca6048236fc47509f11b0e0d2801f007d13e607e84f88d131aa434f46838d061a242cf46a19ec2092c8574691a29e2b2a340c9b30606273a33bca0d142213d44b0466d92ce266a335c6a90d6a0cf232fcb2d13760c645bd4647846e08cc2b1c5fb06bd156e03a8986807f158c32384390ab6191c321803f0ac6169c225805507ae197c79085cb0bba211c4279117237618ec79a8259223210ac21b83df1f0e) (ReplayFast.packedGroup 6 0xc4e1ea8312850f0f54143441987aa1062096c3d5025905061ea81408d330f5450f467987aa48e2327c3d52461188e1ea86a68b3f0f5456e455f87aa1da21a2c3d5068900761ea801c8a8f0f54958454187aa45a2291c3d5239514461ea9202896b0f5436e44a387aa444a23ec3d5110904061ea810087830f5434d402187aa00821dbc3d50b3d0d360d68305935a001217bc3d500e614420e1c1c30023068c07a801f00220bdc8a583b685ef069407a801f00220c120e1c28901da068c0d2867101b606a417b81c3078200ac0f6834d205a42245e885b10f621fdc8dd915b07be419c201905c878306a40d18f491e6e26dc7a6434d805607b481690890cb221e45e885b109da1ca217bc0db035206940d38fb51f4e3e847dc8659016a4bd44308225200d0a2606780ed0352068c17b895703da079e1a68f3681db068c0d281ef034a07940d480ed067a135c8a781378b3a16342cc8595026d03b600881a3034a03d404c871901b606a400f868b229e03b414481c3076e079c7a384a3122224fc44e84d709d624f20f3c1a903da40b40f39080851306a40d181a51f4e3c347d98ebf03cf0adc25188fa813303d4337859d003e16340d280110d261b1404c81e705120c168a58ebe8513068c0d28f0d03523e9c2c6859d229e1a6415b890d1126240427588fd05120fd447c845b12dd0a260d284d9251e12d447f85231f65079e13b80da8133036c0d181a70132079c12c82888133004407a801f2296036c0e181a3229e03d42c68599034e11f418283c122f623cc48a83b701a622c41c780990c26243c48982250e5d0ede75581ed1db50c160f281a5229e0c0407a836503520cdc36d84d7060a0edc3ec88650a821cb44ad4541834a06a426b80f506ca0dbc1d086d106e602644a3447d860203d40d481a51126225445688a509ae0cc41828d1911461ebc1cc42f78352068c0d282f71e460adc7de42f78352068c0d282cf236d03fe06d8257035206942ca81a705ee03fc0b7873506c5026604c83a50ca50fb60d481a50a8d0f5e1c6864e8777149c33c436787660d9a1d4c3650a8109a62d48b3484b709a412d436f9a4603d213fc127100501ae352806a84df01fc137400d801a355a053c3d504ae036c053426385062bb2025c55f009509863a8880084bf16741dd413f831204fa12dc5f704c509463a78e7c830b081442f41638ba21be208ac8bf1e85026606d8163044a15ec2a681a9139603d41ca836501b6069448b891f1232188c04c81150386243c26b891b09d6225a0b1c0f5072a06a44e5854d0af6058c12881ad0309094607a836501b6247c4958937062e2da43d287a30f9a1f5c1f683b70e4a48aa0c2c57b01ea0e541b280db030a24945b482510f49061607a83651f11058e07a836501b6240447b825f11f103d606d81a7030a09841128fe501b609840b1884101ea006c2cc82791d4e096c495857b084a24944f083d71251058e0c281a701b6098411281a31e5216342cc861502c5098642081a9034e03d48ee836f04fe1534130427f8352069c07a91dd108209fc2a6891e84ff036c0d481a701ea47741b789212346245c13f8621030a06341bbc60910650dbe0d481a701ea47740c2884101b6006c2cc854d0af63a9c48f842506de245c4f08279123a1484485436f923e116c48c42f981421fea130c92108c2247a12dc0f50a9a21020c2c84101ea3a9c0c281a9034e03d48ee825b06f623d212dc369030b06a40d380f523ba245c1b788f6822b48048c5826081eb036c08a822501ea069c1d281852015045608a91a301b6068c0d3891704f2096a16ec437217d096e1d28246830b069c0d180f501b60894794824b0bfe091a0b1d00b0496091a08ac1a9034e0d6c091884081eb03d48d181a9034e0e0c1c6811508fa22ca07ad1a30352069c49980f506d20e04491847d116d03d606d91a3126609e40d380f511ae058c0e1891506ee458c491416381b6468c4998279104103d606d859d0352068c2c681a7121a03d449182251fe63ca414682b9122a403417c869281eb036c8d1893304f2069c7f282dd0602468c49980db04f206a40d3835b024622dc0c283b70fbe1ebc4a8855f06ee245408991a3126622dc0c2890d01b60ea400f81a5002222b407380f501a6058c12d8ec085bb036c8d1893304f206a40d387b7044a248c3d7835b06ee048c4a88113122a22dc2af8185121a0c0c16e87df076d1ede8d18933035206940d38fa31fe63fe416d891505f2257c19388ac85bb036c1d481a9034a069c181908d1f7e3fe416e825b02c50be60d481a506660be2396c4eb12951b6e41d892b031622621f6d107240220d21bbc1a9034a069c1ae835b0e6a3fda1b8ca45072d0c16495889909d6249a16ac59d0b1a1a64363411592660ddc48b40dba5f2036c16a88eb0c12237c14285990b1a185408a81a9034621040a48edd1e9640bc15b88d885ab0dc408a830501b6237c420814f0aea239c1f682d515d50fb608a8841029e15d4473801b0b3214bc29088f111ca15ec21289e086e30454420814f2312239c22d857b11c104760858e06822b0c140d181a7023a091c1b8823d02290dc60d181a711063dca08ec58d0b32047430a430581b6237c1bd88d8823b036c46f81a90036166440a88af074a20c42a6857b11ba239c47084250eba063422d89e111ca))) (q (q (ReplayFast.packedGroup 6 0x5b4077817b1b5e06fc1679235195906fe0d0806123d631aa077c17b02da36bc06e8d77034201840df871b044e32b42e082cf07ca31ac05f814d01dd089e0d080610e3636b42c385bf1b3e159c2b58421082906fe0d0822700c105ee0b680dd1aee0684030817b0e7e159c2b586650da6070417e90ff054600640df88150e320b142c385bb0b6a10a46cf8dad082b10cc6d142c58e7e375a0dfc16d01ba35dc332873f02f61b4c0e082fd0546003c0df40dd81ba0ad415982b104b20b121e1d1c319590b1664d86fb19c509660d0806103ef15942b388290986123a06ec28b02da0684030873902ea07dc15d80dd1b32293c1af8dc9220615746dd8c37004a01c4369800303f2011c3d8849500ce1dac3b991170fda49b41e6828d1b6a12fc4e040dd83ee03740b682bb1b5e0adc6cd8cac81bb07dc15b80b5019e0a2c0d080610aca159c0388259082a440c38c86d31996125440082c5185a1ea40128047021611543b787730ef21fb406e83cd026232dc25f8554858b32ec0d080612206332c24a87190006380c7328cb70b0a164401685a707be1a4c3f386b70ec6177c0f2803f1949096696f81f71b360962160c0711866352c02385a71432465422a42af8342343c030425980e20aec1458c4f231e07941078d1b1aea46d42d085b90b7e1cd46f8863f0f36096421989dc855306840308719044f15942b3814f0aad07de14581f7044e20a2116c00b23f5089e11382b9034201840a682a912e208b2154c1a100c215942b38e16845b35d439f86c700e21d0c2b285691cbe193431f8350844f068403089710e7e1b1c37d80710e8615942b48ca5198a1944321835083ef07d43e691c3196107d663781a100c2130c2b28567091d05b60b680710df6470c16388210da6250420b817b0e7e48d46f88dcd0fda1dcc0fa91df0b3644420fac3011032089c627416d834201840fa910305820c040bd85690e7e15ac0b681f7058a08b415e82a912e236ec17e84d51d6a36da116c1a100c207d4881816d058207dc16282c30ad215ac4118eb5190a135463c41f783ee01c20b6c2c1062e0c74180856902da45e44e44201845a0d820fac81f055e07d4019830105820c7418b831f0e7e1b2c1008e36858b332c26a859284030684030816d029a0f0c4e841f58582080461681f50b260684030881f1a62332c18f831d060215a439f86cb25f908061628201189d0b06416881f034201842d98ce3058232c40a688210b2634c466582af060215a439f86cb09aa1afc4188c2d022227ba2d9c82d103e0abc0d0806110420c0439f82c5057a2eb46e4814d0d96200c24684c11be216cc01783df0fda1dcc9958c4f106300cc71b48038aca15a40de42af855e200c6cb482d90421b4a411cc590586327a410c3010e7e05ec0e082fd02da1b346d8481f903e338c1638c54903f0b0c1628c9a81df1304077481b8072052c71b42a98602068403090ff12e2349c65482a919611da615d9214844f08340128067044e1da240ccdaf193604246274815902a206463582bd18dd206616182c91b3120566568c55057e32c2408c2db0171201608691f090070b1465442af855e0aac671480189aa1f5498092c28f9b1f346e482b11b2d1fde0f985de8fab13548ad46138be61c5c30947cd85720b2c6bd44358ace15a420a8cbd086a32123dec6570cb2332c70c8ca88f6f37c42198e228f63042c61b47af80e207ce0f981ed19491ea60e08ce703f230b23d2c02b12591e8e6c584d51b091e7664e8db88ed3011c02147359b260aec72f44359c820b3c66544158826326c62a82b918c9104e52a8d97056e338a1e8c5970b1218520d0cd6b0e6a10b42188dd51ad61cd421681a11bee100c6d041a1886a35ac39a842d07a201c4001873f0ace15ac540848d0f3a38b436385a50d761da47128d691c3220a46c481a10cb24bd4430883f082610545ed47698ad2159c3b4479d8da6072c66b8e2509fe02dc26a879d22b51da627f8e44886b35ac21a47358e6a374c21b8e0c8e6b1cd421a8769150215942b4873f0c2e4d0403a822b1aa11da639a8c3f1c1a01c42b285690ad6102c1f48eb5008607e4256875f2386086a3afc5650ad6042c04b47598b6e185239ac7430ca11cbe023804900851cb6567867515991ca62d285a919c51c966ed8e191b0110d6392843b086a3832392ce1d085a38aa09cc52102711c8e24d849d217e343c86a46f98ada2012324c7d50a19098618d86750c0a09821ecc64907b22adc27889888dcb0c04906830e8a07140c4ed84e913a9140e27585028af716fc5b145738b6600bc24c857289b712ec41640fd8af603f426d42898a5e149c5af401185120042310d02920f20ae47a1441f8c42107a36ecedf1d9e0ae475546db8a5e242a364c5b526a511e623c80e3099106f60c98b8f03791ab63ac920e8d4f1d3433a831b0e0a2424699408b811617f411b4427a5b6109c2fc872286ef187c14283768d4b3dd415d8f50815302a4010469b88c21ea2078c47124e6150c07845e383fe16a401380490ebe4d522bdc4d919f61ab415140d98b6e17c42bd86148003000400380de80fb01f406c44f7a2c21b920c3c18709ed178639e86c8854f083c153911c883f14bc20f457d8bc615f42f04455804a4bda1eac3d508a908be1ea822e89bf0f5426f43f387aa0fca06ac3d501a9) (ReplayFast.packedGroup 6 0x1aec0bdc6f9250105b6077873f0d8e1d0c32585650ad20d420a9c5690ace15ac5eb8bfd08ba1044706414d81de1cfc36380ef1be20024972807081df15a42b282af1b4205342ae8cb70342018419c8c75001201c4369800301dd0536004873f19a61b3400240ef935a1e9206ec6570ae5024e00481a100c224c471291031c3238b40318d8880f30684030846700f237c464d84911a62390203cc46703420184252849318ea34c46ed40638b5e1da2004c0ef00c600244a0820f231d00262b3856901ba002469e8cbd00c61bec0b685650e7e024c26686c7037900260318009246a018c37d81f1008e20a40b680dd0aca15a439f807900e21b1c0de8455099a1dcc23287ed079a1c92004c09300c603bc00492df00c61bec0b680dd034201842b285690ace30d465e8552812748d40314009801206840a7806080f3018c37d816d01ba15a42b380791b2e32f48f6407980c61bec41480dd093a12c4392406382da05340318079012601140a98ce3185a164c62a8025021601c4001872903f21aec8eb409380f2018c0a6816d0126054e0a6807903d6009c0b680711052000c39482050e5e042c033877310a2064c996875e8127338c65d8c2d0b2631548ce85c300e21ca40fc86bb092e05ea03cc00901ba01e48a88ca880f305340318009034201847bb84c1091a05b403c8c4f187605fc2d8802f1c1501e60a6806302da15942b4873f00e21b1c1028043012619b2031c07902da002406e80631b16454421a4063829a06fc03181cb02a507ae0b68c4f059e30a20a9c16d034201842b285690e7e01c43638153037a313c61d82cf098230a20c9c19318fd072e1f4887080c706fc00481a100c21d843f280631eee072c24681c880c71fe43b981bf029a05b40f58c9b189e042c012804900c507ae16788288397002406e81a100c23ddc26091511b0106fe03c816d001206840308ce30f7a332c26a8493039632dc0df87f50eca11b405b8c5509823dda0dfc14d185a01e40df8cca839705346168079199605b467189e50fca1d840dfc15300e105fe61880710d761f3a0a6c1bf02fe20a403c816d001203740d08061029a00cc7bb80e71c6e123426080b31b2e32a46c58d810cae16c45e641bf80f2002406e81a100c215a42b3856b037e05340198f7701ce38dc11684c1003236043d186111b0e10ac6c441bf82fe20a20c9c16d032505fe03a816d0e7e1b1c0bf85650ad219b20c9ce2d059e33120bfc16d08260024077874702fe07943d7894100a6120a0bdc7a9185a1cbc22a41758b6a184a0b6c2a900130684030816d02ea002416481f6801300240ba8dc704963512004c17502da00240d080610e2a072c52782c90cca05ec43384bf1b6905ee0ba802f02da068403087150b6a1b4c03881ed0b52000c004807901ba35ec6dd81f516ae126c35b8b9882eb05b40ba807100061b4c004807901ba06840308ca91996096424a817b097e32dc01685a707be1f943f387610ec61f5465d8e650b0a064c66e871516ae1adc3fb4193801205b40d0806102f612fc65b8439198905ee004816d02ea0374654866504b201e436980710342018456c82af19ba168c6658495000632dc0bd802d07be39943f385850ec649d466286b70c7a176a0bdcccb1976337465b87d50b5600b4170417582da002406e81a100c205d461b8c2d186a0b2461484c3017e340a0bac07102da1b4c0fc800901ba06840308175032632a412c8665019e2b640bd85a319b9064e0ba807102da1b4c0fc800301ba16a40bd80cf03ea072c0c985df108e445c48282d9049e196a0c9c5650ad2064a0bdc0710e5e000c2b28569105211540c9849682eb01c40b686d303f21cbc00481a100c2123426184bf105211543b987ed079a32dc1648db482db00240ba8ce31b920b2406e8d9702da326a0bac17502f5067e013804703d6019a0bdc0dd1af6002465882cf18de05b605f81a102da01820bac00901ba068403082cb059a32a440d8c5482db052c8a940798342018423291031a6210d2004c0dd034201840048079220638646cb4079801203bc06e81a100c201e46cb8d8b0aba30d403886d302da343c6c0416d83f21bec06e8c65004a126c0bd4079801203bc2b58079042a15748d791ff1966161c72f91610f6d01e639c817500f20d84004923500e2000c07786fb02da390469c8c4f1be247b41e9803b19d60f341538e5f0fca346c88b86fd03f249b432a82d9054105b68e180ef034201843a1817f0aca15a433285bd0da625a462e82a1001e09d488e81e5065e0ccc8dc871502da0b020bdcee5079905b632683468013470c16680791a42067c0044079807603bc3a1817f222a463c2c3820f04e649ea004c5670ad21bec0b68cbd23860b346dd80b70cae0f4c03885a5000605ec3c781bf186e0094397800900f235ac6dc41bf8ace15a407786fb02da32f48e182cd1b76127432b83d300e208548d791ff1b6a16143bf8e651b6d05ee2b3856b0bd217ac3ce8dc682db03746bd82cd18c903be0b6817b1b5e03bc6cc82cb059a0f0a077c16d01de06fc8da8cac837f06fc0b6817b1b5e159c0d080610aca0b3c72d8c6a837f05b40bd8daf00e2169400185670ad203746bb8cbd1b4e195c1e981a100c215ac378871b1b5a06fc6cf8499044e32b40cd8c2522fe19f46d18b1b10c1089e07791b4837f)) (q (ReplayFast.packedGroup 6 0x4ccc93d807f0466082c17c858f0fde0f0410d8a65235612b21e0ccd905ce06040f1818f253d0ed62178f6c858308c418a8f731ede0904794842f05810ce619c82310ca609e603a8a648463468c07a8279078208c42064279a4fa133c18a83b5047e3ccc321823101e6185c8e983451e5616dc5408615264e45bc2f882f9088a09e41b48af4876b08c418a80f5076a0d147b483c18c9209721dad27d099e0c547b886430462185c1a28f690b6e2a0430a932722de17c417c844504f22c1422d8b1c846349f403a80ad007e133c8d1927d062a29948ae92d704620ed411f8f2d08863cba1dacf6d08863daa160c08b1ed908c6160823086cf194430b4315a3460c5219cc0af07910c56125823d049201a418a8339043603cc1b3900b1d424324868807f0bc608cc86187ef06f30b9c97843678436079411e824900d249f426790091d0e16a401385e320064bc416c82e71fe60d9c417882b11121e442c0800716150d9e15c82b7201a3b0c3f5840c868b0f742064339847a092453286390ca649f426790091d0e07fc2d480270bc6400c4ec8fa30657011c2e59350862b01d411e824914ca00fc3298d3724fa4b5c2679009200640140ff831483af00c402981d6862b110c118c8d51531075e93d807f0b1e08c4119406980da0f14532806924461942034c06906ce0f0a034c06d03ae0f14532823f049201a419c83b51e66082407a8a95028219442f091bd0fa229da0ebc23f049201a4799833904120de209dc0ef03c501b603a822080d349f49998069078a1934532406980fe08cc93d858f26660ce4124824d1d32022c1da813b078a01b410b8e7b03ae002c01c81e31d760b6415f810906561f243b8806883af09341248f87076a08c404e81d700be11647c08f8d08862eac5ba8315138908c607a802103c6049c14b87ee80db01fc119927b01ea00c403683450fde08c44d2413b8c9a092419c83c501ea088405780ad078243dc09d830c87870de419cc339049208fc1268f2724fa3d9a1bcc3c506f10e7605f802086f33f547c1921c86cf0ce40fd82091ee10ce67ad823d04963fe493e90a483cf0ce40f3435d8b7612e428d435985863d0a118c29704620082096c12d0a2d0d1e061810486730b3c26342fd904a41a2122cf471fda091484142e18b6200ac65542c5879e0f4c83242c1850209dc57c4115910e0452157c2cf1de5055e0ab82a28553113c1bc83670a662d1a153c5e7073909d613a82c305563b8a13aceeb056e423a135c26b20660b24768426b857a0aac81342598256049c010422f82da4a2a116d17d108a41bc215905e844f151423e42079a2e0d720fbc47b0d4a3aba0fac5b707a9015e02d805700c507ae024820d03d507ce2d2861a83d70424012806681733dcc05c82b7212a0b9c0f540b9805a0f7c3f2919b03d60b6417380b9212907c686a855b0962143a0f5cf731bda1744029821303ba370c0f582b7212a000c0778359240907ae7b9802b21a237b42e190c91056414a049c0330125072e35a810314361c1c01085470256018a001c00314b506fe001850a837b000c2f74121800604820d0c003045d047e001811e82bf000c0af413b800604ea0c9c00304d506060018a6682ff000c55f416d80062cf20abc0030ccd054e0019286829b000c2a040c980060322027c003009d03be00191e081c3000c43d4093800644ba03cc003225501c6001874880c7000c0c040618602328410389068097020406c8b768087010c0258ab309d62ac2025c4f112b9010e4bf898109c6261201bc5a50cfe337c2ef4003806e123400181a100c215942b3848f105100de038804b006e054c07780428097000c8e1804a801303849514003806e01c42d38003001207940168079087210ac20b83df0fce1d8c6b58e1d2422012c9228d50801300dc0168079034201842b28567001210e403885a707be10ac24684b10aa235ac70e87151c45012e03c8037085610e42b3856b19ba3274660400980c6012c3f387630fca466c0a68079006e01c400185a70bba190c652807900e218f432186b71b4200240d08061012608541088d6f1aea35044a0871522060b446af88111a79024e2b5856508de01e2031c7e70ec600dc03880032399012e0a687e70ec6018c02580370b5e01e4038800326aa47346c886bd194a35bc6d080351a8208544c94063806e16bc6d08e650b86446c038404b984600dc25885af0cde1fa442987ed0efa1f948cd802d0012024c6fd8e191b0a1964031804b1cde18920a6c03700f210e40a6842b1ad638720a6c56b0ace06840308c9d001200dc03c850f091a12c42158ccd1c45024e01b84b1005a033c1ee8009034201842b2856708ca44fc47484cd1bcd01e60a68df700e2010c01b85a71b4201e40a98cc52386024c6ac810d007e08546d24153806e00240f6850e829b00dc077c3dd13cd01e601b83dd0342018403c84912206389201bcda1034201842b4873f0ace15ac077814d080600dc0b68c9d23d212cc03886c702a638b46fb8e0d1c4a1aec26a893a82a7055c077873f029a06840308da102da1b1c038803723d212cc2b58567193a1d0c2b285690ca205fc25681f31692010c26a83510bb2054a0bfc0751b41055e6d0815702db03bc39f86c7001201c40b692e51c5905b6077873f0d8e1d0c32580710aca15ac0b6863d1cbe) (ReplayFast.packedGroup 6 0x28044ff89c3136603a44dd424b8496263211ec11521ee1904321823d204109360058195081a00f442082910a8e02c20afc05904f6057c77e424b9342263c4d180e91321081e38d8717033212b452941d3821606de7aa898682cf015c0ee415f81a6280a0a3ca6304f629fa0a2c2c3043504ae0778180801708fc0b3805914ca011410d8221036e002c09e812b0292051a095c05914ca086c11081b70016070413e8167008a0514177833305ce004c0af839702fa1b8c1b1827f02ca04ac097889f22a64554211803d076a10f411e824b104d051602c8a65043606dc0e0827d008a0e5c371928b0275002e0e0827d034a0164022871101de074c0f186730016005404e818f028a0a720e9c1c104fa0bbc199801300e106de02c8167008a0e840a48617027a051e1da810b028d04f609e824b1cd505f6389807080b74ba40b4805a82cf0164532804504de33bc93d93330b0e46d410d822107a6020a0afd267050a05f2041d2f10815016e539858f0301016602c805b07b6004c04192048173082c206405980b6020c12b80db008a481439b80590026148c03580a387320a64103405b808a074c041805b0762027c1e3819504e2057c005912880b7020c0e9825701b60ec4022809f240a0f1c138873d00b2004c005805b0a46028c1cb814502d9028e0518123113d028e8df9308810701140e980830146059c0c8838f04ae036c1d8807f028a3774027858f0bee027c05c827282cf028c03f8b288173023c05c40a3a30a020e05180830ca5028e0e980a3031e027c041825701b60ec4022807f028a023c03184a302ce00fc93f914f13520934139805923220cdc78c81b70d4109360e98167007e01fc93f80a3031e01140a283b1009e023c8a789a904ae036c04f8063094604041a3814901060934140833704ea1a8487b830c845718248874167a242028e03f80910062021e01e840c8107074c1d880450be61a043888087072235e400a801901460f445c68e6100b201c404181e1062a059c35a915f0455021e1e58e5903a6027c5c6805904e601143408711076201c4043834f07260bd435582f685eb074c04f8273076201c417b841d05ea018c0cb822a87cb0a448a942f7a5160782140c2f705020a0c5a143c192ea3c1453e40a384ae036c1d8862b0c1e0f0405143d5807e10120f0c0ef03c10f0603880ef078207821e9c2ef00e103f65be80fc879f449c75a42498daa0d8c37583b683a709240e943c3a5be08fa1e0c6b30d5e0eda1dad3650ffd0d7e12b80db0c6618bc06a864484cf17e403841d380ea46140e941fd800a26ac27a8b5283a7086c0e9809f04ae036c02281fd0e6e016400982670a46103401e806b07320e84103818f011a157a0fec1fd08190d56362807083fb00f40fe410580320412043c355010e35e21a2c71100e105f613d8ada82d705ac0be80b085830d1436086bf21a5011602282c1231d0d1685386bb21450ce603f8646811302245bb43158baa1c9a161d2f108110b0602292351f31092601d8075049207f214ec1c104fa018c2518180849b00ec04f81c104fa46442c2858700b233b49028091047202e402d8152849301648da42418b720b0211fd235081906fe27f846a8173078432784a300c501a63ae813e808b011405c8069037e082e01e862b03fb33b48908090808b02e40228069013e06fc01e81f104163dcc12081fd1e51082e01e8069013e02e4022823f049a3cd40fec07f058507c63618758839b04041a341bf881a02e603483cb006201a407a80b91ec6027c0378b4f0042049c07a8b4f04e61cdc02c835f053a148a05cc0b9049a00c40228069076203d4029809f015e01d401f927f039a01fc0df80211f1a3e0406481f11f0e110c87b8aab0502468c5d441cd80d202e4126823f008a3cd46869204817301140e68f7304823ca403f803100d203d40fe809f015e01bc5a782730042049c39b80b883fb00c407a8045039a3dcc1208f2900fe014c010806904ca3dbc1d880af00ea032401f927f076a07c603f85fd1d6213dc21441cd808a01a40e683cb03e107367b7923f25ae3db42158f690b6e1b0c0e641f18d8601d40df820a839b0f2c30a40b98abe0d7a022c24b049208f40fe900b00fe01a412b90d103fe02e491f8fc9013e09cc02c80130bee1adc0229117108e1f3a022c73d01ea36540e686b91d42011486180310902008205cc24b049208f40fe900b00d2099403f80b903e242fc01e82c3a57602c20f8c0b91d42099486881ff00fe432407980b1031e10ac21b80910522431486780390bfa3ac423f91e51dea07c41af90cd0cca126c2c1873b214902e6133826521a216a40ff807f076203d401880530d3202bc059814d01923bd486680b9217e0244098864f08a205442ad872316a102e624d850f01720b0c85241f183e23bd2118c10500c507f603483cb00d2027c11885f303fa2c2413941fd80d207f40ea8075013e03d41e881f5081907f61188069049207f217bca77050a29fa0fec07f013e17cc0df80b1031e07f41a28615012216dc01c90bd21763bc432180f6855f0abc86541fd83fe07f474f41bf80fe396413383b101ea00c405782f7024e06fc25180c325fe46a43e142c18d861852118c069111601a4361820b96124812034c339062a08c4034865301e60b0411f824d1e6a39ec7cd8f8d0116)))) (q (q (q (ReplayFast.packedGroup 6 0x1034540840b142a1d5202cc1d700b2090c03780ad0062194c05c860f01ee468c07a806d00160504729913b020e2a04035868701b20d040d08235115628ea083c06d01ee468c05c86530c1a183c0eb806f00b2194407a814111160a0431484050eaa01ac34880d880b3075c02c40d9861e0cfc11a40b98ca602e41e5927c8173041c0b5850701e6394c07b91a301ea194c036800b0c72222c45e836101b202e40c7808d011e05b46f181b10042102c28c8401081a16dc34f910a81b33cec74680d90b52009c4ec82731f55041e08381d781ee194c93e81d723f1041e037888b05020164729803101ee468c083913b0171041e02c824300de146405680af006203dc8d180f50ca601b404682c30c9e3254031828304ea0c3c11a405981ee002c45e888b00de0a0407b800b1e7616a482685190ca618e47d5896d0b961774423876100b234dc82492d7020e412a02cc0f700163cec2d486390bba213c8dd8d4300de02b405780f500da100c823824d229e016401792a3091a010a17fc207144e0e0c51842f78a4214c450542f581ea1ff40a842f186ea289a161c08d011e0a7213cc52f04f10aa61b4838114490a761d784a30042018c06382fe8537070c4614299954e0c445bf4285901a1b1a0adc00b17ce2fdc5cd8b81161a1a8c0ad427b9c1e2a7a0ccc199154108c6560898b09d62b3a027c04f046103de329827b01ee32541d282838a3240440a0427b8ca603dc38b850c841714c42968a06828f2b0c2948a0c80c3018473840f7828e03dc13d86530b6e0ebc036851901e6141c105803d045e0a0417f83ef035206540a080630536151a140c06d03be194213dc0f70819051e036853f028d09e629d8a0c828f01b419f86e501ee002c31c8e8b20823ce42d4802704c609cc81b910d1f51040e3988103062e0c7c4e84103800a0ca419289a681ef194c07b85b702060e9430c85970281040e32980f7080634dc96b80af2262051c056806d00161c6c1e586510e8a265c0318279020619b41a6827b12dd09e6036800b0dca0cf413c40f78ca6194431492d7015e051c05687450c4e01bc729800b05021014200914f01ee1e242ab87b48503194c005827f8e361ed20f4cf4320b23b5c81d82d31e863ec40f4903a84f73d1c2168f4084f340fc81d842d207109de00592331e19098e2d4802704c509d6251833e84e707e41954263840a3a0a125c00b0495097e4ba897b0636262205cc0b9089d092e125905e84bb002c46640d99e764144746820504b902e61c0838d06ea2e5a036cc7d00ea01b4110821b0666070413e80f30a0e19441e5822f022d01b603a80b9001601b410d865304be03cc7298f9904162a0493e836108160de497880d905b2453c2eb91a301ea3ad456f8e770a2249bc25984db13320ea41fc82a884bf194c03a821b00da02e431c81e50016414412e805f0bae141c7cc820b15020de40f1902705de097c06cc0d9081d097e16c85d701ea3ad456f84dd0a2249bc26d9055136e3b4a12ecf3b20a23a3482485a9004e3a0a126d04d208e10ac82541d78796075a121c00b1a3a090c651423580163ce41218fe2840f0dec1c38389149107766058bdf1742201c58f40b998fa01d405c888b0442086c0d281c104fa03cc28386531ca608bc12687170c1e081c32880ef03ba08d41738363072e0234047825f090909360e0827d045e378c0f1823505ce347a125c00b108508f60058732846b06541978180840f183c0a041dd838209f40f1844b027502e6329927d00ea02e20e9c5b116a1044608681111cc506de1a782a10b2e37720ccc97b09d62a72090c3ab00fe4ccc090415f95261b645674147a5ce03ca09ec14907c904160de861480fb00e403e41018c0e383a07dc3f3038a032207bc08d074a19e2073c08d0cf101ce2fd819880b300c404083130202032426e40458186055a01fc6ed2599004e2da93208017002c03a80130ca6011402c827900e601bc0ca800b22223a9c1d58059015a024c01f8091050609dc03f8ae3133e288406983b4808b004c005807500e601bc02c827901ce0f6c90681dd25be016401f8283020900fe00580ad032a0eac125803f00b2011407b808d071e053c010823303a6032422b88090e6e331a07bc059028e06dc04883e502be01fc13940e78016016413c8075002601cc037920d001602b40ca83ab008a44a4031824b00b24b7c19e84a301f60684176807f01ce0ed411e80f7020b09dc2c5860b1649004e0228013020a1c5c2868045020a1c6c009914f001601d4659803f00e6016413c8ea707220f6c1e882a104c6051c65980ad23e60f942298206820b04f430b401380260114082800b00ea08d49068711075601c40ca88a905e23a9c039819383260242125c0db04f609dc467423580b21944532410580260d9a00ac015020906661ab82348017002c329800b008a04f438b86510c8a097209ec651152a15e2005c13d00160664638918e8333002c09e824b07b606541d58059008a141c0798193114209341c78ea7029e08cc30b8199047a074c13b925a84e703dc1da424b865e08820e9c19902cf12b408a413d808a103491a800b032a00f41d58059225209341c78ea7011a05241198617027a0ed412592ad02ce19c40e9424b808a103491a824d02920164046800b071e08cc7538617076a04f4085824b04f6) (ReplayFast.packedGroup 6 0x1e603c8091002a0e7c1fd84df0dd61bd203cc0e702da053c188823480ef191436381a300f6174a02ac00b0012453c037805900221adc02a840300ee488c96483e7235e07bc25690751f6240ec00d8f431dae079c141407780de01dc19b83af003501de02a8009015a02bc03780110062453c19b80e100ee16340e1910a80ef0cdc35583af00b20ddc07082d9235e06840e584a305d201fc03b85bb221632bc123407783ae267430483ee8097031c06484f9058a012c1b386030c023d247da906720fa40b40cd87d50b9a19743c6405580de0044004805500f2006c11d92d11a7634fc96283af03de01dc1558a74803702b4057801a8127049c124407980f2004402a918f03de00248a780590062488c0f4809100f612b203cc01100aa002405680af00de00c48c781ef229e016420281e9095a0fd402191c10d9e02348c781ef038a016435b80790d160dbc30b83b9004209d4063826680ab02b4057806f0022002419b83af0d56015404982c3029203d202ac009229e02b4057806f002200c405d83370d56016402a83370d56024419180ef810208b2070c4d701de1c1c0d48f630041015616185950b32163400f859d01ea0a6c31d91db029e23bc0aa80ed00a902ee8c783370d56453c02c934100f20e8407a829d00fe0c8c1234079861a03bc355808d0586068c0768954802b024400a819280a70d9c230815a8097010c1ab836680230024057801122f60f24070826f04e1004600480532582004491191c103c100460188053015a02bc1f98336801302bc0259179067a002c004840319f6012c8cc83ab015a01bc0188011026e0682008c0090022012c8cc83ab015a02bc02c84031a2a024c22991af0cda25bc1a6809706a20c1475580d306561bfa008c04b015e45e402583ab015a02bc0378031067a06940d082ed0021012e00580ad0012100c1a0807900b246bc0f780bb061e410481d90371f5203fc025904281ff18f46c8924b108e134c380404b9502012c30b845322de12b205dccfb235e07bc32f4079834a0d041de80ad015e01bc02c8009006246bc03c830f257e09c48e890411e720d2c0a6807f0b1e170c2d4802103e208e48b080c9018e410c1a19039207a409413382a680f302b40048403034a01bc0188341077a068468a8453235e0164048807f00f2453c08a8371047901e602c830a80230ebc0c94009802214fc1ea810300220cf481d80ad015e01bc018918f1e7201e40da80f5206a00bc69f81310c9e05b403180b3017603240638ed1068e09ac0044079806203fc1d08091010201e411640ff8206004419e903b206a053c21b903e80230f54008806f241a02b48c783af006209fc0d280f501fe07bc1af839684ff040c81d80ad075e00c40d081b5836a47cc81c41b5885640d203cc03123e609fa008c00b075e01bc05780ad0022006e03c8093029203d40b64011868201648c78313003616340d4859d036a0ec400881d711a62234349894909ea23221d8c1a7000a22ec48185d904c906d607a81a9036a1c6c38b8ea708920f2a189c341234601bc01880ad075e0684148806f00b20c4c116827f0c2d053605680af076205341e340c78186031a1abc35712dd103e02c861687e7069417681ca86bf277c0d088d3111a13b4462430d86be140213ac31d061a09d4181c977060625ea18ec31d0dbd0d9e1b3885c84a313ac128896087df2d9c4d984eb16b5070e24681c312a90f1e13883c687d31b1419b83ab06ed068e24684cd0d9e4b540648021034606a41e5c1c303ae22ea1dec1031a7d0ee61b0860914fd0ed616482b7204d0d7695e898686b30d7428b43218be21d62133cf391da20adc81242098bea099a0fdc20903f63e2a15ac2b505963d4a12fcb6708b62d320f3c3591dad040e081825f03ce0c8455243a582fe0cda0f0c17f03c10e2e34586ce870b0e341c08b4683ff07fc7b0430b8b6e0c2c30a40ef81de06a426b43158d560c521bfc7150025075e0eb86dc86ef041436343238d9a1b1c19b83af02090c2e2c786c3246d09d674c860504ea0c8c18589be86971a0c93f42df994e0d2c16f4371812e111419184ac86cf0d9c4a989f886cf139c37343639dae12bc83c4361a10e3b747a582831f6d0d5e31e8353935e3d2a1a3d0351da2126c81e431f863e4172195c45f0a050ca645590410d764112192c01d08ad04162da8104863f3eb40f68f3c84e34b0402992bf013e09c218bcedb1e920adc816431586621e0a0fad2f903e9090602c8240848b002c12242fd80160bf2154c45d06ed0996005887282f30dec154404582f2011202dc26500b5061e00581868623151423c41c78016071a123c00b048d0a660058bfe84a7002c12941b18cd206c2143c00b077902e60e080b882530e0c09442838b961e92140c28105060dfc1c28a2a83ff07fc856428396820e2c521428194ba2f141be8b6a818f031c031413f827e29f213ac29913a503165448acf14fa2b340748a9280a3018c062805081330264464424da5e2086a11ac4c9019226f20f3c3271601075e06781e683970ebc0d0819283630d4c150416d811a023c0104141874240ca083c3f7050d03de3ab83b881df0ebc0e540d986e20e8205cc27d01dd01b63a8870512124a2202cc65300b201b4908405980b2141c32980b902d603cc117860f01ee03d432881410c52)) (q (ReplayFast.packedGroup 6 0x204213402181ca038c01040dd81ba3d0a090c17905e22cc202ec05d03f9029e05385232245046629089f682231eac35f86c121dd043e513832712c9031e063829e82070fec26c410185420ebc17581bc81ff14842988a2881f70d8c83940f9836209540954099813200743fd40f7804a1d9a077c3ad053d01d603a800881db084c00440dda0f2416406e907081d3413483c82cb1e85039e1d5832f0302086a070c32f0499035e10d833325e10326173931481770acc1da8f36815f074410d40ab84360ccc0c040a99cea3d0c83a82051d2102160428b76814b43fc5be84c881330294054407785ee051a025c04b088d01be00b8ad680db0a245b54003854218dc001404b856a1492022c04500963e3c1668eb280c70874009406180c22a9c1bd8a8280c30e241c18a7680bb001427784f31361015608891c48027453c009405380ba0732009c05921ea0184009405185522f7a009c05100264834081401380a20f041ec866d00261e7c59c920d00da0d74029897b12fa0dec0c682a880a7002c0c584f500de2a945568ac715aa0dec22f8100802701441e083d90cda002c02a806300a60d74009806f131225ec1bd80f7031a1f7c41c869b027225848e3898280df0f64336818b09ea2a948b587df10721a6c09c8a11238e2b1a009c35d0cde004c04c807680a70f041ec866d00162b344c28acb15422a243a9837b01ee1f6c3ef87bf0f0e2814145828d1526014c37189cb141a071c0d98ac30a3a11c4097851680a72a841bd8acb00162b3c02986070da21a9a031c05500a20f64336806306ba02ac344868700de25840c3861d0c3e12dc4be406f80a20d741e083d909ea284406986090a6201bc3f140ab80a2018c1ae805507820f640058013013226244c589770712181c07490a512f20e3c41b8960813313d456a86071d36042c77784c30a5e42d2031c05500a20f041ec89851596018c3448687141a034c304806f07ca3bba037d1b30789018e5658acd0ea6261433783c1159e031400983890c0e429474d838f02160f5c506405580160ca402a805100c601bc1ae83c107b219b40058a8d154a02641bd916b238e1f5c56387cb24be2a5c1c9903280ab0144037835d00aa0f02037c05100160ca4566406380a20f04005806306ba01bc344832901332624508818b0a6211845779187036501be1ae80558c2e015456a860701ad018e56689851512018c3448a0d070e034c0c182c107222a4c14681190cf62812031c61700c501b64c28acb15422aa41bd81890551015627a8987131619d402a406395961cb456780558c0e42e2029c06d13090146037805114fa25d427581af14f5014602c806f0d9e018c337805300aa02640284055815626144c3897b13160dec14387d90fba219442c8df50ade0152055c0c9021e0c640cc8aa315422a9c3cf84f10712181c54c8a9b08be2ce413d405180161b3c031866f07b606bc366805112aa02ec11889810d3a188c4c2898712ee0e243a6856101f211841d382510f4e25e436c828d142e21541b989730c3e21f443b897d0f7e1f2c05582e506920704111880e80a71b3c037805301331a340d7804280a71b3c337806f00a6026405789848133014c00586cf0cde4704037806d09d602648c68aa316de2b4c55e8d19158a33a40a040998d9e19bc03780990d520c8c11580d78016410a036c00b0cde2b2c5508acf0c0e0dec0c483bf00da1f640af86d710ca2b0c6fa812f0a3a0d6420640538d9e19bc964922300de0f6c0d782310c2e014c4c2898712ee2604230860704a21e9c0018979051a4242029c6cf035e01bc0218617046212341ed805309d62af430380d71d36042c77790ff263a131484890b321564b0c0dd83cc80a71b3c92781af00de010c366861712aa188c2f28231091a0f6c1d988c71196014c565860701ae3a6c7b3810b0b523bbc87f84c521221024855828f221a0f346968fc481af185c85b40c9863a0c0a05dc307151213ac54340af930e01de4bd8077131502660cc8077046101e600e82f880df01bc3674077801645ac3ec8865070604a42b78df480df493c03040638d9a1a2c354804280ab0e2402a829880a7014c55040558e560dca029c3db151101460288307254d01465458607151d013e04f8a7280970b2c3e04045855e3dba018cbab15fe2efc4038b948037118422e8b4a802b0ea40fb401184ee3eda004c00b00a6005454084030012015405783c9231e01bc1d5801b00220c548a780ad00b21adc018912909c2018c2dd86450d8e011435481d7009e012c1b0401580a6100c008800900aa0c541d580af0062014400a80d7097228e2028c0af001201541e4803100a644a41f08403231e01bc1d5801b00220c548a780ad00b202347538eb7029e185c68080510d0a12e406b804f003e0c940b3896f04ca091421d835280a3132c51c805080a7002402a920d015e0f248c7830100de0eac00d8011062a453c0568059006244a4031807700f21b141f480991d4e0b54029409981de0242029c0ad075602bc1e4801b00b2023475392ab1d6e039c0b6814f01f6010c18f896f1e06014a03cd20d231e0c0418a83ab00b2191447786c70a02011435481d7002a29e47538eb700a625ba03bc4050792483418a83ab229e016418680770d8a1a14345812100f2026406d80ed111a235c467818b083d) (ReplayFast.packedGroup 6 0x37606e8c5f194604dc6b893031a760adc015827d125e359209bcd651946037462f82cf0b6200ac13e81ed105e1e5404388531ab64bd46858d3a826303bc6178d3e81df0c04077407d875601f2095c4b9203d04862628694822f011c22a86bb23aa045a08cc059130d045e0fc81f28187042c7464039809200e2014c0290c1209ca001c059053e095400180c311410446069837d05ad001e01582e1259e001c3cb40878f2a214c3cb802b059e195c28a808681a3012c06840b98e7a02e2080c3dd045902ae055822081c3038411040a7a5f2029a07fc597020102ee1b280ba81fb1a2c38e40fb8332118422d8a4c81f316dc190807881ef079400440f58a5e046206ec0f501ba0ebc1d5800925a20cfc00940f581ee30bc07a40f781ba4b4207ac07504fa070410f40dd98ae0372077c3af0e820eac97d40e78f9e47540cf40dd801633bc1d790ff02ce33bc0b983ab02920362064c5810afe08349a7407f81fa121a025c09f009501ce2908527159d014603a840c806300c403a805900e603242db83e306424c9c89483d1234a04f4028807f09960eac1ca8345002a0a44335848a81af005411040c9806201cc09e84d080e701d4028816b002a468c01887210aed014667580728063002c0188075081a0f8c2db80d70816017c2a785490e3603741e28473071603d402c83d106422e3403c80c901ce0b04028403181ba0e2c38d83c50a9e150c2a4851d00b20f4407a807500b201b419485b904822e3430a80ef0be228ec03c80311216077206ec0d7038209f4387854f00ea005406e864525160782077c3ad23a605940b781ba81bb1c6c90940d781ae3ffc06e40e786d6071c51d845d0221014622292790df2014206ec05d01af01d406b819500fd035e38d8075079201fa064c25923a502e617580ee810f195c4da40858d9e15c2041c219001101fe03e8015050a0d0203ec3af25a20cea039c07500d901be2c4858500de1cea036c221002501ae0048e9080bb00240094057827a468a025c0090161011651b86310c5a137a01fc2ef0341007e91f863507a500562068015003e01142bd9121007d01162068015008238ca01cc06523aa1eca010c5fb046d007e00f80f5002a00e402c804519d60f9403e8617031e02340a586f10aea141c890821b234602c411788a124fa43f4042854700420d6c4f080c11502012c00d800b05f6147c0d9404b8096002c06e4045803e005401c83e500fa063c0468507224202c41178137030a091c2bd8f06803f04f400ac015003e1534047818f038a079402c821b01e6141c89080b11d4e06944508547016601141fc854f007e002c10d815700b901162a68131029e0e4c064800b03ae006c83c80fb1dae074c7a1401f802a071410d91210106007c00a818f0162448407981c500b2185c04781b4803f005489081c5003e00fe06b840a803f005489081c5007e007c1978144803f071402c80150c2e00fc2e0808f043606940c780b10a8e141c890833b073243f417781d900e6007a01fc015029e023c0e2821b034a063c05880f300ae448428380590c2e00fc19780e7071e04ec0c086ef044e442a01fc0590c2e0cec1cc90fd05de15d4005807302ae00fc0368244802b07140f1808706664ab4035840d05224a2c28380f3043603d402c803d0122064c2a3807f032e474c14f8015035e02e4978811707ce011205cc03d03aa14e40de83d103e9021e03581e3038a021a022c01b0089021e10d80f3234643f419d91a9002a048407b406b83c603e495683970dc60ccc0e2821b0172021c0db806b0c8a0a8c9029312810f03e40f192ad072e021c89480fe823f01fc51740ff812201fc52240f983c6071407c80f304361c4405c80e7072e0cec87e8a4503a249f2073c0f3032a461407340f9838a086c07980f9065e0b9c0e880d900fe022c048800b007a08b207cc50701e6071410d81e3067606541c8918501f2039c08f812b0baa1c4c3708163039603fa0b1c0f3032e15d48c1816302f907a602c83ee81f30b9c0ca918501f1078e0e281e3081a016430b803d012201fc12341e3838a0e848c280e1081503de16c81e50016409c7468ed320aa03dc79d41cf839e4892039c07304b601c20e7c5cf1101073602c929081ff03fc12241cb8016075a0c0c5850b824b1c0c041c7838e28d41b48a3e838f0dd41c08b8a838b48d478341c38b96073a0dec7370e3d06165398563023d05ee0bd9278808b01140c241bb8076064a0dac0f5048e151c19c829725b906ce82790470862412a0d7c15b002a477409041a388760b720c2cf6f218e3a740c290c08343256403841998dfe29620adc20702b5043e0878a310a622daa00dc01b04bd03fe07f819883374acc75882390dd2144a0ccca2b0a522d7a0c6cacb0c0a2b3a0c3d1510c4105e63dd8f3d0b52417207eccfb01f9059e1218d4282bf0ac47674157841e055a0adc38505fd055e87e81d682ab3b4c1da8f3a81df03bc0ab4139a0b2129c76b406d827201b20a6c14d03f607fa0a6d0751e86080c81d41478172078a0a0cf43209a0b2476b4139851214845b2409384f2024c509410f8a5e14ec51540938a622b3a033c10f0009001e3b8800700cd007e00f809282071ac4081405b82e2016a09bc1a9073904be02c88b482530164453412780b2233a072c18f05e9038e25388048103))) (q (q (ReplayFast.packedGroup 6 0x1bcc0064033808241647a180cb0a1e00cc81482b1209a1c5c2074033806601047a19059019641d40e487e70ec616a405f852b01723ec4727863900e100ce2da80411e864164065850f03921f9c3b1802f20ea16a481d806d014a1b0407082ab057a02d40198fb10afa170c0109029209a069431c80bf0cca05d42318098814f010482c8f430196143c0e487ed0f3200bc83a80a7019e40ec13482ab20f2324481440cf9e8641d40659059008207243f38763014e033c7d880ed0819033e82c802f0b52172c3e78e4f009a1adc31c837f20f1032e0f280c9801202a2053d05900823d0c2878083209a13f40c3404180824164282849f092241cc83880a70082141482c849120e2127c1b6907281771fac83c4041808241e4250849320e61eb48384041891a01041fe40b5a676143c83c82bd01ba4132053c44d020102162e285c7001900960a680251dad013e81d866f0109013633790590a0a036435d8e54804b40ec7a182d320b100066318e91021240a415680b503ca41d400086c1065a1f143e3919b109a0324149400180023ec402690751d2204240129029055a02d416c8e29091a037c3bb876d03d6418c97880011f62009481480b502120ab424680df0eee1db40f59063103a1d8c3ba919b0d82032427d829509a60d0c1e7404da0ea40a415680b5009e4162000d0750602070410c821f20520b6c15681e5009a0434360832d0f8a1f2488b877b0002070a026c2111f62085481d902920ea079416d82ad019e04e408686c108060cb4831804d0f89008e367802280cf033c01182d10022003c1e2904d057e04cc03340a589562b9406c40998132029c01f407396ae33dc25a800f0401004e0398013159101fe0ae8acf0a6a2aca032c01101d5018e1d28340809f169c07140438322034201dc65905761892018c68b0fe600c438e401da286103420583e1020d00662c2858709bd001e2d28205000d005e0fc8116802714bc561400f801e1a2c34786650e321c340d4801319ee0a8c052834f0722005c02781470676018a009c011001e1c643328013072239843c58019255d004e03a801d0026003c3458340803b004403a800f0d1e199438c8717035238f46cd803b00b215d40329151003a002c9388055012e045201dc2eb05e6085a007c0510cca1c6438685bb00760a8c00783fc807701d42ba80590cca1a5c0d4817f0a4601fc73b80bb00260b9c01d80428177056434b407f8196050c03f81cf0911018e91a80628163095c06d8522815b40bc7a582b71db90036006885480cb1c340324083801648f2031c08300c502760aa80bb02be3aaa008c0ad0162027406b8010813b02b4058809d011e0ffc3f580e50e2e0042056c0b1015a1032013c0ad0436009c10f40b1831e01d405840e18d82080c8e640dd897a198c36440d98b4e0f7a06bc03115010036005800c81a3048c1c78150819b0e0c36d40c7835a1e02060c0751a2a1032059c011016102ae03a83f1081901f66cd821a800701f4001409b80fa47f200ac07d0029007e03e801e812301f4063408b80fa0822038c07d020901be03e835480cb01f4038405b93b2077c1f3404f8a464812024c1e5001200ee338803b03ca06e43384047841e01bc88e403fa5e239dc75a403987364812014c00b1da5009e6cd807d015a005487a4023a0ea40ec83c85711dad008683a85c920c5004600880ad047d0046008809f0116002c0108f431e9610bc7a040218016008c04f80ad0022022c0108e951d2210bc74740238b5a16a484340218022002c05680390052008c02380211f6d008e0058011007200a483b80270136027c056809d01220194011876a8053027c04d8233001602b4127803f209a0d3c01090291f62223c01482b70c42416476b814908d100fe013863d04e6027c045800b004210bc7d7402180fa013c2c7809f01360084050816900b2034402d803f044100e603e809b013e02b404e80110122013c2c780210466002c0508059210e41d41279051069e00e4024804720ce3ed4200805b007e205a048c1e5166619c201cd02d111210e418b82b920ba052407584c52111008e03e88130ec2009c008804f0b0e163c04f808b034e002c04e80ad014205a40b8820500ca1dcc428822d007a151c059802320de2ba4834840109a600e43e78fb701a2016c06b80ab025639da01cc5870d6e1aec8458d0f0256494c841907f091a06fa011c09f0116002c04d824f087610bc048906d029e412a008c00b015a028404f8169022a09740118265002203444ec858f05fa012401c8027040a098c032863d0ed61d84574916120dd00e6011801102d203442c781150016028404d8f4b085e10947a04011815a097408a82650046091c00580590ce200440ce85cb00723d2c79284390c7a168c70f85e9049623440938273108e00f441f8547004a3aac8a880c11e6e19747a24039808e172c01385a900ca223c3b58773222e214448285df05b21adc184833d047900460058010804701f4123809b02c2027405680a1013e05dc0b8821b0442035c0d28023011e05b42058eb506f2033423a83fd0819008e03e8247015a097413281e50016027c0bb816902e2064c06c8023007a0bf45b981790496012499e84e500710366110821b01c20de406c4007859e001a03ec00b01ba03bc03e8d3e81bb366c06e86b70261) (ReplayFast.packedGroup 6 0x46c00489ac801b004c010400580ea00840018015000e01640058005003e1184094840b07ee00344f684e9002627fa00fc00500ea000c00384f509d6102c57083f7001a007c011856f00d211848a781e88047001c02c84611771007e002800b00ea00840018015000e0164230812f14be004e06a86c50d1a1a14011400d80ea271a002d14f00b2001c04b800509ea05ea002d14f00b2001c04b80fb0042000c19a844500360014034400b804201d400180ab0029000e010800d0682007c03a85070042003419b83ed0016000c00083e5004a00ac0ad801280570084000802b00c60be403d86e108fe0202015c59f0379007e010800d066e002c001839707421b8c9458025003e016c024402587ca00841e1914f000e016407d8097018e006a008d14f00ea0044206400d80ea06540064005a29e001c02c853101f5000e001800700b20014230800700b2453c25680a100ea45b40028aa1130a28343ad813e8047022c03c402180ea0174110801da46a014200cc0750815005e31a84768027414c01480c30399004625f8558801f063c0008075016500263ab831b087d00160028aa3032a0024006c0010165001600285750022283c0078ab507660024002800d07d6152429e82df15562b4c562844103b60eea002cacb023213d40024011802200160068004802304640078ab509ea152c565400f823200342798004801b0174005800d157a0c048a78acb024e000c1d1918d008a12b2006c70302310006028805900160002001c01d00220074010807f0026000c46b8acf131613d4118800508e233a408180190831000e010801300fe007428e852f00b22b2c3a68985031a2324092800f0c2e29f41c48003000a1cb4011802508de005c050809b023e0234047800d09460312012c059159621d400b8a6c8047215c43280230e0a1b4428b4003824a002c0c7920d00ae0cc41fc80430006463c056400f80b22b2c4c288c9024a2a840308189001e0aa455440218a3a462400ec01d2342024a00ec021003a468428e80770a6e2acc4c28a7d01a60e1c0128031130a008c002402580b22b2c304898503061b848f18c5103364acc28b8a93022604d43c287a104a6089401c8a6c804711c45fc4021803a4684506401d8a3a15b429882f704161b8400e80fd0ced00764b086e109d6282423880f10a2e314439e84b7011100662c68018802f06540254005800a453c5664005800a01645684005802e2b540028a11071a002c41b4017800a2844298801d0ada016456880051422008441e86ad08be19b400b8aac80431f845f882e31549007654b805915a2001475c8a10800b0014552800b004600440668ad4800b007401083890009008630586f10042002c02c91ee80430d941c78395152e2b543a7860b0a5e1c2443f8839004626240c58020804701642308ad080431d3c3e9401d80222b5200bc0a100ea0fd490f8d15080d003e03a801c801b023404780a1032a202c0a9874b1012128c02940018b6e18542cc8b8d07a2185c000807501f203cc06b90f9229e131438b8d9b012e006c04e805523a603fa001c003013e0242003c00b0003005c00091af000203240039079002e16ec011800d005a05040078b570d6e008425c9071091a41d47a185a9004a00ac748840320c647245b887b28057001c83c80170b76008c006802d0282003c5ab86b703ce40ec83a8f430b523b5c015802500024764831919301ce3ec2016c00d1dae001c83c8017004212e483880b7091a41d47a185a9004a032c96740258002003476b810b00d5008e0039079002e16ec81490f9000212340048f4320ea003476b8e9101520472000c0010043001c83c83f1002d00060008075000e01f483c400180ea102c0068ed71d22042c0039079002e12e483880b7091a079483a85bb034a175c0008c611e8616a470392cf20520504332837905ce0a940d883b7016201bc039400180ea102c02f81a5002e0f8c0068ed71d22042c0039079097e41cc25c903b0442000403391c10d1615d409680f51bd227c200bc40d001a3b5c82c802d0272001c83c90750b4e005c2de8095207602946f08fb0802f1034006813920b23b5c7a1801720520adc07b850e802f00340128f4320b204e476b802d20ea03643f387630fda1e64206800720f219940768fb100921f3c41786b7028246cc007811504da481a003c007005e41d435d8009001a3b5c00b8f43059e00142d884a903ca0ccc1708795010e214c83892e10a11001e748800d1dae005c7a19075021612a400340178cde003476b8021235e008c748802f041e41d400b8fb0805f003476b866f20761afc16385ec8047003451180228043003476b84a920b200b4206803520ea1aec06c803b0fce40a43b1804f008e3ec402481f2801b00342bd8050801b41d400680210d6e1aec83c84c500ca0482010c00d005e370483985ff019601047a190750b52354c3f59079150212ec838804d0cae00cc4f180371d22100c0104033801a00cc81487eb017e4534074404d8f2a1e4c42987630fe215f42ef86f70de60212019c00d019601047a19075017616a415c92e110d2218c3cc876313c61ecc748840320c50036006802f81060454114904c801b029c839905900823d0c0e487e70ec61fa4429802f019641d46a985ff006641e402686bb0b8a171c3f8857d0dee)) (q (ReplayFast.packedGroup 3 0x2400a866f06020074199817b00361c2c8b387db0f72044402881ab097202bc01f821a803b01d428380210006006400a801d1d6a4bc4206803d0b7628540588538803b01d4001801d0435004e0108075000600648c2832f017a4bc40134009804201d40018015015600148a78059000e025c00189f915c2273403a802108160fdc4b588a5002a00344fd801f0026002403c83b70a52106c4f84013800a453c03a8021000600544528059000e025c4fc840b07ee00344fd8ae1139a25ac3478012803f1a1c009c9b104c227f2004d14f000a0164003809700ea000c20583f515c227341fb896b114a01e41db841b13e2) (q (ReplayFast.packedGroup 2 0x4a6c0d190ce801b00240018ae1001a005c050811f07ca00841e1800500ea00548a7800100b21984343866501460a04008929b00523dcc84a90cf056e043a009c00b001221040608078801b003419d8020801b002401080750006005420583f710820032004c059229e001c0098445004201d4001801901f6) (ReplayFast.packedGroup 1 0x3c010800300160024570800500ea00548a78001000e016400680130d1e16ec14080110742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30776 : (runProg 6 (evenMask 217) (s30776,get4 s30776 0) p30776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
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
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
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
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h70 h72 h76 h86 h88 h90 h100 h102 h104 h108 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,Z7434,(R u1 Z3 1)⟩,⟨Z984,(R Z5055 u76 76),Z984,Z984⟩,⟨Z1817,Z5857,Z1817,Z1817⟩,⟨(R u22 Z2757 22),(R Z6591 u116 116),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3879,(R (R Z7561 u88 88) u116 116),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u22 Z1193 22),(R Z5233 u90 90),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2125,Z6146,Z2125,Z2125⟩,⟨Z2990,(R Z6776 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z556 79),(R Z4406 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,Z5463,Z1394,Z1394⟩,⟨Z2302,Z6264,Z2302,Z2302⟩,⟨Z3197,(R Z7157 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z757 79),(R Z4931 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u22 Z1514 22),Z5634,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2515 49),Z6412,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z7263,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R Z7486 u116 116),(R u65 Z34 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5099,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z1918 u102 102),Z5915,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2815 63),Z6627,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4100 u76 76),(R Z7636 u104 104),(R u79 (R u72 Z335 72) 79)⟩,⟨(R Z1283 u90 90),Z5264,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2148 44),Z6174,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3025 63),Z6837,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4502,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1410,Z5505,Z1410,Z1410⟩,⟨(R u38 Z2350 38),Z6308,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3226 u128 128),Z7186,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4964 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5703,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2541,Z6460,Z2541,Z2541⟩,⟨Z3531,(R Z7293 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R (R Z7509 u88 88) u116 116),(R u65 Z70 65)⟩,⟨(R u22 Z1080 22),Z5141,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u38 (R Z1950 u6 6) 38),Z6007,(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨Z2875,Z6672,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z441 65),Z4222,(R Z7698 u104 104),(R u65 Z441 65)⟩,⟨Z1301,Z5302,Z1301,Z1301⟩,⟨Z2180,Z6204,Z2180,Z2180⟩,⟨(R u44 Z3091 44),Z7057,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u70 Z702 70),Z4665,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5538 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2378,(R Z6356 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R Z7207 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z917,(R Z4995 u76 76),Z917,Z917⟩,⟨Z1644,Z5747,Z1644,Z1644⟩,⟨(R Z2593 u116 116),(R Z6524 u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3578,(R Z7336 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3842,(R Z7530 u88 88),Z141⟩,⟨Z1154,Z5191,Z1154,Z1154⟩,⟨(R u38 Z2044 38),(R Z6116 u88 88),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2943 113),Z6731,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z484,Z4338,(R (R Z7800 u104 104) u116 116),Z484⟩,⟨Z1364,(R Z5427 u90 90),Z1364,Z1364⟩,⟨Z2241,Z6231,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7096,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4904 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1497,(R Z5578 u90 90),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6387 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7231 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z967,(R Z5038 u76 76),Z967,Z967⟩,⟨(R u100 Z1752 100),Z5834,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2672 u36 36),Z6556,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3619,(R Z7396 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z7441 u116 116),(R u1 Z18 1)⟩,⟨Z988,Z5067,Z988,Z988⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5863,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u38 (R u22 Z2769 22) 38),Z6599,(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3884,(R (R Z7565 u88 88) u116 116),(R u65 Z238 65)⟩,⟨(R Z1207 u8 8),Z5243,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2134,Z6155,Z2134,Z2134⟩,⟨Z3002,Z6791,Z3002,Z3002⟩⟩,⟨⟨Z579,(R Z4415 u90 90),Z579,Z579⟩,⟨Z1398,Z5487,Z1398,Z1398⟩,⟨Z2326,Z6272,Z2326,Z2326⟩,⟨Z3201,Z7172,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z764 15),(R Z4935 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u22 Z1518 22),Z5650,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2527 113),(R Z6424 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R Z7274 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R (R Z7494 u88 88) u104 104),(R u1 Z39 1)⟩,⟨(R u22 Z1032 22),(R Z5110 u90 90),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1923,Z5960,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R (R Z6644 u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4112 u76 76),(R Z7649 u116 116),(R u79 Z344 79)⟩,⟨Z1289,Z5288,Z1289,Z1289⟩,⟨(R u44 Z2152 44),Z6184,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3050 127),Z7038,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4534,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1414,(R Z5510 u90 90),Z1414,Z1414⟩,⟨(R u38 Z2357 38),Z6316,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3237 63),Z7191,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4971 u76 76) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5729,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z6480,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3550,(R Z7308 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R Z7513 u88 88),(R u1 Z92 1)⟩,⟨(R u22 Z1087 22),Z5147,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2015,(R Z6020 u116 116),Z2015,Z2015⟩,⟨Z2883,Z6696,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z450 65),Z4238,(R Z7716 u104 104),(R u65 Z450 65)⟩,⟨Z1305,Z5306,Z1305,Z1305⟩,⟨(R Z2184 u108 108),Z6211,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7078,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u70 Z714 70),Z4686,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1469,(R Z5561 u90 90),Z1469,Z1469⟩,⟨Z2386,(R Z6363 u88 88),Z2386,Z2386⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z7212 u88 88) u116 116),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z934,(R Z5006 u76 76),Z934,Z934⟩,⟨(R (R Z1656 u88 88) u128 128),Z5751,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2597 49),Z6532,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3586,Z7351,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3849,(R Z7537 u88 88),(R (R Z166 u8 8) u36 36)⟩,⟨Z1171,Z5215,Z1171,Z1171⟩,⟨Z2104,Z6123,Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6748,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4356,(R Z7815 u116 116),(R Z507 u76 76)⟩,⟨Z1370,Z5436,Z1370,Z1370⟩,⟨(R u44 Z2248 44),(R Z6240 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3164 127),Z7106,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4916 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u22 Z1502 22),(R Z5582 u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6392 u88 88) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,Z7238,Z3327,Z3327⟩⟩,⟨⟨Z972,(R Z5042 u76 76),Z972,Z972⟩,⟨Z1765,Z5840,Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6562,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3637,(R Z7402 u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z7452,(R u65 Z22 65)⟩,⟨Z999,Z5071,Z999,Z999⟩,⟨(R u38 Z1873 38),Z5868,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2800 u102 102),Z6615,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),(R Z4062 u76 76),Z7576,(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨Z1242,Z5247,Z1242,Z1242⟩,⟨(R u44 Z2138 44),(R Z6160 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3012,(R (R Z6799 u88 88) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u44 Z585 44),Z4442,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1402,Z5492,Z1402,Z1402⟩,⟨Z2339,(R Z6283 u116 116),Z2339,Z2339⟩,⟨Z3212,Z7176,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z787 79),(R Z4954 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1530,Z5659,Z1530,Z1530⟩,⟨(R u113 Z2531 113),Z6442,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z7280 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3758,(R Z7500 u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1069,(R Z5114 u90 90),Z1069,Z1069⟩,⟨(R u38 Z1929 38),Z5968,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2849 127),Z6660,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4138,(R Z7672 u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1293,Z5292,Z1293,Z1293⟩,⟨Z2156,Z6192,Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z7043,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,Z4548,Z671,Z671⟩,⟨Z1427,(R Z5521 u90 90),Z1427,Z1427⟩,⟨(R u38 Z2363 38),(R Z6340 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3244 63),(R Z7195 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u22 Z877 22),(R (R Z4975 u76 76) u90 90),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5735,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6494,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3560,(R (R Z7313 u88 88) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R (R Z7519 u88 88) u116 116),(R u65 Z116 65)⟩,⟨(R u22 (R Z1097 u6 6) 22),Z5174,(R u22 (R Z1097 u6 6) 22),(R u22 (R Z1097 u6 6) 22)⟩,⟨(R Z2024 u104 104),Z6102,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R Z6703 u116 116),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z460,Z4243,(R Z7730 u116 116),Z460⟩,⟨Z1309,Z5310,Z1309,Z1309⟩,⟨(R Z2188 u108 108),Z6220,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3124,(R Z7083 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z720,Z4706,Z720,Z720⟩,⟨Z1479,(R Z5566 u90 90),Z1479,Z1479⟩,⟨(R Z2395 u102 102),(R Z6372 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3268 63),Z7216,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z948,(R Z5010 u76 76),Z948,Z948⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5821,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6539,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z7374 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3861,(R (R Z7546 u88 88) u104 104),(R u72 Z179 72)⟩,⟨(R Z1179 u88 88),Z5220,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2110,Z6130,Z2110,Z2110⟩,⟨Z2971,Z6752,Z2971,Z2971⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4366,(R Z7832 u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨Z1377,Z5447,Z1377,Z1377⟩,⟨(R u44 Z2255 44),Z6248,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3177,Z7118,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z748 79),(R Z4920 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1506,(R Z5586 u90 90),Z1506,Z1506⟩,⟨(R u44 Z2466 44),(R Z6398 u88 88),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3357,(R Z7245 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z976,(R Z5047 u76 76),Z976,Z976⟩,⟨(R Z1788 u36 36),Z5845,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2732 113),Z6568,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3644,(R Z7409 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3704,(R Z7472 u104 104),(R u65 Z28 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5094,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1897,Z5872,Z1897,Z1897⟩,⟨(R (R Z2804 u86 86) u102 102),Z6622,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4078 u76 76),(R Z7617 u104 104),(R u15 Z320 15)⟩,⟨Z1274,Z5260,Z1274,Z1274⟩,⟨Z2144,Z6167,Z2144,Z2144⟩,⟨(R Z3016 u90 90),(R Z6826 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4482,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1406,Z5501,Z1406,Z1406⟩,⟨Z2345,Z6290,Z2345,Z2345⟩,⟨Z3222,(R Z7181 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z794 79),(R Z4960 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5688,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),Z6452,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,Z7289,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3762,(R Z7504 u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1074 u86 86),Z5135,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z1936 38),Z5991,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2859,Z6667,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z4194,Z7687,(R u1 Z426 1)⟩,⟨Z1297,Z5297,Z1297,Z1297⟩,⟨Z2170,Z6199,Z2170,Z2170⟩,⟨Z3075,(R Z7050 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z694,Z4636,Z694,Z694⟩,⟨(R Z1442 u90 90),(R Z5530 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2367,Z6348,Z2367,Z2367⟩,⟨(R u127 Z3255 127),(R Z7203 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4980 u76 76),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1628,Z5740,Z1628,Z1628⟩,⟨(R u113 Z2574 113),Z6504,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3566,(R Z7319 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R (R Z7524 u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z1130,Z5187,Z1130,Z1130⟩,⟨Z2029,Z6108,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6708 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z476,(R Z4314 u90 90),(R (R Z7751 u104 104) u116 116),Z476⟩,⟨Z1341,(R Z5419 u90 90),Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6226,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7091 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4716,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1491,(R Z5573 u90 90),Z1491,Z1491⟩,⟨(R Z2400 u102 102),(R (R Z6376 u88 88) u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3272 63),Z7226,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z952,(R Z5033 u76 76),Z952,Z952⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5828,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,Z6547,Z2665,Z2665⟩,⟨Z3615,(R Z7382 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3874,(R (R Z7551 u88 88) u104 104),(R u1 Z213 1)⟩,⟨(R u22 Z1184 22),(R Z5228 u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2116,Z6136,Z2116,Z2116⟩,⟨Z2982,(R Z6761 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R u15 Z531 15),(R Z4390 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1389,Z5456,Z1389,Z1389⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6255,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3190,Z7135,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z752 79),(R Z4925 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1510,Z5604,Z1510,Z1510⟩,⟨(R (R Z2504 u104 104) u128 128),Z6406,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3417,Z7253,Z3417,Z3417⟩⟩,⟨⟨Z980,(R Z5051 u76 76),Z980,Z980⟩,⟨(R u100 Z1798 100),Z5850,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),Z6579,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,Z7423,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,Z7435,(R u1 Z5 1)⟩,⟨Z985,Z5058,Z985,Z985⟩,⟨(R u100 Z1848 100),Z5858,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u22 Z2766 22),(R Z6592 u116 116),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7562 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1195 22),(R Z5234 u90 90),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2130,Z6147,Z2130,Z2130⟩,⟨Z2992,Z6777,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),(R Z4410 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1395,Z5484,Z1395,Z1395⟩,⟨Z2318,(R Z6266 u104 104),Z2318,Z2318⟩,⟨Z3198,Z7159,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z759 15),(R Z4932 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u22 Z1515 22),Z5639,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2524 49),Z6415,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,Z7268,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3732,Z7488,Z35⟩,⟨Z1023,Z5100,Z1023,Z1023⟩,⟨(R Z1919 u102 102),Z5918,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),Z6628,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4102 u76 76),(R Z7640 u116 116),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),Z5265,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2149 44),(R Z6178 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3037 63),(R (R Z6866 u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4510,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1411,Z5506,Z1411,Z1411⟩,⟨Z2351,Z6310,Z2351,Z2351⟩,⟨(R Z3227 u128 128),Z7187,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4965 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5704,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z6464,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3536,Z7296,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R Z7510 u88 88),(R u65 Z71 65)⟩,⟨(R u22 Z1081 22),Z5144,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1978,Z6015,Z1978,Z1978⟩,⟨Z2878,(R Z6691 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z446 65),Z4226,Z7703,(R u65 Z446 65)⟩,⟨Z1302,Z5303,Z1302,Z1302⟩,⟨Z2181,(R Z6206 u104 104),Z2181,Z2181⟩,⟨Z3093,Z7071,Z3093,Z3093⟩⟩,⟨⟨Z703,Z4678,Z703,Z703⟩,⟨Z1447,(R Z5539 u90 90),Z1447,Z1447⟩,⟨Z2380,(R Z6358 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3260 127),(R (R Z7208 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z922,(R Z4999 u76 76),Z922,Z922⟩,⟨(R Z1653 u88 88),Z5748,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6526,Z2594,Z2594⟩,⟨Z3579,(R Z7340 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3843,(R (R Z7532 u88 88) u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨Z1155,(R Z5208 u90 90),Z1155,Z1155⟩,⟨(R (R Z2055 u8 8) u36 36),Z6118,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u113 Z2946 113),(R Z6734 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z492,Z4346,(R Z7801 u104 104),Z492⟩,⟨Z1366,(R Z5428 u90 90),Z1366,Z1366⟩,⟨(R u44 Z2243 44),Z6232,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3154 127),(R Z7100 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4906 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1499,(R Z5579 u90 90),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6388 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,Z7234,Z3320,Z3320⟩⟩,⟨⟨Z969,(R Z5039 u76 76),Z969,Z969⟩,⟨(R u100 Z1753 100),Z5835,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2673 u36 36),(R Z6558 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3620,(R Z7399 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z7442,(R u65 Z19 65)⟩,⟨Z989,Z5068,Z989,Z989⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5864,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u38 (R u22 Z2773 22) 38),Z6600,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R Z7566 u88 88),(R u65 Z239 65)⟩,⟨Z1235,Z5244,Z1235,Z1235⟩,⟨Z2135,Z6156,Z2135,Z2135⟩,⟨Z3003,(R Z6794 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u44 Z580 44),(R Z4416 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1399,Z5489,Z1399,Z1399⟩,⟨Z2329,Z6278,Z2329,Z2329⟩,⟨Z3203,Z7173,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z765 15),(R Z4936 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1519,Z5655,Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z6428,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R (R Z7275 u104 104) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7497 u88 88),(R u1 Z43 1)⟩,⟨Z1063,(R Z5111 u90 90),Z1063,Z1063⟩,⟨(R u38 Z1925 38),Z5963,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2841 127),(R Z6648 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4114 u76 76),Z7650,(R u79 Z346 79)⟩,⟨Z1290,Z5289,Z1290,Z1290⟩,⟨Z2153,Z6186,Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R Z7039 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4538,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1415,(R Z5514 u90 90),Z1415,Z1415⟩,⟨Z2358,Z6320,Z2358,Z2358⟩,⟨(R u63 Z3238 63),Z7192,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z864,(R (R Z4972 u76 76) u90 90),Z864,Z864⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5730,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6483 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3551,(R Z7309 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,(R Z7514 u88 88),(R u1 Z100 1)⟩,⟨(R u22 Z1089 22),Z5168,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2016,Z6023,Z2016,Z2016⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z6699,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4239,(R Z7717 u104 104),(R u65 Z452 65)⟩,⟨Z1306,Z5307,Z1306,Z1306⟩,⟨(R Z2185 u108 108),Z6212,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7080,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u70 Z715 70),Z4690,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1470,(R Z5562 u90 90),Z1470,Z1470⟩,⟨Z2387,(R Z6364 u88 88),Z2387,Z2387⟩,⟨(R u63 Z3265 63),(R Z7213 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z939,(R Z5007 u76 76),Z939,Z939⟩,⟨(R (R Z1657 u88 88) u128 128),Z5752,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2598 49),Z6535,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R Z7359 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3854,(R (R Z7539 u88 88) u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1174,Z5216,Z1174,Z1174⟩,⟨Z2105,Z6124,Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6749,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4358,(R Z7829 u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨Z1371,Z5439,Z1371,Z1371⟩,⟨(R u44 Z2249 44),Z6242,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3165 127),(R Z7111 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4917 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1503,(R Z5583 u90 90),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6394 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,Z7239,Z3351,Z3351⟩⟩,⟨⟨Z973,(R Z5043 u76 76),Z973,Z973⟩,⟨Z1784,Z5841,Z1784,Z1784⟩,⟨(R u49 Z2719 49),Z6563,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,(R (R Z7404 u88 88) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R Z7461 u104 104),(R u65 Z23 65)⟩,⟨Z1004,Z5072,Z1004,Z1004⟩,⟨(R u38 Z1874 38),Z5869,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2801 u86 86),Z6616,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z300,(R (R Z4066 u76 76) u90 90),(R Z7581 u104 104),Z300⟩,⟨Z1259,Z5254,Z1259,Z1259⟩,⟨(R u44 Z2139 44),Z6163,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3013 u90 90),(R (R Z6803 u88 88) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z618,Z4458,Z618,Z618⟩,⟨Z1403,Z5495,Z1403,Z1403⟩,⟨Z2342,(R Z6284 u116 116),Z2342,Z2342⟩,⟨Z3213,Z7177,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z788 79),(R Z4955 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1536,Z5660,Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6444,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,Z7281,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R Z7501 u88 88),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),Z5127,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z1930 38),(R Z5976 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2850 127),(R Z6662 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z4146,Z7676,Z406⟩,⟨Z1294,Z5294,Z1294,Z1294⟩,⟨Z2167,Z6194,Z2167,Z2167⟩,⟨(R u127 Z3062 127),(R Z7046 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z690,Z4550,Z690,Z690⟩,⟨Z1429,(R Z5525 u90 90),Z1429,Z1429⟩,⟨Z2364,Z6342,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R Z7199 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u22 Z881 22),(R (R Z4976 u76 76) u90 90),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R u49 Z2551 49),Z6495,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3561,(R Z7316 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R Z7520 u88 88),(R u65 Z117 65)⟩,⟨(R u22 (R Z1100 u6 6) 22),Z5176,(R u22 (R Z1100 u6 6) 22),(R u22 (R Z1100 u6 6) 22)⟩,⟨(R Z2025 u104 104),Z6103,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R Z6704 u116 116),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z471,Z4246,(R Z7731 u116 116),Z471⟩,⟨Z1310,Z5311,Z1310,Z1310⟩,⟨Z2189,(R Z6222 u116 116),Z2189,Z2189⟩,⟨(R u63 Z3125 63),(R Z7084 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4710,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1480,(R Z5568 u90 90),Z1480,Z1480⟩,⟨(R Z2396 u102 102),(R (R Z6373 u88 88) u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3269 63),(R Z7220 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z949,(R Z5011 u76 76),Z949,Z949⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5824,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6540,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,Z7375,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),Z3866,(R (R Z7548 u88 88) u104 104),(R u100 (R u72 Z180 72) 100)⟩,⟨(R Z1180 u88 88),Z5221,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2112,Z6131,Z2112,Z2112⟩,⟨Z2977,Z6754,Z2977,Z2977⟩⟩,⟨⟨Z512,(R Z4370 u90 90),(R Z7852 u116 116),Z512⟩,⟨Z1382,Z5450,Z1382,Z1382⟩,⟨(R u44 Z2258 44),Z6250,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3183,(R Z7121 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z749 79),(R Z4922 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1507,Z5591,Z1507,Z1507⟩,⟨Z2478,(R Z6399 u88 88),Z2478,Z2478⟩,⟨Z3359,Z7246,Z3359,Z3359⟩⟩,⟨⟨Z977,(R Z5048 u76 76),Z977,Z977⟩,⟨(R Z1789 u36 36),Z5847,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2733 113),Z6571,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3645,Z7412,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3725,(R Z7473 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5095,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1911,Z5883,Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),Z6623,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4080 u76 76),Z7628,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1277,Z5261,Z1277,Z1277⟩,⟨Z2145,Z6168,Z2145,Z2145⟩,⟨(R Z3017 u90 90),Z6827,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4490,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1407,Z5502,Z1407,Z1407⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨Z3223,Z7182,Z3223,Z3223⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4961 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1549 u90 90),Z5689,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),Z6454,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,(R Z7290 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3763,(R (R Z7505 u88 88) u104 104),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1075,Z5136,Z1075,Z1075⟩,⟨(R u38 Z1938 38),Z5992,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2860,Z6668,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z434 65),(R Z4198 u90 90),(R Z7690 u104 104),(R u65 Z434 65)⟩,⟨Z1298,Z5299,Z1298,Z1298⟩,⟨Z2171,Z6200,Z2171,Z2171⟩,⟨(R u44 Z3085 44),Z7051,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z695 u6 6),Z4649,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5531 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u38 Z2368 38),(R Z6350 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3256 127),(R Z7204 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4988 u76 76),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1629,Z5741,Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6512,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R Z7329 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R Z7527 u88 88),(R u65 Z128 65)⟩,⟨Z1141,Z5188,Z1141,Z1141⟩,⟨(R u38 Z2032 38),Z6110,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2930 49),Z6710,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z478,Z4318,(R Z7752 u104 104),Z478⟩,⟨Z1343,(R Z5420 u90 90),Z1343,Z1343⟩,⟨(R Z2237 u108 108),Z6227,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4718,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1494,(R Z5574 u90 90),Z1494,Z1494⟩,⟨Z2401,(R Z6378 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3273 63),Z7227,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z960,(R Z5034 u76 76),Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5830,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),Z6548,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3616,(R Z7385 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3875,(R Z7553 u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u22 Z1186 22),(R Z5229 u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2119,Z6139,Z2119,Z2119⟩,⟨Z2984,Z6762,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z550 79),(R Z4394 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,Z5460,Z1390,Z1390⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6256,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3194,Z7150,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z753 79),(R Z4926 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u22 Z1511 22),Z5605,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6408,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3418,(R Z7254 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z981,(R Z5052 u76 76),Z981,Z981⟩,⟨(R u100 Z1799 100),Z5853,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),Z6580,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,Z7424,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,Z7436,(R u1 Z6 1)⟩,⟨Z986,Z5062,Z986,Z986⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5859,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u38 Z2767 38),Z6595,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R Z7563 u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1197 22),Z5236,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2131,Z6148,Z2131,Z2131⟩,⟨Z2994,(R Z6779 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z562 u76 76),(R Z4413 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1396,Z5485,Z1396,Z1396⟩,⟨Z2319,(R Z6268 u104 104),Z2319,Z2319⟩,⟨Z3199,(R Z7170 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z761 15),(R Z4933 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1516,Z5647,Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6416,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,(R Z7269 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7489 u88 88),(R u1 Z37 1)⟩,⟨(R u22 Z1025 22),(R Z5103 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1920 u102 102),(R Z5942 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6632 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4106 u76 76),Z7641,(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),Z5266,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2150 44),(R Z6180 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3045 127),(R Z6867 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4522,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1412,Z5507,Z1412,Z1412⟩,⟨Z2352,Z6311,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z7188 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4966 u76 76) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5705,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6468 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3538,Z7305,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3774,(R Z7511 u88 88),Z88⟩,⟨(R u22 Z1083 22),Z5145,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2001,Z6016,Z2001,Z2001⟩,⟨Z2880,(R Z6692 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z447 65),Z4230,Z7710,(R u65 Z447 65)⟩,⟨Z1303,Z5304,Z1303,Z1303⟩,⟨Z2182,(R Z6208 u104 104),Z2182,Z2182⟩,⟨Z3101,Z7074,Z3101,Z3101⟩⟩,⟨⟨(R u70 Z705 70),Z4680,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1452,(R Z5540 u90 90),Z1452,Z1452⟩,⟨Z2381,(R Z6360 u88 88),Z2381,Z2381⟩,⟨(R u127 Z3261 127),(R Z7209 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z925,(R Z5004 u76 76),Z925,Z925⟩,⟨(R (R Z1654 u88 88) u128 128),Z5749,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2595 49),Z6527,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3581,Z7341,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3847,(R Z7533 u88 88),(R (R Z164 u8 8) u36 36)⟩,⟨Z1167,Z5211,Z1167,Z1167⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6735,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z503,Z4350,Z7806,Z503⟩,⟨Z1367,(R Z5429 u90 90),Z1367,Z1367⟩,⟨(R u44 Z2245 44),Z6236,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3162 127),(R Z7104 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4907 u76 76) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1500,(R Z5580 u90 90),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6390 u88 88) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R Z7235 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z970,(R Z5040 u76 76),Z970,Z970⟩,⟨(R u100 Z1754 100),Z5838,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2700,(R Z6559 u116 116),Z2700,Z2700⟩,⟨Z3632,(R Z7400 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7443,(R u65 Z20 65)⟩,⟨Z990,Z5069,Z990,Z990⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5866,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨Z2781,(R Z6604 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u72 (R u70 Z275 70) 72),(R Z4054 u76 76),Z7567,(R u72 (R u70 Z275 70) 72)⟩,⟨Z1236,Z5245,Z1236,Z1236⟩,⟨Z2136,(R Z6158 u116 116),Z2136,Z2136⟩,⟨Z3005,(R Z6795 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u44 Z581 44),(R Z4418 u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1400,Z5490,Z1400,Z1400⟩,⟨Z2330,Z6280,Z2330,Z2330⟩,⟨Z3210,(R Z7174 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4952 u76 76) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u22 Z1520 22),Z5656,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2529 113),Z6436,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,(R Z7276 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R (R Z7498 u88 88) u116 116),(R u1 Z44 1)⟩,⟨Z1064,(R Z5112 u90 90),Z1064,Z1064⟩,⟨(R u38 Z1926 38),Z5964,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2846 127),(R Z6652 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(R Z4118 u76 76),(R (R Z7670 u104 104) u116 116),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1291,Z5290,Z1291,Z1291⟩,⟨Z2154,Z6188,Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z7040,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4540,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1418,(R Z5518 u90 90),Z1418,Z1418⟩,⟨(R u38 Z2359 38),Z6326,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3239 63),Z7193,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u22 Z875 22),(R (R Z4973 u76 76) u90 90),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5732,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6488,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,(R Z7310 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R (R Z7515 u88 88) u104 104),(R u1 Z104 1)⟩,⟨(R u22 Z1091 22),Z5169,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2019,Z6027,Z2019,Z2019⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6700,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z455,Z4240,Z7721,Z455⟩,⟨Z1307,Z5308,Z1307,Z1307⟩,⟨(R Z2186 u108 108),Z6218,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7081,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z716,Z4694,Z716,Z716⟩,⟨Z1471,(R Z5563 u90 90),Z1471,Z1471⟩,⟨Z2390,(R Z6368 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R Z7214 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z940,(R Z5008 u76 76),Z940,Z940⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5817,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,Z7360,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3858,(R Z7542 u88 88),(R u72 Z173 72)⟩,⟨(R Z1176 u88 88),Z5218,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2107,Z6126,Z2107,Z2107⟩,⟨Z2961,(R Z6750 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4362,(R (R Z7830 u104 104) u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨Z1375,Z5440,Z1375,Z1375⟩,⟨(R u44 Z2252 44),Z6244,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3166 127),(R Z7115 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4918 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1504,(R Z5584 u90 90),Z1504,Z1504⟩,⟨Z2454,(R Z6395 u88 88),Z2454,Z2454⟩,⟨Z3352,Z7240,Z3352,Z3352⟩⟩,⟨⟨Z974,(R Z5044 u76 76),Z974,Z974⟩,⟨(R Z1786 u36 36),Z5842,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),Z6566,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3641,(R Z7407 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,Z7466,(R u65 Z24 65)⟩,⟨Z1010,(R Z5088 u90 90),Z1010,Z1010⟩,⟨(R u38 Z1879 38),Z5870,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6619 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4070 u76 76),Z7586,(R u15 Z315 15)⟩,⟨Z1260,Z5255,Z1260,Z1260⟩,⟨(R u44 Z2140 44),Z6164,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3014 u90 90),(R Z6804 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z619 15),Z4466,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1404,Z5497,Z1404,Z1404⟩,⟨Z2343,Z6286,Z2343,Z2343⟩,⟨Z3220,Z7178,Z3220,Z3220⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R Z4958 u76 76),(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨Z1542,Z5661,Z1542,Z1542⟩,⟨(R u113 Z2533 113),Z6446,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,(R Z7287 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R Z7502 u88 88),(R u65 Z64 65)⟩,⟨(R Z1071 u86 86),Z5130,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1932 38),Z5980,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2852 127),(R Z6663 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4178,Z7683,(R u1 Z414 1)⟩,⟨Z1295,Z5295,Z1295,Z1295⟩,⟨Z2168,Z6195,Z2168,Z2168⟩,⟨(R u127 Z3063 127),Z7047,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4630,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1438,(R Z5528 u90 90),Z1438,Z1438⟩,⟨(R u38 Z2365 38),Z6343,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3253 127),Z7200,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z888,(R (R Z4977 u76 76) u90 90),Z888,Z888⟩,⟨Z1617,Z5737,Z1617,Z1617⟩,⟨(R u113 Z2572 113),Z6496,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3563,(R (R Z7317 u88 88) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R Z7521 u88 88),(R u65 Z118 65)⟩,⟨(R u22 (R Z1101 u6 6) 22),Z5178,(R u22 (R Z1101 u6 6) 22),(R u22 (R Z1101 u6 6) 22)⟩,⟨(R Z2027 u104 104),Z6104,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R Z6706 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z472,Z4248,Z7732,Z472⟩,⟨Z1311,Z5312,Z1311,Z1311⟩,⟨(R u44 Z2191 44),(R Z6223 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3126 63),(R Z7085 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4712,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1481,(R Z5570 u90 90),Z1481,Z1481⟩,⟨Z2397,(R (R Z6374 u88 88) u104 104),Z2397,Z2397⟩,⟨(R u63 Z3270 63),Z7223,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z950,(R Z5030 u76 76),Z950,Z950⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5825,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6544 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R (R Z7380 u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z186 72) 100),Z3868,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1181,(R Z5222 u90 90),Z1181,Z1181⟩,⟨Z2113,Z6132,Z2113,Z2113⟩,⟨Z2978,(R Z6757 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z518 15),(R Z4374 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1387,Z5451,Z1387,Z1387⟩,⟨(R u44 Z2261 44),Z6252,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3184,Z7126,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4923 u76 76) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u22 Z1508 22),Z5600,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6400 u88 88),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3412,Z7247,Z3412,Z3412⟩⟩,⟨⟨Z978,(R Z5049 u76 76),Z978,Z978⟩,⟨(R u100 Z1796 100),Z5848,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),Z6572,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3647,Z7419,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3726,Z7484,(R u65 Z30 65)⟩,⟨(R Z1020 u116 116),Z5097,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1912,Z5887,Z1912,Z1912⟩,⟨Z2806,Z6624,Z2806,Z2806⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4094 u76 76),(R Z7631 u116 116),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1280,Z5262,Z1280,Z1280⟩,⟨Z2146,Z6170,Z2146,Z2146⟩,⟨Z3018,(R Z6832 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),Z4494,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1408,Z5503,Z1408,Z1408⟩,⟨Z2348,(R Z6294 u88 88),Z2348,Z2348⟩,⟨(R Z3224 u128 128),Z7184,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4962 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1550 u86 86),Z5694,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2538 113),Z6455,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,(R Z7291 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3764,(R Z7506 u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 Z1077 22),Z5137,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u38 Z1941 38),Z5996,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2871,Z6670,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z437 65),Z4210,(R Z7694 u116 116),(R u65 Z437 65)⟩,⟨Z1299,Z5300,Z1299,Z1299⟩,⟨Z2172,Z6202,Z2172,Z2172⟩,⟨Z3086,Z7052,Z3086,Z3086⟩⟩,⟨⟨(R Z696 u6 6),Z4650,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5535 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2375,(R Z6352 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3257 127),(R Z7205 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4989 u76 76),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1630,Z5743,Z1630,Z1630⟩,⟨(R u113 Z2576 113),Z6519,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3574,Z7331,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R (R Z7528 u88 88) u116 116),(R u65 Z129 65)⟩,⟨Z1150,Z5189,Z1150,Z1150⟩,⟨(R u38 Z2033 38),Z6112,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2932 49),Z6711,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z481,Z4322,(R Z7766 u116 116),Z481⟩,⟨Z1355,(R Z5423 u90 90),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6228,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7093 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4724,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1495,(R Z5575 u90 90),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6379 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),Z7228,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z964,(R Z5035 u76 76),Z964,Z964⟩,⟨Z1712,Z5832,Z1712,Z1712⟩,⟨(R Z2670 u36 36),Z6554,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3617,(R Z7392 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3876,(R (R Z7554 u88 88) u116 116),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1187,(R Z5231 u90 90),Z1187,Z1187⟩,⟨Z2121,Z6140,Z2121,Z2121⟩,⟨Z2986,Z6763,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),(R Z4398 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1392,Z5461,Z1392,Z1392⟩,⟨Z2295,Z6258,Z2295,Z2295⟩,⟨Z3195,(R (R Z7155 u104 104) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z754 79),(R Z4929 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1512,Z5606,Z1512,Z1512⟩,⟨(R u49 Z2509 49),Z6410,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,Z7255,Z3420,Z3420⟩⟩,⟨⟨Z982,(R Z5053 u76 76),Z982,Z982⟩,⟨(R u100 Z1800 100),Z5855,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),Z6587,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3663,(R Z7427 u104 104),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R Z7437 u104 104),(R u1 Z9 1)⟩,⟨Z987,Z5066,Z987,Z987⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5860,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u22 Z2768 22),Z6596,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R (R Z7564 u88 88) u116 116),(R u65 Z237 65)⟩,⟨Z1200,Z5241,Z1200,Z1200⟩,⟨Z2133,Z6154,Z2133,Z2133⟩,⟨Z2997,Z6782,Z2997,Z2997⟩⟩,⟨⟨(R u44 Z569 44),(R Z4414 u90 90),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1397,Z5486,Z1397,Z1397⟩,⟨Z2321,Z6270,Z2321,Z2321⟩,⟨Z3200,(R Z7171 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z762 15),(R Z4934 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u22 Z1517 22),Z5648,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2526 113),Z6420,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,Z7270,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R Z7490 u88 88),(R u1 Z38 1)⟩,⟨(R u22 Z1031 22),(R Z5104 u90 90),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z1922 u102 102),Z5947,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6640 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4110 u76 76),Z7642,(R u79 Z343 79)⟩,⟨Z1287,Z5267,Z1287,Z1287⟩,⟨(R u44 Z2151 44),Z6182,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3049 127),Z7037,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4530,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1413,Z5508,Z1413,Z1413⟩,⟨(R u38 Z2356 38),Z6312,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3235 63),Z7190,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4968 u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5728,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6472,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3539,(R Z7307 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7512 u88 88),(R u1 Z91 1)⟩,⟨(R u22 Z1085 22),Z5146,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2002,(R Z6019 u116 116),Z2002,Z2002⟩,⟨Z2881,Z6695,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z449 65),Z4237,(R (R Z7715 u104 104) u116 116),(R u65 Z449 65)⟩,⟨Z1304,Z5305,Z1304,Z1304⟩,⟨(R Z2183 u108 108),Z6210,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7075 u104 104),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u70 Z711 70),Z4682,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1468,(R Z5541 u90 90),Z1468,Z1468⟩,⟨Z2384,(R Z6362 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3262 127),(R Z7211 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z926,(R Z5005 u76 76),Z926,Z926⟩,⟨(R Z1655 u128 128),Z5750,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 Z2596 49),Z6528,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3585,Z7342,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3848,(R (R Z7536 u88 88) u116 116),(R Z165 u36 36)⟩,⟨Z1168,Z5214,Z1168,Z1168⟩,⟨Z2095,Z6122,Z2095,Z2095⟩,⟨(R u113 Z2953 113),Z6747,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4354,Z7813,(R (R Z506 u76 76) u90 90)⟩,⟨Z1369,(R Z5430 u90 90),Z1369,Z1369⟩,⟨(R u44 Z2246 44),(R Z6238 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3163 127),Z7105,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4910 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1501,(R Z5581 u90 90),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6391 u88 88) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z7236,Z3325,Z3325⟩⟩,⟨⟨Z971,(R Z5041 u76 76),Z971,Z971⟩,⟨(R Z1763 u102 102),Z5839,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6560 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,(R Z7401 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z7451,(R u65 Z21 65)⟩,⟨Z998,Z5070,Z998,Z998⟩,⟨Z1871,Z5867,Z1871,Z1871⟩,⟨Z2790,Z6608,Z2790,Z2790⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),(R Z4056 u76 76),(R Z7571 u104 104),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1239,Z5246,Z1239,Z1239⟩,⟨(R u44 Z2137 44),(R Z6159 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3008,(R Z6798 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u44 Z584 44),Z4422,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1401,Z5491,Z1401,Z1401⟩,⟨Z2338,(R Z6282 u116 116),Z2338,Z2338⟩,⟨Z3211,Z7175,Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z4953 u76 76),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1529,Z5658,Z1529,Z1529⟩,⟨(R u113 Z2530 113),(R Z6440 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R Z7277 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7499 u88 88),(R u1 Z45 1)⟩,⟨Z1065,(R Z5113 u90 90),Z1065,Z1065⟩,⟨(R u38 Z1927 38),Z5966,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2847 127),Z6659,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),Z4130,(R Z7671 u104 104),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1292,Z5291,Z1292,Z1292⟩,⟨Z2155,Z6190,Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z7042,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4546,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1425,(R Z5519 u90 90),Z1425,Z1425⟩,⟨(R u38 Z2362 38),Z6336,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3242 63),Z7194,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u22 Z876 22),(R (R Z4974 u76 76) u90 90),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5734,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6492,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3555,(R Z7312 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R Z7518 u88 88),(R u65 Z115 65)⟩,⟨(R u22 Z1094 22),Z5172,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2022,Z6028,Z2022,Z2022⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z6701 u116 116),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z459,Z4242,Z7728,Z459⟩,⟨Z1308,Z5309,Z1308,Z1308⟩,⟨Z2187,Z6219,Z2187,Z2187⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7082 u88 88),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u70 Z717 70),Z4696,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1478,(R Z5564 u90 90),Z1478,Z1478⟩,⟨Z2393,(R Z6371 u88 88),Z2393,Z2393⟩,⟨(R u63 Z3267 63),Z7215,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z941,(R Z5009 u76 76),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5819,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6538,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3593,(R Z7370 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z3860,(R Z7544 u88 88),(R u100 (R u72 Z174 72) 100)⟩,⟨(R Z1177 u88 88),Z5219,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2108,Z6128,Z2108,Z2108⟩,⟨Z2965,Z6751,Z2965,Z2965⟩⟩,⟨⟨(R Z510 u90 90),Z4364,(R (R Z7831 u104 104) u116 116),(R Z510 u90 90)⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨(R u44 Z2254 44),Z6246,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3175,Z7116,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z747 79),(R Z4919 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u22 Z1505 22),(R Z5585 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u44 Z2465 44),(R Z6396 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3355,(R Z7241 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z975,(R Z5045 u76 76),Z975,Z975⟩,⟨(R Z1787 u36 36),Z5843,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2731 113),Z6567,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3642,(R (R Z7408 u88 88) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R Z7470 u104 104),(R u65 Z25 65)⟩,⟨(R Z1017 u88 88),Z5091,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1885,Z5871,Z1885,Z1885⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6620 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4074 u76 76),Z7587,(R u15 Z318 15)⟩,⟨Z1273,Z5256,Z1273,Z1273⟩,⟨Z2141,Z6166,Z2141,Z2141⟩,⟨(R Z3015 u90 90),Z6817,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z620 15),Z4470,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1405,Z5499,Z1405,Z1405⟩,⟨Z2344,Z6288,Z2344,Z2344⟩,⟨Z3221,Z7180,Z3221,Z3221⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z4959 u76 76),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5662,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),Z6448,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z7288,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R Z7503 u88 88),(R u65 Z65 65)⟩,⟨(R Z1072 u86 86),Z5134,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z1935 38),Z5988,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2855,(R Z6664 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z4186,(R Z7685 u116 116),(R u1 Z415 1)⟩,⟨Z1296,Z5296,Z1296,Z1296⟩,⟨Z2169,Z6196,Z2169,Z2169⟩,⟨Z3071,Z7049,Z3071,Z3071⟩⟩,⟨⟨(R Z693 u6 6),Z4634,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5529 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u38 Z2366 38),Z6346,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3254 127),(R Z7202 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z906,(R (R Z4978 u76 76) u90 90),Z906,Z906⟩,⟨Z1627,Z5739,Z1627,Z1627⟩,⟨(R u113 Z2573 113),Z6500,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3564,(R Z7318 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R Z7523 u88 88),(R u65 Z126 65)⟩,⟨Z1129,Z5179,Z1129,Z1129⟩,⟨(R Z2028 u104 104),Z6106,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6707 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z475,Z4250,(R Z7745 u116 116),Z475⟩,⟨Z1314,(R Z5418 u90 90),Z1314,Z1314⟩,⟨Z2229,(R Z6224 u116 116),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4714,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1482,(R Z5572 u90 90),Z1482,Z1482⟩,⟨(R Z2398 u102 102),(R (R Z6375 u88 88) u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3271 63),(R Z7224 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z951,(R Z5032 u76 76),Z951,Z951⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5826,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6546,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R Z7381 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3873,(R (R Z7550 u88 88) u104 104),(R u1 Z206 1)⟩,⟨(R u22 Z1183 22),(R Z5224 u90 90),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2115,Z6135,Z2115,Z2115⟩,⟨Z2981,Z6760,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z524 15),(R Z4378 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1388,Z5452,Z1388,Z1388⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6254,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3189,Z7127,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z751 79),(R Z4924 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u22 Z1509 22),Z5601,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6404,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3413,Z7249,Z3413,Z3413⟩⟩,⟨⟨Z979,(R Z5050 u76 76),Z979,Z979⟩,⟨(R u100 Z1797 100),Z5849,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),(R Z6576 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,Z7421,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3727,Z7485,(R u65 Z31 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5098,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1917,Z5911,Z1917,Z1917⟩,⟨(R u63 Z2814 63),Z6626,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4098 u76 76),Z7632,(R u79 (R u72 Z334 72) 79)⟩,⟨(R Z1282 u90 90),Z5263,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2147 44),Z6172,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3024 63),(R Z6836 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4498,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1409,Z5504,Z1409,Z1409⟩,⟨Z2349,Z6298,Z2349,Z2349⟩,⟨(R Z3225 u128 128),(R Z7185 u116 116),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4963 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5702,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),Z6456,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3528,Z7292,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R Z7508 u88 88),(R u65 Z69 65)⟩,⟨(R u22 Z1078 22),Z5140,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u38 (R Z1948 u6 6) 38),Z6000,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨Z2872,Z6671,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z440 65),Z4212,Z7695,(R u65 Z440 65)⟩,⟨Z1300,Z5301,Z1300,Z1300⟩,⟨Z2179,Z6203,Z2179,Z2179⟩,⟨(R u44 Z3087 44),(R Z7054 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z697 u6 6),Z4658,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1445 u76 76),(R Z5536 u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2377,(R Z6354 u88 88),Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R Z7206 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4990 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1631,Z5745,Z1631,Z1631⟩,⟨(R u113 Z2577 113),Z6520,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3575,Z7332,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R Z7529 u88 88),(R u65 Z130 65)⟩,⟨Z1153,Z5190,Z1153,Z1153⟩,⟨Z2038,(R Z6114 u88 88),Z2038,Z2038⟩,⟨(R u113 Z2940 113),Z6712,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z483,Z4326,(R Z7799 u104 104),Z483⟩,⟨Z1363,(R Z5424 u90 90),Z1363,Z1363⟩,⟨(R Z2240 u108 108),Z6230,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7094 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4730,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1496,(R Z5577 u90 90),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6380 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩,⟨⟨Z966,(R Z5036 u76 76),Z966,Z966⟩,⟨(R Z1736 u36 36),Z5833,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2671 u36 36),Z6555,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3618,(R Z7395 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3878,(R Z7555 u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1191,(R Z5232 u90 90),Z1191,Z1191⟩,⟨Z2122,(R Z6144 u104 104),Z2122,Z2122⟩,⟨Z2989,(R Z6765 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z555 79),(R Z4402 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1393,Z5462,Z1393,Z1393⟩,⟨Z2300,Z6260,Z2300,Z2300⟩,⟨Z3196,(R Z7156 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z755 79),(R Z4930 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1513,Z5607,Z1513,Z1513⟩,⟨(R u49 Z2511 49),Z6411,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,Z7256,Z3451,Z3451⟩⟩,⟨⟨Z983,(R Z5054 u76 76),Z983,Z983⟩,⟨Z1808,Z5856,Z1808,Z1808⟩,⟨Z2753,Z6588,Z2753,Z2753⟩,⟨Z3671,Z7432,Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30776 ok30776)
