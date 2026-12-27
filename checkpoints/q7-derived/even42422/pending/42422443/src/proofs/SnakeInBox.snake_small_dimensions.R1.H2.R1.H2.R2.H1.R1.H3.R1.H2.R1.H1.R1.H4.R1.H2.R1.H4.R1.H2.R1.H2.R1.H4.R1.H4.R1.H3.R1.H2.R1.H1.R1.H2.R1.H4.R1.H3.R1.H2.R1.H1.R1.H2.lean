import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s38461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 8117513223126915891208) (lf 57349)) (node (lf 1564815) (lf 981863889643962384) (lf 8560172056890246201400) (lf 1564815)) (node (lf 15369674949) (lf 954876381975183438) (lf 15369674949) (lf 15369674949)) (node (lf 7986815079) (lf 1044940126306500620) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188963496369373188) (lf 3277145) (lf 7453232284685629177876) (lf 1188963496369373188)) (node (lf 12550791339) (lf 9150539902853831098384) (lf 1044950569519480914) (lf 12550791339)) (node (lf 113813078204559) (lf 9150548926545760272430) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 105014500917286) (lf 1974385) (lf 1974385))) (node (node (lf 44533509529617) (lf 963877532305375248) (lf 101160438923300) (lf 44533509529617)) (node (lf 1548473) (lf 1116994970222805016) (lf 1548473) (lf 1548473)) (node (lf 118211661586583) (lf 8855392024062220468288) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147497) (lf 990896933730746424) (lf 8121147497) (lf 8121147497))) (node (node (lf 84626873552489231146975240) (lf 878307492667850806) (lf 882798992701292586) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 9150422815860589019164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 9298276037806919712880) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445859000902036996286) (lf 127558314950736) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597575) (lf 3195187) (lf 7231871351402665394188) (lf 1597575)) (node (lf 15100813469) (lf 819747500822282256) (lf 1044936275868319800) (lf 15100813469)) (node (lf 15637995717) (lf 1117010366607327318) (lf 15637995717) (lf 15637995717)) (node (lf 1621357445551800420) (lf 1004406080929234964) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 80396297311661228071944203) (lf 3228003) (lf 8117396136133673811988) (lf 80396297311661228071944203)) (node (lf 1540236) (lf 783712100156669976) (lf 1540236) (lf 1540236)) (node (lf 7583965201) (lf 7822284278442500816950) (lf 7583965201) (lf 7583965201)) (node (lf 17181843694) (lf 990896932522786854) (lf 17181843694) (lf 17181843694))) (node (node (lf 1543675923) (lf 113262784528408) (lf 111056043720740) (lf 1543675923)) (node (lf 101717107957927) (lf 963886874261880856) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967193) (lf 8265096221399022469198) (lf 8120967193) (lf 8120967193)) (node (lf 8255135803) (lf 909834883244310596) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 963877535526600768) (lf 1044936275599491120) (lf 1286173)) (node (lf 12685107357) (lf 8265096193911231774748) (lf 12685107357) (lf 12685107357)) (node (lf 778319) (lf 1004384089891045384) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 5460866824533992112136) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 828739304498331660) (lf 4630683653)) (node (lf 1368103) (lf 7895990169053459496976) (lf 1044938474891575356) (lf 1368103)) (node (lf 1053962173398212802) (lf 8264961095818015064110) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175145129) (lf 1044916484390510612) (lf 16175145129) (lf 16175145129))) (node (node (lf 10537246859) (lf 3375481) (lf 8117477200926966628372) (lf 10537246859)) (node (lf 1071961176664260750) (lf 116559507521560) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953375891) (lf 9298276005921082507318) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712098005) (lf 122608834625584) (lf 16712098005) (lf 16712098005))) (node (node (lf 1220629) (lf 138551552344088) (lf 91264834207782) (lf 1220629)) (node (lf 66524816023577) (lf 1135039055815114776) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 9150666037728258162766) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227553852) (lf 909835989198389318) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 103914654638221) (lf 1135020366734786638) (lf 108857020432432) (lf 103914654638221)) (node (lf 516151) (lf 9298275991627431346204) (lf 516151) (lf 516151)) (node (lf 876647) (lf 1004413776705437704) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 666607518889443336) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 990868890010124300) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 7822284257551779889168) (lf 108858899562566) (lf 8486322024707295297670)) (node (lf 7315529797) (lf 8855301942174068244526) (lf 7315529797) (lf 7315529797)) (node (lf 13429788193594314408036) (lf 108864469516324) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745239183) (lf 3383707) (lf 93463857414180) (lf 11745239183)) (node (lf 16308953267) (lf 1116988373152940056) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 8855419042361449857082) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 1004418177570586674) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 131952670957680) (lf 891803992932794406) (lf 3691192343)) (node (lf 1531963) (lf 7600842270470639566876) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 9298276022413756923988) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 1004418179181199434) (lf 974943) (lf 974943))) (node (node (lf 221199) (lf 1135026965952036954) (lf 828760193340211250) (lf 221199)) (node (lf 141300197728417) (lf 1116992774421282870) (lf 141300197728417) (lf 141300197728417)) (node (lf 1990851) (lf 105012756086796) (lf 1990851) (lf 1990851)) (node (lf 3277083) (lf 828737105475076104) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 90119) (lf 3309863) (lf 6789068428839538032652) (lf 90119)) (node (lf 2214830105) (lf 1134986279256260624) (lf 8117459206319666413624) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 1080977171541786702) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 122604942622732) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907719) (lf 3473755) (lf 765693305882492948) (lf 9731907719)) (node (lf 15772115115) (lf 8855401004873196158992) (lf 15772115115) (lf 15772115115)) (node (lf 999912930287337614) (lf 9150566940944269787182) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695761) (lf 860288695038050342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907429036952849072140) (lf 1116982327450206224) (lf 882808885621522468) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 963875879145439256) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 8265105220901695832128) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 105015709368376) (lf 8121032761) (lf 8121032761))) (node (node (lf 6107389979) (lf 1116999922186387510) (lf 93465736773674) (lf 6107389979)) (node (lf 68723570860061) (lf 8855301932278463594524) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 105014501302310) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 1004423677276291154) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3424567) (lf 909804095509233676) (lf 1335443)) (node (lf 1008911880453062800) (lf 954855489643642896) (lf 8117450201319434911804) (lf 1008911880453062800)) (node (lf 15570878660) (lf 1117012565630582874) (lf 15570878660) (lf 15570878660)) (node (lf 136905372803303) (lf 891817739512496148) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3211625) (lf 8117414150532183326740) (lf 13624254603)) (node (lf 61026184060971) (lf 927827290380009496) (lf 61026184060971) (lf 61026184060971)) (node (lf 63227757764691) (lf 8265069186607118663734) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986896947) (lf 105014501408806) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422773267) (lf 117658683621400) (lf 115454224498724) (lf 3422773267)) (node (lf 100617327796375) (lf 1135023662652096536) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 8043744299713359953998) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 107758515519556) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 1080969474624847936) (lf 909830483788398640) (lf 51129237020685)) (node (lf 12953559197) (lf 8043744272225569259548) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 1004393985495842824) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 7231754255613330292744) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 846753703007846412) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 9150368766067990708240) (lf 8560199085085080240196) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 7600896323561772761134) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 105014500835364) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246853) (lf 3506553) (lf 1044916484390387732) (lf 10537246853)) (node (lf 62126769446959) (lf 131952670539800) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929188018558074372242) (lf 8043645209526441345082) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990869) (lf 115461539381296) (lf 1990869) (lf 1990869))) (node (node (lf 10182981044251920580612) (lf 878307490923020316) (lf 828753596270444582) (lf 10182981044251920580612)) (node (lf 1405189058732695576) (lf 837761900137103388) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9224371956933029609626) (lf 8265105231896812109908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025498287898684) (lf 122608834707526) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 121508719730837) (lf 1080980469741125716) (lf 990902974870536240) (lf 121508719730837)) (node (lf 1564855) (lf 954858789789138990) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 990896930509520904) (lf 1892581) (lf 1892581)) (node (lf 3522827) (lf 828737101985349640) (lf 3522827) (lf 3522827)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 8560280119092047478796) (lf 11208351879)) (node (lf 128105521160329) (lf 8855301925681393827856) (lf 990902974870585418) (lf 128105521160329)) (node (lf 7315529741) (lf 8265069182209072152622) (lf 7315529741) (lf 7315529741)) (node (lf 7584210991) (lf 12818448420) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3506559) (lf 103358119936036) (lf 11745222791)) (node (lf 102816619585683) (lf 927841584031383576) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295916741) (lf 9150666026733141884986) (lf 14295916741) (lf 14295916741)) (node (lf 7986667575) (lf 882806686598291512) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 819750800632234030) (lf 990883183661285414) (lf 12282159251)) (node (lf 33539064422427) (lf 8264925057125391384604) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389402717) (lf 9298140915524447191126) (lf 8389402717) (lf 8389402717)) (node (lf 2105583) (lf 1044957722653294666) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 1135030264486920288) (lf 8560172053591711318066) (lf 1319067)) (node (lf 1153027620231151776) (lf 1008908582387449914) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 882782499154460684) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8117414143935113560072) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 76969035464716) (lf 1106053)) (node (lf 2214797329) (lf 7084252365015470014480) (lf 909828287046959160) (lf 2214797329)) (node (lf 98531217821735768159698950) (lf 981901278274338900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 1004393986301149204) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342520453) (lf 3375457) (lf 909808493555744788) (lf 11342520453)) (node (lf 129204361715851) (lf 9150566924451595370512) (lf 129204361715851) (lf 129204361715851)) (node (lf 6510223439) (lf 9150666020136072118318) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184976) (lf 1004410480183771174) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 88520417976457) (lf 11275624472) (lf 103361341259812) (lf 88520417976457)) (node (lf 31339772698647) (lf 1135012667535654936) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120885333) (lf 9298140903429819285568) (lf 8120885333) (lf 8120885333)) (node (lf 17249018089) (lf 1004410481660166204) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550643867) (lf 963877535123947578) (lf 97863783039024) (lf 12550643867)) (node (lf 1423205656064114716) (lf 7896134290838605381660) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9298167940976811344028) (lf 107764958093380) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034753) (lf 115455969452114) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3211577) (lf 76973062094860) (lf 872488965)) (node (lf 417827) (lf 1080956279210246160) (lf 909830484191166524) (lf 417827)) (node (lf 15570878600) (lf 1135030262674980960) (lf 15570878600) (lf 15570878600)) (node (lf 15638257833) (lf 105013293219860) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624369291) (lf 3285391) (lf 7748515297854340235284) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 1080949679992307736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102158438020455122562727954) (lf 8855392018564662329398) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056435) (lf 891817740988891178) (lf 2056435) (lf 2056435))) (node (node (lf 12013707411) (lf 123156241842200) (lf 990907372917112868) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1117010363385823256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 9298122896727891165262) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 1004418178778546244) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 1135012667535679552) (lf 1044938474622779440) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 9298122869240100470812) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474209) (lf 860288693024784392) (lf 141302345474209) (lf 141302345474209)) (node (lf 3187075) (lf 630578721870413832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882786900221427845) (lf 3547567) (lf 8560172032700990390284) (lf 882786900221427845)) (node (lf 100616656707719) (lf 8264961079325340647440) (lf 1044942872669454404) (lf 100616656707719)) (node (lf 5436432397) (lf 8855274920576303972398) (lf 5436432397) (lf 5436432397)) (node (lf 16040943787) (lf 105015306240036) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3375485) (lf 990873289130475540) (lf 5301739535)) (node (lf 1369155862660497424) (lf 837765192095219736) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6241820755) (lf 9298023806540972556346) (lf 6241820755) (lf 6241820755)) (node (lf 16711983317) (lf 882810542271004722) (lf 16711983317) (lf 16711983317))) (node (node (lf 117108525670547) (lf 1008913529384468508) (lf 7453367402570055188518) (lf 117108525670547)) (node (lf 106115288719529) (lf 963862689703706652) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321755) (lf 8265123246295321624660) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606779068) (lf 990900776048754758) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8117414157133615939732) (lf 1008923977362178134) (lf 127550328799280) (lf 8117414157133615939732)) (node (lf 70922862567473) (lf 1116988376374771758) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876131) (lf 122604674187272) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 990866690986606600) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 828743699055018004) (lf 13356032135)) (node (lf 1044936279962468488) (lf 7896134284241535614992) (lf 990902975944425546) (lf 1044936279962468488)) (node (lf 7315628045) (lf 7896161322331974303790) (lf 7315628045) (lf 7315628045)) (node (lf 16175194319) (lf 122609640030244) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 92369916657680) (lf 115454224236580) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1116992771199516696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 7896134310629814681664) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 891817741928415288) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 927837191689322542) (lf 1044926380263669798) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 7084369465202851627036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 9150666042126304673878) (lf 6241820701) (lf 6241820701)) (node (lf 2056431) (lf 115461539381328) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 92368640606224) (lf 846777890384609336) (lf 1826977)) (node (lf 614467) (lf 927847087629516864) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 909804095509356556) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 8117450172732132589576) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 76971182948364) (lf 1597573)) (node (lf 6509830161) (lf 8855139796094808195088) (lf 101162318168120) (lf 6509830161)) (node (lf 15503909063) (lf 1135023665605214292) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 860288693830090772) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3490145) (lf 81371108605972) (lf 2885787659)) (node (lf 1540266) (lf 9150666003643397701648) (lf 1540266) (lf 1540266)) (node (lf 53331750412305) (lf 7822257256844736544822) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279994892218925104) (lf 105014501179430) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 87970662170764) (lf 107214597963800) (lf 990899676335603748) (lf 87970662170764)) (node (lf 65424633258023) (lf 1008919572671741976) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120885273) (lf 9150666030031676768320) (lf 8120885273) (lf 8120885273)) (node (lf 2056315) (lf 103361341546556) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 927848738507571264) (lf 909828284765110320) (lf 12550627467)) (node (lf 106115557187741) (lf 9150512887853136592924) (lf 106115557187741) (lf 106115557187741)) (node (lf 1826911) (lf 860264503768612872) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 122610311331932) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 7453313345080875483148) (lf 1409392645)) (node (lf 160531180961796) (lf 6862972500923845558288) (lf 103361341423676) (lf 160531180961796)) (node (lf 50033081278475) (lf 6863008546213539004462) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835899561) (lf 990896931314827284) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 15944059559947) (lf 3482023) (lf 7453376399873705295892) (lf 15944059559947)) (node (lf 96218744414351) (lf 100066832859160) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211795902611) (lf 8855446061760190873654) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 105015977410608) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 131954482479128) (lf 127550597431332) (lf 12013756563)) (node (lf 1515577) (lf 1080987063388209176) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 9298140911126400680014) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019261) (lf 1044942872669577284) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736230924) (lf 1008919577168183374) (lf 990899676335603760) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 9150593952646429409308) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564941984) (lf 1004410478170505224) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 7231790284410349322248) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 8117477196528920117260) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 8855274904083629555728) (lf 990899677409542212) (lf 6715398561535624495238)) (node (lf 7315628107) (lf 7822284274044454305838) (lf 7315628107) (lf 7315628107)) (node (lf 1126030764498567338) (lf 105015977410596) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301723143) (lf 3473789) (lf 91264834125860) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 963865983540641816) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995624981) (lf 8855392020763685584954) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072805) (lf 1004411580500721714) (lf 2072805) (lf 2072805))) (node (node (lf 14295474325) (lf 107214598897718) (lf 8560172046994641551398) (lf 14295474325)) (node (lf 16711688377) (lf 1116985077034582044) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605909) (lf 9150593983432754987092) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 111063492853834) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 1117010368419266646) (lf 1044956066809086000) (lf 270363)) (node (lf 96718788228421268288241696) (lf 927841590071377974) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 105012755988492) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 801715507710803976) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271621) (lf 3293523) (lf 990873288056274964) (lf 13745036271621)) (node (lf 10994520702000933650442) (lf 9150512881256066826256) (lf 115455969345616) (lf 10994520702000933650442)) (node (lf 100949364644900102929465414) (lf 9150539919346505515054) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911055) (lf 127550328922148) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361882121) (lf 837759150552727568) (lf 1044932977064558628) (lf 44531361882121)) (node (lf 12685041813) (lf 963872580610506776) (lf 12685041813) (lf 12685041813)) (node (lf 1761367) (lf 9150512907644345892928) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 101161445752888) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893641) (lf 1080971124630487086) (lf 828755797172748330) (lf 1677893641)) (node (lf 7010609527555859234970) (lf 7084387479601361141788) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890978005) (lf 9298167939321234718810) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023647) (lf 120952655151184) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 864770297587499024) (lf 7453367412465659838520) (lf 1826971)) (node (lf 1663171) (lf 1008911880922333248) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 122604942393356) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 945830694042075144) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 990866692060708872) (lf 155653)) (node (lf 1826959) (lf 1008885487810838544) (lf 882806689282687032) (lf 1826959)) (node (lf 14295801989) (lf 963883581229940814) (lf 14295801989) (lf 14295801989)) (node (lf 7047274567) (lf 1044957718492545036) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188963496839159814) (lf 3293529) (lf 747678907372978196) (lf 1188963496839159814)) (node (lf 11745452171) (lf 9298113855443775946768) (lf 1044956067077619804) (lf 11745452171)) (node (lf 131405532717199) (lf 9298122879135705120814) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 122606686961702) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82208726765350394861289480) (lf 1008895936393117712) (lf 990893079265738788) (lf 82208726765350394861289480)) (node (lf 1515669) (lf 1135009369000722456) (lf 1515669) (lf 1515669)) (node (lf 135804116066455) (lf 9150539929242110165056) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295481) (lf 990893079467360312) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269787) (lf 927841589735833654) (lf 7453376411968333201450) (lf 1269787)) (node (lf 1548349) (lf 7600923335263932383260) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 105012756471820) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 7248535632) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3309875) (lf 7231889365801174908940) (lf 1204363)) (node (lf 12953329809) (lf 837761899331797008) (lf 7453367414664683094076) (lf 12953329809)) (node (lf 13356277897) (lf 1135024765116842070) (lf 13356277897) (lf 13356277897)) (node (lf 1621361843598311524) (lf 882810540257738772) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9597722763) (lf 3309923) (lf 828743702544842772) (lf 9597722763)) (node (lf 1433647) (lf 819740897712504856) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 8265006136212335362102) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 1004423674323501094) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1812111379) (lf 116553869975576) (lf 990902974870536228) (lf 1812111379)) (node (lf 135802102669491) (lf 1008922871206674456) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549291054145634328) (lf 8855392031758801862734) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599027) (lf 1004413780731969604) (lf 16980599027) (lf 16980599027))) (node (node (lf 18143888187405) (lf 981891934036115520) (lf 101162317971504) (lf 18143888187405)) (node (lf 16980091067) (lf 8855392004271011168284) (lf 16980091067) (lf 16980091067)) (node (lf 1843423) (lf 105012487553032) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 630578717843881992) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 7231970430594467725324) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 8043564121643404345360) (lf 891820483728162884) (lf 10846928735012479320070)) (node (lf 981897982089117834) (lf 8855256906177794457646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712016041) (lf 105013293449236) (lf 16712016041) (lf 16712016041))) (node (node (lf 86321394720901) (lf 3408249) (lf 909808495837659156) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 117659019165720) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 7600923351756606799930) (lf 133605092909203) (lf 133605092909203)) (node (lf 2040051) (lf 111063492804656) (lf 2040051) (lf 2040051))) (node (node (lf 46731190542357) (lf 107213659275292) (lf 91266713255974) (lf 46731190542357)) (node (lf 1405158271937331224) (lf 1135043453861691416) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956933029675210) (lf 9298239990318203011150) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227422780) (lf 909835982755938374) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121506840682637) (lf 963886881576763476) (lf 990900775847247920) (lf 121506840682637)) (node (lf 516143) (lf 837765199477293102) (lf 516143) (lf 516143)) (node (lf 942183) (lf 105012487913480) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 74770012209160) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 1044912086343876620) (lf 10134560903)) (node (lf 101716168335497) (lf 7896071233846752313360) (lf 990900776921169990) (lf 101716168335497)) (node (lf 5436383245) (lf 9150449847353957941294) (lf 5436383245) (lf 5436383245)) (node (lf 1957999) (lf 122608834625572) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3408255) (lf 93465736462372) (lf 13892722831)) (node (lf 12550824083) (lf 1135002771930857496) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785989) (lf 9150566947541339553850) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 990889780932476978) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 136350717468792) (lf 909818389563260966) (lf 5838675991)) (node (lf 33539064487979) (lf 7822203199355556839452) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 8265123247394833252438) (lf 6510321749) (lf 6510321749)) (node (lf 115457138689183988937637950) (lf 990902981514461258) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 1080987066810892384) (lf 846774591849726002) (lf 778267)) (node (lf 869299194305118368) (lf 1135007172930797622) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 860285394758287372) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 7231970428395444469768) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 6936642381429482881036) (lf 155655)) (node (lf 2214830097) (lf 756690508969115664) (lf 891813888537444408) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 1117005968560816206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 105013292859412) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342520455) (lf 3490139) (lf 765693307761541140) (lf 11342520455)) (node (lf 15771984011) (lf 9150548910053085855760) (lf 15771984011) (lf 15771984011)) (node (lf 1071978770998050958) (lf 8855446057362144362542) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695729) (lf 1004403883113906214) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82209907429036952849072136) (lf 1116999919636250640) (lf 103359462211620) (lf 82209907429036952849072136)) (node (lf 31339772796967) (lf 1008911876090232856) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 8855401031261475225664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259417144) (lf 101162318291000) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85232590957988797898440714) (lf 864793393975787578) (lf 1044928579286925354) (lf 85232590957988797898440714)) (node (lf 68723839311901) (lf 9150449837458353291292) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 105015306608690) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067521) (lf 1044950575089516626) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3506487) (lf 76971183046668) (lf 1597587)) (node (lf 303139) (lf 963862688898400272) (lf 8560172059089269456956) (lf 303139)) (node (lf 13289160840) (lf 1135026964140097626) (lf 13289160840) (lf 13289160840)) (node (lf 16175145191) (lf 1004411578487455764) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476787339) (lf 3309929) (lf 846758101054357524) (lf 11476787339)) (node (lf 25841409253391) (lf 954848888546885656) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 9150512902146787754038) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332403) (lf 122606687453222) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 117660831105048) (lf 120952453726244) (lf 5570453523)) (node (lf 135801968418983) (lf 981902372551442456) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978123) (lf 8265105228598277226574) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 122608700489796) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 1080971125838446656) (lf 103359462211632) (lf 51131384569877)) (node (lf 16980123837) (lf 8265105201110486532124) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 860280996443275272) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 630578719991365640) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 7453367388276404027404) (lf 10000375941)) (node (lf 100617059377319) (lf 9297942718657935556624) (lf 909834884116725828) (lf 100617059377319)) (node (lf 5436432453) (lf 7822257252446690033710) (lf 5436432453) (lf 5436432453)) (node (lf 7315742763) (lf 122606686879780) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 3539321) (lf 81371108868116) (lf 702640716170477700)) (node (lf 62125695688721) (lf 136350717116440) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206032956583854226) (lf 8265006138411358617658) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980582629) (lf 120959097602096) (lf 16980582629) (lf 16980582629))) (node (node (lf 10182981046450943836164) (lf 927831143905607708) (lf 828753598149492774) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 864783497901375516) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 8855401042256591503444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599005) (lf 945864786217418822) (lf 16980599005) (lf 16980599005))) (node (node (lf 121508719730829) (lf 1117009268907638868) (lf 111057922768944) (lf 121508719730829)) (node (lf 1564847) (lf 963865989043896366) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 1044940126038065160) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 846751500763267080) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 990868891083964428) (lf 13355835527)) (node (lf 101166412513416) (lf 9150449830861283524624) (lf 1044946171204337738) (lf 101166412513416)) (node (lf 7315628101) (lf 8855364992568851546158) (lf 7315628101) (lf 7315628101)) (node (lf 7449731119) (lf 6375997476) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 3539327) (lf 107756703318052) (lf 13892706439)) (node (lf 133603213631667) (lf 954863182198259736) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 9298239979323086733370) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130803) (lf 882810542673657912) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 837765199141748782) (lf 91266713518118) (lf 14429642899)) (node (lf 67624059232299) (lf 8855220867485170778140) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321693) (lf 8855446079352376918102) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 111063493083210) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 1117024662070427760) (lf 1044932977333436466) (lf 1319063)) (node (lf 1153027620231119008) (lf 1080966176425508922) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315726437) (lf 1004410478438940684) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 846751503984590856) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 828739301008506892) (lf 1138821)) (node (lf 4362346521) (lf 7600761199080276983824) (lf 945857082321141816) (lf 4362346521)) (node (lf 14430101703) (lf 1008922876038611028) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 860280997248581652) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342585993) (lf 3408225) (lf 81369229557780) (lf 11342585993)) (node (lf 8633913991695749628042) (lf 8855446040869469945872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 9298239972726016966702) (lf 7583965263) (lf 7583965263)) (node (lf 111225344864161882050265136) (lf 891817740720455718) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 720655664502898824) (lf 13087604760) (lf 909834881834975268) (lf 720655664502898824)) (node (lf 65424767508519) (lf 954876376337989656) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167513) (lf 8855446067257749012544) (lf 5839167513) (lf 5839167513)) (node (lf 17249018041) (lf 1004411581171810364) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698127515) (lf 1008908582051905594) (lf 846777889042399280) (lf 14698127515)) (node (lf 1423205656265465884) (lf 8043708243428550230044) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1135030266232520860) (lf 115461539487826) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 1044956072647655516) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 801717704855011340) (lf 1409359877)) (node (lf 1368227) (lf 1116985076229275664) (lf 8117477222917199183932) (lf 1368227)) (node (lf 15570862216) (lf 1117024660258488432) (lf 15570862216) (lf 15570862216)) (node (lf 136905372803301) (lf 81370236452884) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3375473) (lf 8117450179329202356244) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 1116978477548142616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020456222074355730) (lf 9150539923744552026166) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990867) (lf 909832139498405930) (lf 1990867) (lf 1990867))) (node (node (lf 14161191059) (lf 123151745310744) (lf 1044950569250865188) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1135024762163740696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 8265123242996786741326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 990899682979577924) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 1135014321366990912) (lf 103361341259824) (lf 85837127663781805736280084)) (node (lf 1548445) (lf 8265123215508996046876) (lf 1548445) (lf 1548445)) (node (lf 140752589668572) (lf 1004403881100640264) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195139) (lf 666607514057605128) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3178821) (lf 882782500026875916) (lf 1105927)) (node (lf 127005875314855) (lf 8855256889685120040976) (lf 107759387934788) (lf 127005875314855)) (node (lf 6241738821) (lf 9150422825756193669166) (lf 6241738821) (lf 6241738821)) (node (lf 16846250187) (lf 122607492284452) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239499) (lf 3391869) (lf 1044916484659019796) (lf 3154239499)) (node (lf 1369155863667154960) (lf 864786790262095896) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 5704933445) (lf 8265069188806141919290) (lf 5704933445) (lf 5704933445)) (node (lf 2040037) (lf 882803389875388466) (lf 2040037) (lf 2040037))) (node (node (lf 14295408787) (lf 1116999920441557020) (lf 882796791798988838) (lf 14295408787)) (node (lf 136902151184567) (lf 981877088213221404) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057755) (lf 8855419056655101018196) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 1004423676470984774) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939724) (lf 1080981569252753494) (lf 7248412720) (lf 8117414157133615939724)) (node (lf 35737953509409) (lf 1135002774884286510) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925351) (lf 860268902083624972) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 74774038839304) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 882786895388770324) (lf 7305658333200028598407)) (node (lf 127555698237576) (lf 8043708236831480463376) (lf 1044946171472969802) (lf 127555698237576)) (node (lf 12249124504285802430476) (lf 8043735274921919152174) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175194287) (lf 120959097602084) (lf 16175194287) (lf 16175194287))) (node (node (lf 9346855575561) (lf 783715955024183312) (lf 120952453464100) (lf 9346855575561)) (node (lf 12685090995) (lf 1135007169977434136) (lf 12685090995) (lf 12685090995)) (node (lf 14832803989) (lf 8043708263219759530048) (lf 14832803989) (lf 14832803989)) (node (lf 16577880279) (lf 1004411580903374904) (lf 16577880279) (lf 16577880279))) (node (node (lf 963870385950048390) (lf 981880387217866798) (lf 93463857463338) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 7822239228152575868956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 9298239994716249522262) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 115455096930384) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 783705503086870544) (lf 8117414170323392626744) (lf 1269911)) (node (lf 680003) (lf 954868685393788992) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 909832137485139980) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 882780301003620360) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 990868890009763852) (lf 1138823)) (node (lf 6510092321) (lf 9150287701274697891856) (lf 945857084065988664) (lf 6510092321)) (node (lf 14430036103) (lf 981902377785966678) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 828743701672427540) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3514795) (lf 7231952420594004721684) (lf 5033271307)) (node (lf 1392780) (lf 9298239956233342550032) (lf 1392780) (lf 1392780)) (node (lf 62127843434513) (lf 8855274924974350483510) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 122606687223846) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662170760) (lf 107214866432024) (lf 1044942872669356068) (lf 87970662170760)) (node (lf 93696104730989123407855638) (lf 1080977167783411736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967253) (lf 9298239982621621616704) (lf 8120967253) (lf 8120967253)) (node (lf 8389615707) (lf 891820491177246788) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 954868679756505152) (lf 101160438923312) (lf 14698111115)) (node (lf 1548475) (lf 9298086840443081441308) (lf 1548475) (lf 1548475)) (node (lf 794719) (lf 630578720997998600) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 127556167499880) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 828739302619283468) (lf 2483134469)) (node (lf 160535408844834) (lf 7084333429808762830864) (lf 8117513251714218213436) (lf 160535408844834)) (node (lf 129207314800843) (lf 7084369475098456277038) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638241449) (lf 990873288258060308) (lf 15638241449) (lf 15638241449))) (node (node (lf 1946296333) (lf 3506545) (lf 891794095449096212) (lf 1946296333)) (node (lf 131403384971431) (lf 102265856147480) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361361107) (lf 9150593966940080570422) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 107764957872176) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 136347495194648) (lf 828753594659766310) (lf 14161240211)) (node (lf 35737953558553) (lf 1117015860944044056) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 8855446074954330406990) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889492541) (lf 107764958199876) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86322065875085) (lf 1008919579315667022) (lf 1044942872669356080) (lf 86322065875085)) (node (lf 1564735) (lf 9298167905236374257692) (lf 1564735) (lf 1564735)) (node (lf 140752589668512) (lf 891817738707189768) (lf 140752589668512) (lf 140752589668512)) (node (lf 3482023) (lf 7453151213295266594824) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 8560199054298754662412) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 9150422809263519252496) (lf 1044942872938086468) (lf 8486322024707362447522)) (node (lf 6241738765) (lf 7896071250339426730030) (lf 6241738765) (lf 6241738765)) (node (lf 7584194667) (lf 122608163455012) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301985295) (lf 3506557) (lf 1044926379994693668) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 981880382318559256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 46734814781461) (lf 9298113878533520130106) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072789) (lf 909832140035276850) (lf 2072789) (lf 2072789))) (node (node (lf 14295408773) (lf 105564391891008) (lf 882796793678037030) (lf 14295408773)) (node (lf 16711622825) (lf 1134999475544096796) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294557) (lf 9298167936022699835476) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 111057050402890) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 1135024766928781398) (lf 120953527566384) (lf 270359)) (node (lf 96718788228421268288176160) (lf 954863187835650102) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990891) (lf 860278797688422412) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 7231952413996934955016) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9739988966106397196292) (lf 3342675) (lf 1044916484390027284) (lf 9739988966106397196292)) (node (lf 10994736881380318601250) (lf 7896161305839299887120) (lf 1044956066809086032) (lf 10994736881380318601250)) (node (lf 100949364644900102929465358) (lf 9298113871936450363438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 12818677796) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 864780748316999696) (lf 97863783039012) (lf 44533509398541)) (node (lf 1548467) (lf 981886979388424216) (lf 1548467) (lf 1548467)) (node (lf 5839151175) (lf 9298086860234290741312) (lf 5839151175) (lf 5839151175)) (node (lf 16577650871) (lf 122607895183416) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410069) (lf 1116988376039227438) (lf 846770193803214890) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 7822257242551085383708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 9150666047623862812768) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 122610311200848) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 927820693310210064) (lf 882806687403638840) (lf 1237135)) (node (lf 1728707) (lf 1080969474960392256) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 1004418175020449804) (lf 1876165) (lf 1876165)) (node (lf 3227941) (lf 990866690986868744) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 1044909887589253128) (lf 286725)) (node (lf 8191210140627507527822) (lf 1080943082922508304) (lf 7453376419664914595896) (lf 8191210140627507527822)) (node (lf 1026937276495052932) (lf 981897979739455566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 105012756578316) (lf 7047274535) (lf 7047274535))) (node (node (lf 1188963496839159812) (lf 3359067) (lf 747678909252026388) (lf 1188963496839159812)) (node (lf 15772016811) (lf 8043744265628499492880) (lf 15772016811) (lf 15772016811)) (node (lf 131405532684431) (lf 8265123225404600696878) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946225) (lf 860285396503117862) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 82209907356971112272592904) (lf 1080953530431176720) (lf 1044936275599491108) (lf 82209907356971112272592904)) (node (lf 1548437) (lf 927847081589604376) (lf 1548437) (lf 1548437)) (node (lf 1108007568553951430) (lf 9298113881832055013440) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034793) (lf 1044940129259290680) (lf 8658034793) (lf 8658034793))) (node (node (lf 3959660571) (lf 1008906383028650038) (lf 909820588586516522) (lf 3959660571)) (node (lf 35738222026781) (lf 7822284264148849655836) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218709) (lf 105013293342740) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067577) (lf 14966161488) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3326259) (lf 828739301008605196) (lf 1335435)) (node (lf 15100813457) (lf 864783497096069136) (lf 882808886426894396) (lf 15100813457)) (node (lf 15637995657) (lf 1008926174573494362) (lf 15637995657) (lf 15637995657)) (node (lf 1621361844068098150) (lf 882786897200971796) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10403029131) (lf 3342691) (lf 7231970434992514236436) (lf 10403029131)) (node (lf 26941189349415) (lf 837755296490422296) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 8855301946572114755638) (lf 1728595) (lf 1728595)) (node (lf 17181843688) (lf 1044940128051331110) (lf 17181843688) (lf 17181843688))) (node (node (lf 3422724115) (lf 116553870237720) (lf 1044946171204288548) (lf 3422724115)) (node (lf 101717107859607) (lf 1080980466318344216) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956256280) (lf 9150539936938691559502) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980599019) (lf 107757508788287) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537319477269) (lf 1008911880586788928) (lf 882808885621522480) (lf 33537319477269)) (node (lf 139100906021021) (lf 9150539909450900865052) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 122604673597448) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 6789032397843495747592) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 846753701128798220) (lf 9463472261)) (node (lf 10847144912193109418018) (lf 8264925050528321617936) (lf 909834882237677636) (lf 10847144912193109418018)) (node (lf 1053955576127045770) (lf 9150404811357684154414) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063144) (lf 81371108990996) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9731940485) (lf 3424633) (lf 945837291111841812) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 119858042454040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056162730178) (lf 7822284280641524072506) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980533461) (lf 5369225264) (lf 16980533461) (lf 16980533461))) (node (node (lf 10182728842672787832836) (lf 783715955829489692) (lf 7231925408891845099558) (lf 10182728842672787832836)) (node (lf 1405189058262908952) (lf 783718704608559132) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8191345281055680184474) (lf 9298276019115222040654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 108864469598278) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386137229) (lf 1008922875703066708) (lf 108858899480624) (lf 103914386137229)) (node (lf 1581247) (lf 864786797241565230) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 74773166686216) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 828737101985251336) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 76973062357004) (lf 11208302727)) (node (lf 128105521160359) (lf 8043645186436697161744) (lf 1044943972449714246) (lf 128105521160359)) (node (lf 7315628113) (lf 9298023799943902789678) (lf 7315628113) (lf 7315628113)) (node (lf 7584211047) (lf 111063492804644) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3441023) (lf 97859890708516) (lf 11745222795)) (node (lf 16308986035) (lf 837769590141796376) (lf 16308986035) (lf 16308986035)) (node (lf 14832804051) (lf 8855446063959214129210) (lf 14832804051) (lf 14832804051)) (node (lf 8121147447) (lf 1044940128856637490) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 136352529449080) (lf 909818391442309158) (lf 3691175955)) (node (lf 33539064487963) (lf 7895990175650529263644) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057749) (lf 8855419057754612645974) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 1004423676739420234) (lf 2105595) (lf 2105595))) (node (node (lf 778263) (lf 1117015863829921888) (lf 882803388868755506) (lf 778263)) (node (lf 1153027620231151800) (lf 864793394311331898) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1597603) (lf 860288693293219852) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 846751502105542664) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 666609716033650700) (lf 155659)) (node (lf 4362346525) (lf 6420169578360718196752) (lf 909828285167910968) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 1135020367070330958) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 122605478903828) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 3293533) (lf 828743699055116308) (lf 92918464454789)) (node (lf 102816082649227) (lf 9298122862643030704144) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 9150593962542034059310) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129722499121) (lf 860290894061338662) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82209907429036952849055752) (lf 1134996725959720976) (lf 990895278289027108) (lf 82209907429036952849055752)) (node (lf 31339772796951) (lf 1080969471201902616) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 9150548936441364922432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130793) (lf 122607895412792) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361555) (lf 878307492936286266) (lf 828760191729549360) (lf 10537361555)) (node (lf 1423172670715281436) (lf 9298023790048298139676) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1135030266232520916) (lf 105015709261880) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034801) (lf 1044950569250971730) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 945832893065068556) (lf 7158066364012550996100)) (node (lf 319523) (lf 981877087407915024) (lf 882808888305942588) (lf 319523)) (node (lf 127556637982856) (lf 1080987067146436704) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016103) (lf 909832138022010900) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 3342697) (lf 7453367392674450538516) (lf 13624270987)) (node (lf 61026049810471) (lf 963856087935844376) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 7896161326730020814902) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 105014769352746) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 119859854393368) (lf 127550328799268) (lf 10134659219)) (node (lf 135801968320663) (lf 1008923970718318616) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 8855401038958056620110) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 945863686705791044) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 1116998271643877440) (lf 945859281344233520) (lf 51131384569869)) (node (lf 12953559197) (lf 8855401011470265925660) (lf 12953559197) (lf 12953559197)) (node (lf 6510321745) (lf 105012487651336) (lf 6510321745) (lf 6510321745)) (node (lf 9482761497348356702400) (lf 8117197971152999383048) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 882782498147827724) (lf 13221601413)) (node (lf 96218610196615) (lf 7084369458605781860368) (lf 945863679390908484) (lf 96218610196615)) (node (lf 6241787979) (lf 7896044228741662457902) (lf 6241787979) (lf 6241787979)) (node (lf 7181262891) (lf 105014769303588) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3187075) (lf 8117513229723985657876) (lf 1171471)) (node (lf 62126769446929) (lf 138549740404760) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206034056095482002) (lf 8855301948771138011194) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582613) (lf 127556167467056) (lf 16980582613) (lf 16980582613))) (node (node (lf 10182981046451145187332) (lf 963877533110681628) (lf 7231970444888118886438) (lf 10182981046451145187332)) (node (lf 12416639145) (lf 927833892684677148) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 9150548947436481200212) (lf 1810525) (lf 1810525)) (node (lf 17249050845) (lf 1004418178912763974) (lf 17249050845) (lf 17249050845))) (node (node (lf 6936696433977169445004) (lf 981902379597906006) (lf 115454224498736) (lf 6936696433977169445004)) (node (lf 1581121) (lf 1008901985317683246) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 105012488142856) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 882780298319101960) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 1044912086612508684) (lf 11208417415)) (node (lf 127555698237606) (lf 9298023783451228373008) (lf 111057922818122) (lf 127555698237606)) (node (lf 6241689613) (lf 9150512897748741242926) (lf 6241689613) (lf 6241689613)) (node (lf 16175194347) (lf 14965932068) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 107212047581200) (lf 108856349163556) (lf 13892968591)) (node (lf 133602945163411) (lf 1008906378532012056) (lf 133602945163411) (lf 133602945163411)) (node (lf 14295916693) (lf 9298276008120105762874) (lf 14295916693) (lf 14295916693)) (node (lf 16712130791) (lf 882806688410271800) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 864786796906020910) (lf 945847188461338662) (lf 12282159239)) (node (lf 32439015923739) (lf 9150368772665060474908) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057693) (lf 9150593984532266614870) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 111057922941002) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 1135043458626453624) (lf 7231970454783723536440) (lf 1319055)) (node (lf 565315) (lf 1116994973444538426) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 891817738975625228) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 7453367386077380771848) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 846753699786424332) (lf 1204357)) (node (lf 6509830169) (lf 7895909104260166680592) (lf 990893079265935416) (lf 6509830169)) (node (lf 15503843527) (lf 1080980470076670036) (lf 15503843527) (lf 15503843527)) (node (lf 16577781959) (lf 105013292957716) (lf 16577781959) (lf 16577781959))) (node (node (lf 756683911430455428) (lf 3440993) (lf 990873288056373268) (lf 756683911430455428)) (node (lf 12684976269) (lf 9150593946049359642640) (lf 12684976269) (lf 12684976269)) (node (lf 5436465169) (lf 9298276001523035996206) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 1004411579695415334) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 720655664502898824) (lf 95668450738200) (lf 107757508788260) (lf 720655664502898824)) (node (lf 65424767508503) (lf 963883575726948376) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967255) (lf 9150593972437638709312) (lf 8120967255) (lf 8120967255)) (node (lf 16712016057) (lf 1004418178241675324) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550627475) (lf 1008913531397734458) (lf 882806686598234160) (lf 12550627475)) (node (lf 12953559227) (lf 8265069172313467502620) (lf 12953559227) (lf 12953559227)) (node (lf 1135028616763703452) (lf 120959097626716) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657969217) (lf 120953527566399) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3309881) (lf 7231952416195958210572) (lf 2483101701)) (node (lf 1400995) (lf 1134999474738790416) (lf 990895278289190972) (lf 1400995)) (node (lf 1663051) (lf 1135039058768003184) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 122605479264276) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 8560172037099036901396) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 1134992876326060056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 9298113876334496874550) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990835) (lf 105015306240048) (lf 1990835) (lf 1990835))) (node (node (lf 12013723795) (lf 123158389325848) (lf 115455969345572) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1008926169741606936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 8855419053356566134862) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 990899676537126980) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 963883583041880142) (lf 909834881834975280) (lf 85837127663781805736280076)) (node (lf 2072765) (lf 9298140883638609985564) (lf 2072765) (lf 2072765)) (node (lf 123709958095008) (lf 860290892048072712) (lf 123709958095008) (lf 123709958095008)) (node (lf 3219847) (lf 666607514862911496) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 891789697402585100) (lf 1006706695)) (node (lf 100617059360903) (lf 9150404794865009737744) (lf 8560235113882099269700) (lf 100617059360903)) (node (lf 7315480645) (lf 9297996778346138517550) (lf 7315480645) (lf 7315480645)) (node (lf 16846250155) (lf 105015708942372) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3416479) (lf 91262686642212) (lf 5301723147)) (node (lf 1466419) (lf 927837185984806936) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 9298086856935755857978) (lf 5704933397) (lf 5704933397)) (node (lf 2040021) (lf 1004410480989077554) (lf 2040021) (lf 2040021))) (node (node (lf 10537312389) (lf 1135014318951071772) (lf 7748515307749944885286) (lf 10537312389)) (node (lf 136901614297257) (lf 1008898685977493532) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555816989) (lf 9298140914424935563348) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 1044943978019749958) (lf 1056879) (lf 1056879))) (node (node (lf 8117414155484147122316) (lf 1080981571400237142) (lf 990907372917112880) (lf 8117414155484147122316)) (node (lf 96716463925156082222497824) (lf 837769597523804214) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 666609717040283660) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 7453286321284087955464) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3195219) (lf 81369229459476) (lf 1122313)) (node (lf 1400875) (lf 8265069165716397735952) (lf 990907372917112912) (lf 1400875)) (node (lf 1695823) (lf 8265096203806836424750) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 120952655151140) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854089) (lf 878297594512916496) (lf 127550328537124) (lf 26939175854089)) (node (lf 12416606357) (lf 864793387331960856) (lf 12416606357) (lf 12416606357)) (node (lf 14295802005) (lf 8265069192104676802624) (lf 14295802005) (lf 14295802005)) (node (lf 16577880247) (lf 1004413779926663224) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 1008901984982138926) (lf 7231952432688632627242) (lf 31337759301641)) (node (lf 103916399648939) (lf 8855256896282189807644) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369885) (lf 9298276023513268551766) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 122609640030288) (lf 2056383) (lf 2056383))) (node (node (lf 1269903) (lf 819734300642705424) (lf 8560136028093227171896) (lf 1269903)) (node (lf 1614019) (lf 963875884648546368) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 105012756348940) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 909801896888844296) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1044912086343516172) (lf 1204359)) (node (lf 10805813393) (lf 9297861653864642740240) (lf 8560280143281303289912) (lf 10805813393)) (node (lf 127008023109831) (lf 1008923975550238806) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1004403881905946644) (lf 1908841) (lf 1908841))) (node (node (lf 2885902347) (lf 3539297) (lf 828743700665794580) (lf 2885902347)) (node (lf 12617859212) (lf 9298275985030361579536) (lf 12617859212) (lf 12617859212)) (node (lf 7584096337) (lf 9150422830154240180278) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541480) (lf 945860936248999974) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662154376) (lf 105564055535640) (lf 107759387836452) (lf 87970662154376)) (node (lf 93696104730989123407757334) (lf 1117005965339246616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510256153) (lf 9298276011418640646208) (lf 6510256153) (lf 6510256153)) (node (lf 8389615675) (lf 1004411581708681284) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 954870336271843392) (lf 945857082320945200) (lf 14698373275)) (node (lf 12685107357) (lf 7896161312436369653788) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 1004379691844468744) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 127550597431391) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 7748461250260765179916) (lf 4630618117)) (node (lf 1315106069256880132) (lf 7600842263873569800208) (lf 8560280145480326545468) (lf 1315106069256880132)) (node (lf 129206509461643) (lf 7822239238048180518958) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712081641) (lf 1004423673115541524) (lf 16712081641) (lf 16712081641))) (node (node (lf 86321394720907) (lf 3539313) (lf 891794097328144404) (lf 86321394720907)) (node (lf 855780147877691534) (lf 105564391079960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 9150666024534118629430) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 122608700391472) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 136350381572120) (lf 882796790993518630) (lf 14161436819)) (node (lf 66524816023607) (lf 1135030259721961496) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 9150593980134220103758) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 107759388057668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 1080977171206242382) (lf 107759387836464) (lf 121506572230797)) (node (lf 532543) (lf 9150666010240467468316) (lf 532543) (lf 532543)) (node (lf 843877) (lf 1004411577682149384) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 666607517010395144) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 909804097791148044) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 9297996761853464100880) (lf 909835981749305414) (lf 8486285992611741450374)) (node (lf 7315480589) (lf 8043645202929371578414) (lf 7315480589) (lf 7315480589)) (node (lf 7584194661) (lf 107764957872164) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956875) (lf 3539325) (lf 91266713174052) (lf 9731956875)) (node (lf 12550856883) (lf 1008901980485435416) (lf 12550856883) (lf 12550856883)) (node (lf 6241820741) (lf 8265105217603160948794) (lf 6241820741) (lf 6241820741)) (node (lf 1876181) (lf 105015306485810) (lf 1876181) (lf 1876181))) (node (node (lf 954848892909928580) (lf 117660831776854) (lf 7453376409769309945894) (lf 954848892909928580)) (node (lf 136902151184553) (lf 6862972507520915324956) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389369947) (lf 9150666041026793046100) (lf 8389369947) (lf 8389369947)) (node (lf 1007711) (lf 122609103142986) (lf 1007711) (lf 1007711))) (node (node (lf 270351) (lf 1008926176385433690) (lf 127550597431344) (lf 270351)) (node (lf 96718788228421268019740704) (lf 1008906383364194358) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925315) (lf 1004393985764278284) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 828737103596027912) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9739988966106397196292) (lf 3178841) (lf 81371108507668) (lf 9739988966106397196292)) (node (lf 10994736874783047434250) (lf 8265096187314162008080) (lf 120953527566416) (lf 10994736874783047434250)) (node (lf 100949364644900102929432590) (lf 8265105211006091182126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 14966161444) (lf 16040714415) (lf 16040714415))) (node (node (lf 26940249612297) (lf 878307490117713936) (lf 846777889042399268) (lf 26940249612297)) (node (lf 1466517) (lf 1008908577555300376) (lf 1466517) (lf 1466517)) (node (lf 5839151127) (lf 7896161332227578953792) (lf 5839151127) (lf 5839151127)) (node (lf 9150697582724241866934) (lf 945857083193573432) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3825475609) (lf 1116999921649516590) (lf 882798990822244394) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 8264979100320919928860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977949) (lf 9298240000213807661152) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 127556167467088) (lf 1958111) (lf 1958111))) (node (node (lf 1564823) (lf 954842291477086224) (lf 7748515317645549535288) (lf 1564823)) (node (lf 1613893) (lf 1116998271979421760) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 990868890211549196) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 1044909887320621064) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 666609713886167052) (lf 548869)) (node (lf 1318945) (lf 1116971880478343184) (lf 891813886658396216) (lf 1318945)) (node (lf 1630279) (lf 1008919577503727694) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 76973062479884) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454791) (lf 3391835) (lf 7453250299084138692628) (lf 92918464454791)) (node (lf 12550758539) (lf 8265105194513416765456) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998051014) (lf 8855419035764380090414) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186217) (lf 1004400584578973734) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 82209907429028706310520840) (lf 1080971122617221136) (lf 101162317971492) (lf 82209907429028706310520840)) (node (lf 103366442500244) (lf 954868679756480536) (lf 103366442500244) (lf 103366442500244)) (node (lf 999917328870719638) (lf 8043744292016778559552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034745) (lf 1044936275599810616) (lf 8658034745) (lf 8658034745))) (node (node (lf 6107144219) (lf 1080963977066709046) (lf 909820590465564714) (lf 6107144219)) (node (lf 68723839311931) (lf 8265006121918684200988) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890928797) (lf 12818571300) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067569) (lf 990907373118521426) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3359031) (lf 882782497342357516) (lf 1597579)) (node (lf 15101075617) (lf 927833891879370768) (lf 7748515319844572790844) (lf 15101075617)) (node (lf 15637979273) (lf 1080983768611553370) (lf 15637979273) (lf 15637979273)) (node (lf 1621361844068098148) (lf 1004410478975811604) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11476770955) (lf 3178857) (lf 846758099175309332) (lf 11476770955)) (node (lf 26941189349391) (lf 864776894657298456) (lf 26941189349391) (lf 26941189349391)) (node (lf 50033618231379) (lf 9298023804341949300790) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 1044926379995160614) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 116561319460888) (lf 111057922768932) (lf 5570207763)) (node (lf 135802102669479) (lf 1117009263874179096) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 9298113889528636407886) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 107764957970500) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 1008913531800387648) (lf 891816085010481200) (lf 33537050976269)) (node (lf 1581245) (lf 9298113862040845713436) (lf 1581245) (lf 1581245)) (node (lf 1827031) (lf 860278797419986952) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 6936606350433440595976) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 8117414146134136815628) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8855220860888101011472) (lf 8117477227315245695044) (lf 10847144907794593103878)) (node (lf 1053962173196812426) (lf 7084387489496965791790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 122605479493652) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 3449251) (lf 990873288056635412) (lf 10537279629)) (node (lf 35737416622097) (lf 123156577386520) (lf 35737416622097) (lf 35737416622097)) (node (lf 8043744303020015894674) (lf 7896071256936496496698) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072819) (lf 12818448432) (lf 2072819) (lf 2072819))) (node (node (lf 10182981046451145187346) (lf 878301993364799516) (lf 7231952430489609371686) (lf 10182981046451145187346)) (node (lf 11511308769138242404376) (lf 819747501627588636) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 9224371956933029675162) (lf 8043744303011894837332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050138345532) (lf 108858027147334) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 121506572181645) (lf 1008922877850550356) (lf 111056043720752) (lf 121506572181645)) (node (lf 1564859) (lf 927837192024866862) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 945860934235734024) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 74772159692808) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 8560235083095773691916) (lf 13355786375)) (node (lf 128104447402121) (lf 8265006115321614434320) (lf 945866977925791818) (lf 128104447402121)) (node (lf 6241787917) (lf 7822347324439237607470) (lf 6241787917) (lf 6241787917)) (node (lf 7584211023) (lf 122609103093796) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3473791) (lf 101158828245028) (lf 13892706443)) (node (lf 16308920467) (lf 864791188308672536) (lf 16308920467) (lf 16308920467)) (node (lf 121510330785941) (lf 9298167921729048674362) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986896951) (lf 105015306715186) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838921751) (lf 138549740724348) (lf 945847186716491814) (lf 5838921751)) (node (lf 67624059232307) (lf 8043564128240474112028) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555767837) (lf 9150566962934502342742) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 1044946177043005514) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 1117015865977405536) (lf 8117450195821876772914) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 954865386858905658) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8929278100447367282850) (lf 882810539720867852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 7748479262460251439112) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 8559955859918876213260) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 6862891436130552741904) (lf 8117477220718175928376) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 963886879764824148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 860278798225293332) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907717) (lf 3318163) (lf 882786895388868628) (lf 9731907717)) (node (lf 129205167055019) (lf 8855419019271705673744) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 9298167915131978907694) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 882810541465698342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79724190736521) (lf 107212852920344) (lf 1044938474622779428) (lf 79724190736521)) (node (lf 65424767508531) (lf 1116998268757737496) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510272597) (lf 9298122889031309770816) (lf 6510272597) (lf 6510272597)) (node (lf 16712130745) (lf 882810542942093372) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361547) (lf 927843788759089210) (lf 97861903990832) (lf 10537361547)) (node (lf 1423205656265465914) (lf 7822347314543632957468) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1008927827197329564) (lf 105015977697340) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034785) (lf 115461539594322) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3178809) (lf 990868890009862156) (lf 1089541)) (node (lf 352291) (lf 1008898685172187152) (lf 891816085681651772) (lf 352291)) (node (lf 127556637982856) (lf 1117015864165466208) (lf 127556637982856) (lf 127556637982856)) (node (lf 136904835915945) (lf 1004413777510744084) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3244397) (lf 882786896194338836) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 1008892084880637976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102158438002440724053245970) (lf 8265096208204882935862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023667) (lf 882810541734133802) (lf 2023667) (lf 2023667))) (node (node (lf 10403094675) (lf 123151745048600) (lf 7248412708) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1080981565829988376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104575551798932480008470554) (lf 9150548944137946316878) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 945863680263340100) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 1116999922857476160) (lf 990895278289027120) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 9150548916650155622428) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095471648) (lf 860285394489851912) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162371) (lf 8559919828922833928200) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 8117450174931155845132) (lf 13221666949)) (node (lf 127005338443943) (lf 7822239221555506102288) (lf 990899676335702084) (lf 127005338443943)) (node (lf 7315529803) (lf 8264979110216524578862) (lf 7315529803) (lf 7315529803)) (node (lf 16040943819) (lf 12818186276) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3219847) (lf 945837292856688660) (lf 3154255887)) (node (lf 1369155863667154990) (lf 819750793317302296) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1744981) (lf 9150449853951027707962) (lf 1744981) (lf 1744981)) (node (lf 2072825) (lf 7248535600) (lf 2072825) (lf 2072825))) (node (node (lf 10537312403) (lf 981891931620196380) (lf 846767994779959334) (lf 10537312403)) (node (lf 16711622839) (lf 954855490448949276) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817045) (lf 9298122900026426048596) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980353213) (lf 990900782491205702) (lf 16980353213) (lf 16980353213))) (node (node (lf 8117288054694580748428) (lf 1008923975214694486) (lf 120952453726256) (lf 8117288054694580748428)) (node (lf 35738222010417) (lf 1080959579355742254) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 74774039224328) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 74772159791112) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 81367081975828) (lf 13355901063)) (node (lf 127554691580040) (lf 7822347307946563190800) (lf 8560280153176907939914) (lf 127554691580040)) (node (lf 7315431437) (lf 9298086850338686091310) (lf 7315431437) (lf 7315431437)) (node (lf 16175194343) (lf 115461539381284) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 5369102372) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 1080963973643681816) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832804037) (lf 7822347334334842257472) (lf 14832804037) (lf 14832804037)) (node (lf 16712130775) (lf 1004410481391730744) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 878307492130979886) (lf 990883184735125542) (lf 14429642887)) (node (lf 67623924949035) (lf 9297942725255005323292) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369941) (lf 9298167937122211463254) (lf 8389369941) (lf 8389369941)) (node (lf 2056439) (lf 122609103372362) (lf 2056439) (lf 2056439))) (node (node (lf 1564833) (lf 702640708586242064) (lf 7453331383668640809016) (lf 1564833)) (node (lf 581699) (lf 1135009371954053178) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1004411577950584844) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 882780299124572168) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 882782497342259212) (lf 1335429)) (node (lf 4362346513) (lf 8264843985735028801552) (lf 1044936275599687736) (lf 4362346513)) (node (lf 13893165191) (lf 1117009267095699540) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 860285395295158292) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3473761) (lf 1044916484390125588) (lf 1138699)) (node (lf 12617859212) (lf 9298167898639304491024) (lf 12617859212) (lf 12617859212)) (node (lf 62128917192783) (lf 7084387493895012302902) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991730552880) (lf 909832139229970470) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 79724123619464) (lf 107214061027352) (lf 945863679390810148) (lf 79724123619464)) (node (lf 30239992635415) (lf 981897974504865816) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 9298167925027583557696) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315186360) (lf 990895278490615868) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 891813885987192880) (lf 14698111123)) (node (lf 12953559227) (lf 8855364982673246896156) (lf 12953559227) (lf 12953559227)) (node (lf 1135030266232471708) (lf 12818677855) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8657838145) (lf 120953527591004) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 7305739392490930634764) (lf 4630585349)) (node (lf 1466531) (lf 6715398548333900709904) (lf 1044938474622943292) (lf 1466531)) (node (lf 6107553867) (lf 1135043456814514296) (lf 6107553867) (lf 6107553867)) (node (lf 16712016101) (lf 945860935041040404) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 3457393) (lf 882786898073387028) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 95668786282520) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605092925651) (lf 8265105215404137693238) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 105015708942384) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 131952334995480) (lf 120953527566372) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1117012562409111576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 9150566958536455831630) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 1044942878508122180) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 981897979403911246) (lf 107757508788272) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 8855446047466539712540) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564941984) (lf 882810539452432392) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 6936642379230459625480) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 909804095912099852) (lf 1543577607)) (node (lf 127005875364007) (lf 7084387473004291375120) (lf 945863681135755332) (lf 127005875364007)) (node (lf 5033730061) (lf 7600923345159537033262) (lf 5033730061) (lf 5033730061)) (node (lf 15772246187) (lf 122607894986788) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239495) (lf 3441021) (lf 882796790993436708) (lf 3154239495)) (node (lf 11289668611578869858322) (lf 954858784151683096) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51132995625029) (lf 8265096210403906191418) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980418773) (lf 891817741525762098) (lf 16980418773) (lf 16980418773))) (node (node (lf 117108525670533) (lf 95668787241006) (lf 8117450189224807006246) (lf 117108525670533)) (node (lf 12953526441) (lf 1080956280015552540) (lf 12953526441) (lf 12953526441)) (node (lf 6241869909) (lf 8855446078252865290324) (lf 6241869909) (lf 6241869909)) (node (lf 1056863) (lf 108864469827654) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615890572) (lf 1117010366271782998) (lf 115455969345584) (lf 8117414157133615890572)) (node (lf 96718788228421268288241712) (lf 864791195288076342) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892547) (lf 1004384090159480844) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 8117369107938839773192) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13745036271623) (lf 3277139) (lf 945837291111481364) (lf 13745036271623)) (node (lf 32438747488267) (lf 8855364976076177129488) (lf 1044950569250865232) (lf 32438747488267)) (node (lf 44535523139655) (lf 8855392014166615818286) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 127556167467044) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 819744752043212816) (lf 7248150564) (lf 26939175837705)) (node (lf 1515699) (lf 954865381221548056) (lf 1515699) (lf 1515699)) (node (lf 990909030104334484) (lf 8855365002464456196160) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 105015709139000) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 1080959579020197934) (lf 7453313361573549899818) (lf 31337759285257)) (node (lf 102816351084699) (lf 9150404801462079504412) (lf 102816351084699) (lf 102816351084699)) (node (lf 105181121531399715726983196) (lf 9150593986731289870426) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2023663) (lf 120959097602128) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 837748699420622864) (lf 846777892263657528) (lf 1564827)) (node (lf 1630403) (lf 981890283158061120) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 76972189941772) (lf 1908965) (lf 1908965)) (node (lf 3178789) (lf 909801898767892488) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 76973061996556) (lf 1335431)) (node (lf 12953329821) (lf 783718703803252752) (lf 990893080339775544) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 1080981569588297814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 860290892853379092) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033517067) (lf 3162467) (lf 7748461254658811691028) (lf 5033517067)) (node (lf 12617859212) (lf 92369445945368) (lf 12617859212) (lf 12617859212)) (node (lf 6510223377) (lf 7600923349557583544374) (lf 6510223377) (lf 6510223377)) (node (lf 16175186152) (lf 1004418176765280294) (lf 16175186152) (lf 16175186152))) (node (node (lf 1204243) (lf 107215269134360) (lf 108857020432420) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 1135020364117164056) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120868889) (lf 7896161339924160348238) (lf 8120868889) (lf 8120868889)) (node (lf 8255332411) (lf 909834889686761540) (lf 8255332411) (lf 8255332411))) (node (node (lf 8043618171440365453450) (lf 963875884313002048) (lf 990893079265738800) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 8043735265026314502172) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 860268901815189512) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 127558314983528) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 8117396131735627300876) (lf 2483200005)) (node (lf 1315106069256880132) (lf 7822203192758487072784) (lf 990895279363031100) (lf 1315106069256880132)) (node (lf 129207314768011) (lf 7896026214343152943150) (lf 129207314768011) (lf 129207314768011)) (node (lf 136905372803241) (lf 1044940126843371540) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731940491) (lf 3252619) (lf 909808493958610964) (lf 9731940491)) (node (lf 1071961176664260774) (lf 113260972589080) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133604958691475) (lf 9298239977124063477814) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980582643) (lf 108864469516336) (lf 16980582643) (lf 16980582643))) (node (node (lf 7748434236364146507923) (lf 136352529055768) (lf 891803990382477350) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1117024657037197336) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 9298167932724164952142) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227553884) (lf 122608700719172) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 88521223348365) (lf 1117005970372755534) (lf 909835981346619440) (lf 88521223348365)) (node (lf 516155) (lf 9298239962830412316700) (lf 516155) (lf 516155)) (node (lf 942181) (lf 909832137216704520) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 8117233999950018412552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 945832893065330700) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 7600923328666862616592) (lf 909835983628353606) (lf 8486322021408760414342)) (node (lf 6241787973) (lf 8265006131814288850990) (lf 6241787973) (lf 6241787973)) (node (lf 8389533805) (lf 122608700391460) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956871) (lf 3359103) (lf 882798990016725028) (lf 9731956871)) (node (lf 12282388627) (lf 1080959575597105176) (lf 12282388627) (lf 12282388627)) (node (lf 6241820693) (lf 9150548933142830039098) (lf 6241820693) (lf 6241820693)) (node (lf 1135043461781422292) (lf 945860937054306354) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 1237015) (lf 123156577935456) (lf 891803991053746214) (lf 1237015)) (node (lf 1116998273120780456) (lf 7084333436405832597532) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241869853) (lf 9298239993616737894484) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 945866985240674378) (lf 974959) (lf 974959))) (node (node (lf 778273) (lf 1080983768276009050) (lf 7231952437086679138354) (lf 778273)) (node (lf 106115557171361) (lf 1080963977402253366) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925283) (lf 860280996711710732) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 8117396129536604045320) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188959098322862084) (lf 3211609) (lf 7231871355800711905300) (lf 1188959098322862084)) (node (lf 10994736881380117200906) (lf 8855391997673941401616) (lf 127550597431376) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 8855401021365870575662) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 860280998456541222) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44533509398537) (lf 927831143100301328) (lf 882806686598234148) (lf 44533509398537)) (node (lf 12685090965) (lf 1080966172666970136) (lf 12685090965) (lf 12685090965)) (node (lf 135804116164807) (lf 8265096213702441074752) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1004418177973239864) (lf 2039929) (lf 2039929))) (node (node (lf 3825410057) (lf 1135002774548742190) (lf 8560172049193664806954) (lf 3825410057)) (node (lf 9224227824150619963546) (lf 8855274910680699322396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766869) (lf 9298276029010826690656) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 127550328922192) (lf 1958079) (lf 1958079))) (node (node (lf 1826967) (lf 963849490866044944) (lf 8117450199120411656248) (lf 1826967)) (node (lf 11953940565910645915652) (lf 1135012670488936512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 1004423672578670604) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 74774039101448) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p38461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb023f6c7ed03cd231e02083fe8fbb052c3ee83fe9053231c41453b18ce61a729d7c28106f14eb610f83e8a7570194038842ea75301c430c841ea74f03a4072802c87ff0fb41ff53a58bae008412e4979833225e29d1d3990d3513261fd84c8a74308341c2939f830a06ca3f4c8510fd11ca60c48721094e14c21bdc72906f54e7628d851118394e6e28f851b0a222cb29ccc66f0cda179a462c8c711893ede7db8abd067a2ae27dbc341067e2f5a7d6cfb71f5a06ac0d68fa09f5b3efc0d38faca72f183c3224fb79f6e3e9c0d48fe8a72b01940238094a7270fb402081490fba0ffa264c6bd09912f865f08acaa723063c06081cca71f169c37b84190a15132609e84c8a71b02ec503538b961e0e14580538987f2195c2f353878bae008412f437d878e0df25f0cbfd06762f829c2c13309954e0e00c802101294e0600e8094a6ff019412f537d8b4a169c262537b8c2e184c3c0537985020dea16cc23105b14dde1e78a6b1a324dd61658c62a6e70fec09984c8a6e31ca41be500189be135480052ef8f364bba9b7c79f07cd4db61fd84c88f8b223c3e2536b8466183c12d5369819e0ad21bfc3c706fd4d9e1e3872906fd4d9610e80c702310b0e1e582c2a6c70f1410f83e2a6c317b4311535f857e4d7633d86770bcd16ee3d385baa6b305fc0bc900887d71eac1f55059a0b24d64827845520d54d6682c935908a6414a9adc5ed07fd4d6622c9059a0ba4164235904aa54b4a947e480f920494a9607d80ff1f49228684681791f9121663b787650e2d205622d845724b1204e117809f04fd203e4478858900f4b640a447db911e1f6a3eec85b10861f723e7c5d30baa1cd2373c6192549122e2d180e309150d861e287ab044e0f9a0b2c79f0ea100c625182190f26166c33483c3019e0d84448889711c222e43f5881511be1f3c45b9355056a042408586950d2e09d43028059013200c432585eb04fe204c407888f117e1ee44508807001e171c12481650dce079c3b181830e320dfa9abc7ab044e0fa29aac66907860b2c06782b2a6a71e1c38d865f0aba1d1434a88d311aa22d29a8c0e102314d3e1d8934d8f3e0fa29a5c78b07b14d262cd8793094616ba9a3c22307d14a2e06380c1251601a40165345806a08f29a1d31f0f321e029a0c3f70b52169c20f533f844a4c6a99dc7ab26754cf60bf81792135207e04f827c823b233440f4117823a07b408b533b8b46089c2dd533981c6045299bc13d09990c6e1e0831aa66b1f0442a533387ee01ac076841ea66300b495582ed06654cbe0548442a65b064c0c78442a657169c956802d031a0812994c845264f238440a532583de080408a53238b3616bc0d8932191261f9646a87e490bb2174434531f8e4a1c8c2f3531d84464c6e070811aa633193c33f425d8466097298bc0a908894a9611992a4a62b474c22a91c6a60f4c4c929930724894c4e989845708aa4192989d26d08de415a7facfef1ffe11547fa5311878a0faa987c5f70e2a1912986c1e102114c2e39385830ea14c260c38532a60f117422a904ca58316a407692c0a60b02a4223530387ee0b0c2458071083d4c0639584bb0a8d4bfe7f78fff08de3eaa97ed2fd24a611b483252fd88d611c482652fba0c249f4237924ea5f3038408b52f38b36086c97985af25ef213444cc89b11314bd6111811aa5e7086c1ee52f18e4206241b852ef8cda1e022dbc5a30b0e16da0ebc5a5078e1ccc3c041d583aa07a40eb52ed8c0e017c20752eb847a4ba603f92e78ff21f0646787c0a5cb19cc35052e3844a1eac96652e18f62214a11fc22b007608fa457c8bf115d4b7e37d817106654b7637d81710a114b6e0a592d98ffa1f6645887d8a5af1c343888780a5ab19c435052d383da07ac161877706694b4633982c2a59f1c9c2a352cd8b4616ea965c3f925951a963078265064a01b412f469f8d3e1da435252cb8cae02cc22252c98e620dea963c5e70cfe1ac43c052c58b821882961c12f025a0812281c5030df94b0633e848aa57f0f2c16052bd8b5219f4247528b837606fc0608205025a08cc065802d037606fc94552bb8b52122a404c80910c7223c43148b38842470242ec8e111651ec63d8885c800b00140008605048d4ae61fa92b890172334405487788b246e23dbc7b710ed001e00380011153180c20647b58f6a22a242fc7b510bd201640288cf10414ae62fd84f508090af61e582bca56f108482a480d900a233c4064803919a200a417c803119a20ba95ac6050c454ace08692b1912e4abe45c87cea55b05ac0b7802ca55705b40b4802c87d30f141f452a98e4e064c2a352a7819e0b1c08552a580e2097a3dec83711c223421edc3bd07b51eee334849d0f26167406782190b5e224444b87bd0f7622143e788b70a66042422e8694810f021c046802ca5471db43b4828305814a8628e851b0a1e2cc294fc4d109ba47f294ec68f0d1a488294dc46b1ff54a660f581f303a54a5e0c78193088d4a5694a921108de47e294ac45d08ae480a11ec22b047925e63b68765050e0dfa483c76d0eca06441be48f591ea26ac47e82cb12dd23d647a8979058e241a949c2c9059a28e2948d2910d1a1a248d85291a3661a3c92048f585920b3447a528f8eda1dac946c069251701b4102528985920b345245287809a1012866c4d309ba4332942c21b07b1) (ReplayFast.packedGroup 6 0xe140da544f87161e2c1ed544da7820422a0ec20b28920e24a0e544b819e0b1c08454498ada1e242d7544785021d943b4837f03ea503a018c2cb006151161409443a81e1dc41bf5441830a50fe38e8372a87b1e9c2dc543b8f1650e61ed94378e8a50d645888468d3303340f08698a86719949b053e38f2a4f8aa18c1e1282d50be400885aa85b4c9c3e5542b8e4210dc299408d811a031408b5429a5560cd2a13c093022d5096399854aa847090418e5421818a02fc016541fa5560cbaa0ec1850ada083c44987e5017606d2a0dc4a3059a4f4a9e8c66727a1506602580caa82f0f6c9ee8108a82b037c08d54138cd20b249f1541181c2503e14092bea7c74f8ca06c8bd0d29502e32f87870aea061c38d84370e8a4fa429954098e8a501e3f488dca80b038c08d540383121c841b95401831214ca9ffc29305354ff613a829aa7f703849b253f9882a179a9fbc06504b94ebe9d785aea61b4c340da53f58c1e09729f9c22125994fc60c98548a7df199c23d411583ea04529f6c1870ac24fae38d8532a7d3210c46d53e7828606ca9f2c413091a1d563bb850a8d330dcc13a92be8d271a643aa8692a7c708349f0c79507b54f7e3a2875b0d294f763e8884ca7b7038495f53d98b124f1a9ebc79707b54f5607093bca7a71e5c1ed92f7a5ee16ba9e8c0d108f54f3e2309026a79b06d499085ae917b213c45e53cb844a16e29e4c22525994f1e11085b8a78b16bc9e1c89911754f0643487caa77f038414093bd8ce64afa9ddc67d257d4ee633582b4a76f1c6c29853af8e8a4de64588892a6d34d24958810a87d70f141f5535f843e4c429adc06100c60812959c4a325664d229a5c1e7113d4cc608486950fa622f2991c67109194c2600d8094a607104c28552fd8e3622e297dc0d102154bce33886a2a5df0b0c968867b0c894bae45b8694a5a719cc15f52a7907e2272018c3c700614a2e025928aa50b0f2c9814be187924cc23ddc5510f750b0611982c091d70f2c9af48e9841e4c8a473c03525d523961de92f291c74bf497d48e1878e4eba394c59d0e51205622e881491bf00dc9ad47258e4a4bba46ac3c326d1234e1e59378919f3edc5f048cd877a4d2a40fc64d103d22fe3d486a09173167498448a983de4b4a44dc3ef1151223e2f7823c85af08c416b4239845608e21eec3bd07b90ace1e182b284f708bc13d427f845e09fa13ec22f04f9222e10b92a68b5f166c2d7440987de1022207c3ef081d0c761e0831c849308b41244245845a0912123c22d048d090e1168242856b0f0c15a42af87860aba18fc3c1063d0ade1e182b685630f0c158423b845608ea13cc22f04f10b6e11882da90a30ef494243d9877a0f621ebc3bd07ad0f561de83d4895f0fcc257440b87de102a206c3ef081910461f7841089570fcc25544b387e612ca256c3f3095914be2ce852e8a671674299447b8b4211ea3f0c8510fc1028642880a0909f2144427483f90a220fa416c8511059206642888188fa721443e941e79136079a3f3c89b0fcd21be44d886e9087226c44547d191361f423efc89b0fbd200642188008f8f210c3e3482590862092007c88f001d2236447888c9107223c4414879911e21e245bc8b9116d21b645c886c91632354469488791aa221a433c8d510cd20e646a88388fe723843f947b991c21ee2442c8e1110921a64708868906f238441b482791c2209a0c5c8b1031522064588880908322c44204833916220ca40ec8bf103921fe467887e9063233c418481b919e206a2e3c8cd0b8d1ebe46687ae90e72334439476391ce1d8a452c8eb0ec5228e4718762913f23a43b147f591ca1d8a3f9c8df0ec5171e44f85c68fe322942e347ef9146171a0f3c7f303cd1fae3f881e68fc31fd40f347c98fde079a3dcc7eb03cd062e3f0818a81431f24050400f8f72003a3d9c7b3001d1ebe3d7800ea76b013c278840486e30efc1b84373877e0dca29ac59d0a6914c62ce853088f3168423c447d8b4211f2258c3f30961433627090cc86f70f1c1bd52cf8b4a4b3a2ddc5a30b754dbe1e2936e87d7089c1f5537f84664dfa943c3f5250d4e2611a9388a6e30f1c9b8538587f64e129a4c2192691204e3268812a6a3088c9a8532d87f24cb2997c3f9265d4cde35e9336a60b0fe498253b38be608fa2dbc2210b6d4bc61df92f0a62f0fe498b52ed87de4bb2980c5a526014b461e592d0a5930f1c96452a98b064aa215fc3cb057d0b161e582c4891f16a424753a987f24a1a2a1c5a50a8510161fa840488930fe4224444387f2110a220c3f9088112262d48488890f16a4243448d8b521232198c3c906610cd61e48334866f0f2419b44c587f613121c0c3c707010de61e3837884bf08cc12f425b8466096a130c23304c113361fd84cc898f0fec263425984660962286c5a70a19142e2d3850a8a13169c284432f87920cba199c3c906654a8e07292a285e308dc1784293846a0a4a20fc3f7083d11161fc8444888f0fe422344cb87f6132a282c5a70a09141e2d3850687cb0f141f243e7878a0f9a1f1c3c507c5152e2d2854a8a8f16942a345458b4a15122a4c5a50a914a5e1fc92968b6b168c2da45b38b4616ca2dcc5a30b714e1e1fb93a8a6fb0fec9be45e58bca4e1a9a7c21f269d4b762d392dca5bf0f2496f46a584661a9295cc04f25710b0612c825f0c26)) (q (ReplayFast.packedGroup 6 0x2de62dc898b8ece142a245c54d2ae62de436a8ccf2ae2332c2c2857919a233243c2871b0d921b744c58a57044a52a4666865f0e7e236c42188b9086a10dc661848b0ed24b324c5c98b131a55ec66693990f4e1a82abed2cd03da4aeaabdc58519a215e4664871b0f0a1534250865f0e7e236c46c8843116e22e421a8437198655f4334957aaafb1a54165957ba582311aabcc1f30a9555de06d9468a7f34aec246843b27f155d63b387770d3955ce2c38ccb2ae32bd436a8521199d55be040956da5ce08f2ab5c19d0e66151a06fc0dd01be00b2ab4c5872acf1e8c9e35557a7ba0f72aaac1850e3a0dc29b3c3a326cd52462a88437092249a2947c3ad07d133963b4928f0585337e10c8499292132e6374816706392256111883b86ba337a2f2c22301c21794aaa92be8bcb088c67493512a52038411a8275014e5534aab82412aba2254ab380c7018a0a54a43935707d20f8c3b3834b0bca1b9cab48d7b1afa2edc6728b39107632e2ab4d5690cbe35faab4c65f167a55a4956954890770e24a209543105220eaab4d5691679559e44a822326a2553405b9529018e0a54a43935707d21e0cab355698a165522ab3cc31158e2d545f482092abf15d4a044895844633a4aae80e126a2555c15d954d016e54a444a955f041e2b3456487890ada197ca04940f1575559640087f0aac72d0ca048b00aac31a4445b8762aabf088c674889526a255340638a9eaaa3088ca9f55078bea0ffa9bcd3790e9133a61ac8cdf8f4a4c4244ad55f0a4255443c48215044603849a880a72aae0904aa68275046a02dcaae80c7018a0a54a43856907d20f8c3b3834b0bca1b9c66f8bbd16ee12740b085af112a20a418e86e92a9e2eba66fc569042a33a432f8789042a502464e94f302c22254414831d0dd2553c66f540987125022674cce90712541aaafc223067254faa83cbbd19d215b4a2081852a0d55761d39482aaa3088caa8834b2a7d556e29085171ae95566955802d05be0ccaaabc2c32aab1da4a96555385c60df2aa8d3512a9a038411183a707d21da4161931d078a1dac02285e5046a029c032802d02761b9c3d287672a52148428b85051ae9553e956850aaa9b088c1ab953eaa971b9419f870aaa9314646b755479fc205e485155458ac2156c6ad5543867e0584aa0c6e5063954fe1d383e2aa7b146428f8d48aa2306141c4871d2a2154ee0b88204aa7305c428655378e364eba923d059102a491c2379270827704ec09b8204aa6b2fac61a944116ad54ce2b4856b0aa22ed2a98c4b50a0954be2b4856b0ac62e9aa96c3a707d1338638e871b19c154ae1ab8769262154a61d5934caa4f06441ce81ccaa4b08842c385b4aa47548c54a849114f1548e24f84951a7954862be85b8a93f03ac338949eaa3f1d94350551d94d6126467c550baa1635eaa8dd51b1af62a6424c8d40aa37546c251849b1a79546e54a849714f1546633e80ed0919545e211842104dd53660b394d8aa2b108c2108272907320e442355138126046aa3bc3a528ed4f5e10d93d6aa2320dc1b9550f8e425002a86c6410d3d542e2488d40aa13542454a849d1531542624f84a11af5541ea6481b4a5d715d432f8787041e1274a2492eb275d5416105878701765232986c20b0fa21f9c98655038176082c24f94492a034ac4084548183225202a7fc28106fd53f60748255058551eea3d8108a9f712d428454f980b20922a6ec67d29b953de15e81fb066d53d63d585b8a9e7083c24e9448a9e31c6c3a254ef85961a52a76d4c903652ee62b48575177153ae3b786f50df64dcc2a354e982d20cbaa73c86d112d53960b8850a905b20b445254e381a2033c63653af8f124ebaa70d3a70585537e1fd83f90a89537607682c2a9b706440e854d98dd20c6aa6bc7e110e153560cb8204a7834f0408554d38eca1da4a68c549299f07d495d4ce38e3a1c6c67154cd86a24c44a5fc7670ed252faa65d407036953263f3883ca813061438e940903694bae44b875b25d5531ea038742a98b0a0c95f54c3877e20dc3dc837102be0b5419954c183ea1522a5ec24b057e0af43bb94bca97f092c16194bd83f60cd2a5dc4b525b9521e1cb9486a9730a049ddc0ed277552de3da8854a96b1dd43a8543d844250f2a59c2210b7552c6398828906fd1ae61e386b8a95f011c9ad802ca95b4d6c04a54ab83ea046aa54c2250b75529e3f281b4a94b064c2be81d2a7a7086c9e954a3833a0df298ad315236d5286112879d25995136a26847aa93f105c246549d882610a20d8c1430361526e4438892a933172c982549787b652560da94938fce2132a48c0d10211523ea1783fea91b197c998548b83da4b32a44c79b25c9521ea23828107d207a40f69442a90b1dc4a0754838f524d1a043c087031a4b0c0e653d98f3a4f62a40c28126cd51fe13a943f830a50faa3ec18d031e00b2a1fc389287d4d36111934ca8f74abc3f55479910e21aaa3bc19126cd51d60c6815103a151ce3b3876f0ea151c6817902708a640a2a37c457237951b63798780a8d710dca34c66b08f51ae6396837d0d721e02a33c21f28cb1ea41f454638cd60acaa30c62328bf1ed43fc545d82c20c72a2dc769058551160c89444a8b35164236845b236951668dc84572391515e32a8292a8ab1cc41bf54538e4e15ec3a85331819e19a49985451830a) (q (ReplayFast.packedGroup 6 0x7f43bd8da31b56372c6d7822b0c9a17bc285823d26da1fdc71c8dc69cff0fc41e383c905e207f43bd8e3f1c16384c70b85ef04561934285823d26da1fdc71b8e398d5a171a700c05b078e0f241788e011c9a394411781250f5e05e43df80809c03016c1e383c905e208ac70087b10f5e103c093812509f24db476f4e018fee55ea6f6ce8d078e1dfc10083c90796123471c84050022004c00a802f009e0124026825904c2174c2ea863105261114178809f08a236fe7168f411d6636fc7328edb07de08bc04c805b024a39fcabd409f9c02374c6f68de31be636646ec8ddf07de08c4092805b013e223c73fc00f0ffd38e673f8e391d021dd40fb84e909de151a71cd2b90eda07bc27785b91c721134742844d1d1a3d047b381fd0efe1db43bd850b0b5a13a47af86a31d8613ec3478d6a9d1b0f241e58e898c3201c41304e859c5a08040f784271b7e046c76185ad02f203fc5014e399ec63a1471c8e7f040207bc21384211b923d3c08d8ecb02f211dc07f89fa9d0b0f2474286e72b1a10c2742c20103de544c7c9876d03de16e473f877b1d0a372413187171e021c24a914e859f2607dc3ba85490eda07bc2dc877f0d463b2c07f868f14ee2a4ca488a8e9d030f241e584410886174c00d82609cff1dfc10083c90796123420a841704c1383e00d80ca81a7034c7478e9908c23aa2069c0d32572383a724c17f0101376e2fc93b49b4f17bc02184d31b13523c11e49b18c0610224cdc5372609034e06989b12b86266c724803f1d021ffc3ed81450f8a034c267876d0ef6138426a8e8f1d3a57142fd86b31bb6069c74683010e9e1b7c38b84272b52369a4cdc0d3099e13840bc8e8f2b26369a069d5c31c9200fc74087ff0fb60524ae58e932b86266c7508e810fee0474724803f0ffe1f6c0a581491cfe3aa4ad787fb115e034c6c483c707760f2c1c2838b0cc21e5474b8e8905ee3a1416b86ad0d561aa40b08e9d063a13944148c4b0cd21fd274bd5c31d02392401f87ff0fb6035a749d5c313363a8474087f7023a392401f87ff0fb6052c0a48ea91d263a340d38ddb2b8a3a3c2308e989d27034c18082fb1d123a1419d82d89cff392401f95c31d021ffc3ed81490bea17bc7478ea5084e57024cdd5c31c9200fc4cd8da71d021ffc3ed814b029206ac0bb8e7e9d0355ec7244e7f9d1a0c04744499b93363a3c2358ea893371534ae18e49007e07f43b681ef0ef617ecac886db09d216e474e8509133606ac7468ea9060217cc744817b2b35266eae18e49007e052c3ea887308463a4c74c84fb0b5a12b42ae8d6e81af05ec0a440d39d52034c7468e4901ae3a942f78e81007e08f43fc87b506023a2438495aa81a70e0c15080d31d0a0f1c1e5899b06c639fc05382931d52195c74b845908aa571a4cdce8101a63a1472480d71d4a17bc01f823d0ffa21043fb811d2b860f1c1e282db071a1ab40d58e9d1d421394ae2899b1989034e06b83c7078a0bdcade8e9d2b92034cad955c99c92035c75282f71d120e0c2f78e81007e08f43ff87db2b8605040f781f707920f146ed81cd034e2dc40a2833f2b322e2a069ce4901ae3a942f78e81007e08f43ff87db2b86034c0a584db09b2571e74795c51d41034e72480d71d4a17bc740803f047a1ffc0d583891d42034c26d8e8f2b8b17ecae355b384da2f92740ce0f06063a02ad6cc3b067e2b4a740c0d71d4a1dfc3b683c52b5a3a04ad9869d17f556ce3458ea8ab5b09b406bce4901ae17cc75449b189be3a8206bce492b5a00fc11e87ff0ffa21042fb95c501a656cc06b8393076a3a3206bc4cf01ae3a340d38ddb250e266e2708e8e81af1d3c2b88ea081a71f6cae18e49007e08ac6c483c707760f241e583c50292052c10480d71a0a331462c8ca113361b3c0c281611a06034caa140d78fb6392401f95c302960524104822b1b120f1c1dd83c907960f1436a86db1a3a26c46688ca718ca550c0c2816101a720ac0f380d701a6003aae2c7372b8a56ce2fb8e492b5a00fc11e87fd10661ffc3ed95c3099e138474795b3028a4a1cae455cd8d661b7aad9c17909c256caae4cddb099e17dcad68143034e3a341808e8909aa3a7435986df0dfe0d22ae2c5f71c9256b401f823d0ffe1f6cae1814902965714ae48ddb034e572e746830102f63a22ae4ce49047a1ffc40795c707fe3a3aae3c4ef250d57162ba8ea0ab87049c0928e9d2b7a3a12ae0c1791b4d56fe28c84aeab7b0f1c1e495bb827a1af417855b98bf24a1aad6ce0f060a56b2adbc0b727f956cead98da6ab5f192cad78e7eab6b22bc33055ad9d520f1c1e582a10532029c14986571d2e1154ad655b3884e3a3aad8cd19067e3292ad7c3c70796191c324829301663a5aad6d2b91d1d56ae31386891d3156a604280f91d31569e01f95a582924b6444755a38b82187aad0c6032b3f016c207559d807e566e0a492d9047956663b6877b0e2d565e3019360ab2b1ab409584aeab2717ecac8c0490809563e3599384ab1b0f241e5958b80ca0962a77c66929dd56261df871d0fe5561e4138844a82f1e5410b82cd282d5616a17823cab0708d411982beab03130c286557f8f4218fc34e47458e3a1d12173c2e70d6604faa62c02d274e5312abdc03f04711eee16587baaae702ec10581b4a7971e9c9e555718d8a1b5c9ae4cc9a57e0b0c142824f0bcd) (ReplayFast.packedGroup 6 0x36be2ed82929b3f196c1e483cb0c1e0984029936b04ce367c72e8db71c4600d40bb80810f821fe411c4d9f87920f2c9b582670c1e098400e80531d1a382c2fa80431b5e367c714823d1ccb1ffc3e28e6182fe1fba6d7c0430bea08f43ff87db0f8a13840bd8149024a39340408dae9c9b0f1c1e485c69c170f241e5936b04ce3a347308da31c1600dc0bb87ef0f861f6472684e10291393609281271ca256f47374e3f9c9e03dc6ec4e01806e0ffc99a807e8cb70f241e5860f04c2006c029801126d609941338e8d1caa3bac6d885f5008608f43ff87c500fe196c07880cb07920f2c9b5826504ce36c472a80431d1a17d411e87ff0f8a203c1ff865b1c02071c26e8f009c030f241e5936b04ca099c6d88e55008617d4307826100a6386470087ff0479196e7788eb71bca016c32d4ded8f8a1fba118c09b046237366e685ef0bda39726e6cf370bea39da118c09b0462034a6c4c0431b11266e16682cb18b11fc60e3815c8fdf016c0404683807e05dcab7465b81ee01fa254c6b3026613b49b64231878e0f2411887ef1bda12a400e85c78d6a0bc2254cded07920f2c13085fd0952373472e44a9878e0f241e582610baa0bc409895bd1d1a196c2548e611e96171c714465b9cf63e3c72185c78086223c26d948e89530f1c1e483cb04c217541788131004617f42e995bd095239bc70584db00820ffc42a87b50c421a2c72744a987da08ac021888f0fee1ffc3fc86830f62203c3da845507fe18844cd865b088a1fc42e38475095210226f6ce8d1da23b5c7288ee70086223c30187f90f6a18843458eb48fdf3cdc73b8ee5008656f417e8f8b1c7e136c6c4423184621fbc79b4dbb814e0a4a44dc1cb05311fbe7cd84611ef908c63f7889b1b7608c46e6cf3b1d761a2c6e3c82b047508c67468043046237347ab958d04c63c2444787f90f6a1c24acb4231808636ec22a899b1d2608c43258ead0d163666415823c846311544cd82310d4e1ab43f8499b808636ec74247f180860f241e587f11b8e08f43ff880f07fe11ac23784cf1b923a746cc47f1808636ec1e483cb00ca09842e9823d0ff21ed4310868b1d9211ac2378ecb13363782118c04307da36ec11888130fe136ee74683c9079617f4301826100ca36ea44dc7ef1d1a0f241e58e5d1b46398473d80650c06393c130868b0baa1884453889b08aa399244dc3ed04623a4c726864b1d42171a3f7ce8d0fde3c6c7308f5700863a3411e87ff0ff21f1440787b507fe226c3458ebe91370f241e586210c4e17f413080530a3e02023f7c89b1cba39ec22a8e650c060fbc1188e931c9a192c6f687ef0d4e3a863568e6f07920f2c235846f1ce637642728e9d8a6e02a42658447003a3a662e982609bdb00dc301805b10c61f14407840f0102144c1ff4683806e118423784550d05226e301805b006a37b2341c60300b61fdc3ff87f90f621f143da889b010201fc310821101a21a2c341944c9d270f1c1e58e8f8cae02cc1494e85847a1fe476187b51d031a2c3104e399026216a6f6c23d0fee1ffc3fc87b10f8a1ed420780810a32188a04dc5fb013520aea2f86209027200444741a382f2027a04dc0d31bda026c0d18813105538c620785c3095d37d63db88609b9717bca30888e9b872cdc2a88b3a8f77062439087ba9b5700d4447482b9d1a0f241e5882b26d610c2415cdf508063a347a28dc300b608040f783c9079610c43078265023639a41308ef7006a006c0bf808101961f040ac87f92af638c2409cded1d1a563421382631e8a3df477b8e690c061c242f786230eeb22b4400823a8347034c6f6809b1d1a1dd43bf820103ee068c9da84eb0a8e38e23f5d2e701010c7e28c8521150d0ade5458a070a2e2a520d1c0d31bda026c05b83c907960f140d1936b084e19047188dc3264a3b1c0bc80f713f227cc1648a04834738c4069877f0eda1dec1e583c50346563404982630d463b1c7be8ef70e2e05ec3848b0f25122cfa0d1c77b01a63a340fe850b034636ec6e582b702f636c47468dbb0c0600e405b84cf1b4617bc11e87f70ffe1fe43d887db0f6a188c28c840f09de0c040058fad02950ade05b82b7035213bc6e442b7856e13a46e342b783de07dc27d8aad09de073a0d1c03901a6133c6d581791d0a016c04087bf0f86202c3d887d91d023a3c0918121029a02dc1dd81a3034e02ec7498e99056e226c73b42b78b42036c3358e970fd6205c415883d10da0adc18f94690eb20dc44094e99840207bc1e4811313e93a5e2d080db03cd3a4e10081ef0796044c4f94e8f80720522740c0391d013a167468e609d03049404087c30fb205223d9c85f0f6539fe4fa833d13f138e62468f771d02116c7ac4dab9d1a0f241e58dab04c2014c71c8179007202043e087f9111d38e601c8f5502f238e404085bd2ad936ae2fe8dab1eaa38e60bc805b007202043df87b1081e13ec2748f8a9b57175401c84cf1b5638e43ff888e9c73016c01c8e018f8a36fe0bc80809b570f1c1e48179013e3b5c178811f2b49027e09295a481373a341e3877f04020f241e584050022004c00a802f009e0124026825904c2174c2ea85fd0c620a4c04d848d0889026e1e383c905e207f43bd809f1b7e0fc404d8e7f1b5638047aa8eb11cc23b5c2f7822f0c9a08f428587f726da171c3568f4a9b570fc41e383c905e2)))) (q (q (ReplayFast.packedGroup 6 0x16463a785909dd716942d484430882004c2e5840481b3127458d40d581aa03643d74ee7a86a1d02772c3010ea13b6e0ac81d09daf0ccc19a82e104a6179a768c0db28c53abe75785ae90ff148c43f88549d77168c2d385a91d762a1c2488a709d77127c2d185a70b5212546954eafa7861a5a756c8bd0d2139eea1a87429ce755b40424e69854a091a263c5a70b4a131a728c6b326f9390e0e6858e898f04cc2634def86120b626eecdef270e3772716c575094202ec105878707160b34a1894969c472e9c2a98b9e9c3f1ccc0ce837e9c330e2c1c48af49c2f1e2c38d94389c275164a384e0b846609b2702c39f26e1379e3d087169bcb52dc3104de38e12188a08ac1e902290c7e18f82b69ba71f6c43c8e7a9b9b017c123440f895e002c2074db78e4e150a6cfc1a71b0f4b6c11e4d838ba6097265ac657088d32662f58ddf16e7517c11e4acf87720a82402d5a30cc11cee14d82a107360a4a354c58d0326165a258c1930a950eee30294f8871b180c31142aba8821e2c41c83d884ef201c9d942458df654e2116c41f00ce10ca0d2c28703320de20a5c6b3013b14dc9c2405d8086541a007ce5d00ba003c2678ede80bb003c72e8e3700fe3b446f38e2300ba0c2c77583011da201fc711805d06163bac01f809d047a17cc79d409d9e1e3b447118125007e133c3fb87ff0ff221cc3ed87b5029605240d58f33013a0494267807f09ca3cb435684af02f214646db82691b9a4ad479b409d87920f1436a835e80bb00fc02e8f0f0472049426787f70ffe04743ed82d902961ab40d58f2d09ca3cca02ec03f024a01fc0d2822c801f0274007805c848704743fb422d845a1fdc11e85bf0b7a0b644028244845b200c08e8e68834b0a54705405d9bce38dc76882951d5e388c03f83c907960c047758ebb061605ec1528ace801f027472e8e370486374c71b8de3034a04946c185f500860fb4270800f06023792007c07f045a0f1c1dd83c907960f141858c99187a328411e836d054a0aac13b83b3076a1ffc0078b73196a0174106944f0f722112121cedf1dae3b7c1c684e10bea010c03f8301047a38647218e150fee0c2c32582a51016200c121827c871f0834a4b438d852a1384709427b825609ea156c5f51d5909ee35684b0813b397404e8f0f1c3e04a602185f51ca208f204ece5d1c6e04a46f38de31ba6010c2fa823d0fee1ffc3fe87fb0fb622bc1838e05023a202c6c1809d08aa367a0d2cd9f0317115470241299cba38dc0c58e23007e3b446c8807f060e0e3479d85f3047a1fdc3ff87fd0ff61fe4405811d0fb622bc3da809d1d5e39cc2e585db1d761b7c37f87151e6e18146c3409d90820ce4092807f07760d8c32581a505b60b5c13d827f0e761ce43548317054a0ab4155809d113e3b940f3820902510e3671187371e7600fc6c885f3047a1fdc3fe87fb1016047442088af034a3abc13cce931e3e113c79341a5824a01fc1dd83630c9609ec13f82db071e0e4416b8661055a0aac04e86a90d561e540d283172695062e02185f5047a1ffc407818b1c7e385a0c5c0430bea08f43fb811d10163b7c2708e2d06c6062c13d82790b8a003600682da83173b6c03f412986c621041c682130f160f74426884503ce1fcc094809d0e36062a772c3c7078a05141c58af49dbf17d46c44edb854a385276bc4e11c2d3b0e42788ca9d7f1e441ee4eb38fc606d2750c5cb0bb61b7a734c2450b860b6271bce371cbb39a472e4e7bab7e0522734ce7b08c239a2726c803048d38deade8e370bea3cb417b82fd1dd6388c01f8e4d2af61ffc3ed80d789aa035a71bcea105fa38dc758c4e11b113ab6021823c9d53005401180ca9d4b05e4acd4e37808608f43ff880f2b7a38dc26983fe848700241214e2d9c263a4c71684551c85393608f8e4c9d430bf46f38e231d4203c401f82f705f63bac787823d0ff6207475d8f27079e3cec34682d29d4300fcade8f2d024e0f1c1e4823d0ffe1f6c7508eaf014e39cc2ed82f1002a032c0d084d502953a8613a8e9d85f60a62742c33d06822b3a73bc2a5059d39ce1e383cb1b7539be021948f111d399617b826c9cb3010c4478e518ffe203c71fc4e107fd382e75782a51d75377e30186890c4137263018da38d1e18826cfcddf1d2637ca6c3c68b0c3d196e301862087270b2c1668ad284634b9cabd40d38d664db204dc127029101fe06983c90796026c118936b04ce196c6cf8e0b00fe010c01b8da280ff0f241e5860f04c2006c008936b04ce372472782fd1ca20c1472c83cf1b0e01fc07880cb038e38fa03fc3c907964dac133860f04c200441828e591b46006c029807f0f8621041c983c90796183c130801d0022031c71f84f302b938fe739846b1cf5376635985e687270f1406581a1038e05641c98e730ade29826c3ce4f079e368c6c3861d078e08041dd81ef07920f2c1e281131c7e37645268a3b14ae0c3c320864306ce11bc231937714d21e3433495609b9317d41e483cb0c1e0984029936b04ce08f43ff87c51b9239246d64dc98bea08f43fe88410ffe203c3e283c90796183c13080531cca02043fe88410ffe203c6e44e6582fe372618283c907964dac133860f04c200740088db5079e36d41ff84cf02ba06841c9856f1b9238a60e382a09c17196c1e483cb26d6099c7468f1b1cba36dc01a8e650471) (q (ReplayFast.packedGroup 6 0x1554aa24ce581d233929bec0db28d54de61d09444a6ef0624a155367842e512a99bc21928353cde0b68f369c97133c72553358de65602992c3892aa94b6e1d19480a56b0884a9052b3841a513a954c2212949207e1079448845f08bc40f48518f2e2142950c4ed2b1d4a3e0719322a2bf16949544fad83d207d408c4f9f8c0618148af4f9b892a034410b88cd27ba04127c9c537088d3e3e2f185e1255a00b420d850a9f171beca724f898c12182c3c04f81843e4a3a7b1c5811ec50c6e372831a9efb0a0470f4f77814e028c95f4f698b5e539c23e4f63896a3d4a7b0c7930cbe4de4a794f538326151a7a6c2210b693d2e0f981eb039d3d2603582049e6f094419a4f33824a361a780c605048d24ae2d480e3040924a6494892b0bcd3bce1068217042627ba4ebc9d70a2e2792770c21b04262cea76cc59b0b3e35b2760d2a116764a842898d6c9d77195c0598583088d3aae33a85e69d4b1dc495d4ea38596033c2519501269123963cb88e49d3f034424d866708f93a4611394f49d071ad436f4e638b4a5352728c2250231392e26a84e11ca23cc2717c1871bf7083c0da4dbd841a51422d6c33d06762cea0d1cdbd1e0237ec0d18f0f1f11068e6fd81a30b5a36f427d8f0f040607c47bd81191d75388e7cc84691ef537ee0d185ad1b7a168c2d381f103f216942a68dfb09f64ae40e78e230ad6157c6b14e238b46169c2d28ba90aa22eaa6fdc5ad1b7a3c046fd84671ee916b66de8f010346187479695c51c4616b47b0844d1ee916b678095c51c463cb427d85ad1eba11647c245ad8efa1dac2d185a70b5216b469584930d4635aa711cf2d1f123d9427d877d0ed6168c2d385a91ef611dc695849d0d4634b26f7c873095d377609381251dc1371e6078515182536f60d184070c3a10a26c3c03f1b0d30066008c13092e30526d4ce231741237e00083fe90c70a049b3452d8926301a263c8630ffd068e0d183f38b4e16a472541a39bba068c74f83f31b8e36a401a861d0a5a375c2638dbd09ea135c71c88de9bbb169c2d48ec1270e3a0a6dec61d0a5a371c6eb84c70b4e16a46de9387257210ba6dec61d0efa1dac34e826f1d561a2c60a452d9b7a371c6d48e63006a17bc75241a39b8e36a401a85a70b4a18741fd93371bde394471784cf0346375a26bc5a70b5214b2263c61d039237746eb85a30b4e16942d484cf098e3a7c74893871d463c7426b8f4d1ea53a8e30e92b91bad3a4630e8dd7099e131c74f81c91bba168c2d28e9b1d22135c7a68ea29d37133c743c5fb250d398e09381251d0e3a7c35e8dee9c234b647894dbd899e13546de4dc79c22371c7a44e598bde39626e3ce111cc63844760868f1b4e17bc6e34e95807e2dca743c5a70b4a047c09384cd1d3d38462d485a7270e3a6c2118e9108c23aaa06bc12701ad2dce2f78b731b4537be2d385a91d0d36f67288e9e9b4f3cdc77986030c0a16f42e185fd0b4e16946d38e9f07f64cdc7178e5109d21acc7088f4b099a010408f801d07fe4e4c9a0885302f23a546de8ed9023a37ba789c03f0291369e6d384a51e6e3bcc30186050b7a17f40ff81f906060bdc1808f331c2204fc01f81271e26566a6f7cdef1e813c4e01f83f50efa080c0bc8da90846012474a8f130466098c03293f71b3e00b46ee80a7257d369e7a58da71e653d360e3858e9e6f180c30284cf1ca23cdc74f84d31e953cde26786030c0a18747288e9f09aa13440e48f372b8a3772779c6030c0a187477981c91bba3d3474f8f6309a2134c79b95c51e953d8e30286031d1618747798f331bae1c243bc876b0e2e16f47378f4b09ea3c7c5934f4d8c3a3bcc7178dd69de718143018e8b0e121de430e876b0e2e169c2d285a902f624fc7798127024a3a7c99b8e879db24e1c7434ef38c061814745817b0ef218743b587170e12168c59d85a71662143c2d28b370b7a4e4c7a585511e1e3cda74fc5a70b523a7c9c38f4c9b53169c2d48dbd270e36a2745c5a70b523bcc9c38e8a9bbb169c2d48ddc9e83098c9bf4f338b4e16a47a04e3d80b255ba717c4ed098d375e6eb8e469b4717bc6d14dd78392375c7998e272b8a38f479684591c5d3cce2d285a908aa4cbc7174eeb8f624bb2733c2192565390e2728e509c6b0164473444989e23baa0e4c1c90892116e05b829a8393380c22d8e351cce17bc01d8e7d1ed23d8c7b781c91c863cca0e4c5a30b4a07227b1c45d1ec53da63ff880f099e13c41ff8f2308ba3cfa73ec03b111d399e7338e7c9ecf11dc2064e6788ba399a0e4c1c90b1d3d8e7ab84f308de390c7914f5f8c0a01641234f5988ee13ec58a4f578392168c2d284f30b213d5627384c69e8318143018e4b9c964e1c7314f0f8b4616942778f0f1c8538d671784511c6938ae18087169c23169c2d486050c0638449c38e2a88b73d0422d84671eb93d3ea6b847a9e97169c2d486050c0614b674893871e3914ae296852b26953d067b2845d1f313cde2d385a90c0a180c75193871ea53cce22b8f3e9e5b16942d4932e9e4f23143fa4f1f9e3e168c2d38d4d0a2e356278fc5a30b4e3c6e290953c9c8757142d181f103f2169495c8e429e1f1d3c2c6440d80be181c2064e039f023c3c70184691f3d3c3e2d285a9265e3da42278f9e9e1314846974f0189d23942778cd051abe0b2463d44498b4a16a405986570891) (ReplayFast.packedGroup 6 0x26264d7833b131155b6049956cacf30e6c16e81a4ace31dfc3be81352b7959ae1d0829caccf0ecc1505511aa222112b32c79507b158d605796869a2f1e441ec4ccb87ee58d25c3cb8719960e2468b563f82660572ab6c7692ada045cb1c8769279254343bb95552c264e3c28585090826106cb1f966b0cfe177c328942109720a641da86deaac35584b3296671671599629085191ad55556b3895552cca59e4b33c515165d5556b3896672aaa59f2b38d6712cca59e428a8b0905922b62b32c5210a325992b38d6672cfa145cb38569f8c22107ab4ed2390d1648daa0dc65f28355a4eb49854aad37197c9d74ffd9ffa1a3c3458ffe9ffb3ff43469004ac6b0fe4b1a969981c61222b4bc5f51c695a561648213041a2a82b49c549097a165ab48c771052a0df4b4355b195de0cf45864cbd997a56c2974c03525d208e2b47c06d2cbd5a3625c8508ad17086c1078215154d5a2679b9558ad0f1944149546183d65182b3ed67d167d59ae2e4966aad0b09bc139834d2cbd5a0e3288298ad03197caaf567f9a362e241c48cccacfb2c3c1648ae0acf708341098ab105922a8285fd0bf21961154857567996722c2c1648adcaa9f584caa742ed846e179c1769420ac7307acb1c5677961608245c35675846a0a6ab39c5f31ce559c664082c91a195996b328c7cacdf19fc328829aacdb1824309826ea9f353e424e849319e959ae2e5867eac6b175cb1a565f8efe1dc43be87692cbd59a63278444accf35ec68a82c9191959966b582c91a11598e05280a30409598624f8491144d597e9bd8260acbb1454590565ba50e045aa55c1e92955596616e8e052caf07cc199550587f65412b2ac9a709222662b29c02302b959460fa838099ff148467f563783d658dab27c7bd0e89544e0719512ac9b0d5c1f2564b83d60ccab24c51918f9591e249843724d933fe28f8cfe94cb15e4a058a64a8a30e74172c2e528a112ee2c084baac8b247c19f8980a9ef08d4119823729ed08b61168428ac870d641f55641846609aab1fc5d50bb619fab1ec3a926ad228e2d093770e42228ab1dc1eb0a11528e17294a2ab0f0ccc198816d04b91f26ac387c8ac7307ec08d563783f6046225bc4b70a1106ce2b981b2ac6b177433f563388261412b18c611085958be0c8839d2c5b0b741be562b846608dc1985629ab121c741c488d10e85228e44388a2ac4f182432256258826580a755c6791d55588e172837cac43433c26990b6ac3f1dfc3be92c302b912ee25d8f52ac3b024c99f561b83223812b0cc34d04965852b0bc04b02b958561708330ac270fec1fb8504ac2308dc1fd86bd0bcd53360f5875491530d44a66824b1151583e3b487772c1b190c38b560b86ae4c42b04c35707560f92b03c2e1066532e61208cb8ac0b08d4119944eac0712dc2825601880e3da2affc5e7096e4b72afec01104c1575628595d50a0957ee6188521186d57e69bb947926f957de2a581f30a19501e38d818703671d0ca0381b2abeb049c6c355c18f0a5702af9c51f14c157c60a181b6abd30d34af455ef8b064fc2af6c49515a957ae24a8c6c844f089c2dd55e985ba4b7aaf3c171066d57961d49466abc715ac05d9060abc3092c13655df842a084451755dd8a2e3082aedc067091120b61e086e9105a32e2aecc5211859575e0f48546997b0d0419d8cbcabab05ac26555d384960d3413655d18a422b22ae7c2dd1c090c6e0b0831aab9715242a1819726d94bde3cb92f710a157262bd8548aadb0d5ca2c407baada01eaae3c6031b95570e28b8d4aab8315bc3a44e73806a39caadfd2ab066656f609c8204a52b4a54820903508aa40e2208c607082156d60ce8195099556ce0b88334ab5f0d5c1f54e4d9c9a1fdaad5d5b50ff54ac695881049b9b181c6e655a983d6142aad2c1eb2599568e40d87f90479566e106838b1199565e4438846ab1f061ca6594f0837322149bb41b7836e07640dc558790520c6aac0d38726660af2ab0cd7b167e555628b8d70aa8b14645fa553da53a48643459216aa7330242488c2caa6f01b412f4bdf95922fec19d8bdeaa432b246198519183d547e5648c150a3a30b2a83d017223a118c80f5505897200b2a80d4d7167e357428e8d7aa9f3344c2488cf6a9eb2c3c68a851d1a0553ce88c9127223a114c89b54e780e20972a47c06d291d518e0729462a8d31e441099468a9cb29dc2488a92a9af535c59c851b1649535e290851f1aad53563459252a96f52dca62c68f0d1a434aa5bd0cb0d164322a52c7690eee1c5aa4bc6e502c24d2a406c06500c60cda123c80d048d523e192825ea8e3523c3469470a91f44e4347912ea903117423d54718d1644b2a35c51925d951a6aa1958707b1518e05382bca8c307ec089545984464c4288cd45922321164889545988aa11ac891545183220df2a27c0e10579513644b88b70d21512e15d867ea8930384a22c21d0235405e2308469202d510688a846f203150e610e81cca5170b2c310528584664a2a13bd333250900ee01d8276a863560ca624cc9a6ba3322a15c7712a3d4cc6165933097c317845f04f8f8de63e3a737c5ed1cdd367e01d8d9e9d0317ac740541b8aa654da04fc03f013d504e2509504a7bb1e54a094ec1a7363b02751c2191d4538be2aa8e2ea76b00fc11e48c78bda231a6efc5eb1bbd3a5e1e18e96a70b))) (q (ReplayFast.packedGroup 6 0x55b43b482e51f025a5250dc4951a750b963b489a90ed255b45358a652ada1da45358a1b05ca0e4c10880b71d6656a452996830f0a595c666967f030a1c742ba8f9ba98e55ca759ce0f0ee25a1402280cb014e02945484a658ed226a41c986db1d66147c4cdc99b14ca3402759c6db0ed226a41c9851f1479344e109820914212a3e52982c7192529961638c76947b3acc5304a1b8ed255b417282b714d62a4c1c98a3d04e6286c02285191a264b7c17d867e947b29541c988f52d7602dc3b4866306720d3452683c10dca147c28c8d132ce201147cd96a30cfe0e0c1cd86dd2c4a16cc2a68579147a29dc52c88a3151d28f62a68a3d1422299452f4a3d9de628f416492930d1650245064f9babe63ace53f82c9147d2ee6053829895230e6c1bf4a6b9352346215bc2b705ca1a7a531c3070d92057252dc45524d529567cd8a6c856f1da44d482b6943709cc13680652cbd25f6458873e92f7298c16696b8856f55b4a5182b68993152c2c742b7aada1da44d482b72512281a15bc76913520adcab68d1912fa25ec54a84c90f1219c4a7182150cc61ddc52a80c90182286c28b8a6b058e33e452d8d0c94d71e24331877718da320452dc5692c02553a52ac769135255b468c897d12f62a5426487890ce2538c10a85ab05ca02dc7078bb92d0a01d44848a1baa3a0b1caf54909a56216ba264cc95058e347215bd56d0ed226a468c866f0b560b943bf877d0eee242c5248909099209cc136804500ca0984b4480c1014a028c114820502e20ada264c90b12122a5454e867114f2036c3b489a914d61e5c1e182150cda16ac2cd80b70ee2198c3bb8339069a29540b08a1b019203041d984452a4615a42d796c11122227420388690f72213c9be818307b22a441c3854b0a92296c2c0837d2a9e132254ac6c70db24e6250dca1b0a3a2a043388a791212242c10a85ab0ee22a5475986dd273107060e08228ac9b0b245064ca588263e2a61dc13d0995298e61d8ca485cb1da417289a9874e593233fd6a505310b964d486090c3a02dcab687770c76190447a8d19072619fc96382e522f2298c10895a914a61e14b41965718c259fc66680cf0e3a06142ba81b50fc620dca6193250b3e0b5496f96acad072e24b40c2cb16bd595e16596af2abe311aad4c211059a0b1c1a08c9316d631441c585751b7a524c68b4a63a2f223d417292c70726346405b96bb14c629a45368a1114ae0824b4051798ee21ddc1cd8ce185ba595c1be4a63872634641a082132d7623d496382e51f36146428f8d13147a29fc96f92dd2976286416e84a5151e0e2c2ba8ce1030e14c4acb8d168cff55b432083931a3223d431d968f135218243b4877705ca19fc28c96ad1c1e098413584252b524b32529cd1b0596319233fc6090c76190447a82e5072602dcb62867f14d2147c28c8a628cff19041c996c52d76182431d88f505ca4b1c30e8f9b0a32147c68996830cfd0b963b882e48cff28f44828a4714a6286453f838b2c4a51a433f9319054a19448bbd17722ea11548bc56b78aea55cab57c2cb2d5d5a3eab686412cf55a0e3bb8427084209acb47850a8823017c20842e587665a0c1724a4d949a5adc5294e7fad8639fcb62c341067e2932b61ca6b140e0cec52a4c3b859630ea57dc71b0e3a2beab60c7891ed15afe2c3943c92fb26bc163897cad7b07a42dc497b935a0b1c4bd56bb8f221e3453452c78efe1df43b48777076a0a6411a86c71d56194496356b9858e310ab5bc2c9146d26a632089a885cb0ecc1728298ad2b4fcc54949a98ed226a4ab693f30ed23e04b3dcd191526528e29083929f37292c1648a9a85cb08d46dd82e50bcd26a632089a89d670ce41a686c714aa2a740b0838b119a21343f38e971b7a061c52d94a3152126a61ab80b72cf655b468c88f506721824331834d0726147c28c82112d5a18ecb4a8f9b194a34045c489a90dca1b6cb128d1b0cfe33dc3c285750ca2168414c8383073633340c295891d653e6e10882c712ee2dac63b86db2c4a324c635838b119a3e6c2ba96b5909a05e43f381b6ad2b0b343c682cb16be25b462c86db2c4a319433f865f0aea1944a0482990736311ab3dd56d1a3202dc47a83390c12198c1a683930a3e146431d8a6314d2294c4828a1914fe2a24b3d87910dca1b6cb128a9b0cfe29dc1c588cd0ca2168442282992b120e6c52c4a63872623d4304861d0f1a28f450888fb14c2298c10486db2c4a29b433f85750cbe1944a0482990736295a51ec6632d2a0b2450688f3147e290436d9625149628f41c588cd0cbe124c75656af8cbe31929bad6ad1a274dd45204a939a262a4ab56d6ad05960b1c6854d139a260b34b5b56ad98b60b3463f4a93ad5e2a4a9baca6305922a22944cb0f058e2b82689cd13058e322a68cd6ad251234641638c90a5134a249ba56adad5a2a621c9d6b5072627e416489f2ad6f0b2c62f56b5961a28141638adead672b7459c82cb14055ac61808298ad5f29141648a66ad5b4a2453556258eee589475556ab85320fa405381e92d215aa609d8508ad4f145c64056498a425922b52c0a701955a8e00b802501955a8698881eb066959c6b428e0f8022383a54aca95153a15b450d55f78ee21ddcafb4af5821e59c4a104aa3954e0cf45514ae595ea0cf45724919ac8a0cf448c54a38736528ab3ec3b50541) (q (ReplayFast.packedGroup 6 0x374e2d08f4e99cf049c6e94af5894252321d5d3a507561b6c04786d908091326234844f20710eae1da82a10ee21da41da86db0ea21b649e493a507561b3c04484c9021e044405f80c70532163cb0f82350ca2339c57a83fb07f20fdc2a58429033a589c3398292a60f4c1c82ed05d08c211a4227904aad2b5a54b5dd6bb08c211a481a56bba07611bc8fd5695a432480c2319040a73719f41fc97052cd1332e22791f88c2711b422f903a875713249d28ccb0ce65bec1d58777076a0a6415086cf0c26029c0f996baa58f4e6c6ac49d7a58e275c49e52c7a58e24c428c89cea58f148428a89289dcb117c22691b499973b9433e8ccb0cf219f4b4a4ee5a74a022477284c90eee54a41da86d9258e1b3c309962706be05c4b4f84292e0f5714150524b8c9e110282ed05d08a2118c925505da0a6112c82e5705804a4d72b81c4db1dbd5c066178c1d0a322b1ab7fd0ef1dbe46daae1d5c31aad469622591a4adfb147449b561f808e587ab7dc0652da95be63b887770a1a5bde0f98546adcf312c62c838516c554e6020804320e914b6a9c849d0a590eae1d59482822703840894613adce0d7a12dc61304b55bd69c58ab2ade70a0454855c3ab862c94b78c50f165d570e28e95c2acbb597468a53c58f264f1434a56cdad9a2fe2b77cac9157a0b2455b55ddabba2b2c28a8ac2abbb1484aee56b9ad725b1ab76c2dd06f55bae28b8c1eadd3144c60e544d8f2651342d7544b8c26512ab73c2f7066d5b962498d3cadc74f84b5cc8bd2d894e9608b93a5076a5ae454a96e1846a0a629d2c6d909924e92b6fcbc917e60b2460a56dd8a2e34b2b5dc2f72d220a629d2c6cf2c4e1b6c36396bb274958c609384db27254e961da82990ca208d406284052c62179a963c613076a0a6415d93a5258d01ee01a807a9fef3fd422584611fed5b6e2f885ed22715b662f785f30bea496ab6bc44b22c95b56309825cada744bc22a9120ada3012c273963ead9f2fac1c28b56ad9b30b41648bccacef0e14b3b4eaf8f263aba98cc675260a5a62574c33d15d144fe23f93189877016c02c913e8d7b1af461d56cb8be24e4ab64c5f30479339e3a78306899354343b4877119ce19dc33e9605076a59f4b2b8751018e4c5c1fd86db01264cfca5584c891470efc451566d889e11848da4ce7812659b265dcce7197559b666586d92cd95a2e36c968a9dcb1dc43b48ee4acdb59b496356958db24b1ab45c6c71d5559de0c2838e993f0cfc64f5645a08211449084aa395465a52a7ad4f519ff33fcb224cbbad1659da576c5f31c692a8e1a08aa293130cf41a08aee8b5b16b465d834115d9246648c8988ad8f1e541ee565d9a1214645855645acba2c2a48cc91906825912b62c7950d294f0e9e18692ad8704c40ae56c1935a148448e565d8a362c1aa6cc20903614e6e6a68517164d1d663ac83729e373c6c9cd965d16453b5e1a6962b1dad2dde5bb94d9175d5aee1fb83f5085d5ae61fb83f508555ade14180bf0535339eb458213041a2aba5becce7070e0e2c5be4ce799ce0e145dd56af850206441d0837eaadb1574ab656ad85020e8c14c56a5816e0a5ab4acb7706762acab49c213041a2acab47c28107360a62b42c0e101265112b41c24b069a59c6049826aacbf0aec13556578db21b1c9ae52a7903e4a9ca1f564fa9f6164a65dc5ad19753276580833b193958d60cb9692ac031274a854ceda92636f24c4c989127d2f065e0838707162e025e0cbc1070a33b2af9cb27067632caaf5cb4306763302ad4c5690b5d4f361728a6c951f1dfc3be8651052658d4055820494a72a3c1668a52a48f061482cc49f04324f3240ad059248e2054238846d249555b63c5838726ee4fa43a253cd817615ac9e6551d817650229fed03b01ee3f7282bc43720ad313628c8c4c854f5434153517983d24c42507c5752b1d0ade747829a854f0a9c15b9666855705640ea42a78ed226a415b967d2ada0e4c50782ab2ada346415b834d22f2547454793fd2cfe5a0c1538ccca7cf15cc9f342a7aada3464108878518c20a9c41e87e70aea0614ab953fd869a45e41088341058e2dac628838b119a211441b93fcaa3b0b345299683059a0b2c1a69179188e0adca71d3fd107a15d43f38185071255ca507c2b72cfa283a958c4a525b9283eab6839305562954ab68d131a325aec1a6917905ca283c5348a19148e29641a088cd10720a9a507d56d069a45e41728d131a325aeca71951d25620d0451d82a7106e23445078a4caa3b593450842a7830a1c741df86630eee4c94a1f82d5054e4b7c199937502be167c371934aa56355b415b834d22f2344c14d956d05ca3464b5d827525614ff69fe943eaa2320dca3f54e3a526295a172c2e514220e2452b42ab8ed226a41554a4d8cbe1d12155c2ab2ada34641c9897b149a0e0c1cd83b52a222a3ca8e9683199a31840c294e30fc65adaa8ec2c716d602ecad4551184220b343c6968314a602ecb2b54e3904e20dcaa182a5287d0aaeab683931a263464b5d897b067e29341c182b707360ed452a829b04ea4ac45348a1905562962958c65f2562284452b8a0f2947593ca1f52b18592233494995111419293615b82a092f725ec526528980e210c2759c045019529ae2a685b294cb15d42af85711aa9283e2ba8a10856f543415b42e5870e0e2c50742b7856e) (ReplayFast.packedGroup 6 0x233416a83390676307465b97590662094c3954f9b8ade1d0a73dc6f1196e0cec2b78e7b07b1331e2cf859b139e27442ce8d630706331cba04ea58b3e166c4e789d10b3a358c3ae81e303be1d5c36986cf0d8635bc75594c707060e2466e8cc79d4a387a4cfc4850eba16740f181df0eae167c99d85b327e64f246b3899f17521b3c6b4499f8a9a12143ae81e30eae167c2bd8cc7133e2ab458489ff07163e6a4cfc4850eba078c0ef87570b3e267c50a84a12f462eb2663c59f151a1284bd18d72933f531c1c1838b071226844cf8cc70da61b0c70f8eab1d4b0a24b9e81d69acf359c5988d0d175e15ec6ba8d778716531a242cea503da07ec24297c1259a16742cd8d770dde4c0abe0c4850b3a166cbe0851f16695646214959108615f0e2fb869aaf83522c75244859d4a07b496684849263118c70344859d4a121429f97c12f7e121c29b86ef04021664ba3859b12622792761c3dd1d861c2a4f2c3f92f7a5c9a498c9e50a3e24c2be0c4851d4a14fc99c97bf8ede13fcb1d453f840207ec2cc87810826143429f8486890b3a940fd8777090a142abdec5fb2f655ee62e885e30dbd5ecebdc97b2af7728bc2508c2caf6b1664bdc97b51b2336442308d96a98f15cca6393e6af73117c2328f3caf6f1664bdac7810a765ece79a84611f2d5ebe2fb86de883b19e420e848c9d4b3a94bd697af0d665ec62099338af5f1ddc26784132ba93a9675297ad88261232bd5cf3d09a613747c885371f2d3a9675285fb0bee3db423f84289e7311843448f389d4b3a9435987772c2619d433c97ab0bcd3db62fd8f219e423db42258f3c9d4b1ddc99c850908fe3a92bd5c777099e005c20297ab27924fcc96696a303d6142c23f9306af5719c42cd89e30942104c481842b0126257abd4cd450a3e2c7abd3c4a114dd3c8622784611e415cbe3b487672e5d5e962ea85d9083a5c9abd1c6710c7a1a8abd0c4a11ae55e7e3218c1caf3b013c202579b832e00b2bccc643180d5e5e60386431a795e5628f8d3c887f12d4a7395310a0e1dbc37b81f3255a179c21f854aae4f3aac243848d087607ecbab85e69d4b07cc0fd8ea50a9555e6abc85089b3705e46cd563b83ea12042a553398a0e14140fd877709192a1610e93388b63167c2ce8d6917521e9c6b284a1150a08942d885b4aa275034377963aa86f50dc1ec4d29a9260f62683d7270bcd16c62cf859d0f4e35942d08d290b621284542951318352ea699d859f0b3a341c2d993c927e615345428ba907165e543f2884725660b3460d950d1ac95e560f19572ae671e74b995793882a19e42465791890e12243bb978f83f61432bc6c4a1150d5af6393854aa983121c24487712981533e2a185450ee2533aa12c19d284957263ce857b2d7a5722afbd5f7090d1cae395872f0bcd5e2e33892baaf13197c7cb5787950e12846b5578581c61232bc1c77708fe1432bc0c0e326c95dfe00b802902b9594e0099652aefb182c37985e69bfb11942348405009a37f2bbdc04d0152032a697c5a10b3e166c69797231a555de630e8430aeef119c70357758f3a16cabb9c7750c4d5dc600e815c9d9f1a3c767576f8afa3d32bb6c0670851139e273809c92570444495576b815200b2bb4c0a700595d9e2cf859b02f21354291976310e621f24d8c5a10b3e26c2bb2c8810a455d8e2ce859f024e12b2bb0c13300595d7e3d385b2aebb016c205575b8d5a0b6297bc79f07c91f263c985ae8247086c97b41218246048409287c8aeb30f243788780996b02cc65a528da51a0982babc6f70a1553260c2943f299255caa76c18529da50fa868d0d1216e114c8615755a5965d3c22257538d761adc3c057518de61e0435d850cae9f039495f574d9cfa1fec40e82ceab47568c167574b8c1e097aba4c7850e3a50fc3de8742ae8f1ac43578780ae8b1c6c2ac873eae87053c0aa93a6ae8335bc1c38cdca773036c9dc573f8f4e4b92b9ec6ed0dd6179ab9dc6432e730d6c139535f8f4a0d649af57378cce126c34a410b842e042ab9ac2250f564c42b99c5850b655cc6377972f88264c0c0fd848caaaf18f46f3410baaae042ab96c2cd2d8d5cae3d386a2ae531e94a2c47238e4e1c8c3b786cd0d96575420c931eae4f0094223572589d21012042c6ef0a15020e042800101055c8e3d185b2ae4318641304bcfae3e2f3c51882c717f528f64cd8a3cae3f5c7c16682c9143d5c7e5e282cb14495c76ac1802d274e0194161571b97fa28cc1668c32858b08cc1625719842e0f6ab8bd55702114b6601f823d25b20512b8ac5e10bc60b9c01657138d6613122e3c5c7060d5c4624d9416ae1f1dc43b2869cae1b18ac31a931eae174a448d541a38346380aa06c7a325990f5e3ca940d07ad5c263d086a2ae0b17d426d814d824e56720a3c14d0006051ab6dd6db0f2a0b3451a8a2305ca1d12b6dcbff177e2f943c38744ada3078423d4b49870e2d22aa9c0b31d1e554c0164bbf96962ffc1c48be4970f0e1c5df4b7d96fa2e1ab0cc7930f12346a71fc0331c7d504e1659412a8971944a2556098bea5b6ab03c1c72da1344e1088d12896f1bcc25b55c98e4e5722b01c79f2c1157be37a9606ab671bd4b0c431b867e0c6aa73c6f32c0552363d193c889771cac25d54518e5a51429d2c7272bdd4cd637d95b2a0731864a734f4f82d64cd2295c59d0a55))))) (q (q (q (ReplayFast.packedGroup 6 0x10743ce86a9090a16c220ec59b0d5216740eb87670ed21acc2cf841d1ac51aa635981d70eca1d9c2cf859b0d52151c7a981f30d9220942848d49175615c47c384d509a638ec95c8f34904b075c3b286b30d521b162a381e90b691aa636481d70e9a1d943ae81df0eae167c2cd84850d8a165c3548d6f1a921e843d48d6d1a125144ba08f9b11ba213c68b834116590f6ea1a83da8daf121cb1d92ba8d53167c2cd8d6b1ade352435986a90cbe15042a546c5890a075c3a6854d0d661da40f187570b3e1e9c3d5857d0d8a5464243848d01c64dd436b88251a162eb4544838b138b02ec1c748258b3e128432f854114f51b5ebd08a8c8d8b075c3a687a70f461eac24286b30ed21d94b1d92bb0afa1acc3ae859d03c6077c3ab859f0a7e359c2a086c50a3e2cba362c6b30d121b1428f859f166632dc55646c58d664ae42108e4109aa3e322a0d7ab1f224ae426a8e448a7f167c6a78d4d1a9633f45ce8b210cbe0e2c1a08f1906023c2a242c1d70d661da43b3841d88265e3c24641d78d8a075c359841d08265e420ebc6c503ae17ec2fb949c883b14fc20e84850d89075e362853f0dae2a140eb85990b3615044e284b52f611b5e1fd83f907ee57da2a0ceab2f4a5c9c39585e708764aec10097bf0f0114fe20e86c5150a075c2ce859b104a354220ec6c508261674542859b083a1b140eb8d512672120e27497b2883b1b1420e8413298110763628a8503ae16642cd841d03ea080424184812e8e14fc3b78547096a27144f2441d8d8a10743b897ac883b1b1420e83f9150a075c2cc859b0dae104c24696f9096a15044e297bd19b91b5e359854703e607dcbc197468d8b2a140eb859d0b3e166c6b189d1139e35245958ba91ade1b1439386d71d56534421d85e71a8e166c2cf8a8513a2273c0eb8d49175235bc36b86c50b3a358c59587271d56534421d85e70b3207d410084810a8e3e24274842897532a142cf859b1656075c6a4859d1ac62ea4a6784e91e412ea654281d70b36167c6a48b2b175235a46b5865f1aca273c4e8859d1ac6166421d847f2f66365c2fd97470bcd35a62cd859f1ad6128454380e30cbe16746b1848d0ee25ecc7cb84e90aea3d4c5d54d658b36167c33c84a1150e1054bc24ba99656075c542859b0b3e35244e789d10b3a358c33897c317522eac25d819319ba05646b283b303a1359633881ed1a8f10542464cdd8e56179c21d854897532cac0eb8a850b36167c2ce8d6317522ec42ba8f1697630bec18283010b3e166c6a486d51ada0e9c68485751c763c0c73a8ee30682201eabd803f024a201a595c1d7150a166c2cf8d490b3a358c2bf85811ade2eac5958ba987060e2c1c48d0919ba0674399837d05ee0f92595ca8503ae166c2cf8d490b3a358c2bf8581175635bc277854d0eba078c0ef87570e86236c3f38cc703692a162d98a85165615e4b9985b096572a140eb859f1656352c25093c914f52cae338859f03ae2a142ce8d470b6615ec2cc8b2b10f65d1a595c6712f865e8c36f4a85a59a07ac0f693e4904b1394bd844858a6e5ec20ebc1d7090a2a14412859d0b3e147c2d9857b165520962cf8825090a075c50ac51f1665209626781d70dfe2ec436f86af0d622a14242859f17524ad44128d650ce22eb425093c9142935962cc878110f707bc9664825899e075c37f8bb10dbe1abc35986b10d4e3a0c2ce85990b3e35943c0807f1b26362c09584b310f6209416c82db06160e246c683011b1d359654281d7090a167c33893c90a3e2cbc25089fe998f11a42318f3c97532a142428ba897632a14242859d0b3e172c2fd85f725e62ec495a8d691aca197c7b68f3d260a24c25d8c5f725e612142cf8cc717622eb432f8ecf1f39331e5428cc72f7a17dc97985fb03ae12142cf8d911ae63db473dcf392f5536462fd933b1eda14dc28f8cb78eba078c0ef87570b3e2c24597838b0cbe32dc0d94cc783ae12142ce859f0a3e2caa542c1d70dfe1214267859d0b3e166c6b18cc7150a36445d58d952f7a1b7a6cac6b10d663d4a6c8c59f0b3635bc26785990ae636546c886712e8e5f0c36f4d918b3e166c6b797891ad52a16242859f0b36331c6b7859d1ac62a142fd85f725e635ac73d8f6c950b133c66381d70dfe1b7c35986b10a9a16742cd859f090a358c2cc8597096236449d4840500922a1454384a11ad619c434d9747084208042464d918b3a166c2cf84851ac61acc35884b10d5e331c6b78d912f6e19c46b58e7b8cbe5eaa663c59d0b36167c2428d63099e16643938cc71cf6160c7528f6d1db24aec243820101c658ecba3936d002a3aa420293069db3167c2cd89cf13a25a2a752c6d9090a133c6638e7b1db2375495c859d0b36167c6b1843b0e4e273c4e886c72d163a942f34ed98b3a166c2cf84851ac6133c6638e7b0b062eac0a18b2c9d4b16742cd859f1ac616646c897b51f12185434d848d1ad6038cbc64dd59c8a11a42308dd52b8a389273dc59d0b36167c6b187270ea1331e2ce859b0b3e358c393874f198e5ecc2fd93a91bfb37f4bbb8f96998f572c35994ce933f0674399837c83af267c2cd84850b3e075c5964cb79f22136c79e41d7890a267c76c859f0b363a945d589cf13a216746b1875d0b32078c0ef87570da61b3c361935f1ade3aac6848cc71cf6075c66e8f9b11a2237441b884f06e2) (ReplayFast.packedGroup 6 0x16840d9840500924ae4ae28825162d107624181b31e424cbc20e46a9871602ec0eb469b8b4206cc2ce8181267633cc3ae81df0eae16d47a685b3044a2c5c5c987a30f4e1e745398d371a6a34e4166834107161aa41ee44838906172c0d9869b1ed914fe0c08599267606cc3ae85a103c6077c3ab859f19e234c458a838b1aee347c2bc85b31a5e1e9c1a0853f1a591aa63b08ee689070604bb78599267606cc3ae85a103c6077c3ab859f09061ac435986a919e22e4439285790d891c966988d1f1aee2c52354c6af0d661ac42ed81b30a1207cc2a5869ba62e1072241c1810b32120c2bc97b28b331e742bd85b28907167c3ab81df03c616843ae81b30302120c36f87a30b6614dc790448383ca08840f4933b090615042bc86df2a26347c6788d31162a35dc5c845418a8e1d942d944838af64b3a0f2d2cd0b6a50343a685790dbd06060d985a10b3e166c69584830a822e540c0841b08321a6c2108599163216842cd8d21172a26ec4dc859d1a661d740f181df0eae1aa438a81e50d66179c46486cf1a7d07962cf859b0b4234ac96e8ca903ca3bb42698efc8b3316842cd8b190d92166c2d089b91376179c2cf8d2b0b3a34cc25a92dd19521874395875d0eae07942cc8d3d2a962304461882711620c6c16a8725033a066c66986db02b634fc27b83890a9a1d0a392c9bb13721cac2a58547271215342bf83811a7e334c36bc3890e85166625a85990dde1c54a7d8d8d03e64b5c327854a8d371a6c36a869b0d8616842cd81b31a42167c695869b0dde060420c8541172a120c4dd89b90b3a34cc3ae859903c6077c3ab85e71632050c36b8d851c82232469f87251a761a2472248c9a98e0e0c1c48cd30512387a36bcb191a422e5436783031a7e1c5ca6387a5071633d234dc59b0b4206cc34d8b190d5316842cd86a8883b10744988f3c8d37120c0d985a10b3a166c69989bb1372167c695818108321cac20d84b50dae1a6c58c46d789de100c2a3819b83365e6a34dc59f0b3616840d98d2b0b3a34cc25a8181083615045ca89bb1372077c3ab84330d36066c0ce819719a600b4023808f008a13dc53a854d0afe34fc20e951c8d37167c2cd85a1036634ac2ce8d331a7a273ca7d87770ece12dc25a92dd1952079424189bb1372060420c872b0a822e542a3854b0afe4e2469f869b0dae0c0469d8e1f1e7223224e7c59b0b4206cc2cf8d2b0b3a34cc25a92dd1952079424189bb1372060420c872b083615045ca875d0eae07cc0b585470a961534277857f08664b2c69f86d70fbe107439f88d710520c6c16a83810602232666983891e311f7e022976a8daf3bb42308f0a830306cc2a08483030216842cd859d1a66167c69589b913761f7c6908b190dae5e523efc403087d1b5e2cd85a10b3e34ac7c58ca9163207945ca859d1a661bbc042953102d634840a186d71c361c54ac846d7809e05720f2c339067e0cec4e78d3d19ea1bbc3d287168303120c0d985a10b3a166c69989bb1372150421486d70e5610ac03a859f1a563e2c654861d0eba077c0f287571632273c4f286ef1a7a552c46488c30a3e1f7c4588d21030212d421f8141008a13dc2a6857f1a7e107439f49e58b42166c58c8b950b3e34ac2ce8d330b32142ca9881eb03f607f469081430a3e34f438a92d72c3e386a4e7c33f2f2d1b5e2d0859b0b3e34ac2ce8d330dee18b4a988b190d5334f428f8d208a83167c2cd85a1036634ac2a085d5083227922a0c6d7139e16842cd81b30b3a34cc35485811a42120c4dd89b90e56179c35984b1262e10742a046d78b3606cc2d089cf0b3a34cc35485830b02120c2ed86df13ca1b5cbcc843293cb16842cd81b30b3a34cc35485830906160436f89cf2f3210a236bc5a10b3606cc21286d713ca29d236bc5db0b42166c0d9859d1a661aa42c08483094234ec33686d70d4527960498c06883b11a420e49cf890606cc2d0859d0b3634cc3548581080a012495c95c5163220966ea882508d2366a412c1791b9d1aa6bd984830b42166c0d989bb1372167c695859d1a661aa402684051ec610fc20c872a8d535ecc95c85a10b3606cc2ce8d33090626ec4dc859f1a563d2c9c7872b1ec637f22d8c7b10811120e7b685fb0b9606cc98b84830bf6331a241ce07083b11846f441d7a9961d0a0d9c1d72e5e1aa42cf81b30b36273c4e885b1083a075c3b484830dae35ac2508a8701c64fe236bc7a10f361b7a241c59f0b3606cc35489cf13a216c420e81d70dae534c21d85e71aca35ac3cd81d70dae16c43b2882509063d4a412c6a9083a075c0d9859f0b361b5c4e789d10b62534c21d85e71aca35ac6b787a91a12133c5d5857507162ec478b46d78d52167c0d9859b139e27442d8841d03ae1da43b284ef09ca1b5c21d85e70366075c3b4859f0b361054246842901c618acbc346a98dba06cc2cf859b03ae17ec2d897b30e9a35bc7b68d492f56197c6b587a11d8114fe3b08ee71a2d06ce2d881d70eca06cc2bc85b503d2120c2a341b38d5216c40eb87ab0f3a1e9c3d1841d0b3e1b7c2fd85f71eda5ecc2be81b31a9e39ec6b941b3af6614dc3ae81e303be1d5c2cf853f2f56197c2308bad1a163cbc1c584d5036516c60eb859d0b3e166c2d8972f1ac516c635481d70f3a16c23b0c76103be1d5c344868d1d851aa6b9781d6890b08942da441d83ae)) (q (ReplayFast.packedGroup 6 0x2d0c3de8b3f044e2c3c3c58217127a2bc45598d8507164e34ac795631efa2cda578cd91140d24f611394b3140e2c3c10b8b430f162acc9c68d850736558a3dec2cd19bd021e2d18b430dae0f2c49f893d01c2089495f82752e7e2cfc5789357161e2b2ca08828316020e1c3de80c7010e5112578c3830dae038495f827528222c041d987bd96862acc6c2943f0f7a293236bc6d716762bc466fd33b161d2bc666f83830ce62cfc33e8b1d0cc61e545788a07059a126c10b80d11a925c646fe884d10de5202578caf107562d0a578cacb1ade2accb498af09adf19cc59f86d7167619f458e865f0ee21da4b578b01256a366a578ccdf0ce62cfc33e8b1d0aea124c32f8af107362c02578c67d163a19cc59f879519be0e0c2d086630e8a234446c88dd106e562445b884f264a1a44b32830f0c3a0ce4af08af099bf19cc59f867d163a337c58787951ade2d0c6cb8ab32d260e2c6e7857528162cdc7be8b012ac61d1405b88d1106e51fc14b4dfd859a126cb714dcf8ce62cfc6b7865f1685365e33e8b1d0ce62cfc36b8b3b19be2c3c6b78b430ee2198cb578b010cbe0e1c2498d97059a281c06392a91b3755b459b4d97a6a65b8c59b82170afa064c0f28a069adf24fc49e965699bf1b5c9ab8b3a8daf35bc5a186d70ad2337a36bc6d70b560e0c6cd83a7161d337e3398b3f0cfa2c7424b87930ed2365c2d78897113a4abc4278dcf19be2c3a6e7cd6f16861b5c3398b3f0ee24f84959838715665abc5804cdf9ade2d0c36b8673167e19f458e84970ed23e049a38ab3140e37a4b528cde9b2f083c10d8ab3275a2c3a6b7cd6f1566365c6e78673167e19f458e84970f261da4331930b166e375496d8b009bab10dc390818926ee14cc44481dd10da11ea6e7cd6f15661b5c2d583830762366c5874d6f841e1b5c3398b3f0cfa2c7424b87930ee224fc49e856b0b5e22744278d6f161e4f841c1938b11a61ad436c935c9adf19cc59f867d163a125c10787930ad616bc44b92af0dae54a41d78a0719be02dc15046d78dae373c5a146d78ce62cfc3b486d7140e0b3458789a915951b5e5658673167e19f458e84971baa2acc6f4944f103e2274427889311621f942b6820f0f26092c36b8b01290e2c3c1c588cd1ade0e6c14b46d78ada1c7436b4de984ea0a049538b009bab19cc59f87691f022c3c1668ba9140d373e3398b3f0756370e50382cd161e580c5654d9b967619f458e8673167e125c3318ee127a65b8c59d8673167e197c5a18d978ee21da42a6893f127a1d44ab883b9164e159c5594d938cbe2cfa6c8d63d161e0b34a598b3e9b1b36345878d8f875a4d8c1ab8aca9b1b0b346c5cacb2a1a2cfa6c2cb430aea2aca6bbc4ef0cbb17ec20243b7893a2c3c10d83b70f92225c45b889310ce1f9432e4d6f961e02dc0638aa31adb36f47178b01166e35a61cd8f7c9acf59f405b8dbc8cbb233c0498b0f127a246419c865d079e0b24a5581172c722b8405b80c701c209cc1358aa30c7609340db8cc928420504173465d919e024c0788b0f0f2a045c7e780b701061f1c4568d670cba39cc8774d678d2a1a4ca198472876f16ac587854d0ac615a42b58dc32be62d0c551819302b20edc6b2c21d03a1358e65e8b3e821b011cbb04107820e07740864d4f893a506a06cc0d91672124c58c40d9892203626a6c1f306f90e3e3c581870ac20e3a6a4c0d12e21351e10b82cd01a24f0474f4d3f8dea0b8419b45338b5e526c299487788aa21da69ec7a506ba347e1d383e49a171e9457bc35907c900c60188ac0924b1ea41f249238e5a588a018c3571a1627f468f8aab07d62c8c69d8b290ada0e9c4d487a9164a128c9a4803115ee4a9c13a82988063342c4fe89251246521c0188ad69a770ebc97b4d0b8446342ca9f4d39844633a2526c787149934de3d494589a6b0d2c1f14d33872a0d5c1f14d2f89464f0c9a44d1f843e0eb41f18d0b86ae2b0242ec85d26f90d4e1a98d098de21c5a29cc539098933ce233846520a533c6095975a848704ac121975a99a717bc11d4cc7998e118c237927e998f496c2349250996f18bc31c85e699531dbc1be4bb188c2209a5d6c5f50bde48025d4c0c72ccd2e4628082049657118c237912e942b2cac2888a149657353c28c8b28962f174c2e58644950f175c2e78644950b17642e8864494e70ecc14e42c5846a0b124f2d2dd0dcd273e7c59039266924c61e481692b7a2326378833291870b7c197427984f20a644618305001d230e22d827984f23cea460c6050c41209e1fe88e308c6117c8354825ac42138426a92568ec3084c10b8a02849318141858623114e200c08e824900160b623aec75d1e5a3d947bd844f1f311d767118dfe8eaf12743e44725809a032a362c197027d091e123827c8d53393411e469b832608842be81d08a831564394453f8dde1412241c6d10d82179a20ec3cb0cf61e020f2c21d018e074a0f1c35706c106ce17d92de8303060420e8483036616642fd85b50b6607a43d1854103bf1acc27486de83670604241976f036616842cf81df0a7e2e420efc41d0bf606042418579080a004c0d981df259a07943b387650bb61acc222957883bf10742fd8181090615e420280492b8a153495c976f0b324cec0d9875d0b42078c0ef8757044a209455489fb160a1aa458f4483883a17ec34d84ef0b3a) (q (ReplayFast.packedGroup 6 0x17ac211803f04761fe43da86270c420034302830320fd39362f58e771cfa08f4810904d005e18146d188a71006001422782a5209639348114e778d1617ac3fc87b50c4218148a984692041296e2118425198e108c2128e772db2019c1fb80451d9e00b452d8d89046a1a7c928925b1db21a34b0293bb120a12544de4a5b846a1a7c75282bf057a58143b481ed259a296c928925b0d1a241424f89e294b7178c2e8939b14b53a962f182351db2296c770846109c23a948644ee1899e134c26e92811b1a4a0a76cc2350d3e49448ac925b22fe1a3415289769d9f02a452d92511d8737b492d4a5b94b637b422592729d4b0c1414c4cc7998e41b473dccc71cf6418a6f6c4611bd939ee663846120a139de2128423223644b423091389c9b08d4059802c9bdb113c9244cffac6a164a67ac49519e933b62ed8dec99cf0fdc36485e6997f0fdc20c95fe975b0b7c96f4b079d060c1a43cc495180d208e1d4936289870fdc20c816b0a12130c2f3409d884a1a7c0a2800d013a208c43c851f0a22134c27084dd165e104c58d8b07092a28145bac09315912c1e90a92132c0e427243cc00d028a3b7c416d10108c2441a411c4232d290516006809d084a1bfc0a28edf099e208c28f950115924cec049826d161a0e4c12589889047109434f481b8182594a3bac3a71249171699d8c2c87a72ee415041458e120512169c2a3207105160a282fd084a41ec0a2800d02f6109489684e1046e019c1fb82d30896118c9c99125203a047c3ef42d3884a58220a2c42521f20034212814505a641ec09284e102f658249c942d3860a443a0a2c145008e0f3c1c1800d013a109437f806707ee0b4c11986190b8a44cc26983d306120cfc74486ab0dba1b240a985e726ba00b49d3870585224afa355c031160d171627692a12c7e4d8cbb78cfe87a7134c356812b2eb6208c4108879106212bc28c834285a70f3c13690db06160b4c99a83312aea5482169c38316ea2f5a0a2c383060d00362118425001a446c212800d0846480404e82d324560bec18291e9216a04940bd803f0e0e55ec3fb87ff0ffa1fec08e87db106620744578149028a137c92d96d9105a0b5c16c8343030a171435583d30cc2331c0eb42d3884610940069201013a0e0c1e7870523d20c1c3ba92552dc20b4a3bac6ad0256206c3ba87f7023a0b64416c30b1c9a4562169c423084a494403383f7021a12a496f82d31037206c3fc8775adb208ea169c2cf05a60a8c07d8e8920a245640538e7722fd1c161e784250846494403383f7046e0bf485a803f02f655ec3ff87fd0ff61f6c419881d01ae0d0c16992551c9a03ec09e915920a239dc022976922fd0036211870923f6003417e90ff213600fcabd8b730ffe170c38291fd084608dc09e9203084647ec03383f7089e5aec3ef91f88e0b1354673400d8eea0904211870923be47ec04e842521fe2eb40068383060a426c01f8125111e2dcc3fb85c3023a0b6416d83091d120a8c01f888f0ff620743ff87db024a1c14ad182d128d2040407d809f028a0f6426f8cec801b1c2421190ff084a2eb43ba82410466477c380870523f6027418391ed04761fdc3fd87f91016047443988af0f6a368c2e085c30bfe00348ba882d206a11a4901400d86c6003413f482d808e108c7748eed23f6019c1fb80a7005a043408f91fd05b20b6c1b28367113e20b490188432b2a12cc2278661253e4faa3bac4230e1247ec21291470c0a43fc5d687751b452dd697b83e507c64d8c3b287a903d22dd41be8c9b071232fa21ec43d25753936184833d1d120a8c167409d88461094726809d24a21c248fd409d9c9a02743458709243102767268425225a3b7c26784d309c2137493b90c924f61acc04e8a5b94b649fa73ac4d31dbd3936212868d0d1e108c92d84250d1a1a3ca389609008608f422f844b0ffe4a0c939880f07fe133c26984e12502052ca624e4989322c6a722d48d012939063d18e3b8dde1c5a717c0e10585388e37785088a63061c2984e1b841e15542d74e078f4218f49d84dff894253ba6fec6fb2bcd37ee20997849bdb0a144754de38c0a378a6f4c0591c9127964f293869b9f4b2c14d4dc389ca363a6c1c4471b2e360a6cdc6530a76111a6cbccb52776110a6c9d76510c136466f687fe9b1f1acc6c6c5370995361610580bb266135be2ba8d6d0fc6544414c4d6d830a0e240da4531841e15543e4949b0a61337e009804527fd2bc651a82cd17fd2ace0e895c503991ef695c82788daf14dc95043b7875e0fa2043caf10dae337c043934d159650441db938b15650ede04387bd167e337c9a68b0f0dae03841618acb0496587459d83b7093a048c2b58ab3ad0a2aca66fc7bd167e370c0434af1876a021a49ec5a728d91ef6a4480879686021c59d87bd161e24f45038af1156615b41c58cdf01da2c7424c881f11261f949c68d6c99bf15b436b92bf281e09d4a648b0095e324f46c68a06927b24f49fd8ab2927b2d0c3de8b0f0716021c59d856d0dae038495f82750f1250446f48b01287e20f441b87e711a236f423487448f7b1ef42f28a068f7b2d0c0438b3b290e2c043de8891112620dc3f28d8f156615b41c48185287e37ec13a80b7074e0a723dec08716761b5c3de8d8f15651ef65a1856d269222fc59f4087810e2d0c6c987a70dae1a82043c087140e) (ReplayFast.packedGroup 6 0x52dc76f84cf09ba134c11e87ff101e00f4230868f08964a04941814b24e509de2128b910482068c30c94a510b235ec1fb90390dce5d643d18277008a0a8414d82b9050a120c1d983e0852327c455e82cd159109de5c886e72072109412081a3294a019c04a80e127b609dc10e89311dc109de5c89039084a5294033809527b6038412081a310b21b9cbac87a30de218646bd83f705220f840168be125561b44785938904ed2e46033842504da003400a8e451d9e02549b2842508460d4c136800d002a019c04a8e450d961a7c5c88f4a9d9f003400a842504da0d4c21186cb0d3e019c7678b91012a3d2e0708f4a972307ec0068015084a09b41a980671e161a7c04a80e117213b3e6bd800d084a09b4a5283530d3e0f8416196cd2dde145c76784b91e5d35ee119802900190f8605583e11eca18646bd4f65884a5294055835308461b2c34f8067001a0b0c00a8f4bad9a5bbc413851d28e2362468f4f2f82d6388a771ce8f0736554a6bdc425294a0fdc81c92bf0cae35ea375c0cb05410f862128859294a02ac1a9806725763b8c9a0841f07c21bbc32c87170eda1bac14290388dd7109434f8423001a0b0c5e7816b0a121bac09d4ee3884a1a7c20c861905862e46b668ecf0a2e5bba1f0c425294a4aec1a9869f00ce4d0420f86ef0e2e1db41f092bf2072003414d8bcf02d60444b5443e1884a019ca5292bb083e1bbc38b876d26820d4c34f842307c20034161816b179e142477186eb82224c1a1f0c067083e1b9c4f292df0da65842148c06707ee004c011800d286240e2056c6b3099502ae21294a510b20d4c1fb80931c1609b411482411d1a18640d186eb09062e4421e9387015602b495f86591d1202c4a9d40ad9d1a02bc14883e1040902ae05580ad0cb12e46212826d0c32382c1fb86eb09060d4c04980910846019c01686cd0482068c7468229294a21645c892c3126204ec74484f7257e195c67f4b9183f62e449c38f0b8dde5a325c8c69f082603b478546eb884a09b4705809301220d4c211806707ee2e440fd86eb005a032c79780ed1e773a2437896889e5f4e1c37785090982110c98346eb84da1bac0739386972309b412081a30452382ca5288591e5e2e4430c8e8d07ee00b4498813b1d124afc6cb8657032e151c35f85969e5f09b4a5292bb270e1bac382c0cb260d1bae114826d0e0a1baa5c8c0a91e5d1bae1fb8e0b04da186435f85970482068c74688590826583c3759307088202c40568b910a8d1c1612081a304521c1438b8769087a4e1c3758f39a60e3cbe059829a887b039c21e47058c321ddc37886ef1d124ccc3824d7b8d861b4c2f346cbadb2582488e85eb22351afe35f86cb0bcd1bae7468f772cc60f860b88e8886a7109403383e104da18649a08d7b10761e940f683530e2e3a243bb86ef0dd639ee13b92bf0da64e226bdc3e101223cbc99d8423084a01d473d8f391e76582469d869f2a02558426784131af636248808709225935ee54c8d811a8203446bd8f3d874e0a826bdcd7b0f122cfc10880b70ad2242279dd1fb222a4944b6c87092ee53ce6212933b1e5e1a7c04e95089cf71a7ca3896d91a3e010c11e87ff101e0ffc26784dd09a63b042708413296e00f4a8d851f01b100f668f803d0d1639ec93d960724ed00f693c927f24fa04ccb1f81c70079347e68f868f29a9347e928868d24b50f8668f8f2f1e720114a9f83e105413cd602384251e6a54f279cc06701293cbe99d83c507ee023c049822328b21d9c3b4876b0f4a3cbc11990390dce03849a893db1eee56fc13d4f2f8126109434f800d1e5e54f4752816b0a1204cc79ad4b702f602745654f2f81262dd4790d5d918653c666168c15279212e43b385089e2f34641c9851f14793c2e5498f038726145c9ba4efda9ba4b2a776c2cd17e53ba65aa8b590a422a7a771c13b1dc309ec08c4ed9a5225a72767cc1f17960b245fa4ea5abba5c0271ccbd1059628ca6c7c51b0a1e308252dc16b0a1122ae3b882be8fe300a40118015283d003600687f108c2296c3f8868f001a17b403383f71b1e43743028621114e22ac401880f08c6407c13d90e3054a0014225845f07fe449c89b84d30fbe02a489a85df1f25363e52d87f1001a17b40218e3907fe112c22f84cf09a6363c3028b729b1f45948b78d8f22d91fc652d800d0bda3a9489780432b0a17b401e83ff008a133c27084dd21961fc493e4ea58bda108c3458ea521b2181431088a71016200c72690e104f65102752c68b0bda010c11e845508d61ffc3fc880f0f6a0ffc31084cf09a618148b391631b1e45a2413c095291a547a330c6150dde107a01ec5ed20ca00f422b83ff24da209c26784d31b1e49e2006ca5b084600348ad92530c0a19848c0827b20a644746d1cda328be39f2330ca5b084600348ad860524a61094152911d2db2368c45388ad10062004002823c84f708d403383f7008a5da2006c00d084609ec11a91150cc239de227911284f7296c345800d04f617ac3028621114e202c4018e4d0846437a726c2a50c963c04004827c8cc3108c88a806707ee1f7c80b427b8846435a006ca5b0d1617ac211806707ee3934006823d0fee1fec3fc8873115e1ed431386210dfe1704302866122a6113c232873722a2455c3ef80a91b86177c11b97b9088e45548a284cf0a4e09ea006ca5b0d16)))) (q (q (ReplayFast.packedGroup 6 0x3766b2785969b330e24a514d89aea6132a5bfcb7f1859360e1c3874488af11bc22b8f6a9af715b410793ae970f1e8c38b49618ad2158c60c495792c2255c164895a95ef1e941d38af696ff28bc1658bcc967f0fdc20c8dd91c4521c655b82cb13e1209e0f581fb28b60fa23f8c5212d991a3e2508493144d0bb6198833505da58da098cbfd17da0e1c61b410593e2040628c8a2a813b146c04e40fb8f321c5a055cac7185e147c609409d9582148460b400d80ce0fdc6bd80ab001a023c3f880ab001a0384049809d1af6019c2f280fb29ba513c161969f050a1ddc09884c30da60d7a07dc09d0c320034049948f0156051403386192682008c070809307960444731813b1b0600f696089e4801b02ac04e8423084a00f407d868f020a024413188271c8a003466380230201209e13194dd0dd71274250849314e903ee04e80fb00ce011c04a8263001a053c04e80fb00ce011c04a8263001a008c37541018202032a0cbd67f032e2dfc1c58cea832f0e145c34101838e3d3207dc03d01560274212869f032e098c518810101f6127c24a88272f763024232933b0cfa03b496093bb17f6503c65a827517d61664bb78c3516ae5b3ca6448279462127c24a97bb18124cec33e80ed25824eec5fd940f196a2fac2cc976f186a2d5c3c5955e832f00f4055842508461b2c0068023032e0ba41a9c353223a112c893435388c239da0cbc02305d2065c1a98461089e1f4e8a890ad07c3181474a435386a6112c6c484e121850d4e8ad83e1216d065e0cb8ec285d35374b348f3a832f11846c484e121a500f605582a3013a35ec21284230d9604140488263001a00f40cb82e906a6494475890c886a70d4c8a990af07c3181401f8d9886a7010c6c4823d0ff21ed431084e10c0a420a174d07521b2445489684e1008218146f283fe832f008c211842500ce0fdc08686cb032e445489794411d52071c235912a832f065c45388ad1006200411e80010086454c7809250832f065c8a988c124a1065e6c484d307c223048b3403d8d9651c468f8e451b12010c26784dd09a608f4a17803c820b041404e814586020a82082c067008a0252055c425020a51c42118d1f00860274055800d004600546bd86cb00ce0fdc6c4823d099e134c27084dd0ffe52dc407810d007a1a3c1f04105813a02ac0068015084a1a7c0338145020a02540cb8c2d267652341af4197884a1a7c0828ac92dd6027405584250d3e04140a28067001a00540b5819706be3c2c4134197aba20d646194105813a109434f8423080e01d4049819705d22cbc56f8393140a104c067933b06ba2c6cb598b3f0cd6126410c878f08fa3da4438854d0fa6041405b88e285d302741ab84250d3e024c0cb809d015600349ba82e906a62a4a5baca19058e2daa1a9c16b0a4214741a98d188dd70bfc37542e9813a02ac0068093084a1a7c17443539e1628f2174c35b1e2e54941808ea90541065e04e835b01260274212869f032e0d5c1c9419789f2146468c933b2ac1051604e80ab001a109434f8131028a024c1a8835502974dd468c85190725051604e80ab001a04c4212869f1592307c1a78519186504c66fe813d25b902ae1319038813b109434f835301560ba40498e7b084a0ba413680910496052c174842504da092c05583530d3e05140988b7502d6008c17484250126104c055869f084602746cb8445259659a40cb84c10e5e4afc284854703da1d9c96695010b023aa4b4a4d718b6a16cc673c1ed0ed24afa04ec2e9084a09b4125809c96eb0fdc03382e9012235ec016842504da092c141829b0fbe02740a5c14b2a79027621282e9012604c420980ab06a61a7c211809d1a82358c54c849523f64864495c45524190ba6098841301560d4c6bd84250d3e019c1fb82e92072279437392df027a0274b8d808f0fe35adc01642e9826202ac1a984250d3e003499a8d7102d61a7c467953d18662dd4290851f1e3104c605583531af6109403383f702621ddcb4f867d054e40e4006801500463cd2098c0ab06a635ec212806707ee04c4006826d002a008c6738f4b1dc20f24a1487f102d218541748139083e537449582b69e97339c098842504da0d4c34f8bcf29ba3cee96582be99cf04c40068023002a109413680ab06a635ec34f806707ee339c20f86151e6b50a4770c69f1d9f233ca9e952099cf537495d80e3179d04c69c3813125823b3c81c4131a70e339c81c93bb016604c26b8c09d2e3504c63738067015635ec212869f08460fdca9094711e6a347c01692ab025252dc09883331d4a02543b393c899cf4e1c30c842501223b3c12593bb0cae052ca9e80ab084a1a7c6bd809d010e35c42898d5d0dba339a0a5c0ab06a61094211869f013a052c6b14145828a358a767c09301560d4c212869f1cf7027468c4e45a8e2347c09494b69723144c6b846d18a32352a13bc7a327e502ae36882770126024472280230156503411080ca815709dc5c88d7b012239140118e7b0c320fdc05586c30da60ecc2f38e8d850a0a6273dc3f71e7539163688277012210945c882410346529442c8d7b00ce0fdc016943101823a2405587a32eb11b46b3386d09ad714746b546d1884a09dc5c882410346186474694a510b202aca0687a303da1c5cba397590dde39ec74443e1a502118493b414b8d9651c468f80430252) (q (ReplayFast.packedGroup 6 0x26cc1d488e9133106e678581b182fa26cc0138019019606c436d899c83630fe40be89b3274a268c0d8975f1152269a0d8c1b1135e05f44d985890a36269a0d8c17d0d9e26ca0bec3f907f606c44a4817d134e251c40a84b10b021dbc0dc899c902b250c4d1895d12ca05f44d38789004225bc47e82190b5e2244434881526fa266240ac3a9102a197c4d54947928e25960be89a7036225242a685531be125760be89a707ee0fe44ac88fd2d3259524acc4a3093226ac4aac3a91331250e4a19016928f05f44d381b1129200844b78f191e16268c05b894311fa3a8c45489aa8373143c0dc48a987f20ea4a488998902b05f44d388a913560fd41fb8815135e247e31e8428915322a40d89667129122a60be89a7123e153445489438362031c4a4491f82fa269c0d889491e32268c2a988a9018e3c2a454c02112de19a434088fd11ea086425193c482fb05f40d889491ed6268c45489ab0cbe247c4d58787004225bc1fa83f707f24c1cb4c80b711fa23d457a491f93560fe4b238998915306c4a59894882fb06c44a482210b7606c44a488a90b0e26ac32f899d036225241fa83f907f620940e38303252a05f448f48a9836225247b589a30aba08841fb83f90b7250f43b489ab090e197c931899924fa11dc938488982be408a40ac521123d06c61fb81b1102a22a4444928f135522a64d3820f0f1215d4010896f07f20fec4cc96550b5e224444988690fca22c49be9577134650944c68d6d08ba1d1240ac1b1134e083c3c4857503421cdc01383f500320fe41fd88fd0196127c40a85af0b26224ca1287e51f222632444c02112de0fdc1fc88a8836300844b783f707f20fec0d88389131a50944448999075226ac454d4132d3223f2444c9a30aea00844b7843725fa2224436937d092a124c47e94a9135506c60d0802707ea00641fc81b113564c1ca5480ca87530fdc1fc8f34836300844b783f707f2504c47e81b12d3226620d8c02112de504c47e86690f0e15d41fc83fb0b42502c4d19425131a293446889552b1100867b28021075206c42f28999129226cc2d088a91356199c3c38943128e263438e85750cbe293424988d11af656244d389559eda52344d74947928606c401083a90bca26cc45489ab1eca26644a483f907f65094a0589a2928700841d481b10bca26cc4a483892d1e2632454c3a9004206c42f289492e7e269c9ea8275136622a495393bf131922a601085e52e7e3d94b2a442d885a27844aa41b18042179401094a10361209e2bd8db68363269c7b2899909220ea44a4856b0042209c4c68185041e0fd41fc9489260e26ac05b86670f261d5c6ea889313461f946db857f133a06c448f4827875650421d4d3fb004106e6b0989a0804306e481088a9128e00844a1835707d625442908d3d12a500861d4935f061200842eb83f707f64d5c9b193ad06ae1d9c12f88270a1a3e6c4ae851512c9251e48783a926c60d5c48948a9a04206e44a388a90696208c4a14947928e0ea49b1835712b1412e193825e9077087c41d49bf816e35b24dac5210a2e26fc79d89b4a0470fdc1fd8506a0430684382501787ea0fe49834f9d83d20f9a69ac21f075234d27cdc9e7126a14644e84f9987ea0fec7cbc15909ed0ec610f83b126dd3e3622a926893c327a42aa89e09ef7145c4874db787f20fec6db4995875e0a824a7c9dd132a0e24a03442d885a15842b689dc885b25442a9894e837306e4339842c9ed34fbca3c88b8837306e44d3973f085923a647e84951ef506e647e8f65133212542f085cf07f20fec10c8f690a9a06e44d19425131a23a44d987890b5e224c3f28f8d1f2225242c086de9f2302ec6b64f8d885a18f421687a127613db61fb83fb0dca1b8c4c08245134123a61fd83f90372268ca12898d0b4a3da42a688fd1eca266424a842d07961e6c8af87270afe25243c0899d017606147b689af0f1e23a40a1891e9edb1bbc28789a083733d944cc8f690a9a23f410c8495085a03440dc8f8d0b5e3db44484f8d8f061e3c9d8863d135d3db67b28999086e21a4442847b26ee1d6c4c688b9050259ac4a441b991fa08647b28999092a10b40138019019606e49724f699eca3da44cc41b98aa23d944cc87830eca16bcb578891037226327b4c8fd092a009c00c83f92922268c78c89490196578a6f8cf19134524261408296885b26ac47e8f651332199c24d80d107ea0fdc1fc8df1134e08643c987051ed226cc32f8569260e513405b861d121201d42164f699eca26641fd915f25b6268c4c685511ba91c1601383f500320fe43824df191fa26644d5802700320fe41fd8f6d1ed24f644a480cb1be2268c393857b0a8537c647e80bb0cce126c06883f707f20fec21b81871be2374c48f815f02c63e1e28389a09ed323f44cc89ab093626cc32f802707ea00641fc930724da494c065843708a63da44d14f7b91fa009c00c83f927b257244a480cb134602ec82b4f6d8422247a7b5c57d1e313da62be927c8e8b0e243a24f658cfa0fdc1fc80ed091d3d2e0f981eb03a13cee37796129e6b19c42434f198326537a785c3f507f22052780c5210a2e3c044e586ef13853c0628b961313853b8607692bc9d870b74464483990724bc2314c5c90baa18a49d14eb1831a053c0e84e7b843e0ea40e84e77893a197c9e24e458dce53726f2c2cd17f1) (ReplayFast.packedGroup 6 0xebe1d58e2e873b21ccaca424587360b7418341b990de210c24984372da24faa0bec39d29b500ae1c4939e804325f4449401987ea0fdc1fc83fb0042006412296130a0e3cec3b3876f03d616e42a1802b02fa257427b81b90db60c14181842d0a5247fc76f910283730fec01083f5005605f47cb895c82fb00ac00c8f3b128500ae1fb83fb0032141c0f580212c261d9c2dc8f3b126a279c28f894700561b6c4f4402b80420fec1fa801907ee141c0f596130ece16e449a8f3b13ce147c4a384f705fa05041fc876f0a8607cc39b87851f3210b44a8830504120df44a740278f3e0eda00cc0210bc2173c2ee85d7004e06e449489d10032559c7cc89d90a3e270a00cc021004e06e44e88e9102fa17742eb85cf0bc224a41fa83f907f6253400c84f70daa276436d8303060a0d044ed838b23da47bc22991f28033009c0dc894d0bba175c2e785e11252008401583f500320fec4e1815d0286433485984d1216106e601081b90daa5c8c47441b98372246423c83af127e144436d8926875f1b6c1d7447980423a440be84790a3227b44a9892d120227ac716890a88f30084748817d1282243c4968901127238b447641b9804206e47cc83af124e144449f43af8a2619220dcc0212ace2552013c959004e1b5448b402792b217842e785dd0bae24a429086d513b10086444802708f20ebc4548517122e13f40dc88f5004205f444a8912804311e41d785171272125c2a6821b0f92224c3f28027202e02dc1fc83fb018e23f46de891b284a1ca40c38020915311e41d78027117224d428c88a89113009c23c83af1112245c48cc9350a32279a48bc5150a2e24fa47ac9bb136a2482013c92d11ea11e41d79017004e006448080cb0342247a480c3f507ee10a42158093150d23d613b8964918b2314aa544799e7611e41fb83fb0a0e07ac12296130ece405c0e5852903f61ddc1fa83f9085210ac063938304d2099c32083e9058623d48ca919b0896466223cd017004e006423c80ca8e0b1f946de4479ac261ddc3b38f3b07ee0fec28383f52c7210a404986a1150d0ebe480817d08f20ebc480817d08f21e7c48b9017004e00649a380ca88f3245c48c890102fa405c05b896f0e0a03c423c89d113b61e244a6820f0a9a0fe41fd85930cbe5094a0489908e0b245c382496f92020e9c0be4919922e24040be9017004e00643d593c90195245e48b90170386072c480817d0bc2173c2ee85d713a224644ec8521125124661fa83f70f4a0f9c38a8428920324644b786d51202270a4b7c91912de274436a895892df24644b2d017004e0064a4680ca923317742eb85cf0bc224a44ec851f0a42270c4e885850b0e24644ed49178b0e245c4e149438a3a250a4aecf01124d25662d585e10b9e17742eb88e91386147449449198bc2173c2ee85d71252253448c89d892ab1b5447449498f2a0b2434b492d87ea0fdca54842b085219049c1491f925a24fc289891e925b144428c892c928f3c044e349438a3624fa496c90f0b0e249a48fc9cb0b0e254a48bc917120317842e785dd0bae24044944919871608343c8854d0a420d044e8959b0af2213442389cd0fce210c4588187036a4bf422e94f0922f270c2f085cf0bba175c4ec851f1251240628e827713a123f67bd895091d322e44e38517124d22e62878513126922a64f386d5138d22261fa83f7123d209e3c5873e902b135427092268a6712846c2452f81763a8a27ec3f507ee10ac2148643270511e64ea9483120100862f085cf0bba175c4948437092213f448b80210f2e16bc29988910eb621a4442847909f614ba27ec43707864df433580db10d6374c44384fd0a5d1eee21b92fc8a530ce4294478f8e361e2c3a14729925a145c4ee46498a32272a2c4c6f1066115fe0c883788967167c2ce84b28a530f9c48c44b1845617cc324956504790ea61d593da874b1e941f241e585ba0cc4197876f1a9906c697083fe82fb06c40be81b987ee0fe4b4c417d83ca268c0be89b3037207cc6db857f133a0ea44d383f707f6143c7c341e5875259544cc89a7036205f44d9802112de154421b937d2bf221ac434898d110e22442948949074a06440f2858b09622672294c8b90ea6386a258c3f507f249141fd84d324cd0ea60d8817d294226ca0d8c17d136606c44d383a9004e00649ec80ca836305f44d984b11b6e268c1d480b7004206c44d5896f11fa154475144b1875202dc0d889ab11fa00844b7854d0e523a8c4d343a991fa05f44d984b1134e14a43c7858907511e3e01081b111ea0fd41fc8e128a5305f44d984b1134e209c4d18021036223d41fc83fb0f1e40a4294902c8f1f12c44d38729004206c447a902e8e5305f44d988271346167401081b111ea26ac4b788fd019e0f0c2a685890b0a25244ce84a10416061c084947b0f961f344449327110a1f944d09355036a1ca40b3827507062634b768980896306c44d588fd004225bc785854d1d4623f40be89b307f612c44d1915f075112c647e84b10a4e00844b781b1135623f42a6934911224c9c9aa82750b5605f44d9858f0f7651dc4c644b182fa26cc2c583a9817625220d8c1b112a906e61fc83fb2d7906c647e83a9134e256410c81b90a9a06c40be89b3004225bc25889a326fa21a444885af0f1e1b3c4d744b18042009c2ee83f907f650949ff43a982fa))) (q (ReplayFast.packedGroup 6 0x176602187eb055901ce2ec860f0c1a01cc016499d8f0e197ca7849998af216e40f594fa932f15a473b499387720752313c60f046617dc38892d72e8e19542f346258c4e16f43124991806636fa404c8091b99006600c8ee28d7f006435f4629803218a24c7c01929c1263600c8cec821b00640864987803232da241c01909051f7e00c87de930b0064683498380323372395c0190e5510fe00c843e93030064bbe497f80324e8a0cdc019033525f600c971c92ef0064a3e472380321c8a4bac0192e7925ce00c974292e30064a14496f80325c324b6c0191dad25ae00c8a9492d30064b12496580325a224aec0191d55256600c943081bf006406f4955803233224a9c0192ab1254600c935c929f0064a57494d803250824a5c019273123ae00c88ea92930064942494780324d0a4a2c0192655250e00c931e92830064955493f80324ab2016c0190059179e00c85e692730e2cacd94350e8d06e62ae86670cbe1e1c38d81b911b61cfa49bd2cb1b2e492cba749359f5a02d22efc5e30ba2177c2ec89d6925b1e84bd14929846e08cc1a7858891e31e1c478430f8f160c3a3ddc55d0f75249e3c58d82924319a44a4491f8936351a1c7c38b071d247605396908aa7178c2a946bb869e3b0a29cc6bb0a71246e2f793b48ec3086c3b04919842e5cb2461c16911851e5e3cb9618873f0e7cb76443d8cea10f20c0c1811c65245e0c08f28922b06046e2491383023dfa487c1811ef124360c08ef8921706047354905830237da481c1811f0523fe0c08f5a91fb06047b948fb83023d1a47cc0190546007c9d348f78782525a478c2cb15e923be1fe8ff691db4c64bc24851879a2a8a374c20927cd19262b48f608aa71bd45f0452b867651a223ed3bb2b0111ee18096e086e3038c95d436f93c65bf44e443198f3a514a18bd1a523550b1622c8ff0852f07ac1f3416786ba0e9200fc01f052e059cb0288ed0c92126447e890482cf0a5c00f8167046e08cc11a96052b064b4c15e88f10eee198c3b48771120a03340fa81ed29ee0e04b05879311f6086c47c88f70b3623fc16283b5121a0c5c1d988ee862f1c7410d83c10b36061440f856d1122048c41b87b9061a0dc2162c3c1046e08cc11a91e322f60c5c8a7416782ce007c11982352b060af43b481ed058a54b44ad42c5803e0a5c0b382c50632382c48e85210c8626b218cc35b2d810b16ac1823504660af40f6952a82cf0a5c10c859b003e0b1411982350f2e154c0b382cd06de4f5c4819583057a1ddc33180cd29ee0c644c1436f803e0a5c2a98167059a08dc11a918f06c645ca0b3c2350c9223f41b780d1043208cc11a9583057a1ddc331877103ea07eca7b898702ce0cec49b41678f2e0ef44288123109a1534437847d08f6101c21a850b0a92274c4ef86e902ce14aa2a9c01f052e154c11b8233046a560c96982bd0ee259444cb4649858a08cc11a92d31379154e3cb8219058a08dc16688ff27a64f5c481898f0c9226dc2aa85531296586c4e04903909622dc426886f0fa20b3433392fb1d3e1a5c03a84072ef123fe11a836f87060a6214bc297003e0b144dc895f11fa278c33385a1046e08cc11a96052b060af448188ed0eee1da43b880cd03ea07b4a7b8381130a264c18c960b13490c661e08237046608d41668795042e463c8b99141062f0db41b7831706324d2a47ec233046a4b4a479c0d1021523b614b801f058a23cc476890291e70a5c00f82c50946126c4dc48ed892e23fa3f4c56d27a51d4e38e855d086e5002187c3872e310b16076867d05890a5e00f96052b060a5c47942ed886e3da214bc769278e59d411a889a83af05e404f401fadc20e0c0eb88fd12021d4c4ba87a7076a25fc1cd896b00321c74476896d0f16075c14b8945041a0ef400f85d10bbe08cc2ec967525aa1a8405b89710eee198c6de85a10fc61f9441b87f3108e4c941ec8339061e0bb44b447538ea60ed44bf475391fa0a5c4a288ed12da0e6c4b59675016e36f43f4875292030a5c47948fd852e25140eb854d0ad625d49e588f3ad4659d22bfc54d28790a5e1d996e083af23b44b6890112fe075c1c58387128a15fc4b541d792ee24044bf88ed12da1e5411a81d7128a15fc1d9896b0cbe1c743a088dd109e23f4466821711e6031c14b48fd91da25b411b823306720c1c0ac89152f720cec2c4896883af25dc480897f11da25b43ca820d11fa25cc0c385610e36075a47ec8ed12da08344bb890112fe1e54324896b030a1c742ba81d791fa075a2bfc237046a0e842bf4901876a5b8247ec0b72ce923d624e856b27a523b61d396e08ea715b43c488dd07161d4c4b586490f1e25ca3a9c38b0e3a1d0a324c19d0c910dee11b8235073e0dea3a4c74909a6135484d4749a13e13848fe47478e921d4c3a348e98ede1d9c1ca8f9d06f922e633e96689153183c133937e912b0d5c411488b838e2226054941890bb4e746e348318c0a17bc31145678ace3b948e4844b2371159e8e391cf08a646da2adc55b0ae6159c6bc4729a08a48d40d490a68c9308dc11a87330701178681491b508de472a2eecc151dda28a22ebc4a1092627ea2c6c6cf0b19173e321835b0a53024c13944fd8cd22174b6244d1911650b446a447990621fe2216c2c727710fee3d1960c87f31bc419a43f780b64ba21fac3ab0d410ede1a082132e59) (q (ReplayFast.packedGroup 6 0x5b9201dcd97007637ac7968f23089a1d747218f3100fa168c2d385a901aa026c21281491e3a3cac27d847713b234aa04dcd970136397c226875d0606389c01f8e4b1c863cc40938e031b4e17bc65b823d2b3a1fdc28c82f710e6565476a40d59b2e026c1818e270e2a035204dcd971dde00ec6f58f2d1e4611343ae85a30b4e16942d4809b137613cc713817b0292380c3848b1d086e2cda0a4cd97007637ac7968f23089a1d747218f3100fa169c2d484251e3a3d64795409b889a1d742d185a50daa163201dc03b0daa00ec226875d09e6390c6cb8f3100fa026c2128f1d09f605241808e27016e168c2d381f103f2073478881a7155a2ebc2908baa829300ec226875d1c86365c79885a900fa026c2128f1d09f6169c2d18f2b09e6389c777817b162a2cb204dc03b1b2e11343ae84f31c4e380c6d381491dde1c2404d41499c0611343ae8e431b2e3cc401d84f31c4e049c2678e5f0bde367c1808f108077365c2d185a70076389c0e489bb1b2e11343ae8e431e6201f42128f1d09f63d5c78887151dde1dac0f8844d0eba3d5c38a83e70ee6169c0fc814903462c2417e86cf06fa2ccc1c38af88347168c2d3851d2f3d05263b581f1089a1d747ab83e703fe169c3bc8cfd16420bf419d8333195900ee6cb844d0eba390c798807d0b4e392c0a484251e3a13ec01d87151dde05ec590403b9b2e00ec79f41498b46169c4dd80d59b2e380c6d386ff013732dc72f403b9b2e392c226875d1c863cc40938f1f0076397a03ec07d013636746cb8db908de374204dc07d089a1d747968dc1013657146dc409b80fa11546e8407d889a1d74721807d013600d40a480d5099e13bc76f81a281ab11343ae85a30b4e169406a41a39e62068c6e68e26829311343ae85a30b4e16940a441a39bd2398426b409b889a1d742d185a70b4a026c706814989e603562c689ba813711343ae8e431b4a01f40bf80d51c96397c01981411ce2026c09396310f8e1f542df83f31bdd03566d2803300fa05fc226875d0b4e37e473884d501ae1f5c3e08de907e613bc59040a18ff21ed432d407d829201f40508dd51b4a1bfc38a8e030346369c4188dcb115a010c4008db91b4a11343ae95c51b3a4ecc6e840a1899e11343ae84ef1b723b7c6d2407d829211246ea84cf02920e741818449089a1d742d3807d166205e41f4407d889211343ae87730b4607e42d285a90fb2360c1018e0d1cbe390c36d830105ee05e46ee83ed07e6026c5a18e5b06fa394c58e8b37167624ec9c980590faa1f5c3c48ce316020d8c2f887af01aa1f040c4873f087201f405088dc8407332410147d9889a13bc3ae439d889a1d74277814908920e7428c83030b46145449785a5166a16a458c89330dc611343ae877303f2360c1018e0d1cbe390c36d830105ee37741f9809b167a396c1be8e53272601643ea87d70f0a2bf41b185ed0f5e03543e081890e1610e403e80a11195080e2d185a7040636da1cec5a30b4e0e745968179060611343ae83e99c1a13bc3ec439d889a1d7429084ef089a1d741818d8307d2390c17b8e710136394c1ce87d487d311343ae87730ed6169c0f881f91c861b6c18082f716660df457c8db3070e0fa45844db39e223c54b828e208efb10ac306864484073a942d185a71d821df4101835704ca190476f8df11d792c562488b14999305e43eccedf1c4d1f0e2e6864488931f0c18184488f871f0c1ad81790daa2b023e1c44d0eba1f0c7218715060639c426a8dd68f870c0c22481790e2a36da224c7151bad05262248db31cae332401a8df70f861f646fc8eff024e13540a44df9889a390c3ae4df7806a36843f78e8a8893112470e4df5806a38f26dbce03034636dc6d54449889a1d747aa8eff1cae112473a8eee889311343ae84491dea3c342278efa9be30b0caaa4dd58b46169c4dd47c79bd21f0c3e387d910b6035c1ff85f11c8d37363e187d901ad371e3e389909b8b4e5c19b4dbf80e6179a6dbd2e71b4300d402c808080fb016403e80f91cd9365e2268f0f0eb9363e50189ff0a2a281a6c2cd8f185d0fce73884fb07e5360e6c18041006e36826c1ce27006636e204dce71013638326a6c17b2725351e306841e9a0f13ec676ccdd1bea565266ec4fb25d933260bc817b1b6532de01f8dca97c3056473d4af58f8a2642552c05b13ad1136552844d08ca11647ae444d9ede11347c24aa58b4a16a49978aa51c12119c7c24aa588ca11c46fc4aa38eee55fa54ac56911c90ace068866b058e0aca543c6790cea278a4f6ce19154a0e1c55341b3860206ca474c951131d0a5e1a588e919c20ccc3b2829693d70114a5649e98b5658024f3c5690245278e36986c30bcd27863cd896b0d4102ae0558ad70a4231e2055c51b0a3a2b8204ec0ab013a277e60b851d159527761638bcc93b740e47c549d98a2e3c224ebc4fb02f2049c291887d0f6221cc71849d58cd2265a4e9c4712379274624f89cd8ad24f4a4e5c7870cbe37fa4e3c65f2d71268e2b089a293871e8cabe49c1841615d47c8452f8ad614ba4dec4b50a0d26ee78d8ec1258d01be0378f48937318dc31685e6936f02ec98649b5833a1ccc1cd962c936715a43ab49af81d600b24d6c28913571b642f349a78192030449f49a58e9e1accada93709347061c9db95972b352686251821926d11fae000800b0291) (ReplayFast.packedGroup 6 0x3e1c7c280c5017e1a7c7ccd6e11f3258e47d0cea5013a553c284841b2a093e662128f91aa9e3a92708cf85052a1a7c9b58f991bb32c547c38f85018a02fc063869f08f638447c896391bb210842858ea49bb33a946ec8f291f3b487c8ff846124293e4621384251d4a0274aa79531003e4cbc7c84f999f0e3e627cdc13903e13e666fd8ea49f2f3c2c8b54f91a2ee24ec1529149229611848a34f859f0a045a7c7c28527a92f6e5ed8ac09f0b11ec69b8f851f13233c7c3c63d0d3d3e1634f847b1c33109cb4a4bbf811225325a4cbbf16912fbe70c8acc977f2efc1c5838517dd2d265ad8b4916953e0e2b885751ab53dfe0ca894c9ef708347b94f79870e3dca7bac71d1ee71e2ca1b41b7a92606da25bc4b70bcd3b9e3c58ee711990bbe14482ef06f911eea86847a9edf176c32a8ef903f13bbe7778e8e9edb3a241374f6b927e142276ac94b1da918a605782928b5f2d441c58c2288f711ecaae835e80431e2401085ae88f711ec3144f6985c2252a49ec93d03f13d96339825a816302c422141198c6a179a061d63702320cdc06e823705be00b205ec0bd018600b2655c63d195518a63d0863d0c513d8620a89829ebb1c9c0fc4f5b8ee21d427acc14f02aa00b27abd239208a11bc91249818ede26027aac46108d2410a7a7d5ab047912c6336866f13c50e7603f839c87e30fc425849db93b637f27a4c4e91c453ca62b48f289e8f0f244a0802d03e204e419b4f3f9052517279dcac717f20cec5ee4bdb97e60cec5ed4f3198462b3428b8c308ac715ac2b18b4e9e5b006c20f4f2b88921b7a794c57516a916362c697570bcd3af60b58ebc8c27184c90a8463207d300e55f8c0b0a32300a791c6732df53c7e87791b70252424a78ec2df12651afeb7086be9e370c04a52454f8a9e2ed278cc44f20b53c564a0835e9e2317242ea86de9e1f45acb6b915a9e1b106c0164f0ba2a611548b14f0982f241d2780c445260d132626496449dff1bc41a787169df71e84314c6290d3a19b44f14ef98c161bf277ac9ed15693bbe4919388996f181465b43f58f360fd2776c04120dd3b960bd817f1f6937fe1088a169bf337fc6fc4ee383f61a941614ed79b1e0cda76ac6590bcd3b0e72f826a9d833a9404e8ebd8972141a261cf8f09863d3a755c3f3261d3a7e04494149d172b74b248c8c9cef2fa438e8c308a1b14344dd4e71815631d2736d32f0cb139ae0558c7515ba147c6464e5f8c1e10e272dc1772e09395e086800f0275394e37d876a9c971dec0fe850a930319644c04e47ac721422721c15300590e0639683809c7b1dbc32c8d8e9c671e6c34e4e318dda0982713c66d090521769d58260839321740e44e21873a10e2706c5ef25b10afe1e582bf257e01a47064e1d80d2097a6cbc01b1b2d0bce19a82f3066d03ee378834f01f5386619d8be29c2700342144e11abf62b32706c39d04bd375609f802c9b2f00446cb493d927a1bdc2f34db39b66347268aca6115020cf45274ca39946375468a4e0b842a27e2704c7310bcd380e0bf817b1f8137fe9ac817b1f4137e69ac8fa49bef3404592833b1961363e37c86f50bcd0c7e18f8d8e9bdf12746f74df18f320a8c00f870f083a1afa329c65303f137be24f94e4851f0a3c2f34deb927a4e226eec70f0e2607e26ebcb250a42355a6eac33f161537460f7820102353116622833b15c137361f183e51b8f07b4a2d4dc182f23f826b2d4ab1ac936e608a94389b6f4b2c9834db3994e0cfc5884973adc207d40f689730399185e30b904a9b4f5b843cd896b0d3936961a094f89b3b097c4bb894103e1365e00e897c9b1307d46c2c1ed03a1360e0e181bd03e1358e13293969a53216c0058dc685df0bbc2f34cf984c64fda671c2230231332695c8432995b0d347444cab8f4252943514bcb873a09825d5c0612bb52cee59d901f0bd6407259dc5ef0be641b259bc1f503f604fa59ac3c705c6135c0164b3189d2141a596ce112af508161d58204964307bc1008118962b1d9c3bb86a08fab049c06b84fb1bde1f52580c13502e52bf665e95b11ac52be667c833b19552ab6ab58e8e93d724fc28349e9858e2f2a4ecd12f22561cf4885498b8e5615224b2c2f3054106660cc81950059253e3da8624929316d42d981eb1315251e8fd817b215d24ee98a966d2396112c8de493382d204fa498c9812a9d0a5e16e8395052d24bea7893e9276d0a36146819928852376036806903e11f660fa932d252e19d424647d7892e280a3e3c5fb2e491e0609491108ef340e4744835525bd1dce07693228ed70d344b2475d888a110c32985468d730aecb43406f80de05fc0bc907080df3f140bd8fb2807700ec0374627807652b22d4c03b13d5169e01d86268b4b00ec6c4441d807610722d1c03b1261163601d975089af00ecb31444d80765d4a224c03b2e8d10e601d928c87e700ec7c4413b807604ea1f6c03b129d0fa601d86b887cf00ec9ad439d80764dea1b1c03b1291081601d8946840700ec96b41ff80764b0a0fcc03b0f0107c601d82048393361460b41a3841a0e1469493a08137026c0d18c130a2e303a0d1c51d2dd1026e5608ac30a1e2b1a01dc1a30076026c230844b1edd068e01d809b08c611847968e088293019413393f4813700ec04d8edf1cd903561c58122813700ec226875d09a6390c7ba407d93d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59d487046758292023c02486330846109c04a80650cea20341508f3d1e362e12406c45105d220344b2c6d52b2120362e5873a88a320344b2845120612596234844f2051203681591c708ba474a33ac08f0092025403280630c66240421184270292444c99d86752e362e145e782910eee19dc285851f0bba100469f901f1d9d1a3e1cd82b68ceb023c024809500ca108c319868f05d20184406848d0cea1cea406cdcf0d1f023c889933b0092025403280630d1e24ac46783350ece35dc2d9468f811e444c99d835f0846109c4be9591099e3e2c0248095175601940a489650d1e20324bec08f22264cec1af86330092172c4b2897d0e75444e0478049012a018c2118427222656445988ea488a311448e5511388020272375c0d90dd653948898a1aa2370c7c2509560a2271244b6e4d3f812a0194031890106be34fc5db468f8ece16cc2718b970d1e5482887c75b287543e61af8dd9268d023e79e808ea1c748d483081a7218d023e0a48fc5001a4144871808f01123eb498390e1a1c20a6a871cfc5001a05245e7829b1b6f54646db50e1a5965e14a8c87710031437e3bb8b84a1bb28cc7168bfca1b70ba483550d9abaa26ea86bc4c725d94336866946f2061433622a90cc9c8b3914a8c50cd88ba409a858cca5137536be81d921908ba48325f7cbef17fd0dde1bb8daf05e1095e1428256a13f1bc44a950239592408c5fd507faa324b2a838d76d012941b6267809a9ad735acb788b389ad7144c6b5506b996a267c7474ce381be338a64cc03f193125f680b8633012a25f43bb880c8f8717543e14bd9957e2f6419d8bf0a0b70e1c5f4505795760e1c566505397e630641c58b4e849317b4356824889b7465484684db233941467b48956976f2f3c4a88b858c66405c4be8bce827b08d409e95bb050e00b25bdcb7b174e0e1c5c24b97a28247048c78d07239928665cb8a1909322eda71cce391865412e4ae848ca08725441615023868230ca810d4fd12b10b06ac680652b160384160425784ae179a80fcd8f12e1405e00a93809f6740e430c847c9f3b0fd44808efa9f1f14646314e27aaea25c26ecc3a706bd07360f581cc926b037449a44fd892613f2281c6150a0519be3378e26934b13944d2499d8aba26724c7d583131d26362e5898c92ab15d46ec48eb9ed22552146cf6911d50396072828c9f07126c9e84f69ac0a2402791c53709c6172c22380230b9a132a77fc0910116024c480802c873b09041ce4b3f967e021276ac209298d38ae71596e089fb0b2427e412187820482268c2c709a138661c497489c230e24a764dd9871253224a9d62b12a525aeb70896a8b53070c0de85a89b7754bc7948c309b2f125424f95231ed22c6266fd52f1f062e82495ce11233518ce00993088c5307aca3246278c4e11844954627a422112c90c42ef832a0bba1efcdd91f390dd6add82892c210bae1fa89011da9070614a930682931a7c31a83f5120218cc0a488bf0cda252c1d3946505420a640f489231b7505261fa8149008a02540e087a727e6383a0e0c69f084a18f41fa89010292011458a809500363e420a4c69f0c7a0524467835f1c31052634f8633029218d458a83f5120207043d48f81117e252cb5082eb05360114707809485d719b41e483f506ea519415081e9123a0bac6dd4375872e0f7c66f86290c4d070634f86330292109c31a8b1507ea24041ba81c10f4e16ec35081eb1a7e252a0e0c1c11b2e011404a82f71019365e150839b0ee507061e4829905360704179804503e6189a514d38912750dd634f83c90292109c58a83f506620cd40f981eb0b520a6c1ba87739d1e4c1a319c69f084e10941fa86730ee6365c04a804505360a14baa9306897f2fcc51482c717910fd6a54863307ea12fc3d08efe8c6718f425fd50d0c660fd47d994ab0d3e2c547c783f5097e031405f90172dc2250431983370c1e18d47915017897e18cca8683f5052a4f547c7c9db1d493c8e1fa8633097e031405f8ff12dc23e3c33994fd12b23c8c2f34ff788d6473a7f8c3332c5625027d9c3f5097e043c08880c5017e3eccb7086332a1a1a7c58a880d1e8e10949fa860f0c6a3e2c7c785e70d9226ea7d9c4bf02221a7c31983f5162a203408780bf018a0a549ea81491e8e37f42ef4f698a3234aa25fc4bf0d3d3c8e3598303126512fe08b950d07ea58dc3198b15066e0ccc3078fad27ee4f541418f8f2cea0a8417f8f23002a24cc21286350bce24c425f89ba9e4718ccb1b83f5162a543419b860f1e464fdc9ea8283011e25f2319cfb30f4208dc1fa869f0d4218cc7b44fc59f8a40c49e7902a9f8b3f148db846f23a53f16234846323793ecea8682371f66031405f83f512822c547d0447b88f6466a6eccdd908be1194901437585360dd41504fb392ca08dc1fa9637022e2c5434f8335029201949ea8283011e254a7cccc1717e60d045604f8997f230bc1a08ac69f0b440476f91fa9c234664228902492e358ac4b84dd9a43247ec235921488f7468c230919487eb0fd432083f508f614a2651c341067a2bca2d6c5ad194534de7c18bbb0ade2e821fac3f51a6e3e149ea82951f6534de7c3847b1a6e233c34f8e110ce21ddc9b58f871f0a031405f8f99052a3762708ce1108f634dc7c44e119c223eca7dad1f723e211848f642efadc20bbc1bf4fb3962a) (ReplayFast.packedGroup 6 0x524087411180c6018401280b7084e003a087cbcf0dd63b1a030c02500c605240308901150a031c08786d52efd043e030890100c60524542948d084e2a147b496e1074e255c36a8f1f06de030e24e895e80c3009406180610222043c0ff8bbe818700940228063084a0d2c0308111021e2efc09d89eb0b46030c012804500c610941a589eb177e031c0878111011217dc0a48427162e1f0c32293972096182c7a39043088a16a499d9529074e4d1cbd7876519fe13da2d4c8cf2dde0d7c31389472a42124c60145a380c6018421385a30c5a1c4438685a88b47009408780630bee0d2c0a48425084e2c5c3e1904b0b45018603080630bee00940a480450c2e2bdc3618bb68c2f009402280630bee0d2c0a48425162e1f0c4988bb726763a92030c06100c61c34388862d084e16a64f186531275018603185f7004a0524022809500c21f0c212904b06962c5c21385a3888a24ea1f8c49d16f90d2e05f8632864b19d42518e4884935b840e2977e80c7009403183f1022233a40318249001a0c92124c24908460d2a160c07f1c2a3b3465b8e4e849300941f8810f0222018c37f8045018e16a436a824907e2018c2d482c10daa52341fa85a3085116a61f88063291a022436a8025017e043c08880b70e261c3c715894d1cae3cbc04d424982ba5b0cb1f81ff1d9201fc13c8ecd1d6a092475b45a39e3e026c99a8413180225f479d8bdf092e2f622a9c6892131037687690d501ba43921f8c025008a0254033834b80c60c963698964858300940228065012a0444087958d046625346b581ff00c60c942d187cf05810c96031832526fe1b9c2e48964864b0d3c031403d807a40e2031c02500c60444192953f12220c9499d802500c6108c022834b017e43e46ec87672dc23e421a5c34b064b0094031810f022202241fa8911084601141f89051064a25342a985a9119e185c1fa876d0efe3bdc9e4848d0a59185e0128111021e16a446783f5017e41442118045027654f44f595208b530f246b594e88aa70fd482880bf06be3e2c7a387670eee4f247179554864b018c1fa83f120a200940878111011256344a681ff064a154c3ee958a8aa70094088810f2b1a0fd4828894d1ad607fc05f80451fe21ddc37c93f70f9e4f6a1f8c02500c60fd44888423008a16a41f88617119e46848cd91972276154c8d14617817e3e2c4b8876727923a922a9c6891bbe548445384f91dd50fc62d48d3f004a018c0878111011208cc4a681ff027635ac2a988cf2b160b049bf908d233a463472292cb0bfa1ab487391a3233200fc1f84553804a018c088810f046602244a68d6b017e244421180451f16154c7f887670eee1be49e493f727b6095c20089ba8b5300940318911084601141af8f8b0b523a92192c911004a018c02283250b5335dc2424325804a24442118063008a0224119810f06be0f24088832503e2066c26b802d032a3e2c1fa89bb0dba0c0414c86db0d921eb412b861680c7009402280951c1e2444031933b004a0114319890108463e043b38f9080c700940228633120224442118063170a553c0a48d071a123b3a031c025008a025470789111a0e052469f8025008a025403184230b523d3470988cf233617ec20284e90a0e446a709cf8b1d49341e0128045012a341c7074daf8eee38f2683c91106be00942118f8b079216a47a68ea499c7208c06549d38ece0f92488cce30112274c6838daf2aa2233c7099551004a043c0888eb7122207fcb70894c9b5f341c4e9802519c6043c088808907ea0f240ff9551129a5b847b489571221341e4e9802519c6043c088808905fe5b846d7835f078a341a6d7c9d305fe5b840128ce3021e044404483c91a0f07fc4a649d39c26341a3eec025021e044402283cb1ed2274c053802d1ad61f3e14a8306808301043ee46178c2e4fdcb7d87cf03f1341e6718d072aa2338c68385e5078a0094087811101120d2cac580bf074e5b844a68d6b0532436c49d4d6b826a3e6a683c02519c6043c08880891ad634fc48896e1129a04ec6d788cf09b7465426d8d069b5f5b844a6895b85be0c1a488c025017e043c022829508f6233c4a987770df24afc9fb88c3129a258c488834112b535ae6718025017e043c0888089008a0d7c1e483012dc23c544a68e63053232d449d4d3f8792233c75b4d09804a011404a806500c618cc19a8e2721bd341e76f90e699c700940229070970b009402287772aea2e125d5c7a31a112cae6b595c28883194c2204b219f26176c6c649d38582513a236c46d204e274c8dc446d964211ac23690309643476c237902e8bc343342f04a8fa22a2cac80c487190e22b224bed19509c2423249ac49f1aad20363cf8f5c8faf0e5c74746538c9e194a33cc64f0cf2120a3aac4c11c451ceebdd849f093a28c233aca050fae27ea2c6c489090e54640f681fb151d037668390f0811f19543288ddc804b19d404480250cea023c02484231f5a2032012c6752c6e023c2118025010a030ea4686d50135009633a80892c6e2c844be808f0092108c0a480c30046009406e893519c6394404e84012cfa0a2cb5b87ad2aaa1d542c640c3811e19d40248bab044a39449e4933b01c21d9c39d85d327ee030c467835f099313246d74bab8cea58dc0478049084659d4760802c92fb114433a8fad011e01242118089101b)) (q (ReplayFast.packedGroup 6 0xb8c77f502781ce1f7c244501f92023aa43ef4a5581260092529ca5314a9022604487229f5b360424d8d449f371394ae64f93a14a05e47f145a38b4629fc24a8d229ef70e1466c4b918a3e2e42745c51113fd35e62af8d788a2b3a2c7bd851515c13dee74596492d4d1636747858c835b06ac0d6900c9ee3031c08b4f6d84f23b7c72e4d85891a1f646c24efd9dfa3a3a7aeca931a32146c51e4f478eb64f127a2c8f905793cbe15d89589e5b30dc617856d16b13c6e1a88f6c9def435476f913c9deb1e3434a45158a2a148456c4eeb96b202ec5194ee59a324dd42888a3c9dbb3bcc68b4ecf964a27f416686aa9cd7360468e82cd15390bd617a899e9c3f08940894defa99a4b326bec34f0dcd32b60608b19819200b24a3c24100fe251a243ccad207103ae244848701d65b5239acdef0e692a5e125826e94eb09bc1aa8438888f53d4a8082c91cd5096e47c92be834b387c0d2844684b340e412c825b00d2123a509d0af1dbe41d233ac6751632126c59c47358e6a29d424994e4913f19a444f43f187e2065a4d7ca97094235f2073c0e7135d125e24b8a1287af19a41eb4ec99c86142205ac0b5127d1aa630286a8811327b428f80889d8f4894760cedf22153a4e4a083369cdb126c67d4e638ae215bc5ad4bb58ade15c42ab8bb49b8b363c6e248bd917a5b1a5cec7671739395e1af92dd13753946618905b17f139265dd8559176539160089770973b1dbc3bb893c917b22f43494b95973a2e9250bca19142e126c5ca4e438ede1ddc3bd893c8a971cac2a54e3d88c2113c9114e37969602ec51246a38eda1a8a717c43b1b1d25ae3cd896b0d412e161f48b849c570cfc64b4105820a10ca713c43d1e5932ce659833b1a0537ae19f83411941377e51a8a25070e288a6ecd2252462115491c40b38166436a5c5c1c728312026404840c96e32894505838b14690416320810490a321445b88aa7067e2e2a6cbc569004135fe25e8f5298773a4c6f54bf58416280a599c219041e27ba53dcb33167a14545a14105820a1a7a52dc2f12b76296a4ebc0c9018225c2495d0571579056e4e789f0820b18f40ad87a707ea24041f58a7b0bf216ec08281eb0d42233caf7894a820b29ec21085f902b61e9c1fa89010b7607ac58a92e50d42142c4a581052bde4daa082c7a725aa1a8497285b307d60fd44eb9287080a004cb3481051255275e1f585ab099e13c427189d7020b04144e788890a3227a64f48bf493af3f248cb919d211a30ec4eb4a7b82b61e9c9728d7f02b60fac2dd81eb162a233c53d83349aff18d40ad87a70d424b340f592d5162a4fcc1fa8901129610ac6bf8d471c1e5a526bfc6b30a11303e6078ac10a32305a2d2c405002a1692684d695265e189a082c1051465341e339902099ff0a24548443f887e032a1c0c381052a0df265fc72316fa146c0444abf8cfe0a820adc63d02b5273e55e82c7156d251e0a7836291132ff41638bd0887f02a4145865882b7027421f8775119e3a947c584210c6a0fd448089cf0df63e2c65f94bb194a19cca7e8889050a056c028942b1cd910fe04e8b15099e18ac21f8ea5128e26142108cfe930b3e2c4c2488992a613ae0118958887f2c541fa843f1d4a222421084eb0a0922260ac8888896f19cc4c7443f8eea18ac31a83f512023a944a3843f157e19cc161898d096d10fe752894707ea24044f0942b162a18ac31a95471a12108420194e70a0a553c4a584e3087e03046834d09928e133c67f4abf958e2af44f88abf156e1264163919a99ff0fd443c8f84887f539c21f954f0bce164c1458659015233fc2328469207d222631388892d29341e67f8879acc221e45174cffa4324854238903a9997116490a46278c4e480c66591fa97832df44f68521011127b64f68ef516220e1458140899782022246ec01d11b933f67ee8179213911e61a48479047933d62fc8404973b14645ce4cf39dbe47b2676c235151e278a674cfc31dbe3f3266dc48d01d64fd2601d2a527fa466a600c6890c492f661f985e6977f17e49cb4bb79b1e0cd25d8c9f114660d045124b85a8aa179a450cee5114112de0fd84b691bb006c0cf88dc96f7561c9b54b098bee1912561c9b9151f194432a820294f740e42154a1baa9235fa4c2d5370a1507fe0ff961692cb084cb63495782b6390a4a3c3f51202527c3388413091a3af421580e7080600b2498c95d06e1244646e93f491c72574243454f8ab615942a7471388c648b2044c089199e0e2468e413b8e26112409d47458cbe1d12391c72316f634141c48cc48fbb0e2c7bd479991c616a65d885a88e6b128450d472396f60e2c1c28cda8e1f29ec4fe851915011bae375849f0922297a375ccf514cd185e6cb831e8b5333cc92c8469209d168e24997a688831bbc1d587990e4607e21b7c4931a4102c60cd80b086970d2c1b785110a321aaa1b7cb0f0a26340a1a5cd0d1612147c67e41cd8a3e2b0a0a4c653130a1054220413b8e6a3772088d507151d043e28c8d5c81132f045c5406396121454587406183e60732012c025016e018c213842502920d2c03083c507961dec0f7876d04021dfc0fe807f1c6e4b34246850b0222043c044813b20a25bbcb66906d0a5a043428b8edd1e8a33b47b8413b8a5a3b1a087c06300c21dec21281fd0a1608043bf848d03de1db496683cb078a) (q (ReplayFast.packedGroup 6 0x553c83b8f0c86eb25c41dc85f7091e18c435a802728e64f6414c938905fa4e9417b86310532190c13589d7084e10941ba84f692e317dc1dc96e1091e18c401394730182032414c89710d6a179c7d8828505e200743b5826085e300b412882f092e3123c1dc82650c62009ca3980c101923fc44b88261003a0d8c1834971891e0ee414c85f72dc218c414290d0804f123c0e180272b8a162c06383b90c861d449ec82991d7625c41428f5d127525c61dc848f0c6217dc8b3448f87722b3c6c287512166032406081c71eb61b3c0a785f70c8a18349cb8b1728e60bf418183b112e2123c98b9180891f5b84073848f224b02cc14c4d858d9e0ee43a890b3159e46642fb96e1162e1f0cb138645272e2f64305860d077244946c29316a24b03241dc96e10182553c9ec93a5234a449427bc4f721b1469606381ed043e0b0c5e7893aa33302dc70581c7001d4606467835f0c4d45fe3a6874b0d9e0fcc32250b38db642ca5ecc74d0e9611245ec50b38bf22b3c4b7c0c908091d461dc96e10f3625bc3a89707215a42cc08242bf850a0afa859c63d0c8257941af83b92dc225bc3cd863d0c8218ac31a917f0cda579485981f90ea2162c9ec86fb137545fe1dc9167adc2434636385e6a1670f241af4103842e040a039c1f5031a01ca856c64100493d3e2f98f4ea13f434484f90b308b242b2451c26d0049155e2ab88a2a22f199c3348c6ca0e705540284f29a0e613847945073a22e13548394def9bde459a8bdc157137525d65c386d312e945de18e824129b945d621b8f82a2e709d412082aea2df1534b91516d8de20fea8b4c7870cbe5cda8b3c4132e5e522c24649c78cce124c4e3486fad7221343e8886f290204226f7c4130ed237ba8afd427004a045a08dc0250235181e17f935705fe00948af86072dc2054c06f92f4a2bf0d6404e4df38a3a30526d4cda90865181e0258f3c88af0f141e488ce84ff192c13f418b88ae062c6f942478c0e091a8acd253248a11649274f8d88d63e327adc7691eb5455e1348024a2ab098c01249998af212d44cc85b90ede575a8a7c0352add0bd617f82f4a29342bcafa924c9fdb07d47f65147875a0a825e5c1f9064e2f2a7cbce351f2d45162608594a27f0894a02513da4f211549334b9f8aba29945cf4f6b9ed626ea308c611227d44ee3b293c8848f0a9402f82469c5f38bc6d746b789fe185435b86fc8923348c2488d569db33b64b855139ada6445209fd713027d01f603e950a84b332d412c4ec39d8609ca038c23300e200b289ac4931a35382e3b694b48ec31d847054b0b8ec22c2c1088a66a26751c476f8d1ea24f46f4871cedf21ed4306616865f18614126518865f14693fb60fd813f01cd2fd61048bf49f630a2414c4b0b8ec2382c5854f5588be46f214ecf5505391c4e2308fb0853b1c4c824428b85160a72162cff3058a3fb284fc46b08aa430283bc02309723daa825c24b29b9382e10c8e0aa0871d742a240ef814603ba779cef3154d2ba65748b049a57128473f485da0862172607c59b0b3e168469541cd839a303a821d5fd0809407e139826d01160e7413042ef80460bbc1494f6f8d8626e2794c4d320ed37563c2873e977725dc6ea4bb39e523dbc5ad4a7d9f3604fa1c0c3812a662eec2ae8bb294df29bc53e84951a4129be248849f14dd3dbe2b58c3082a305441b14e4990362e2a6d4cd47085536860bc8da09a4b105482544d9824e13646c3482b911e17bc4154b1396262c9424d89fc988b3494540849b1ab92be66228af8954b13545524d2d9c1e407a1c0c56b1a590dde3968380815f02bc1bb4d9d869e427a6bfcf692085287637b8a1c99ff16046bf47318e6233fa406c3c510191d560b58754931b3da44c649c992020fd44e44d4d84663672261c5cd0985006611a801893031ddc4c046518ca23dba59ac23716691f5626a87d4935b13846a6437b86f626b22a7cda90a9e3922673c5091375327e31885e6988b0d0464f4a19988a318a50bc3e519ce0f8a05ac1f303f602d224bca19142e128c50c8497142d413e20d904e82af055c0a8802c835b06b4871512583a206340c984cca22730bc5ee833f158d43e61328263086543b60bd817f1f792cce10a8b32a1c340d476f90128deb175437a9586a1bf23e44a892be9ecf40a41394ee18b5a127c73f4ec9a9fa09543bb897094af0b2c52b4363848201fc1b14e438ece390a6c7ca5b137535e69cb87c30519350e55b8bd106822f123bec77d0865186e6c785e712ba18c412984150c3533ce67990fc9a833dac49f8ec892db363c4b640e585e203941304c219cfe02ec42846918f1a1a420e6c1cd1842144c56541cd8a220732696c5751af1287620c850485cb4f341728a5d070a287254cc4a1092a350a544c2cd2d0109663738ee104b103ae960903901d5268e25289a2898f131c7b34a7194e2146453cca79094212546a04a799532124c53c4a7194e2128424a8d2c94e32a242498a7092931ca427189488e53141428387672b4900e601c803f203106b60d6872895e32bc461a4f2f849a3cba4acc24d12b1436e09989ea9b8f16cc6e385b495370d6c01249af935e127424f8a9aa1ab039c24650cda3763b7c87a419b8336152a838c0911dfe3d161418f449d931d9c764506daca658fc7b5505b8a2a0c7c1659560a09f104c0775029850e) (ReplayFast.packedGroup 6 0x1db40f7877b07960f14210850b1ba24b349ba8a3d0a1e2a4a0fbc3cb078a2f3c00781ef084218f456741c9801e07f41e583c51e923c0a0c5c2b71d6e0c040078e4f058207dc76685ef0392385415b8eb705ee3ad40928eb90316147c6c38d9f03560c2a0c5ceb9001e393c0e48e15056e3adc17b8eb5007e07dc766888f0ffe1f6c2f7812525b2051c0c5830b9d9657146f041f78392385415b8eb7001e0f1c0f781f7078a0c0475c8ab3084e36b40bc89ed0542571470542c18392385415b8eb7001e07bc0fb82c10e2a0c0475c8ab3084e36b41e383c502f25bd2160c2c10393072415bc2b71d9a003c03f83c707920f1422b86a3084e36b40bf8ab9157a1b3c18590571d6a0bec75c46a3856e3b3419c800f00fe09043514457856e115c76646a3884e09aa22bc339001e01fc120842704d6115a15bc61d0672566403f861d067209041368456813b04944d6400f801e027213cc77f0d45003e05b800e83173c8c70a409d84f20f1c1e582b70315003e04e800e972b2e54289851f175d0e763a5874d07392dee3078b7a8deb08cc4a586730dea3d9238bc3f30e2d41a681880f923a5419e07b80ff20c940761fa8ac8a01f1a7c5184041824a13840204faf834e40aa75fc20d1d7d025652a80949e47069c75c4f19ab8a10ca72ece5d20ea00cc7e34ba58ad62e9215ac66905690fe61a783f896434074508906308ca41a478c906709c73c8c2718405002600545904f19a572403c831846520d235dc02484d51f5e00fcb6481270ffe1f6c78c4a119bda284278cc1791e2537b66f684551c42113c9284e21ab8a37b422c844f24f51416a73850525ba27ac2838ebd0ece1dbc05280a703d63fc47104deda4d637b450884652b8a49ba508ca1108d23c62508ca1120c5130e2ed84c29edb24a47b64f8d88c23e325fac01520ed2c2e3d392d48ec32c2c2d587608273083c5fa40af827202ba827c3fd127529d653a827281cb006c0725027aefe41b278dcf1b04e52e1602290268bc75b845c244c38bc6130a7f8cf6921bd069696481a484af08d412b4a91833a1ccc5484f6d8de21daa7b5c6ed0e2d38c63d18717175638c2793c1e120b126fe2b6881f254e224c13a87e5137e0a6a122c34d04891c2e30e827289233c9c385436f892212741b74c9f8c76327a7afc209041608344fc4f0581c223aa72ec035007e3ef272ace55225a17b488a4e558bde17d49284e4b82fe39ca70ed301130536d6a92976f293210126d8c7352ede4cba003c8a70f62001a69fc17f229d284622e926a9057181441549d3848201fc707806900da360a0d4d03b03524272199c1fb0666387243dd38706610cbe0b6832e86a30d444e98ff08f7b2e245448a108ea31db443d41c986063ada04ecd3f03920c0c04e8f051caa01fc6d88eb70ea21ef20e4cf6b013a0c0cacc8456813b3dac1e483c5013a1c541af409d813a29540788f6b00fe031c95c82791cba010c15687ff0f8a5a5c6d88457060a01fc1e383c51bd21b3c5a48db4813b3dac1e482fd00fe0f2c1e2809d0e2a34fc0e48bcf1d6e3ad46d6830b02fe2ae20e4c77b2aad02767b5809d084a392c3b681ef259a3d7c0e44d3f9ed6009204ecf6b06061db40f78d3f09ea57142dc809c9a7f0f2c1e28105179e34fa7b5c3031ebe01fc12081fd0eda07bc7b5826d04d6190c2128507259a26ea7b5cf5f009604cc7b5881b1dfd3dae359807f048209c432197af004e58fa7afc4cf09ea3db274cce99052515de26f8576971b0ed41d983a717193d5e29386bc9e1b038408d4ee189c2137484a45518aa215746184e29af3a10ba6c2cf89093a408a6bdd1050d12440268ac509083d2e762b78a4c85c30b8437a429d853a3d5a469d48511a52b3e1e28e4b179e16ec0e449938db223aa0dbc143036d25c65ce850480ef002c03b92d89083246c0bb8840828f137c0d5814690834b9c04147ef871a568428c87ee902303fc16847518c0a0ab43fc87b50fee200c2fa8f5f251638d232cc295257d02862f780a12769143629b8cb487631c741c48d7a872320444208390827b275c94c8334812704f42c580930d9e4f6404e43758a120186b7089a700c1024e09e85830b160dd401386cf076205941dc93d90db20c1c36386bd0a1a369c32c854d04e601d404989bb29ea540479492dd1a2a16b416689a1019a033c47580aa8cb30ee4013850d027a160c2c58375060e059436586cf07624f640d0865904e61d4416f894387a63bfa3a8c0930d7a3b848a4924d09aa42ba32cc165077204f42c1858b06ea0c1c35e8edf104a118409484d3218914360b2850d01920244839450da7b21b3c09e858b02ca160c1ba83b9060e1af44dd874b0db25b8428687770ef6390c32c8657053e0304997841313d5196694a80c70182269c2838d830cb20a14827450d827a160c2c5837507720c1c36796e127b20a8435e80c11ed504f601386cf06ea264c06483b92dc20304a3987510ed64f641838d890db21b1c4758f4b0db60a64139826d00ca3a2409e850c8ea34f64247c6db0d9e02721bac0270d9e0ec40b283b92dc2053c1ba94731c1659f40608947037e06ec4eb83ed04e2233c1ef4375877238a20b2cacf0bf61b6c4b74027acfa1b6c4b8848f07725b842fb86310c86250c013816506ea1b1c2f3898d053202cc063875127b225bcb3d893a89ef)))) (q (q (ReplayFast.packedGroup 6 0x197c3a044b187522f2400f84b12afd0d665e48d3d07510af619c8ad70752065451f82bd18b20cec61e8bc90de20fec2f242bd832a28fc99d85e482170af45b1810b18b22f2441d83a8857b0af463a810b18b20ea40d0856b06b20f542cb919e87ab0d6469d42bd82164cec62c410b87520af40ca8a3f15ae084408583d5108e22c4426872322de1d145b18195136e28fa3a2c3a90f4608849ec92b50b7631ec639899d18ed1c8e1d48195147e128424a8c77125a319a15ecc7502160ea431c819513a228fa085c10b18ea0ea413b8b63071618e2085c10b18ee1d144268899032a28fc56b821107521b3c15e410b8752065451f87230eb231d44968c6701a2126408580752e762f223acc3a90d9e31ec1c594b316c51c8e39183a88e8b065451f8ad704220ea41ee87238f1618e63678c7a87532f24a8683a88bcb127c63a43a99ce2179456b8c77075231640ca8a3f18f21284437851918ce37bc63845e58752316463c834115ad0ebe19c882287534cec73842bd936631ea0ffc3a9075e0eacb5683b501c20094a2282251c3e1e7418c81ff089223744a68b27060e1b64367825784ae0d7a0cac1950bca2f2415e876d18250af60708025288a0af45a78ac104260fd460a8795079a12742b587c911262274458884f07b23e645ed86cf1832197c4ce83b1182226d45f342bd969e0f3482983852d5a2f9a102cedf232906560ca85e5079a08141c182bd01c22ea439182b78db21b1c4754205832a03842f283f52d062ea410283af0756090436782b70f3a11244c942b7879a0adc65d95012cca213444c86390e8a32bc2958d588e8b14845d287568c732c8c555856b0ead08160ca85e52c3a173c5d487592d060fd4a8083cd056e32ec66f87952cca2134423889911621d5c5d08d5b0e8a335a0cac19514aa08060468200832b295430e85e507ea31dc3ca8ad704260f3400f820506720d6c1a68c79187a17dc17b83012a96232c427896507b22ea41508b632dce02fc062838b1de21b1c7028fb103e607d40ca8dbe840b29541fa8c770c7231d489f8c671aa2124c10283b50542031432e8f84840b2b5c2f2801f0409354631c8c750bca2b5c63d8d510682190c63c4d5187ea31dc52a913f18ce199c30e85e50f2a2ea45b184930cbe3ab4acd46398c8602aa102c341067631e461e862f0c721bc41024d138f0e557a2f2c5e51a2634e42e78bf28bcb1aac6a885e50a424b8c63a4d5198b21bfca7a8d4d94aa4cfa689cd030bca31e2676cdab006a364238bc26f090e09ca007c00f0e2d1416007850497b3003c5ec4ce1801e45fa4b8c00f12e1169600785a483ff003c0ff4bcb801e2f2a66dc00f1d8532ce0078eaa94eb003c53a4baf801e360a488c00f122104ee007813a91bb003c46e4a8f801e2a3a593c00f1ad511060078440811f003c0474149801e0522102c00f0409194e00786528ca3003c328493d801e24f258ec00f1e552c660078e5e95f3003c6ee4ac3801e353201dc00f0075135e00784d6889b003c2264449801e112221cc00f08710fce00783f287db003c1f643e7801e0f9a4a2c00f1289080e007820283f3003c0fc41f1801e07c2531ca552729169ea7d84b52ded08d600781bb1eb206fc01d412f825e09ca111d2352466113c91f412f801e169c11a812f151e18bc4f1412f801e5ebc35786b10bee3a0c7508f110b4e029c320829504d62c1c025894714c604b409782ef2cbe0ae40fc81f12832089411187ac8b4f17dc943800f0b4e2b0a575c00f0b4f18b467642bb801e0aec2d34ac38bee3c4408286448ab7003c11a8ac28a9f153c9c2855b1aaa15b46a84607804a181c6dc4ae98ada083c40f93211ad921be10b82cd0cce03444378918959f504c7168bc48bc70fd429643e992a24f6a147c67307d218d4315828f0bc52ae68888edf2459227e009889e95670b5418d46a98bde1aa24d6c3a10ef525661a08d168eb30e6c15e431d9092211441488370eb20c72484c6c713550af60708f69057907561108587272251d458c81d491a7251cb33489f80463d123bfc959131d1dee14082988edb089478640d58ada03523a8cbf5228a1422396c35b07360792172c69f0e69065e0cb84a105c91a8e4bb8ab28d433a2496e93868a1f3e34936845324f9142e338951919b5115e40588031c99111632b844485df5b842f382930e5a0bba1e5c105179d094e12990a5215611848534253a156094c8058469214d094e85590a708ca571485441e5adc21bc40f28ce104a61b4c3618e08857b0a0495f82bd049a1dc44848f7f06fd0f26682865f1a010bb62af82ec878f0f0c44f43c585020de40fa88d286170f4c75982a08583474430191c0856f0adc6f58aeb067a1aaa15bccb3164d080632e843283fb2eb403841f795f22ba458e41ef8be637d20e4c5f31a7d062e288809e80ff144c6ba400f83ee062c03f82410efe1db41e583c50ea207bc350800f04de295454981c92cf5003e3bf876d03de1a84007807f0482545c0c581fd0ef60f2c1e284270c863744285814a83df062c3bf82010eda07bc1e583c502361a845e742799ebe344c77941f784f207dc0c5800f00fe09040fe877b07960f1415b826f2a2e29542858393147a144c9ba42b784f2062c10081ef07960f1408d8bce84f309e40fbc18b056e0fd432081f6856f003c213818b03fa) (q (ReplayFast.packedGroup 6 0x3a14ad6462da6021c9c31b862d13051c9e219843108023d82391c5792ebd1bdea5382488d7f17242e584828d5b3a7c08b96390ece1d444a6467b8e8a28ba2d0cabb06762f522cfc3f5129a044cb37459d8ad230922cdd2bf27e9162e12a8d9c80d301a407745839dc2137c84742c5a13e53cc76f82c50a1e479a291c1cb160d145e96e8a5a8a1f05e440344ed82f6370226bc46b08c244aa028c0c900a112ce8339068895b143c8ac44ab95125932248c77b179d0c8e191832b04d5114e7e4919d211a2a948cb41a98352485220ed279225e486486592531cb63ffa208c65d002a034a00fc2a3003e25421e3c1271c19018eb2e80630a2e1484686400380060f1a205c00309211026001934a8243000c09043e7800623da1cec0032c510ade00195888527000ca61425780061fd2124c0030fd9079e00181e6845b000c3dc41bb80061f820c0c0030ec504fe00188a48267000c3f9412b8d8e1b644ae408f811e3bb4875408f808600fc8474027812609243a5874d0b16160c0dd802707722ea4480934f05420f4c06481c7037a04cc095808f0b92174c2ea897f179e37c420e88e91e2a0bdc37b813e811f04ac12483b9054206f40e380c905320f4c5d48901269e023c78a8baf03020a1412b88f883030ee49a7812b175206ec0138da7179d04ae1dc82990492162c0dd802717524d3c9ec81810256023c1538e331eb9023e04786be825706041dc83d31752240415080c9049206f40e18027026609bc1f3802d0532174c09582928303009c099826f04920ee415081c701920a643a5874d0b16160c5d48901050a08b42e485d50cf624f417b9713030108b6124802702ca2ea409983b905320a141e98901054203240de81c307ce00b40e3822d03f6095e17389aa845b537448083e7128a08b2099c24907720a840e181bd01920a641e9874b0e9a06ec0138ba9073a274c12b82b9056e04ca12bc25d19f22f2c53a82a68493009c1dc8f5b1c6606ec5d4934f27b21b1c36786d90db60c0c6c482491afe3d72124c3b90606362414c80271eb638cc0dd8ba9269e4f64367967b0db21b3c363824883770ee49a7809303760a6475d8cb51eb61c9c6ca8af90db20c0c17b8d8920d602cc124c2b704ad06fe0df91d31eaa476a0dfc1bf236e11948dc41bf88c23fda0ddc165127506c69dd8936830323ac59b877e82670ae4561412b85c6586a073d215243e1a2490e40df83262f82052d0630d164192035c5f70892179a001c90b014a2454035800309c205e40d840a592161024035800309c239bc4894003800623ec48b806b0d5a17ec0268423122a5d9cb9288fc80d7060403584b2814713b4b1f406b8d5a04ac0c0804b09da01ac05180a50d5a13b4359937301be240402580a32c0e58fc2dc82350ece553a052c6ad09da1acc9b980030152135c28096071ea2114c7a140a3844258fa035c6ad09da1acc9b980df120204cc025806b014a06fc18280a3005a2ee435640a39c1e1ab2035c6ad09da1acc9b980df120204cc950804b0006028c073802d107601ac26e96071ea1029635684ed0d664dcc06f804b049202940dd80ca84931ab427686b326e6037c480804b03e2206c49f40df8266012cb1f8249037606fc05e80df02de07c2204c003084a23ea0d8c59f0b3621fc02e412b921639d447e4003800604ac203842f0006244c0d884090c0626c43d888a703020c0c486870926c110260d8800309c21d6473c81b109c21d6400185f500ba148c429817b0f623c1c20891551d4d06c609589168007240c00188fd036204ac359891708aa23fc20484e508d6243a204c6ad14aa34b401389012f5e1c443868653137106c60958003122e23f448a85f108aa1acc39188ff0f62214c71f846b0302139c487412b8d5a013400187c711f9000e001812b099e135420481b08257000c48b812b081221d442f81810eda245421389b11225102600184b28257000cbb1812b0812060427a82fd1da510260d882fd25723b4a0d8c6ad1d0e3892001c5a10b3a167c2698409095a12ac00181b0881316842cf88750f6e217c42b8409081616f446f41b1801616fc0d8840a90cb1d3c15045a793321d9c2d346ad920a1ab423789028b4f1d942d341cf8afa064c11081ce9027204c43246ad8966241448b86ad120a243c23889028d5b06046bb8049122a5d9c47e84e311fe117448144b3a572245a095c6ad025612ca2f6c5ed07fd1d663ac88c68edb167c2cd81791b261c8a291c5a10b3e166c291887d11021ec442b876c907716842cd8c0f096a3482208c5a10b3e10423b6c8df08151d6697089b08e8b27745fc47238b42167cbae469385120a7a31fc0251ee10fde6019695084217941fb86399fc23f742348fa48bcb44048098469220d0fde2f283f7241517962f988e700b6481c23490368bbb284493f439983220e640e844bf9c7a2ae2258d0c924fe44b42f992d88753085cb8b435991360a6a15ed6df0bba0a8c0ca40fb875203ec15e8af7097d0af61d480fb032a0d6451e8aa3057a379c1ad83a8857b03ec0ca83a915ee042e25f863f147903ee1d4863901f618742588c77032a28fc1ac8c5915ae042c5e483a9067630f415e872d18960c3c42588b70cbe1a4a07dc3a915ae042c1ac8c59067630f407d8c7b096231dc3ca8bc9032a28fc3968c4b070e0c3c38e88471162) (ReplayFast.packedGroup 6 0x5e48d5888f0ffe1f144c8808300ee4a1c7d742c1809e424c01f807b23a20ddc21182630582466c224c7091b9510e603d830104e5102e205807b009e424c7e7817906ee13a48e68127099e4744ad390ee8817013c849837709d2473409384cf00f64744211840b21de098c2f780b92335102e1bb84e9239a470427d804f2126049c267807b23a245045cb8cdd10c21ec43db88a7095e16fc6f182f7233502e60bd959c80f7013c8498377084e3f3c019807b233643bcabd87ff0f8a3984459407b86ee013c849842721de3f3c72e822b02f210848e083ef00b60bdc8c791d3024a17cc11e92d900f61fdc3ff87af0fb602e4789902b09be57148e743779e3e013e95c96ff009e46dc26e84d3239e0ddc8e6404f899e013c32e43778dae413a196d09321de46dc72c91d0864b43b467e424383ea0b9c47c416987f205b44618137929a5182089c113164a0b24355412d864a19d2089c1951d9d042e3f6806f02f23b7c7ed406d82261b540fd86a500da042c08981690c82097c27484ef0bee04b43f681eb03e6183c1198421080658e42da83f70a0a081421c83090652416c09b42058d9223aa0b4d3f50d8213245df41379f924634873919d0066090c11c41138216109c35295b907ed042e2fb86a5025a01b40fd81eb03e60904119861d021605c40b5974b11522c6432088eb02261ad435983f70c8632b41bb865909b609e418386c90d8e0e0c14a92bf0cc61d2409b8d01164a35742958cb0826f04dcb3282cd0f2a212452789fd118a2a0209bc8531942340c6628d050dca1e3438e840a821701b4085974b0bee07ec0f981eb163223ac36486a503d601b408581f3163205cc09b82a3160222a40968749032a0c1c1d98ea907ed042e2fb81f30c1e08cc0b4832d08921a940f5876900da4c4412f81690bee04b430782330b361d242668a8713c619dc2cf810b040913362fb859b0c1e08cc26684828b370ca409686a50b361bd49cb459b84960a9c26d44cd825a01b4352860f0cee097410286d5054d112635980d309ca13342f3864f13150cb60b485f700da07cc3078233065a1acc06984e5099a387412f8da8865b05a40368233065a166c224894d0c1e1c44096806d0d4a07ec14c92bf04ba190426d83a70295166e194812d0d4a1f3c224c25f0e510cb619681f90c1e08cc03586550bee11240b4812d00da1a940fd81eb0b3623ac14d9311129a1904321814b09b5166e119860f065a07e4035865500da07ec2cd425f84ce0092102d0e712fa0812096c6a500da04b440d883b04be012cb4a425f846604b4036802d103620ec307825f02e2298c9fa82831f6610aa41dd3f5046617e4027802d050620ea40dc6a504ce0fdc4638233025a01b4027802d09ea206a463c12d00da1a9411988c7009600b4465c0a90c4d231e13387298d4a0fda089c94d0225196698883e30ed21962360c5f705761b0428bc01f257d12fe1a08b24832f1b540cb44199bda434a14ec3831db5065e46e89010e52231c20c85bb2e66169c6f784cf2a4a4cec96685b50ece1d9427284f30a1207cc465829d032e12fc1be86b50dba52c42f344bf8d92145c183419785ee0df44f6819705420c2c509932f02f23fd214ec8cb118e169c6f784cf053a4cbc25f8dd891970e0c18085b509ca4b343b3850903f64b7499d952511ba231c2dd97330b4e37bc6848afd03ee1b7436488ca91bb4f2452a85b50ece13947234317862e46a2463c4ef0b691ca64638728919739fc4678851184235246d988eb282618da463c4e50b69229652a84328b4f15e42d3489b804a3f3a440c2c72e3108b6068822c90ff1e443c58d80846300fc11880808b3b11a459045438a863d4cbbd45458a8e15143b880a92f0a1d72190c321126515462a8859d185521f6508928290f72584618856f182521d67e081ab20051a863d392f289ff4e1c27f86a08edb0fd480e8acd153e5bbc9758ac68ec71db43b1485f809a19fa18fca710bad018e0319561059a0c7a2ebc5d716361254502483bae964fd48108d071fe21b0cb13458daa3216323cdc2a30e2d13ae02282a089931904972879b0f521e9c3b38e070ce60fd442b84212a32217c275829b050209d402792cb099200941fa825510f243b441d44eb90ea006c2754875804a2404aa7831f1806233ca7e895290bf4b943208e0710ae10843d387670ce60fd44808f77009a3e4242bc641004a041241ec18503ce20f41b9485387820ef41df8c9690772a7c4f88acd12aa2aea403cacd0cbe2b223f4c38b0fd11fd6ace87ff00162bd23f6c7ed21391fcebd48d268fdb1fcc3f6909a8ef72c24388877a8fe71184851464d8c9a091a3f6d0a3213a119423490a12b8a40221ccc21f07311f8607f8e728f730e1c4f3477b8e1a194c03546158766599c1e980c90ed50956a868254883f4b7c20f861510f51db657283411c551d8e64e8cce8e4f0fd448086c90dba252a12ac74507ea240477d8727067209543a2957513ae599a12ac7270e8a5c3cb17957507ea095448083b32cce0f4c14c80c92d0e2504b958fa08eb30f3c031425586721c9c12a83f512020ecc14c82831eb20c1c16f8cad2ccd1d46566834117fd1d163208339004a041431e85f90c820fd44808727162a599c06480c112de2504b5f8fa08e4f0ce441188ce865f1d2c3a681f884a3094419746379432))) (q (ReplayFast.packedGroup 6 0x52245e893670f9a1f942d98079185e15342c2857b182e30a40c3813081d30fd45198079185e12545858c0a80f31264619849d00f22d640748c37051e2fb424c8c33041f1c741c4820f0cb1126603c8b59051e2fb40c280e9186e0e243c483f520b228ca147c499051e2b2c5e880e9186e01e45ac8963146614bc0678c332a0622241d387a928ca3ec40f489230a3a046460b86dd12fd1266074807907ea07341cb8c3716b2083c61989b31126219c1478bd10cd216ac796849d0cbe513430e899715960a8405b851d08e60ff4899428f81d230dc03c85ab1e5a2d64a43828117fa07341c583f514664eec6058499051e4f4a10dd52906720dec4674131a9b22b2a074c6db13bd01e603c863f146501e603c8bfd0c9a009c61b813117a203a44e8413180f22ff410d864d026230cc01389d5186d01e63038a33043219340988c33004e30dc5659147016e15a432f89971cce43dc697866500f2372a326c131186619340138c370c9e181c5198e390432521c5f6871d0ad219d632f80208c0f208c1d680c70c0d19662b4969a8c9f30cc5fe971b05922f440129448826319340138c3707ea57945198bfd0c9e2224074825513cd03a64b1838302620f149bc82e301d232b44b9464f8c9a009c61b95e517fa095454a464d8c9a127c519464d87ea1274619464b8f1256a2147c0f12e36258c14093bd03ea0e6cb799447051e5c3a0e6cc3716b2193c3268c3317fa29540e682c9267e2f420e6c64d186630dc5fe8b59071608340e685750cbe192a327d0dd186507365fe81cd1c5a28ca0e6cbfd07164acc42388b1090a26742498c29181615e46f781cc8c9b30cc61b865f18662d645fe8c37185e0e2c106849d1a9e279c1d88c29119e26d45f6464ba21e4f8a316c66909a1173636186d311d516865da8b9f174d131e959838b29261ba20b5ca5501c64f940b5816f026d0f8652a862c85570ecc155410380ea040a1cfc19105ba23821bdc6c72cb20e7c37c837a854b2574bc242478cbe344a000c00103172954696407b852a41aa000c0250002295403d818b1d6609a4465418b804a000452a807b03160c2c17f8ded083204a492d418b9bda488203dceb30846109c05380970b42098c03d8ded24ca49cc8c5864d22e101ee71091dc8003009403d818b00f6295475980a7000217bc012824704c60a6417f83e11e160a9445388ad08ae2004156917c87c3494c72c90ca854b1a2c4608f0a848f0004313407b94aa3acc000802500f6232c053826305320bfc123804308c22dcc3028f0e848f1f4c227915b07c242da03dc93b0003295403d8247089e108c75980a70bde0094152826310be062c7cf82ff1d02229c4568803100208f49da8001211239a484142a588464ae430e85cd0fd9091e2118a5500f617bc123920b0c06468c90c800796e6372423b8006848f3acc05380970bde0094131885f05fe091c84c91d32286471426393b4848f091c930916107c242f2123c603048e19348c48e952115091e8b58e95210901ee012807b0846295475980a724be48448c3826310be472c8b282ff00be0a94861803f0d5101ee211804500f6029c52a80ca80f729540128eb3012e01ec906918524ba098c325818b048e458a03dceb3012e17bc01286890c9e098c14c82ff00f64ed405087f722ba46fc22b918280f7421c85c908100f64242327c6891d52011490280a108ca1fb490784f102b917362e6953d089e028490345cd889e466a2d0ce212441167e27087ec8b37190c14f917304e1042633484a1019e23c408487d11176248434b878d1a3914ae5de83411561136e0258305054113362b98e10895f288c5f282cd17d5125e125826a891b16845f244898cae4c1a21cc27304d6183c13041198c5604621edc217059a0f6a205c6e7204240e20fed33503fa553a1edc78b07b61e3a1bbc35b07f50b66a92840485af1da4b55425d8baa173412e8ed683af2954ac984f504a6075c213842306163b64a9282e5221648dc050922e83af0124b70959308460b5c16c81ed03ae2954012808b0d460c2a16cc4890cf2123216bc1d704a65b84024959308461004160951914aa109c16b933b0d42052c02791b1236643a464c91a685af109c34f96e10092564c21184010582546452a905b2236013a160d33912d212e486a41d789ea564a0d3c8e309121acc35a8fec829b217c150412d892e050c096407b8c96091a027c1d700f647441bb804f212643bc2f781a7099e13a40a691cc83af062c027909302f2226a0d3c1d705ee0ddc0d384232382013c84990ef007e01ec8e8919b0e12571a0d3c07b23a23f3c027909302f2075c87785ef06ee17ec17d9287235640ac1188e73034e01da0ebd0ef031601ec8e883770bf6013c8498ec5231e049416091410466102c21c8fcf03ae05e46d58e0d09aa33b43fb87ff239a4704405811d0f8a4a1c359861920721b9c4c880832056179c15183090012015c02a820b034e191c13e82d705b21c7c41e4439a31e102cac983768817062c267802503af43bc03d91d1009e424c0eb8fce8583013c849807b23a200fc44787ff0f8a0b046d08fce858300940c5c07b23a20ddc027909305824504877826f007e108c8e0840b231e223c65b87f70f624bb428c818a881701ec73282c1881601ec8e883770bf6013c84990ef007e17bc1608fcf0872) (q (ReplayFast.packedGroup 6 0x50c2b9851f030a1c74266802b034601e426382750fc60ce45ef8bcf27761bc460480d10525198e99d951e8c7f30d43678ac90492194c60a463d979e18fa124c6d515923c8406f82492a4a2d5a2edd597061d0926b99933b0bb6309c2bc8c352676176c61382490b8a28c405d902f179e35a42e28a31186a538c5f545db8b8a28c45fd8c35071606840c385db2ae61f8c41b88850f763024076867d2776503c13a95348493171499d8bfb071628c42d38c1f049218f45f58d69179e46ba31ec0bb041635ba124c5c514622fec1c583bd04160e6c14a8beb030a27042ed87e527763024068824902c62b222e2c63d17f619bc2e2463d8c7a121434c463d8d022d5c3318c15079a009434c863d227e16142bc9023181230d4613959b2b2e1eea340c663182a1a042c386998cde30b2340c663182a031c155466fa03a148431e80788cc7407431e86538a3e01e231ed48d185a407436a8df28c671a9495945db81e22f3c5fd878b01be271224dc5db0d022c4c24d8c45068233ba2edca8113fa0d0453044ab89561ef22a7ccd3055a55ec85a44ab89562dd22a1d29318a20b1c52c450baa320a9cbc2448989123c0216bc6412072142a111c0ff07a60a8432083f512022c5431e82f704460d7c16b80c91d2640e470942d78c8200941fa885f1c1e4fd46fe8da884470a8416b88be81ff0fd44808299050a046435982a10ba219cc85685f71dc6190418186c90c6603fc4b78d891b2a4b4498292c113ca10aa07fc5d11c0e19cc77182f707ea240431585db0f520a8414c83030c660a1408c86c90d661d941e280ff0446153c2a181be844732fc8d740ff8ba2381c3398ee305ee0fd4480862b0bb61ea41508299060618cc14281190d9242b41e2864101fe194c65f9235247e1184914977b0445194e2e8952e81ff2df46dd92351fd203fc517463387ea240414281190d92165c121c0c904862eba2edce8d00d517461fa890113c1172e73f8afd093607da2bfc1850e3a102227fc5d1018e295405f8ea10afe164c21d83f5060213fc32995510f5913fe2e583f5018e0a542ed83e907061d9ca2c84ff00f21fc43b644ff852a176c2e583e914aa13fc13545d18602554475084cf07ea295406380bf0afe164c21d80f10f5a194c67491270ba20904576805904d643ac58b96091c01174626782950bb6172c1f48a551dee13fe27f842a8aff15e42bf452b8a562e222d0c3f5161a124c582457fa27e110a2a8ca650b4112ee0bc9672896b0c2437343e19f521c4c97f43d78aea26da1b0c35522d90a76a978d36843b082c05d824681bf149c013852701be21ec2a68f4c820312d41b040df8a9a040474885270202153406f855082030f842b4821d120215340808551053a0f5c3d0863d0cde1a721ebc54d0a4e087448083e10ad204042a8829d0d3e12ec08c872f1ec63a9214ecc2d21821cec517829d0dfe2fe41668217158e3e24b5c875b0dd255ac7288ee682030f842ae821d0a4e1534ab480790afe04045fb8abd0b4e5512080d5690202309c2d39520820355a403c87850ba20564110817d07ae18cc51685a7020118ce2e885c92ad201e4351856382b2158a1ebc9f1158a0a44403892b15762b2410b81cf07ba1c7425080b7108a5ae41eb9417106e198c34c8ab68ba355a403c90230cbe05642e88abd004a380a2bfc57f0a4d17461a08ac50ac70ecc34d43e18a4e54941f044b5843e064c18181d087c32b346188521053b1b5403c421d8a4e0a7443d8551043a259c6188acd0a423cc403c84b51ec628742e8872a843b0a742a8887b0a4e15342b4819317c229541fa8c2d0f0e2b1c860895f03262fe410e82130ac60f842968c070cce5b8ca2496cc8ac701e40ca884711621ba4ab58e770e810a762a68484843b087414e45278d52158c5d9854d0c662d6c2ae852716a518ce35485630aea157c3198c2a8d53158c7318b4f0aea3062319c563176615343198527953e5c8c29386c10d5118ce2b185751766149c319854d159a5c8c360c51900f1158e36085630d9a15c436d8c128dd312d428c8c1c8d9b158c5aa86c18f3a29aa35fc3410b91158e2d5856b0ac61b3477446a996a2169c5a946339856169c611402da02e18cc024806500591a96acb93ec8d472b146028def0a32306a350c7891e4e540a34bc52100f119e6250804e83330e6c16e82452cf2094402581991952254a043c08715c119de2ba959b071652522e9c5d31c4d199658b8dc48c9f2ab465a464d8046436a31fc73b009d181e39a804e873f0e6c1cf45d18ba21afa2eac0111d91142e320850a8b93124c43743e99ed20fa2007c6ed001d01ce0f98072851f172414744c38de6130a2bdc79510fd10462748410832b084c4ac402980522fd207dc19501f50bc60268db4846f08dc17840e5804603920c7c5f717b101ce0c7807287af0b241eb428f8baa349212ccf6911d107fe6bd9106839b4eec12c94dc80f301e4617933b01d303a46198bfd051e0b245e8971b00f230bc32781cd12c61b6c0ff428f851e013a24cd10f2dc50a3e03c8c2f01d230cc25084931466302c098ca55227d03a60748b5900f252cc61740e980f230bc3d392e501d230dc2ba83f503423bac5fe838b0f1628cc03c8c2f17a22224440838f109a30a43f38723182e57c456540e997fa0fd451980e903423bac03c8c2f0f4e) (ReplayFast.packedGroup 6 0x17dc07f81090c8a1df402695c500e60c6a07fc3012dc20bdc38a94b328ce0f4c58a80ff0192088c1af8f1505ae0cda18dd6e11e9639ec332835e8567294c2ba84aa804714dc6e1802308850a7e3a283de84931cd498b84ac83c329e42eb849309420d0452f41dd86024d5a0d7c8ed265d05be94d8ffe821f3f8471a914a821b4b2c12441038de24daa079c0f3035d021601581dd010a0a7c19c83cd05662e8c0878a7f164a37dc08686f109121cb44cd8cd9070a061426383c4810b05bc6ae835b02de357436782b302de35740818d4b1746043c4e48d5f06da566c6ab88491052190c5d58975010a32c465c898c82df2c943688103821e29fc1598ba304162c941bb8d5d06362124414816f02060c720b7c3771aba0c6c4248829109a2c941de8d5f03c2043c53f82b31746082c081834d02dd0786592810f14fe0acc5d1820b02060ed40f0816f996205840b781e686ef0ddc1e2c6cf1abd0dde377873706da0ddc6ab436d9abe0acc5d1857301a90c6e3c883cd021e29fc1598ba304163afcacd83d9147a148c6af42b3964a10b46ab810f005627241d982b31aba0d6c32189751d1a0212159c3c5085a355c2208d0127b2357c28c8d4b1bde348c18d82b30b050c6e0878d010f1629fc108819507ba0e1c25f8a3c85671d9c01583b313920acc30a8cb085672114993884d108621244148765021e29fc06883bd27b2357c10881610636550c0f382d50482241c66c836d0ea60acc6a980fb0afa4fc495182e88b0710b49f98d56885b166c6808583021e0f142168a3d004e5a3c6af87b919b110b62c1842c8b3716ac9af95008b07043c53f8935021e2c9413b8d5d0da237bc2d14573821e127c53f4441a6be3e046ae87ab1bad043e5d4810f06721104aa88d0088832c941a0802b0b9e3572087c10f1a024b8c0878d011a725402087c4411a962cac592948d021d11062c185731aae2c944e484410a4235722c1c5731aae2e8c4e48d5f01aa05ac1b7457394aa2724112848527925284356453f830a20f4adb86f68a475ab47bd44bfad1e3362216ca95004e357a18ec0bb0ced0786216831d03c23362216cd3b1a010c760498ba3164a0e1418e88450d9e20dc6ae829904ea500c2908d530632355a18ecb25032a10b20f0d5cf03e61aec6ae81e905ba2c94a6b85190f3a352c2dc86fb134a14220b7c16f03bb34041ab83eb15ee54020b7c1dd03c229fc06780fb01a2348ca5c8cd929ba09049dd827502de2e8c18483cd070a37dc18e88cd1a2e357c216c6cf1ab905be1e28027112a357c680878b070e0c741ec410d819e034407d904b1a45040e0c2818719b2354c1cd89b5133e2acc658408594fe1bfc69e86cf1a0228f46af8217085a02143c58cd907ba0e1c42688450fce040c1d989c11745040e8fa90fd19a617bc3fc87b50c3e18042ff82b6810b10b43678d5f0dfe0e6c0428ba3071612fa042c39b085a0f3451e8a7f042e27243678d5f0f160f744229327109a1f4407d80cf03221cc44ba81031a462cac71d8413010a269c29f897902de0184086859a897f47d487e8cd3129e1fe2216ca7f01f6033c1e68a3d042e0ce41e2829f17461b3c6af838b256637dc42286f10e5a336438e818505250a7e25f8d5c8207033c159842d04ea090414f8271016e040a263c2170e3a0c3c14988448913272419c834100563574ae994bd2b660a144c343c58672208c68089c91bee2c941a0802b1aba1bc430a439182722ccc6ff427f8cbe0e4413f42ef95ee1a5a133cee10b0646e212fcf4d04931cd425641cb8be605e43fa96c88213295412481cb004a09a4321863b04ce0c2c1da8a55084e09240e5825f004a09a4321863b04ce3acc69688cb014e3aa4838830b267609e405b89010c3a0bbc1e284890c6e39fc57e82cb0211122617d8330878b26046d78ef885df24041778daf0c6e39fc57e82cb12750bbe49d83931a320cfcb0a897a84cf4f64a928f4d038e148a12fc04500ca099c04a4249804a072c2128a55084e190c79c933b1f8a0a6c6db84891bde052a0e5c2ef0492097c0128045084e29541348ce3015212b417a81cb26c50bd652a83a70615097e12f863b0049097e12f82f5078a0bbc124804f14aa109c3218bcf28c60ba4759835909590f1617a82ef049229541e28eb307660a621e2c04f28c659ea17ac2f505de29540538eb3004e011412482951202109c212802504d2022c77f83c5160e19348bd43c5809e133c75e8f850eb23b1a17ac64300490bbe012864304920094027826714aa109c9838f3905d23cf4b3d424994aa1cec52a8735084a0924a8c8901084e0244321863b0c623f1417782a721a90bbe01187352a3241742d48fc51b36416c153829b2e5e30ea124d15714aa1cd421295191202109c02280250116190c31d8631170a008c7548ce3049259ec0df4249804654640e583590b1a3ec4177402b9592092460a8653159200ac5ab8249182a147413b8c2c834703240608d9c805718fc5648249182a00ac1c58bfb0a3e2bdc03c402b8492198c0158ac9049230540a18253034218fc2e28bfb03462fac1e284c7030e309c4da82f517be464a1e2cbcf09b65b0c1e241a38c7e2b241248c1517f6147c03c878b0342594c72285730286068c5ef84db1b3900ae31f85c514622b241088249182a0e0c1d383b307362fec5ab8beb0f16))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c02785f703ba0a642848eef1f3612b2022d1fb0076001634f804f1a3e01149288005209a3954015804f222a0a8c73e974d0ff61fe41e6881d0f6a0b4446086210c4a03dc8a985fd0dfe3fbc1258f4115fa47ea002c0450546494402792531a3e019c0159115015a098c8a986051d02229c45688031002001444740ad815a0a549129115008a0a04928804f1a3e00ac03392530bd60a8c7928fef04de2a5c01a93450482568c3fc83d10f6a188419c85c10c0217fc7a78739070e095c57f8f3f193502b60278d1f0056019c19c9253053243e40e04067809e49448fd80451a3e00ac151911500ce42bc48d87fb0ff220743da82cf2bc226243124067a22a494466980450fee202c11784db056a0a9c48082350195011692882b5054e240416292530bd64454033829905420f4c056827304da08ec022827b1d121fdc16f83091ca604748f2830719e212a492640ada22a013c68f9251056a0c0c857803f090e20ac8a9406780ce1a3c9834067a22a494c928829522fa02b403341c1852a45f488a92510bd6013c8a9826f08ae1fdc9da8001038a42ba056c2b5009e334c3fb848708ae454a033c0b70382013c16282b5054e09cc13680671d120ed41cd83b314a607bc2558d2d15d22a4c17d841f25be02b40a541c1858a0ad478d82d71d1207041d3829883830ad40e084eb05420f4c13d82df06a10b5e0278d1f24a20b5c8a941c18fae070216bd253222a17ac46088ad1002334a162c04f1a3e00aa15ac2b52a1a490c0279115058a494472a8cd30ff21ed468f865a858b0424215422f85460a0c054917d045e491215ac02508550a9e88a80f114aa3fbc15a82a723f50ad652a825e854f09947254269a9564c6c66d42658be6494a12fc03b0865097652a803b04d5096612c846908ce487a12cd04108ca40fa121c5b30b6a1d9cb254227819e0b2c4d04223a24644dc22e901a83df150c6238a570a8633320eec3a520b502560238e450129072e02783250725070e7458a06837b22e430841af83ce205c15a4149a0fe193a07fcdf9064a11a470140ef8a26147c54540dd9b4a01f2056d48d12022a1c4e1408f82f21fb2035d4a1227e4f242428225085658e43b38f9b1d3e345201dc06b011e00ec39388be811f00ec1ab806b011e1c5458480ad09d2287475240ad8e2a00ec1ab85f702121df2047c1dd007501ae01d83010e2a17dc0358f111d420d5c322822701dd01ae01d85f706ae01ac748822719c101ae01d871506ae0c040778b170cda22fa01dc0dd0d8e02b406e808f0e2a455c18096e10bee25ac6b1803b00d626ec72b85092c66327cb1c81af0c0d01aea50879d259a16cc0f581ed0e9614246bf81f9029604ac18f804e807717dc38a80dd0602023c4b58d63060602b417b91572dc200ec3b3876f0eee182ca398cb300d60d3437e81490842106c281841301fe528418c92cd03da35fc78b893b265e3f1207fd6e1035e163c7e286070d8a2532056c0dd0e2a17dc04782f722ae0c0435980ff12d6358c6fe80ad0d6e0522056c301011e455c0568149838610aa056c3012dc21acc38a808f01ba03fc2fb82f712d6358c6fe835f193e00ec21080ad029213040d7893b1b1a06fa0d7ce8d088d05262c781bf131a111a056c6b329420c643ce80ad02923aa498340ff93760c6426240dd811e17dc38a95cd1d421b7c17b83012dc200ec06e83f50c820d7c72b82a12e7e16ec70781eb04b903762fb8715011e1b7c35786b10606573417b9157060200ec6b180dd0112267c1be859503e606bc67340dd84a606f407f84d5102a3f9c0bc80dc81ff03fc0e1d5b9054106f68d690e923663f2c26a8035039506be24285b51b8e07a40f5837d0a8e142404485511dca46ba047c1af0c82023c18096b104ca0bdc05985f72dc21b244989157037a1214112819709de3a7c6d441bd835e190404796b104ca1c540de86c905ee455ca5583012dc2327c32a837d2c721b6c18184cf00761eb45e0865101fe108459841bd869a06be38a82f706be455c18096e10bee06bc04796390cc906be38a835f2d6206bc36483012dc217dc315872702324e2432a8b1505ee0c0419b81f903f61e9cbc58222835f1b2418096e10e2a17dc3079397064e4e242f3872701d619540fc87a7044503fe55c80ff08c23b0207fcf931fc644240f7914c811f0bdcb5885f70e2a358c267915706025b8405981af06060d7c58496270cca18347718bcf01fe100c2b384e5011d06be180803b157e17dc38a8d6306025ac405981af04ea133c8ab96e10076136c20186c90db6327c7d8898d0956346452981bd05660b120dec54d1c32150c24541af81fe100c49d40ff860200ec55f40efadc217dc4dd8e4301fe242436380ee81ff17dc36f95cd0f8618a428440ef8c1a182440690d881bb044c15084df09aa571491d408f811e037476f91bd211e072c7e640bd8a8a06ba039c5b32aaa06fa01dd667019201cc013826504d2190418096e106060bdc38a85f701fe10ac12f81bd03863e6c01d82a71b5203bcb1c8a7d017903be0de802705ae07ec0778a7d0486096216bc061175d0a9e0de96e11fda537489292bb123a0d6212fcd891aca449412f92c125760a9c0df40ff804e0d5c1a6864106025b8418187150bee1084adc82d92b8a1b243d68f4b193e2cc4328829880e70c0c17b83010e2a) (q (ReplayFast.packedGroup 6 0x47681389ba81c3038408e804d246e49042328d772479047607092370b3a4902070d22b246e118492040cb8d3e0384065816f2a1a0fd4027803b0992009408e416f80762492065c0e10542032c0e383f50096038433f40cb837a00140b7869f24fa115493480a900960fd40658303053d06f61fe81c082df543406f40e1824a038434f4125aa1a009207ac5ef01e90476192815a81c3013c01d864109920fd4182832513e21dd44e740a5801a013a022c00b20320ff476f8e7509c24c4c3cc905f0dae403201cc51f00b9002e82680e1201a00e480c800b007640ecabd87ff0f8a109c7d58e61256d002e8319019209a17ec070900d007241940b78737001640cc09280a5111e133c26a84df0fee1fe482f811d0f6a573437f8dcb2b8e18942e185ff0c02415434382db08460e747d581790089002e39b9065203217bc82685fb01c2403401c82fb208a1cf4005906109de3a0c17b86ff207605ec23c838b25b105be832901920c64134070900d054205bc26784e920be049c052416f8bde41342fd80e1201a00e417d9033024a029444784d509be1fdc3fd87f920be418408e88af0f6a1d3cae686ff0602072431186252076170c343817b08f20b6cb3b92d881c34ae4826400b8072002c092903301c23eac0bc823081c34134211842720aa418c17b95c70e1240ea052c039165a03847d5817b207600ec8328b3b2d921fe43da80a481c305e459640a5a0c641342119055014a196a05ec0cf027e102440c831111a9028e29d859280e3431c93d912b24ea06b41e3406b850222acb574059830a079a029d0ad021100f680c912f08e244aa011ca55007a3f1c029915f018a008c3e380048047457c063803d14aa014c76f88ef02de133c286853700460a6489f859080a7295401e8ff91ffe17cc8af80c71cea00142fd92b92b8a3ef47fd9001024e149c05c811b1fb900f6029806b00b201c40028a5501e210ac0519139007a17d47cb40a3838a01ac52a8053085601648af8071014602fc6cd860d07ea06f41018b0881472954a55804f22be02fc1fa84ad0eba038c97a9051051e02f40de877a80e3457c06380c5014501660e2803b00b201ac0e28053009e29541fa85f70d660c943be95510ab60fa4b77405980d6457c0278a552956014c1fa807101c2107419288072dde528402c40e180760712038c1c500765542035c0712a9a01aa038c1c50076457c0278053000a031c06280f10146038403885f51c9501c61fa912f2252135c0bf84d309e6044a035c1c504ba295401d863b0c62190ca559639009e014c8af80bf018a0fd4035842b00e20b9c7828e89175a55520e2c053114903869098e752201014e8af80c514aa0fd402992b901c217ecae2865d09d2121408d826b04e65454b2085050c86558208dca55295658e405f80c5007610c41378071038a186417383211e0a0982070d15f009e2954a5580e12b8a031432e84e9225e44aca388459084202f489040e1809e457c1fa80f12572038408d90cb09be05e40898e73010616fc2de85ef0f7e13a40ee87b110e649e427d840e80a7457c1fa802b009e037c02992b902370384ae2927c81c303c42f9967311ce016c0bc94b7084242ea029d15f00a6353452a94ab263a44bc95c8f0900b3037c070811b040e0fd401580c7016e2a7c4038abd158e218c3ab8abb0e0a224a029c05300b24ae483a405980a644bc0bc83f50056457c06380b7153e201c06f952929425bbc55e8ac70f2a2394b3b8abb0d9e086a029c0f100a64ba4078805b00b212ec13e405394aa03c413d8e3511ce014c13f92b9210509fe81c93f5086109f6930903922d509ee2f992b92195043e087910680433d1c010426597de0e1c246425794f6556c50d423b9fa605e484c42358cbe1262117c5eb258a3d3a0eed27f08424982052c0a5009d07263458804838b019494441c1a572001207ed471009d03d62f5912e815b1ec4a354099864a0a42033c70d0d860aec1998516808b4b642f784b08013026413f4005800a0114004803b0991002600282b500121834584804500ce03d4a6e40678dfe001415a8045054e24040568d4700ce136c07a889f131a130c4dc40f58dfe445400482b5005603d46be91fa81eb013c15a8009001a3fbc92985f3006a08f43fe88330ffe1f140bf8e4b1bd20b348a984b5068d019e00282b524a6013c004800d1fde42bc0bc91150be64ed4b39802b1bea1ff4166915310661b9c184834700cd02b60298005056a494c027800d1fde00ec8fd81c922290026002800900cf00ec8fd4009856a001402284251fde0a8c1538901009e3c9488a8265006a4d143fb87fd023a20cc00493bb050a392c64f925301ee03f407a86a702fe34fc826800b00ae0a5491283cf06860d24ad186e50e0e1a1435a91e505b60d9c1b2840880130ad40028045084a3fbc027833900ce445413293450ffe1f6c3fb880b006a4e1c31d8e4b01ee34fc8268009045e02b426184db215e035c359924c815b0ad40028045084a3fbc88a8265268a1fdc40582a30c1a0a9c48088eb0bce0ae4323827d22f9019e15a8005084a09aa022c2b5000a0a9c02780450672019c05686410212013c00282a7056a011419c8067015a19041c9804502fe3fba056c00d0795019e0228339074e0f8c0f581e907ca1d9c57b877507d634ec15a80050c1a) (ReplayFast.packedGroup 6 0x295408b80b7018a04c42d08209048e330c52a8117044a58e4a558e9f166a44ec1be405980b2008c52a913f09262e0a02cc05914aa008c249913f1551016600b8787001652342a683390046084c249865f00b25b1c42388b100e215e40988b930e361cfa038c65f0a9a084cb6388471162249c42488290b2a01c45cc8b811bde267c16a82dd16ed01c65ca851f1bde2e3a02cca55059244fc99f8b60802f005c0118a55092644fc5cd401780b2005c0988cfa80b3016452a8023092644fc58f4059801601641c280710b2a01cc17b899e80e7008c52a8493227e3352038d3c90ece295408b948d2dc2008c09884931a8a031405f84f70a3234c202cc00b14aa045c05b820d0a9a0ce4b3296b503a100f6071852c8017554452a811700b2002c9658073018a00f41fa802301b2189c051808d19e9002e01e805907ea008c06c807300e2457c063807f001601f428f808d06dd028e01e83f5004614a4296408d8046295427a95c50fda05e427684651fbd002e06e94a510b2002a03fc0c7007a008c1fa83df0c4e164c98b8a9107e23ed427f85cf0a59016652a811700e201cc0468059082623b46fd8777082605aca9897b880b301c4039808d007a01644dd85df080201fc21080e080ff00f42948ea480b301cc01183f500b214a4015929d08f5016601e83f500e201cc046978100460f7c31385970b2610ec29e80d7150a016424e807e80b30fd40469781007a0f7c2cb86270b2610ec29e80d70f5a028c1f9802300b226d41f8847b1f6a5b3414a847d2a31035e05f80c514aa590464f963908f6142c20b89572e2901661f98627017e00f41fa87c30dfa07e445c8058811b02348af80d701bb1b54adc40d7af0200f41ef86d50b2d02362e786d5007a0fd4bc0829d0b2e039c015407394aa01cc2e780dd011a24a406b816901de03ac23f903925f23ddc062858a811b173c01e808c81df1b4c15240dd8b9e00f42f1802281af0b84af781eb1e19023601183f51e7612745ef407380e200f452a80dd01ae14a40469641175218ec08b80bf00e64a1ca8a80e18d920a92039ca552c7200f406b86310c76590406e83f50f5a008c070849d0b5a57bc3b596831ca624c49c48e2f0b2601ca070c03d01ae0fd457e8e532ac1035e01183f51b09034e5428b17272e2eda038c0710d9e00f406e83ab06e2038c1da96e1051e026e14c8657121101c636d807080ff00f401183f52ac205ac06c852100f901c6367803d07ea54041da83ab0db201c431383df2dc20a6423d8657031e54f2038ca552cb50166b66847a807b457c02c803d0466089452a93c90ece023405f876b04d1016601e822514aa52ac78690391222071201ec0592ce25234b9a88cf27921d9cb15803c80b3457c02c95c509090166a46802314aa0fd4b38802b0efa17a402c868d08f5016652a80f1021d00f652a8331066a05b409a8136805f28545a1807f1ac1005e01183f52269004e1df8058801f1c3c07781c313f9002e57c82030bf61b542028013002a00f400797230016005c1cd819e802f1b54b91829d0d8617ec2028015099601c494392b90092079c07f802f00260044ac88017013501c695c85fb0daa4a1c2028049005e01c4ac8409b8dfe1d74240973103e205cc1848345106a20cc3ed87fd047241e406b913080e3079c07f9723070632ac37f822310fa223c3ff888300e20364863927509aa040a038d73125821c5c04d4017874e0e0c114973925f21db2007c5fb0daa101400b80110406564457c85970b2a1e8c7208975259a2e1c007841103d2038201ec6d500e2165c99d87a3259a07a401e4071a5722be42fd86d5080a012400a928704061b0cb91829d01a6008c0d680710436132a069c2030bf61b54202804915f25c8c14e92b9002e56449438cab0d86096406980ff01b210542f380f92e52059c39d40f98bf61b54943869313d900f62fd86d5080a005c00882032b222be401e85970b2a1e8c7208975170e003c20880e18cc210ec2a5403d84064ae457c83070bf61b542028049002e56449438cab0d865c8c14e803d0d7a01c412c80ff01b210542f380d3296227b2069c1bd01c203e48234071864a01c201ec6d52e460a7495c8af90bf610140248017002a080cac89287195615242a380d30a02079c59f973101fe195ca2a80d913da48d2005d2b915f217ec36a84050092080c14e8015002256449438cab04620ff40f380ff022a151c069973101b2008c005803d1ff6431c93d821b0176210208ac2fb03e607d408a88c904ba1b9c161863c84bb09c42e6972084632be4118421b95f2086c118c7a503f21bbc20891790a8d086e101970915f217ec95c82790daa564414e842303ce03fc55389ef156a2ac455782cd0942081e32f802083cf096490a41dd83a2094c0eb8781245902e62f780b882071494355811327a5019e081860f00cd040e0818b7a83a71a7c015411ba57217ec274811a83a33f940e88fe308c23faa0e8cfeb1fca11942348fe92b8a3e9a07cc4690bde075c7f580f91ce605e495c8252827b0ecc11081930afa04f40e8815929d504f61d981d303a23ac41b1813c83930e1c12941c7841a0e3c319838b08ba385a0e2ca550861037601183f501ba03620e0c4cf1e6506f6886910b037a117c88441bda22206f488695c5221611a480a41bd88ca442a0b7cdb12ef5))) (q (ReplayFast.packedGroup 6 0x33ca0e1c27f001a01e40e1815a838b007c15041c38a4252cc207415f86a214841b140db81b62f34006813b80f2148455b40db838a007c9ab827f16162f1c033c4950195007e006806702be061400f81c504160e9c1da8bc50276350c18e401f874e019c0af801f01b60b1c1da8bfe82bf0e9c1d981e680cf0e9c1cd8066803f0e9c0c2871d01b6082c00680790f0a0b2c01580cf058e2af4290840f16162fc433583e717ae007c08dc7e31381007e00680790f0a20dc12993250dc60b544ed801e81b7003403c80db01f2148407840db874e09fc585811b01b619ac14783f50766079c1cd8067030a0ed409d871d036a083400680790f220e0c0788311068e0f9c426884503863a5c129851902be1b8400f82f32072183c4c242538e3a0f0c41b8133055250fa0f3cb4516960b1c0de413b97fe2f4c16380c280cf2f945e182c7033d007e4f481e6801b3e1c0068af704fd00361298af71f0e00341d0841c801b019c01d8253004e00341a78a9b2cce0ecc18186d30d861b5417b842f01920a6400f86e7050a2be409d82c3131e07ec6c487550a721b12129c2bf05fe11347c38af700ce0a4454d825302f20742226c30100cd0bfeb478af70d9e2d2215fc06709b60bfc15ec457054105be180841e801b019c01d816f15ee019c1818421001a3e1c0158ffd296e05e4148406780ce529422682bd0f462eac15f83ca857b1b547c38af7057a0a4428e828d1859113603388588877234c22b406795d63a74033428d9bca03e2033c5f70d86019c2ad828c8583032c08441bb8786033c0dd41198d3e00ec33888bf0582118cbaf86350c8224b433889bb194a5ec4209972f119e113479a8119087616941ef42c188c618d442b842108060b04baf8641125a3a92231c92d10ae10849918f3503da138c2dd933909de26ea1f0c46307c211a47f9447b9e1e1184227915088c70f8423192fe845f36aca2f822e88f3154c0274471857223aa233c3010615097e01383010532029c1b286db1d0e097a1a9c353227105be01284308017002c0b7412d801604b222fc00b1c91005e00b8bba829b002c0a64457801619fa0f7c00b03dd018e005806288ab002c78b41cb8016072a04cc00b0131111e00587248887002c69542b380160aca0f0c00b03c10e4600583908883002c24d410d80160432124c00b049110fe00b864c885b002c2e5442b802e3dba0ccc017033100b60058017005907f600b81fc884b002c25741a7802e069a08cc01702310b0600b82c0883f002c42f441d80161242034c00b00d1105e00b8cac882b002c88d440f801619ea095c01702550b9600582e48813002c2eb430b80160c2a0eac01703a909e60058278880b005c7ac43f58016403a1f8c017193d0fb600b850487d3005c6a043d9801612aa1e8c00b15e10f3e00b89708797005c4ba43c780161d8209cc00b02710f1600590488757002cb3d4157802e055a05ac01701690e7600b861a8727005c4b6438f801629ba1bbc00b0c2d052e005814a86e3002c53c436f8016168a1b6c00b14a50d9e0058c208337005c0cd436580163aca1b1c00b10e10d460058b7e8693002c4d7434780163b721a1c00b1cd50cd600b89568667002c5c5433180162cca193c00b1c6d0c96005843e82b7002c0ad432180162dc218fc00b1bbd0c6e00595228633002c43c400f8016003a188c00b176102c600b80b085cf002c39a42e1802e27aa16dc00b0e750b6600586ea85af002c71c42d1802e36ba167c01713c50b2600b89a6858b002c44542bb80165062148c00b05210ad600b8482854f005c3ef42a580165dea14fc01712ed0a7600596da851f002cb8f427f80162f3a13ec00b12f509ee0058e7e84d3002c707425d80164dd2119c00b072508c60058a928453005caa74225802e1daa111c00b1a31086e00595de8413002c7544203802e0fb2100c00b13f907d60058a0483e3002c51c41e7801628aa0e2c00b143d070e0058a20837b002c50541b5801628920d6c00b14b9067e0058a22831f002c4fb4173802e179a0b6c00b148505ae0058a0c82d3002c51b41378016292a09ac00b147504c60058a448237002c5134117801629da08ac00b13f5043e0058a088207002c54140ff801629a207cc00b145d03c600589f081df002c52840eb80162902071c00b13e503860058a4881bb002c50140d7801627fa063c00b13e903160058a068187002c51a40bf80162a72051c00b13dd026e0058a46811b002c4fc407f8016299a039c00b151901c60058a6c807b002c51640238016280200bc9010017295408b80c70046295400580170076457c08d84328047002c52a80170076080200bc03d07ea00ac00b802300e212741da8c3080e3008c1fa802b093a008c1fa80170a5a038c01580c3051e00f461883ab01360dc201ec737002e2ecc0388017004629541fa803c80e301c41fa802b0e6e457c00b800b0672008c52a8cbb052a52ac24e865f17f22d541c58f7323661c6473b96f32d9901c600b802314aa0fd4038803d807a4bd2038d15f016e005c0058339197601c45fc8b550716233442687e71b7a06d45f4818715223092038c3f5005612740114017a9424cec242800b0602005a02cc6890b39005e00b83f500562954005961d00761c5c218401780e215340058339002e016432f893880e3005c011849300b2) (q (ReplayFast.packedGroup 6 0xa41a4434f8052201a089c02902250d1e0148414868700a4204433380520f6218ec02907a10c6601490c0862b00a41e2431380520eaa17fc0291af1052e014814a85e700a41b8428f80520a3a178c02917210bb60148a9885d700a41b742e780520db216dc02906850b5e01482e6858f00a481142c380520b6a15ac02915f90a460148290854f00a43cb427d8052512a12ec02916550966014827c84ab00a465e42538052558211fc02904b908ce0148232846300a411842238052088a11ec029272d08ee01487ac83eb00a40fa422b80522bfa114c02918c1075e0148ade838b00a467b41c3805231aa08bc029022d06b60148b38835300a463f40ff805203fa0c6c029199905de0148b2e82df00a4577416580522ac20afc0291921026e014809a82a300a462841478052322a093c02916d504960148c42821300a45a040b98052346a02dc0291ae501660148c92802b00a46c0400b8052321a003c03f00164ae4ae28007024a401a003c007001635dc00a95c5024a40b46e18450800f00a400584ef000e571426a808500b2013a003c029001604246ed804f08d257147d1900708a2138c816812709aa40442f981c50076001a005c0290016042402784651fa243cc21085f32386016c69f803b233d002e0148147009a197495c84cf09d2013c232844f23b242548ea91c9024e0a940e1800b21e65ec405c919f06020a646c48657082a5e4c15a4147824a40bc232804e824b11a402741198052021469383c90b92040a017d5251bde00ba082c165088d03be2c084bd2085032e0148cd1035a0b3467540b18442536a056c02901de2c4204fc029167a197c59c40838052057a02ec0290882021201fc03f00ba46f201fc03f21c6134c26e91d723b61acc27391cb0896013a02ed2b9007f4264065803780ba00fc87b803723ba42647e98033111e1ffc3ed87c51322020c3f584df23b65714259405d807e08ea01bc03b2346426401f8fd3006600dc8a18de90f821fe411c90f6806f00fc7e9803700ba471401f90991fa6468c0bb842123ba1c2402790f704e6074c42086e700f2128c5d58ac680bb426401f8fd3234605dc019805b21ee1a0c2ec85bf0b7a26448de87d50f7e475c3d8959f09f2104201fd099020a477402e8423238a180c01f91a3016243da01fd099020a477402e8423238a455487b9143007e0bdc04f888f2b8e144486b409fa13243dc01f9155228604148ee805d084647148c8888f2b8e027c05687f680bb01748de4105884e032e87b8129237902c601f844880bb426409490f6806f46f487b85f500ba426471f885b100243dc2fa80370479017602e80b10ace0ccc18283d281630b140df405da37a43dc2fa90310bc211b4058805d10b6200411f40b189a61b5c8eb40a18bf62c72014c119014200a4a8680cb08a2007cb9f8318814304640148dce80cb167c0164029824a00a401d84331f0e019401480a1082e0464a5980cb0862106c1bb40a1abca3e740c683030ba254341af81df1e3901960b780299f0e0414032950d009a028400f867309925cac7bb95751d4a00a4114840b096d028605082552a1a037cae2919e8143019434f8447014e0a9431585f928561b2417540659d0e0412022c1410b3e05e40164007a0265a54003804504b241046ed85f326b21f84812402d857e014c016405f8ed21dfa016c007057e4654313920124061a2c34f802b04da01940028469206a0a9c002920321fe11a481a88cb0d1600041ef8359058a366c65a850d19fe1d240424007857e001c02f802c812f10549f282e680bf001c15f805f084e025c344868d2341025e15f80490846109c2328d772572482490e80a10fd9017e23285e52b8a440a016c02d241a117402295c5199500b621392170bd644040248d77242a4ae43f6805f276a025c37f802d0e6e077c26c9212812f109c90b87f90f6a0e342119206805b1fb488084df007e109c90b888f1e661ffc8f0802d05f6075a02fc1a1054a06a2016c88d0fb6137c0d5814709b23ccc290921323c215dc2748f56800f0afc02480071aee037c90f4007857e48642139221000e484488384230116482c301802d23461a7ca9e8da3014241043f6818b054e070c0a88253165500b615f84232416109c91080072422441c024914b25721fb401f802d08ea204c206402da20e1fb401f920b2296017c1f7822b0cba13bc27480b124361d7466e8127012e1eca003c2bf084e488490c802d220e17bc8d195152416180c003402d857e4864211920b08ee00b48a588090546007c8d142bf857e3f720e9c27303a50afe15f8fdb1fc2119431c95c51fbd0afe7f084611fb90aa63178f6a83cf03440f3428f9f5a02fa06dc39b01b5071e2af81c683330d340cc427f8fb20a92129c015087d077e2fd81de820315f4080401b80361752074c00d01d108361a6849683fb127432c41e789260bb20f2c35503c907160bb959c83870bc415241af8df607f20afc2e7009d03be32f8b0c81b30f0c1898315035d01f603e834101b101fe03f80ef067603720add4b708f2425a033c689009d007e033869f003d036e491873102e5007e13f800d003e4d5c0af82d680cf00ec06d815b058e007c165802b124a04640338bf082b7007c006807902b64d5c492815e82b709fc2e881c3064207140068079003e056c188851f083e) (ReplayFast.packedGroup 6 0x63c46888d90a3622dc06e813f1bde04541a186670d221c0415b413f81ae09dc28880c4825b26b4095808d03ea038c119812d0cbe15bc09f802309fa01ac08a84a71bde035a09fc3a10afa46ba096c1f501c619a411980dd078e265a095c08d070e063c0fa812b06ed03260c894ff0ee22384171828126f2096c064897282575a3c119406b83ea1e1c046812b01461c6c49781d90306062470b8f73031e08cc1488339050201aca5e83a128aa093c167827a82570e2c0c3892e817b07d406e83c7136500263e48891264e226444e8669278a3abc3c98ea3044e4d5446a800906d20dac0dd8003017a05d43818345105e0eea094c1670019046638e83bf027e046441f830d2649046e01682be8233082c2bf4111a16e39d486740d9801a001a03ec34305e60d0403e40978d9e5dd42c285990f3a4f64363809701b24c1c10484cb06a64b3422f81ed0222046409592ba82330bcc175851f0685044600290bf2e0644f206cc3b527b2053205ec669019e0b2c1e180d90179041e31b827b076a041415a83b328262142082cdb3194657aa07fd7332a4a4cec267802d01fe44cc21189490296578413d88512d1e0b343b1821d1b6503fe99d802d2a4a09e4b9988a301220ad41b6824b0466088c173834101fe08a41e180cf020a0e0c1cd818d0e3a041c2118949056608fc0b1853e820f0244451824b020a0e6c1c1973326760b9c36e952504f2041c14d818b0e3a061416882930235041e14a8772820b549415e4065914600b4045810500ca0ad402f83d312860cd44ad4065899e0244899831300c6108c2008ebd29ce3cbc7f8405f856a092c02f8064820b133c0168007007e013c21490cd0d121c241298413063503f6411809101f9040e05483a707a503f679e83a708ad01c60028edf00e103be07780fd09c241d207ec2ad0ff21ed431280f58252056a077c4e1219101c6038811080cb362c1d382552bc2088a016c075005a019476f80ee81e70034977801e81df01d4416802c80cb01d401684d309ba019426783fd004a022c077921f2436581c36b929481df03bc02380a5814a053c20b40ef80ea00b41fe846f252a184c36b903c817f0dbc7cd40b98be20272054c3c913510296104815c80fb07840e2849501fd01ce22182b480e301c4160912d20ea01cc38491010dfe0c0423380a50852571474389d91e9a3d2c274850704ae0f4c0824071a25e4ae400283fd00e101ce0a08073000a54e427085ed10aa1ed430e80fd0c4901ceae2912f00e644ac22c912080e703d42fd95c501524ea421184e9223e09fc894875d0c060e3427d84750b62229a038c353058a135a02fc2330a4208c202dc12d071d00be03e82d880271f9c0c280f30025006e00d81a32ccd005601380150692013a00ac27700be009c01780bf0cf20052017c071005e009c02f851900e619e402d407180be009c0848679021d00be01782772c7a017c0138def00e20424588810f16862c7c1a18795123e23cc203833d1f162bca038cdef00be009c01f802f04ee01c41a88103017e00541478d45123e23cc203833b1f163302038d63d00be009c05c807119f603bc108800725f61f2c43491751f0634442be8876820737bc01781070442009c28f81970205041e013827706a2017c109834107ba21343e882ed11e6041c05b800708da161c3f9402f80be001c01740ef817239b4038402f84ee009c017952500be00fc03a963d004e06040d880ef11420ce408c40ef8362017cb1e802702122ca4588810f163e099c2e483390ea203bc1ac41b1ac7a009c0e781091622043c58f81b10b91073e02f803f2c7a009c0e781198a3e04620e7d63d004e06c619c81570ea1060602f807504ee58f401380bf002a34745a18d450b9201e419c88a102af234c13540ef804e04bcb3340cb86021a6a02fd63d00bd02160ad88c10831017e065802705ce0c7402f80d10109017e1d982210b0e0aac2db94750192017a042c027010903461d987a306b60aa474682ce810b0b6c04282cd021e147c08140858212147c04240cb804e0b9c18e80cb277653741ec8283049a34140d8815703aa0a540e740cb804e01c405c82e7063a33ec068854d0b0e15f46828d1107a245d4653886b0496221c03593770195034601382e7063a4f1c3b287a305b65abc06580d11a0a0f44653834d297d03461df8783004e01c467d80d10172199c5888211044203bc6889175086e1c840c4886b10da06041f388870dc6329c29a92b11a1d03be3b292a303264fc40778ce52596105c53943d9804e2c441ec95670a3e0b6a0d8c1b105cd0f6601382e70afa06c60d892c087a3009c5888161078202e403884a104220b9c67d866701a20f442be8d11086e374c0c489ad01950f4601380b919f6199c17381a1278e1e0c3b287a325465abc16d80cb0dca155c6888b8d27e2111414c43c98ece08921e2c00d075700ac1bbc65f007d0dc6787847b1e150dbe3a6874f0e961b64363836f07e64e2414c436f804e21940c58f18836332d40d84097996a1d3c14c40298052025a03ec02900f9034e01480d286db00a4295412d805204b20f7c02903dd018e014806286c700a422a41cb8052072a04cc02901310ace01482b283c300a40f0408580520212015c02900550436014810c849300a4124435f805210b21aac02908490d46014857a8693)))) (q (q (ReplayFast.packedGroup 6 0x4b60108c530252041c627812bab5e020a094c021012e02ac627402180421b3c62a402182a204ac62781f1094608642b4865f004207bc1d381288257590c04b8c5502562d74ab480fb15a207c4623821703de054432f84a10ade04b461c833b12ca5ae4423875b1162209a096c361010504ae62381511c5a07c208bc0d31929045636780aa821f147407d40ab8db602aa083c0d3020d042e06980d9020f148457140d9ac06020a069c0d901a6038206cc08301ae225406c8c630446057c25182190b5614544cb8a95222e329431b40f185ba59e412282510809036606c84a301e208642b4820681e7225404140f181ae16ac04188950625035e06b8b6d0a422a82071c3f104e5035e2b682190106127c05d864b15d2224c43380d701c60b3432f847307fa03c41118c53072e0a641438ae106ae3cf418582bb0a3a380c08540f18a422b4c041835715a23cf41d3829704d20c2c21c40d781ae038e0af80d98a42075a06bc49f0ada086410340d38a42000a063cb651bde2d82050c4a3041d026610c82150005024e5718e2d1541020e0418bcd012e2f4c00f83aa810704ec015801f007e1b3c32f8bd280db3bf4983406980d63cec13289cd17dd0176029805b80b60c1402e405b8c861b3c006803f00b60d3a02ec42b151e0a6202dc643001a2282014c083074e024c3218083007610842fc8427076a09ac0ef80292a32083402d829b07ee11c4142835f056a09ec36483cf009e0b341a5405b884e024c014820d007609ac12684212a32020c18283b50c86077c1d9839b0c6217e405b804d052a0a94ae2819b1ae20e0402d802f0ec604144288ae90b59016e01d80930c8610843f6806d242a0d1c598805a805300ec2138083060a0bec1da80930c86077c13583b3084217e40e5805d0536013415295c5034e01a404c82bf00da023c01482330b56114a04cc02f04860d7a02ec083060a00ec21381cb012609ac12083b507660e6c3218383084209d414a858d07ee09f41af802f1f16034c050805d0f062284001809906965c6499480c681a7041c069807d0395034e17c84f10485017613c835f00ba092c11982e7066607bc0a184cc813357b400140938bf2024c06c82ff003e001a049c0d90bf2109c01d808300f20a541fb823d0126034c0fd80f3000d024e1d38fb68107035c150803b084217e4213804d2b8a0a6420f809312de208ca9281df09ea1b240a481a71b120b5c04181cb11d6026206ec2a31d1d035e32180d8811f05fc04740c7855e3b4415880cf0cd2045a05ec00315ce0b340b740b586f62aea00ac2c700d60c44166803f0cbe0052051c315007d008e3c384a10cbe15d4011406b81462fe405a8abd00d6147ca928bf2816b028c5fc809717fe00ac035878d036a2d2c10583270cbe08745678be5050235a45fb871b141e079c1c18bf12582073416e81a481472af4290806a811b1c740fe406b80f201ac3678bfe80d703a41d5402387ae22ec46d93de8007000c096810e800707d406b80dd093a01ac0518139018e000c01187370cbe02346a7859307620e0c7ca818f290e02d405e40d7812e043c99d808d83ea197c0638003004601ac051808d0716071ca05823302560452063c003004601ac05185550ac2037404b810e817b000c011871b00d607d43c980a31c3614c444884a5026602f468580c4817b1b9437180c725ba035a001c0bd2676000c0fa849d01b902f6096810f00d6028c05e8233011a4acc42388b1071607d432f85750e8d000e0fa812d021e02f4071806b0146000c06e80f1011a0e2c0a040f1874e078c07841418cbe4f72001c0bd025a043c0a081f500d6028c198820f031e0e5c399819d06fe0df440f88990ada1e1c0718669136a031c0788d3d06ae03143728003029e1ce4a26861d1ecd053e096810f00d6028c32481f4828301ac051808d04661fa2096c09701ba1b6c10086cf0a36031205ec0bd021e0ed46b4818f025a02343cf83e5027f097c4ca412d80d6028c04b813901ba15ac0fa875711261f946b340bd83ea02f406e878700d6028c09685a71bde080408a86671ad2063c1c48b9d027e23440628837056e1b9499286e1018e0b540b88337049603c2096c0bd01ba04b42bc81411ad2063a0a0c00f027f01ac0518389040207d45ce88db0fce1e1c32f85751b3209d4b21808d08b636f2096c1f50cbe01ac051857524fa01ac05181f50686197c2ba812b8cfa03b40fa878700d6028c9dd940f04ea36640c740bd83ea12740358331014635a44df818e816b19a4071406b80d6009c087406b80d6037405a935f018a02f428d8200817b02d41d780b502b204ac9af80c500d6037405e8d35018d04ae38d871d0046063c2c08398817b1b941e0856903ea197c24e87931b2e37540ed88d711a220a409995410cce19a4120811529ba038a05ac06b01ba15a40fa865f011a02f40a088931162249c0c7812d0daa0802035c3b303ea025c087865f2c7a05043d19569040204fc2b7812b025a1bbc0c792b50e3a2e7401188db11a201ac0c48843106e12941b9950f1c460dd413a84350592055405a414183ea197c06287870766050406e80bd029e127444b875b0e361c7445b86950046063c7be823282830504a928200829f07d432f80dd078e12746cb414d80c208842c381d508362de20a0c1f50cbe1e1c095812d2b82) (q (ReplayFast.packedGroup 6 0x2e0418013001602341ca81e28017002c022802118c5011602c80128043002c56980eb001608a4009809718ca008462d85a71bde31740dc8c568043002c56986d51f1d004e0058013008a0e0c030813504521e4c04980d907720082049c6cf00260284022402187462d7c923802080c302341ca80458026020c02280d302ce002c009804501a6026c56940458026002c022811518c9011604181670026042c07340138106002c62f808d072e059c073829905122b741ab82971a6631040f4833f005a248c071400b8016011400980ab15b9002e022800b079a025c0588061000608cc571821701262a84110858702b2158c0be8adb00422bec32f855d070e50ea049c0450006002c04b81a1012502c6022801315c1018607d8511008a002c00180b115b201846f785c915a901861e6804500060184009800b01060ce431b813d15b615641ed838701e102c60228003012e0352030c09715c601160228061012e04dc0058013192a1afc6378def0a32320a030c01301ce011406b851f0db603ea022c01301560114098800b01ce0edc42588b7108e22c41e68231094238b435f865f16d231a428c8ef5076631f43ad84130a3e03ec0ac8061137a32142ae8dd4808b002c0228e2d01c2004c058952516d902c607b80e1001601141db88471162031c2c38159076602c407940c780161afc28c80c681ef038408380f7021e169c2b1851916c9043ea928b66820f002c716804481c3002c0228e2d01f6038428f80f780160114166821300260f340418b6d191208841d981930afa1a6c9548eb10182251c181820304e204f4250865f0c3a18dc45e40e1801601141668013079a147c5b680e10c6e246442588b70a2632046f7916918d90386009800b059a020c1a680e1190203dc078c0f1004103de2ed854081c3020c1a6800b059a57a496f802105aa0e1c41c830e808b004c070804501d7147c07d4045802603841a0800b01d6259442388b1008a03dc0e3816a81ef002c11085870ac605640b6817d01e7157432f8927004103ae00980e106820f34109800b0cbe03ac19982210b0e158c0ac816d02fa157438d8f79004103ae005865f002603841a085750fba1c6c022c5190089039e0558c8c81af036464740ab8156036206ac0930015011607585a702d9004e36a800b01aa0b3410b80fb0026128c0228565040d011636780f300270354367800b00262b7413b809280270354041864300160d6c00983fb0dc2011419d8161123200b44248829284609c2022c08306b6190c720836101f6144c61f401381060d6c07d801301ae050c0228b69067631043788f3703460a8206bc0fb01ae144c63e40d78106004c3678c8f06b6035c19d8c4103ca4b7c01082fd0391035e321835b0da600b43f6827105fa1de471440d580b204c4001809b8a3a041a02cc08306c21e8c321835b10b2407a009c00b0f2a0e0c04d80fb0d9e004c09b83b3073605ac01081850e3a3b54001401387661b3c1c1805901aa1b3c00940d5813603ec1c1800b01aa4cdc2b2851d0d9e2b8a06ac0d5022a04da06ac73701430e6c050409b87061b3c04d80a101aa0e840059337059a15a447a8b6e81ab0e0c367809b0142002c09b83a10c9205aa04dc3830d9e002c04180132ad20d8402c813702d605a42ba80d502da15e404d40d58aea002c32f871b0fba0cec001409b8c86000c19d835b01cd01660058217059a128402c8b6f0cbe45bc24c405980161e541669719109a12848b789b68027002c64781311c5a0ecc5b4400b8016016404b8115028d002e00581270766075c00581270026026cab4815f02b2053407b409b83ae026c07d851f02bd026e041835b0026020c04d916d0249026e0eb833b0106190c016811b1992023a009c1d7028e043c36a80d28017075c04d80d7024a0cec0058147093e0352005c01303ae035c092833b2b3621140b0809b042e0ef4041835b02be147c07d800b01ef14640d4400b8136169c6f7800b0386061c116401383ae035c092833b2b3621340b0838b0136085c009811701f5004e08d809b099e05e4047801302a20e6c27a8cf281af04ac094838b03ae026c04180d700ea03dcb9d827302be00a40ca851f0682438442681990fce2704010412b869a020a06bc0d7028e075c041834d0106046c1a0916d02bd035e0d087370136020c050872d01ad04a61c5809b02521a840a34129810604a41b0815e8253075c28f80fb068214640d485a702e21bec28489a30015045e2b7838b017606dcacd40a181b2028436a80f3821e2b8a050c0210e3a0234050809b026a02641c381fc8143036404682a70042028411480f3020f1b5407d40f3870e1c742b28219093e192c44988b10e850286010808d014203ec2b280f30a3a2b4a079c387266d028636a80d8811b008404680a081b3041c08b40a181b22b8c05080f302562b72050c1d70006590c9af8add01422a8206cc09715ba0f54079408d811a04a406c812b191d04a60798d3d010503ce08580ab022d02360798021025604a438e8083072202345b480d302ce0e0c0fe408d804204ac094808d043a04c2046c389011904a6041809b028e034c1ae8823024e127ca0e40218042314c0948107189e04b45ae963d0042314c0948107189e2b440a881f1188e1afc6248def189904b60f88151025231540968e2d188d) (ReplayFast.packedGroup 6 0x5ec7dc4021807e0066230804e802b0f8497f400180020c0c0008053001209b446983050615000600c8049002a002454d8339011600840008301004e03040154031804e00aeae282f703be3d2c00b4021828a005200cc00901160054029854f0ff21ed4365835704c62a6c19c80190042000418081a10196549420b8299196a047c49d8371010a361c96c836329ba138428f82f30009008600a826305420a6c1cd806c80330024045801500a6153c3fc87b50ffe203c1318339028a000418081a1082e030408f801929ba0ba417285dd06e242fc0028e0d007220c200cc00906ae2a6c14c808b01220a7c189893b037e366c00c401580a6005401080490cba1b5400480ff000d008603a811b00a60054004808b0122228c01783eb085200849c3807d000a03d415a802b035d008603a811b00a600542a787ff0ff21ed4004808b0122228c017880f0d960fac6f7803100860ffc07a80208063002400280732bc2052c01f91bb0e123002017c3cb294a216471880d1050a0c9414d402b83660f4a010c2f11b1614440bb401580a6002404880150cba1b5407e8064802b005441182f4802b014c4518429002a0024048807502360084209802f000a0cb407a805f056a0f4c0d74021801201944dd401580a61b4c36a86ff0012024400a802105ca00aa010d5910c320b3c21e8f6d10ba03b42e6401580a61b4c36a9591294a002469e86cf0dfe024403a811b002a0084015c00501de01c2010c2d72e62097424e84a100fd005636186d300121b542a787ff101e3db41fc93350b12174c0f582fb073a4e4416b85970492005200dc27906ce04144288763048e0ad200ac799000a010c2cb84cf0bda331a006c007085d0026004800d00560ddc01e400980121a5c00a40098062006c0048b5526be0024018801b16aa34d400d80150042002401e803116aa194c60980792226087c07c802b0f0e086c0ac82c306320114a439527001602dc998404581be0c645ee816117d239dc6ea86e500561e1c46b88d110520adcaa086690cce090400594dd180d00f6010803c80630084018803d803630c400482ef002900c601587870cbe002400d801504360b0c0188533001608741d59487001a1a5c5f440318056197c07c83b1033e521c005801f13a9006e0049357074e002600d800904ee00f200dc045007a003400a806b04260084015801b27c2213402c806b002a084c01e800d0036011401580df094208d200dc01b008a00f4006801500d6084c010802b07062d24140803100c20e2c5a384a10cbe0cec0b096b92d8e271c3af8849169a20a48bb4061870600f40108b4900360a040188d69008a01ac0158bef0b920734606401b808a00f4006802b00d61e54010800b019e01845a483c516b602ec25083a926ce2fbc3e5932700350186022800b007a003400a806b0426008401593e1109a212c45b802b139601665ad802b01be12844db4045807a008400680a2807b016402280210186005403580790682084c03080690642233442388b10642030c015831501be267414e8d69007901a6030804500b20084061801500d601e41a08213135a0c5418f835501be3dd2030c059008a0084061801500d601e41a0821300565b1c42388b100c20c5406f8927135a067a030c06b0682084c01596c7108e22c40618321037a037c0e38a4d007a35a40cf4059808a008400f80a2808b00540358079001200ac1db884b116e01640308587008a01a44e5800a80d3016400480610b0e01142a68079002a01ac01583b7108e22c416682130942197c49384990706032428f8be680c300247a68059802a0084035800900f2018401583b7109a0b3403480df09421afc4db8059181901a600a802100d6002403c80611c5a00aa030c02b059a084c5ad80df09421afc32f8b4d093201666f785190b5d011603c80150042147c60c401b8736006c018c2dd0d7607cc1bc400980620b0c00a806b042600ac01080df0eae22449938045068203a49e9838300122d241908299003709d4140935500150026161801500d6084c01881a101be0084022834101d24f4c01580590012002c03c833b0672018400d806880c3037c015839f2d5e2f8c38c867480b300540358021042600c4022834101d2028a022c02b01be1d5c44e884f058601ac48c96c70246007c19089ad063d00c6010802b06320a3401f4021812e123a00ac02b0006008456384a3002a004c0188a9f290e2aec1078acd027e34ea018c015002600ac0018021158e128c04c9487004e2aec566871d069e365a00ac0150d9e0a440184015808a0a44035802b0006008456384a301be239419c8015119e2a7c1c58385016a2b32022c29100d600ac0018021158e128c06f93d2804300849ab8291012e00c61a7803e8043025c1c1802100d60a440018217159a00ac1a780df09421262010c097159a000c01583ad072e2a7c10e8aba8027004c0058021158e00c401580030a5e009c54f40318042007c0158013158e02640058669132e2b32010c00b0026580c01081ad074e000c24f809902120a6444a8f3d06ae05940538365137e09cc1f1812f04561b7431881e901b5008600182cb007e027c32f852f112a2ad2009c7ab1352000c3d59643012e002c00f802b069e2b3403c866909423bd4a098787116a2a7c45883ad020216dc56297450061))) (q (ReplayFast.packedGroup 6 0x1c35a8a28800f0c1c03786b5001d000e1828001000a017401483b307360ed400385f700de0a44034808704d6008405e80032b9a01cc08940038dca000c13c80010bee001402e8029099e1b2402c80cd004e002c42882b5020a1d8c0fb87870cce0462005c7ed0096015409096ca800f0014000802905f6010c01a803f009a02e40244005807600060008007000a208a003c00d0016001c0008d3d0daa0252006c0070016011c00083a7001a0fac00489a912861d9c0a9811c801b0d5c0124007800a00041d383eb000e002c18386b515ee0a641f284eb004a1d9c08190291b1d002e00282730011001e00083a7000a002c0038299001a00940458091060e0f4c054902900f900360028273000a001c005801f05a60032005c00500020e9c03b807100a21b2436e80590011001600280018002005c00584db060a004400386d527560294150400b8032001c00a829900020f4c18386d300121b0cb9d8943011640a400582df00f900660088000802b000418086d5000e0ecc1cd80170d9e00b436586d300125cec36182fb002a006400d818b0b2e018200dc00100125cec048808b005e001a00cc29b00160374983401780021b54004973b01221972007c069001500060008339002e0074007806900ca0cfc03582fd25be01e2007c00100ae007438480170672001c120800904e601d401f84db11a6008cb1f96c30036010c00c830925be33c4007834b10421ed43128c010c59006600c803e8047000419c801d001209cc0a98305128500760008017067200241398075003a01a4032817b0e1200aa00ec339000e090401f805700921c240bd8b0f1b160314334868909a1005e0008017000200fc02b800900da006603382b4802f0024036805f05690006000802c800f09b400440018606001c17b8301028a0a64743843322aa02cc000400785ee0c040a280070dba1b2414c8009002e0f4c011808b0122250c01c807b00c6013c25c83e8802f0f4c14c86c90dba001c2018d7709d2107c6c48f4b002e007477f826f003201641f68078804710bc00cc26f0f36002a003c035000e097cb3e40078606001c365804d009200640d082f70082010a00cc007009a006401f82f7060211ac022803d0112267c0114019806a0c0c01f8049006600940458091060205141e9803100320132018c031083d00e60ea8466806700fc02b85eb007200cc2678179000e01341ff8d29272500b6016807f03a5004e1518012803f0a8c00f400180020d4a005c471001501fe00081fe80fb0a8c74c407b85460c4a03cc2a3029501de50b800a80e7000479440719b9a002a037c00100dd01b6ae9800a80d70a8c12c4069854608ca032c2a304450186000911880bf0004a38405b800253ca02cc8eb0015015e00090f480ab000487f40518572002a027c2850015013600090ea809700048834049800241ba022c00121e5010e00090e4807b0004874403980023f0a01ac00121cd00ae000907a804f03b400540218496002a00dc00121e1005600090fb223a027483e401186b60022002c35700110006004802b000209ac00a8011004e0ecc1d3839b076a00ac000827300ba00a41358005057e004400d92df0496052c0108fcc804f00dc18340158002009c01480050029008e2ca80970b1d00160158005004600d4000826b006f012c21d40358542008e1828005806a00ac0088001060e08e43ff87db0f8a0014047803d01020ed401187eb099e209435982732e765eba011c01100560c1c0028001076a00f401c90d3216e044476f86b3099e016cbd74005800a00ac04780030be600d400882390ffe1f143ed83070706020402a805700ee1fac10580bb0ae20e9c1cd83b5015a0ef437b818504562c0c1668022804f00ac0008272800b00ac000800507fa009c230846b217e43248638e750bee431402e80be804f0ff401b40058be600f40158001004e00143f0908e807b00ac000802904e500e601580010e1500de30e8432805700ec0008433060600a40088001006e00e48028fd91f8217bc0a295c5060207748018875005500e62f98037000200440a283012b8a074401e80391fae3efc20f8e870342070201bc02900220514021803723d6434c28784df2b8a4a0a01bc043028a00d411c87f90f6a1ffc3e287db0fee1ec42f787ef006e05e44c88e9b0fd500de01b803504721fec40e8029000242f438b82a32196056c4084043828a00a4008804306025714508803d807a0a62021c145009a00d4014800106b60d5c18095c50bf6001c34583d3045e1cdc0ef841f1d0e3624102871705c2052a01ec5fb054a4ea403d8d89040900e6008800108b23eec7ea81ab0057137c799401180120044014800105ee09ca008c00905ee00ac00882fb000209ac12786b50bee3a340b9402b8012000413790f904e5004617b8009002200ac00081568057000413982fb0bee09ac307801100a200e401580af053100e61958329044a0e4c060828a8023002417d800104e60bf435a8011074a4bdcbd78013099e3b7c0134011800209cc135860f0d6a17dc0b982fb007209840728011003a3ec411b403980020c8c16e82fd04e609ac30786b50bee05cc17d83d305321ae4a2b8a8f1d1e07e401c80972f5e133c76f8027046627b418b403984761b6c19790b1021900ae13080db003a171a013d33d057e) (q (ReplayFast.packedGroup 1 0xe9c79e83e3053204bc0f686c900b24e24009806f09e6016a001c00100a6000c00282a1001209ac01b8005000217dc004826b0c62000c14c8029060e) (ReplayFast.packedGroup 0 0x100a6000400486310006001469d85f70052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38461 : (runProg 6 (evenMask 217) (s38461,get4 s38461 0) p38461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z6870,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z4746 u76 76),Z7649,(R u79 Z754 79)⟩,⟨(R u100 Z1752 100),(R Z5285 u20 20),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2596 49),Z6090,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3729,Z7060,(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1051 86),Z4887,(R Z7840 u118 118),(R u86 Z1051 86)⟩,⟨Z2016,Z5497,Z2016,Z2016⟩,⟨Z2859,(R Z6238 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z373,Z4028,(R (R Z7231 u82 82) u104 104),Z373⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5000 u76 76),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2230,Z5735,Z2230,Z2230⟩,⟨(R u44 Z3079 44),Z6478,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z586,Z4428,(R Z7451 u118 118),Z586⟩,⟨Z1499,Z5136,Z1499,Z1499⟩,⟨Z2381,Z5872,Z2381,Z2381⟩,⟨(R u127 Z3263 127),(R Z6644 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3555,Z6922,(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R Z4771 u20 20),(R Z7685 u118 118),(R u79 Z788 79)⟩,⟨(R u100 Z1847 100),(R Z5301 u20 20),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6128,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z218,Z3769,Z7114,Z218⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4906 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u38 Z2046 38),Z5601,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6278,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4092 u76 76),(R (R Z7265 u82 82) u104 104),(R u1 Z408 1)⟩,⟨Z1369,(R Z5036 u76 76),Z1369,Z1369⟩,⟨(R u44 Z2261 44),Z5819,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3140 63),Z6539,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4532,(R Z7509 u88 88),Z671⟩,⟨(R u86 Z1534 86),Z5174,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5960,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z6713,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R Z6980 u118 118),(R u1 Z44 1)⟩,⟨Z917,Z4807,(R Z7730 u118 118),Z917⟩,⟨(R Z1918 u102 102),Z5439,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2692 100),Z6159,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u86 Z281 86),Z3858,Z7148,(R u86 Z281 86)⟩,⟨(R Z1179 u88 88),(R (R Z4930 u20 20) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2122,Z5652,Z2122,Z2122⟩,⟨(R u122 Z2994 122),(R Z6368 u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z459,(R Z4120 u76 76),(R (R Z7313 u88 88) u104 104),Z459⟩,⟨Z1413,(R Z5055 u76 76),Z1413,Z1413⟩,⟨Z2339,Z5835,Z2339,Z2339⟩,⟨(R Z3199 u58 58),Z6570,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z711,Z4646,(R (R Z7532 u88 88) u104 104),Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5192,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z6000,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z6746 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R Z7018 u104 104),(R u65 Z115 65)⟩,⟨Z969,Z4852,(R (R Z7780 u104 104) u118 118),Z969⟩,⟨(R u38 Z1936 38),Z5461,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2775 u22 22),(R Z6198 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R (R Z7195 u82 82) u104 104),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),(R Z4964 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2151 44),Z5699,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),(R Z4242 u20 20),(R Z7368 u118 118),(R u15 Z518 15)⟩,⟨Z1447,Z5094,Z1447,Z1447⟩,⟨Z2358,Z5852,Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z6608,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4708,(R Z7571 u104 104),(R u15 Z732 15)⟩,⟨Z1648,(R Z5245 u20 20),Z1648,Z1648⟩,⟨(R u113 Z2537 113),(R Z6046 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3446,(R Z6827 u118 118),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z6889,(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R Z4750 u76 76),Z7656,(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),(R Z5289 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6096 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3738,(R Z7075 u104 104),(R u100 Z174 100)⟩,⟨(R u86 Z1058 86),Z4891,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2025 u104 104),Z5501,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2871,Z6246,Z2871,Z2871⟩⟩,⟨⟨Z377,Z4042,(R Z7238 u82 82),Z377⟩,⟨Z1341,(R Z5006 u76 76),Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z5739,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3091 44),(R Z6486 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4464,(R (R Z7472 u104 104) u118 118),(R u15 Z634 15)⟩,⟨Z1510,Z5145,Z1510,Z1510⟩,⟨Z2390,Z5891,Z2390,Z2390⟩,⟨(R u63 Z3267 63),Z6660,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z6951 u88 88),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R Z4777 u20 20),Z7693,(R Z810 u76 76)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5305 u20 20),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2678,Z6134,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3794,Z7124,(R u65 Z227 65)⟩,⟨Z1133,(R Z4913 u76 76),Z1133,Z1133⟩,⟨Z2086,Z5628,Z2086,Z2086⟩,⟨(R u49 Z2927 49),(R Z6286 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4098 u76 76),(R (R Z7272 u82 82) u104 104),(R u1 Z423 1)⟩,⟨Z1381,(R Z5041 u76 76),Z1381,Z1381⟩,⟨Z2300,Z5823,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6543 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,Z4542,(R Z7514 u88 88),Z689⟩,⟨(R u90 Z1538 90),Z5178,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5968,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),Z6721,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z6990 u118 118),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),Z4811,Z7745,(R Z941 u20 20)⟩,⟨Z1923,Z5446,Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R Z6170 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3863,(R Z7155 u104 104),(R u86 Z290 86)⟩,⟨Z1191,(R (R Z4934 u20 20) u76 76),Z1191,Z1191⟩,⟨Z2133,Z5658,Z2133,Z2133⟩,⟨(R u122 (R u90 Z3001 90) 122),(R Z6378 u88 88),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R Z483 u26 26),Z4148,(R Z7336 u104 104),(R Z483 u26 26)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5061 u20 20),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2345,Z5839,Z2345,Z2345⟩,⟨(R Z3203 u58 58),(R Z6576 u104 104),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z716,Z4662,(R Z7542 u88 88),Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5215 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),Z6014,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3370,(R Z6794 u88 88),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,Z7031,(R u65 Z126 65)⟩,⟨Z1016,Z4856,(R Z7799 u104 104),Z1016⟩,⟨(R u38 Z1940 38),Z5484,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2815 63),(R (R Z6206 u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,(R (R Z7204 u82 82) u88 88),(R u79 Z343 79)⟩,⟨Z1273,(R Z4983 u76 76),Z1273,Z1273⟩,⟨(R u122 Z2170 122),Z5705,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3037 63),Z6453,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4318,(R Z7379 u104 104),(R u79 Z550 79)⟩,⟨Z1455,Z5098,Z1455,Z1455⟩,⟨(R u38 Z2362 38),Z5856,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3250 127),Z6620,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4720,Z7594,(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),(R Z5254 u20 20),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2541,Z6063,Z2541,Z2541⟩,⟨Z3458,Z6835,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R (R Z6903 u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4757,(R Z7665 u118 118),(R u15 Z763 15)⟩,⟨Z1791,(R Z5293 u20 20),Z1791,Z1791⟩,⟨(R u113 Z2632 113),Z6108,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3758,(R Z7087 u88 88),(R u100 Z183 100)⟩,⟨Z1065,Z4896,Z1065,Z1065⟩,⟨(R u38 Z2032 38),Z5506,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2880,Z6256,Z2880,Z2880⟩⟩,⟨⟨Z390,(R (R Z4054 u20 20) u76 76),(R (R Z7246 u82 82) u118 118),Z390⟩,⟨Z1349,(R Z5011 u76 76),Z1349,Z1349⟩,⟨(R u44 Z2245 44),Z5746,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u122 Z3108 122),Z6496,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4492,(R (R Z7499 u88 88) u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5166,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2397,Z5915,Z2397,Z2397⟩,⟨(R u63 Z3271 63),(R Z6667 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R (R Z6957 u88 88) u118 118),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4781 u20 20),(R Z7705 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5309 u20 20),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u100 Z2683 100),(R Z6142 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,Z7131,(R u65 Z238 65)⟩,⟨Z1151,(R Z4918 u76 76),Z1151,Z1151⟩,⟨Z2108,Z5635,Z2108,Z2108⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6314,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4106 u76 76),(R Z7279 u82 82),(R u65 Z440 65)⟩,⟨Z1389,(R Z5045 u76 76),Z1389,Z1389⟩,⟨Z2318,Z5827,Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6548,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,Z4551,(R Z7519 u88 88),Z693⟩,⟨Z1542,Z5182,Z1542,Z1542⟩,⟨Z2496,Z5982,Z2496,Z2496⟩,⟨Z3318,(R Z6729 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3620,Z6998,(R Z87 u82 82)⟩,⟨Z951,Z4834,(R Z7751 u104 104),Z951⟩,⟨(R u38 Z1928 38),Z5451,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2739 113),(R Z6182 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,(R Z7168 u118 118),(R u15 Z309 15)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z4954 u76 76),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u44 Z2137 44),Z5662,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 Z3005 122),Z6410,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z492,Z4176,Z7354,Z492⟩,⟨Z1425,(R Z5067 u20 20),Z1425,Z1425⟩,⟨(R u38 Z2350 38),Z5843,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3227 u118 118),Z6587,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z720,Z4680,(R (R Z7549 u88 88) u104 104),Z720⟩,⟨Z1621,(R Z5220 u20 20),Z1621,Z1621⟩,⟨(R u113 Z2529 113),(R Z6024 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R Z6802 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R Z7041 u82 82),(R u65 Z130 65)⟩,⟨(R Z1020 u82 82),Z4877,(R Z7813 u118 118),(R Z1020 u82 82)⟩,⟨(R u38 Z1944 38),Z5488,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2840 127),(R Z6212 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,(R Z3982 u20 20),(R (R Z7209 u82 82) u88 88),Z353⟩,⟨Z1287,(R Z4989 u76 76),Z1287,Z1287⟩,⟨Z2180,Z5726,Z2180,Z2180⟩,⟨(R u127 Z3051 127),Z6458,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4338,(R Z7395 u118 118),(R u79 Z557 79)⟩,⟨Z1470,Z5116,Z1470,Z1470⟩,⟨(R u38 Z2366 38),Z5860,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3254 127),(R Z6630 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4734 u20 20) u76 76),(R Z7636 u104 104),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5260 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6069,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,Z6844,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R (R Z6910 u82 82) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4765,(R (R Z7671 u104 104) u118 118),(R u15 Z767 15)⟩,⟨(R u100 Z1799 100),(R Z5297 u20 20),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2636 113),Z6122,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R (R Z7093 u88 88) u118 118),(R u1 Z200 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z4901,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2039,Z5591,Z2039,Z2039⟩,⟨Z2885,(R Z6266 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4072 u76 76),(R Z7253 u82 82),(R (R Z403 u88 88) u104 104)⟩,⟨Z1356,(R Z5032 u76 76),Z1356,Z1356⟩,⟨(R u44 Z2252 44),Z5750,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3124,(R Z6527 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),Z4524,(R Z7504 u88 88),(R u79 Z658 79)⟩,⟨Z1529,Z5170,Z1529,Z1529⟩,⟨Z2401,Z5954,Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z6696 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z6974,(R u1 Z40 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4801,(R (R Z7716 u104 104) u118 118),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1886,Z5431,Z1886,Z1886⟩,⟨Z2688,Z6154,Z2688,Z2688⟩⟩,⟨⟨Z249,Z3830,Z7137,Z249⟩,⟨Z1167,(R (R Z4924 u20 20) u76 76),Z1167,Z1167⟩,⟨Z2113,Z5647,Z2113,Z2113⟩,⟨(R u113 Z2953 113),(R Z6358 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4112 u76 76),(R (R Z7290 u82 82) u118 118),(R u65 Z449 65)⟩,⟨Z1394,(R Z5051 u76 76),Z1394,Z1394⟩,⟨Z2327,Z5831,Z2327,Z2327⟩,⟨Z3186,Z6559,Z3186,Z3186⟩⟩,⟨⟨Z697,Z4634,(R Z7527 u88 88),Z697⟩,⟨(R u86 Z1546 86),Z5188,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2504 u104 104),Z5992,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3325,Z6738,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7012,(R u1 Z91 1)⟩,⟨Z964,Z4846,(R Z7764 u118 118),Z964⟩,⟨(R u38 Z1932 38),Z5457,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2750 u118 118),(R Z6190 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3877,(R (R Z7181 u82 82) u104 104),(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R Z4960 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2143,Z5690,Z2143,Z2143⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6416,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4204 u20 20),Z7359,(R u90 Z504 90)⟩,⟨(R u90 Z1433 90),(R Z5071 u20 20),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2354,Z5848,Z2354,Z2354⟩,⟨(R u63 Z3237 63),(R Z6602 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4688,(R Z7561 u88 88),(R u15 Z726 15)⟩,⟨Z1629,(R Z5239 u20 20),Z1629,Z1629⟩,⟨(R u113 Z2533 113),(R Z6034 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z6816 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z152,Z3704,(R Z7049 u82 82),Z152⟩,⟨(R Z1044 u22 22),Z4881,(R (R Z7821 u104 104) u118 118),(R Z1044 u22 22)⟩,⟨Z1998,Z5492,Z1998,Z1998⟩,⟨(R u127 Z2849 127),(R Z6223 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z366,Z4002,(R Z7224 u82 82),Z366⟩,⟨(R u90 Z1320 90),(R Z4996 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6467 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4360,(R Z7432 u118 118),(R u44 Z580 44)⟩,⟨Z1494,Z5127,Z1494,Z1494⟩,⟨Z2375,Z5865,Z2375,Z2375⟩,⟨(R u127 Z3258 127),(R Z6639 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4740 u76 76),Z7644,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5264 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6076 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,(R Z6863 u104 104),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z6879 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z4747 u76 76),(R Z7650 u118 118),(R u79 Z755 79)⟩,⟨(R u100 Z1753 100),(R Z5286 u20 20),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2597 49),Z6092,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3730,(R Z7061 u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R u86 Z1052 86),Z4888,(R Z7849 u118 118),(R u86 Z1052 86)⟩,⟨Z2019,Z5498,Z2019,Z2019⟩,⟨Z2860,(R Z6240 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z374,Z4034,(R Z7234 u82 82),Z374⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5001 u76 76),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2235,Z5736,Z2235,Z2235⟩,⟨Z3080,Z6479,Z3080,Z3080⟩⟩,⟨⟨Z618,Z4438,Z7453,Z618⟩,⟨Z1500,Z5140,Z1500,Z1500⟩,⟨Z2384,Z5879,Z2384,Z2384⟩,⟨Z3264,(R (R Z6647 u104 104) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3560,Z6936,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R Z4772 u20 20),Z7689,(R u79 Z792 79)⟩,⟨(R u100 Z1848 100),(R Z5302 u20 20),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6130,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R Z7116 u118 118),(R u65 Z221 65)⟩,⟨Z1129,(R Z4908 u76 76),Z1129,Z1129⟩,⟨Z2050,Z5604,Z2050,Z2050⟩,⟨(R (R Z2910 u88 88) u104 104),Z6280,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4093 u76 76),(R Z7268 u82 82),(R u1 Z411 1)⟩,⟨Z1371,(R Z5038 u76 76),Z1371,Z1371⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5820,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3151 127),Z6540,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z682,Z4536,(R (R Z7510 u88 88) u118 118),Z682⟩,⟨(R u86 Z1535 86),Z5175,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5962 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),(R Z6717 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z6982,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z4808,(R Z7734 u104 104),(R Z938 u20 20)⟩,⟨(R Z1919 u102 102),Z5440,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2693 100),(R Z6162 u118 118),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z284,Z3859,(R Z7150 u118 118),Z284⟩,⟨(R Z1180 u88 88),(R (R Z4931 u20 20) u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2125,Z5655,Z2125,Z2125⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z6370 u88 88),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨Z472,(R Z4124 u20 20),(R (R Z7318 u88 88) u118 118),Z472⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5056 u76 76),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2342,Z5836,Z2342,Z2342⟩,⟨(R Z3200 u58 58),Z6571,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z712,Z4652,(R Z7535 u88 88),Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5210 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6002 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R (R Z6750 u82 82) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R Z7019 u104 104),(R u65 Z116 65)⟩,⟨Z1004,Z4853,(R Z7792 u118 118),Z1004⟩,⟨(R u38 Z1937 38),Z5462,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2806,(R Z6200 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R (R Z7200 u82 82) u118 118),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),(R Z4965 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2167,Z5700,Z2167,Z2167⟩,⟨(R u63 Z3024 63),Z6435,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4246 u20 20),(R Z7370 u104 104),(R u15 Z519 15)⟩,⟨Z1452,Z5095,Z1452,Z1452⟩,⟨(R u38 Z2359 38),Z5853,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3247 63),Z6614,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4710,(R Z7581 u104 104),(R u15 Z734 15)⟩,⟨(R Z1653 u88 88),(R Z5246 u20 20),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2538 113),Z6050,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,Z6829,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z6890,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z4751 u20 20),(R Z7658 u118 118),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R Z5290 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6102 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3739,(R Z7080 u118 118),(R u100 Z177 100)⟩,⟨(R u86 Z1059 86),Z4892,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2027 u104 104),Z5503,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2872,Z6248,Z2872,Z2872⟩⟩,⟨⟨Z378,Z4044,(R (R Z7241 u82 82) u104 104),Z378⟩,⟨Z1343,(R Z5008 u76 76),Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z5740,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3093 u58 58),(R Z6487 u118 118),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z643,Z4470,(R Z7486 u118 118),Z643⟩,⟨Z1516,Z5146,Z1516,Z1516⟩,⟨Z2393,Z5903,Z2393,Z2393⟩,⟨(R u63 Z3268 63),Z6662,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R (R Z6952 u88 88) u104 104),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4778 u20 20),Z7694,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5306 u20 20),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u100 Z2679 100),Z6136,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z7126 u118 118),(R u65 Z232 65)⟩,⟨Z1141,(R Z4914 u76 76),Z1141,Z1141⟩,⟨Z2104,Z5630,Z2104,Z2104⟩,⟨(R u49 Z2930 49),(R Z6288 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),(R (R Z7274 u82 82) u104 104),(R u1 Z426 1)⟩,⟨Z1382,(R Z5042 u76 76),Z1382,Z1382⟩,⟨Z2303,Z5824,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z6544 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,Z4544,(R (R Z7515 u88 88) u104 104),Z690⟩,⟨(R u90 Z1539 90),Z5179,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2454,Z5970,Z2454,Z2454⟩,⟨(R u127 Z3300 127),(R Z6724 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,Z6993,(R u65 Z66 65)⟩,⟨Z948,Z4812,(R Z7746 u118 118),Z948⟩,⟨(R u38 Z1925 38),Z5447,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2707 49),(R Z6172 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3864,(R (R Z7156 u104 104) u118 118),(R Z295 u102 102)⟩,⟨Z1192,(R (R Z4935 u20 20) u76 76),Z1192,Z1192⟩,⟨Z2134,Z5659,Z2134,Z2134⟩,⟨(R u122 Z3002 122),(R Z6386 u88 88),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z484 u26 26),Z4158,(R Z7341 u118 118),(R Z484 u26 26)⟩,⟨(R u90 Z1421 90),(R Z5062 u20 20),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2347,Z5840,Z2347,Z2347⟩,⟨(R u122 Z3209 122),Z6578,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z717,Z4668,(R (R Z7544 u88 88) u118 118),Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5216 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),Z6018,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z6795 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R Z7032 u118 118),(R u65 Z127 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4857,(R Z7800 u104 104),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1941 38),Z5485,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2826 63),(R (R Z6207 u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,(R (R Z7205 u82 82) u88 88),(R u79 Z344 79)⟩,⟨Z1274,(R Z4984 u76 76),Z1274,Z1274⟩,⟨Z2171,Z5706,Z2171,Z2171⟩,⟨(R u127 Z3045 127),Z6454,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4322,(R (R Z7381 u104 104) u118 118),(R u79 Z551 79)⟩,⟨Z1456,Z5099,Z1456,Z1456⟩,⟨(R u38 Z2363 38),Z5857,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3251 127),(R Z6622 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4724,(R Z7630 u118 118),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),(R Z5255 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2542 49),Z6064,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R Z6837 u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z6905 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4760,(R Z7667 u104 104),(R u15 Z764 15)⟩,⟨(R u100 Z1796 100),(R Z5294 u20 20),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),Z6110,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3759,(R (R Z7088 u88 88) u104 104),(R u100 Z186 100)⟩,⟨Z1075,Z4898,Z1075,Z1075⟩,⟨(R u38 Z2033 38),Z5507,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2882,Z6258,Z2882,Z2882⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4056 u20 20) u76 76),(R Z7249 u82 82),(R Z400 u88 88)⟩,⟨Z1350,(R Z5029 u76 76),Z1350,Z1350⟩,⟨(R u44 Z2246 44),Z5747,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u122 Z3110 122),Z6500,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4498,(R Z7501 u88 88),(R u79 Z648 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5167,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2398 u102 102),Z5931,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3272 63),Z6690,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R Z6964 u104 104),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4782 u20 20),Z7708,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5310 u20 20),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2684,(R Z6143 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z239 65),Z3826,Z7133,(R u65 Z239 65)⟩,⟨Z1153,(R Z4919 u76 76),Z1153,Z1153⟩,⟨Z2109,Z5636,Z2109,Z2109⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6318,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4107 u76 76),(R Z7280 u82 82),(R u65 Z441 65)⟩,⟨Z1390,(R Z5046 u76 76),Z1390,Z1390⟩,⟨Z2319,Z5828,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6554,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,Z4552,(R (R Z7520 u88 88) u118 118),Z694⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5183,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5984,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3319,(R Z6731 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z6999 u118 118),Z88⟩,⟨Z952,Z4835,(R (R Z7752 u104 104) u118 118),Z952⟩,⟨(R u38 Z1929 38),Z5452,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2743 113),(R Z6184 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3874,(R Z7170 u118 118),(R u15 Z314 15)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z4955 u76 76),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u44 Z2138 44),Z5683,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6411,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u90 Z495 90),Z4184,(R Z7355 u104 104),(R u90 Z495 90)⟩,⟨Z1427,(R Z5068 u20 20),Z1427,Z1427⟩,⟨Z2351,Z5844,Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z6588,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z721,Z4682,(R (R (R Z7550 u88 88) u104 104) u118 118),Z721⟩,⟨Z1623,(R Z5221 u20 20),Z1623,Z1623⟩,⟨(R u113 Z2530 113),Z6030,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R (R Z6804 u88 88) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3697,(R Z7043 u82 82),Z139⟩,⟨(R (R Z1022 u82 82) u88 88),Z4878,(R Z7815 u118 118),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z1950 38),Z5489,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 Z2841 127),(R Z6218 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z354,Z3990,(R (R Z7211 u82 82) u88 88),Z354⟩,⟨(R u90 Z1315 90),(R Z4990 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u122 Z2181 122),Z5727,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3056 127),Z6460,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4350,(R (R Z7404 u88 88) u104 104),(R Z562 u76 76)⟩,⟨Z1471,Z5120,Z1471,Z1471⟩,⟨Z2367,Z5861,Z2367,Z2367⟩,⟨(R u127 Z3255 127),(R Z6631 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4736 u76 76),Z7639,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5261 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z6070,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R Z6846 u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R Z6913 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),Z4766,(R Z7676 u118 118),(R u15 Z768 15)⟩,⟨(R u100 Z1800 100),(R Z5298 u20 20),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2645,Z6123,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3763,Z7108,(R u1 Z201 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z4902,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2040,Z5595,Z2040,Z2040⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6268 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4076 u76 76),(R Z7254 u82 82),(R (R Z404 u88 88) u104 104)⟩,⟨Z1364,(R Z5033 u76 76),Z1364,Z1364⟩,⟨(R u44 Z2254 44),Z5751,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3127 63),Z6534,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4527,(R (R Z7505 u88 88) u104 104),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5171,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5955,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6702 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z6975 u104 104),(R u1 Z41 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4802,Z7719,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1911,Z5432,Z1911,Z1911⟩,⟨(R u100 Z2689 100),Z6155,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u38 Z262 38),Z3831,(R Z7138 u104 104),(R u38 Z262 38)⟩,⟨Z1168,(R (R Z4925 u20 20) u76 76),Z1168,Z1168⟩,⟨Z2115,Z5648,Z2115,Z2115⟩,⟨(R u113 Z2955 113),(R Z6362 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4113 u76 76),(R Z7308 u88 88),(R u65 Z450 65)⟩,⟨Z1400,(R Z5052 u76 76),Z1400,Z1400⟩,⟨Z2329,Z5832,Z2329,Z2329⟩,⟨Z3192,(R Z6562 u118 118),Z3192,Z3192⟩⟩,⟨⟨Z702,Z4636,(R Z7528 u88 88),Z702⟩,⟨Z1553,Z5189,Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u108 108),Z5994,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3335,Z6740,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,Z7013,(R u1 Z92 1)⟩,⟨Z965,Z4847,(R Z7766 u118 118),Z965⟩,⟨(R u38 Z1933 38),Z5458,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2756 38),(R Z6192 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R Z7185 u82 82),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R Z4961 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2145,Z5692,Z2145,Z2145⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6418,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4210 u20 20),(R Z7360 u118 118),(R u90 Z505 90)⟩,⟨(R u90 Z1435 90),(R Z5072 u20 20),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2355,Z5849,Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R Z6603 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4692,(R (R Z7562 u88 88) u118 118),(R u15 Z727 15)⟩,⟨Z1630,(R Z5240 u20 20),Z1630,Z1630⟩,⟨(R u113 Z2534 113),Z6038,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,Z6819,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3706,(R Z7050 u82 82),(R Z162 u20 20)⟩,⟨(R Z1045 u22 22),Z4883,(R Z7827 u104 104),(R Z1045 u22 22)⟩,⟨Z2001,Z5493,Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R (R Z6226 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z369,Z4006,(R (R Z7225 u82 82) u118 118),Z369⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z4997 u76 76),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R u44 Z2191 44),Z5731,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3063 127),(R Z6468 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4362,(R Z7437 u104 104),(R u44 Z581 44)⟩,⟨Z1495,Z5131,Z1495,Z1495⟩,⟨Z2377,Z5869,Z2377,Z2377⟩,⟨(R u127 Z3259 127),(R Z6640 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4743 u76 76),(R Z7645 u104 104),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5265 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6080,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3491,(R Z6865 u104 104),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R Z6881 u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R Z4748 u76 76),Z7652,(R u79 Z757 79)⟩,⟨(R Z1763 u102 102),(R Z5287 u20 20),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2598 49),(R Z6094 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3733,(R Z7066 u118 118),(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1053 86),Z4889,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2022,Z5499,Z2022,Z2022⟩,⟨Z2863,Z6242,Z2863,Z2863⟩⟩,⟨⟨Z375,Z4038,(R Z7235 u82 82),Z375⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5004 u76 76),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R Z2236 u108 108),Z5737,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3088 44),Z6482,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4454,(R Z7461 u104 104),(R u15 Z621 15)⟩,⟨Z1503,Z5141,Z1503,Z1503⟩,⟨Z2386,Z5883,Z2386,Z2386⟩,⟨(R u63 Z3265 63),(R (R Z6648 u104 104) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3561,(R Z6947 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),(R Z4773 u20 20),(R Z7690 u104 104),(R u79 Z793 79)⟩,⟨(R u100 Z1854 100),(R Z5303 u20 20),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6131,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,Z7118,(R u65 Z225 65)⟩,⟨Z1130,(R Z4909 u76 76),Z1130,Z1130⟩,⟨Z2083,Z5605,Z2083,Z2083⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6282,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4095 u76 76),(R Z7269 u82 82),(R u1 Z414 1)⟩,⟨Z1375,(R Z5039 u76 76),Z1375,Z1375⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5821,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3152 127),(R Z6541 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z683,Z4538,(R Z7512 u88 88),Z683⟩,⟨Z1536,Z5176,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5964 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z6719,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R Z6985 u104 104),(R u65 Z62 65)⟩,⟨(R Z939 u20 20),Z4809,(R Z7741 u104 104),(R Z939 u20 20)⟩,⟨(R Z1920 u102 102),Z5441,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2695,(R Z6163 u118 118),Z2695,Z2695⟩⟩,⟨⟨(R u86 Z285 86),Z3860,(R Z7152 u104 104),(R u86 Z285 86)⟩,⟨Z1181,(R (R Z4932 u20 20) u76 76),Z1181,Z1181⟩,⟨Z2130,Z5656,Z2130,Z2130⟩,⟨(R u122 Z2997 122),(R (R Z6373 u88 88) u104 104),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R Z480 u26 26),Z4130,Z7322,(R Z480 u26 26)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5058 u20 20),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2343,Z5837,Z2343,Z2343⟩,⟨Z3201,(R Z6574 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z714,Z4658,(R (R Z7537 u88 88) u118 118),Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5211 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6003 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z6752 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R (R Z7020 u104 104) u118 118),(R u65 Z117 65)⟩,⟨Z1005,Z4854,(R Z7794 u118 118),Z1005⟩,⟨(R u38 Z1938 38),Z5463,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2811 63),(R Z6202 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,(R (R Z7202 u82 82) u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),(R Z4979 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u122 Z2168 122),Z5702,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3025 63),Z6438,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4248 u20 20),(R Z7375 u118 118),(R u15 Z524 15)⟩,⟨Z1453,Z5096,Z1453,Z1453⟩,⟨Z2360,Z5854,Z2360,Z2360⟩,⟨(R u127 Z3248 127),Z6616,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4714,(R Z7590 u104 104),(R u15 Z737 15)⟩,⟨(R Z1654 u88 88),(R Z5247 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2539 113),Z6054,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3452,(R Z6832 u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R Z6894 u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4753,(R Z7660 u104 104),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R Z5291 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6104 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z179,Z3747,(R Z7083 u88 88),Z179⟩,⟨Z1063,Z4893,Z1063,Z1063⟩,⟨(R Z2028 u104 104),Z5504,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2875,Z6250,Z2875,Z2875⟩⟩,⟨⟨Z379,Z4046,(R Z7244 u82 82),Z379⟩,⟨Z1344,(R Z5009 u76 76),Z1344,Z1344⟩,⟨Z2241,Z5741,Z2241,Z2241⟩,⟨(R u122 Z3099 122),(R Z6488 u118 118),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4472,(R Z7489 u88 88),(R u79 Z645 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5147,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2395 u102 102),Z5907,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3269 63),Z6663,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R Z6953 u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4779 u20 20),(R Z7695 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5307 u20 20),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2681 100),Z6138,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,Z7129,(R u65 Z233 65)⟩,⟨Z1142,(R Z4915 u76 76),Z1142,Z1142⟩,⟨Z2105,Z5632,Z2105,Z2105⟩,⟨(R u49 Z2932 49),(R Z6294 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4104 u76 76),(R (R Z7275 u82 82) u104 104),(R u65 Z434 65)⟩,⟨Z1387,(R Z5043 u76 76),Z1387,Z1387⟩,⟨Z2304,Z5825,Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6546,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,Z4546,(R Z7516 u88 88),Z691⟩,⟨(R u86 Z1540 86),Z5180,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u44 Z2465 44),(R Z5974 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3316,Z6727,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R Z6994 u104 104),(R u65 Z68 65)⟩,⟨Z949,Z4827,(R Z7748 u104 104),Z949⟩,⟨(R u38 Z1926 38),Z5448,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2719 49),(R Z6174 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3866,Z7159,Z300⟩,⟨Z1202,(R (R Z4936 u20 20) u76 76),Z1202,Z1202⟩,⟨Z2135,Z5660,Z2135,Z2135⟩,⟨(R u122 Z3003 122),(R Z6390 u88 88),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R Z485 u26 26),Z4168,Z7343,(R Z485 u26 26)⟩,⟨(R u90 Z1422 90),(R Z5065 u20 20),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2348,Z5841,Z2348,Z2348⟩,⟨(R u122 Z3215 122),Z6580,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z718,Z4676,(R (R Z7546 u88 88) u104 104),Z718⟩,⟨Z1606,(R Z5218 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2527 113),(R Z6022 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,(R Z6796 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R Z7034 u118 118),(R u65 Z128 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4858,(R (R Z7801 u104 104) u118 118),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1942 38),Z5486,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2834 127),(R (R Z6208 u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3976 u76 76),(R (R Z7206 u82 82) u88 88),(R u79 Z346 79)⟩,⟨Z1277,(R Z4987 u76 76),Z1277,Z1277⟩,⟨(R u122 Z2172 122),Z5707,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3049 127),Z6455,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4326,(R Z7386 u118 118),(R u79 Z555 79)⟩,⟨Z1464,Z5100,Z1464,Z1464⟩,⟨Z2364,Z5858,Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z6623 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4732,Z7633,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5256 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),Z6066,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,Z6840,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z6906 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4762,(R Z7669 u104 104),(R u15 Z765 15)⟩,⟨(R u100 Z1797 100),(R Z5295 u20 20),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2634 113),(R Z6114 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3760,(R Z7091 u88 88),(R Z188 u76 76)⟩,⟨(R u86 Z1110 86),Z4899,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u38 Z2034 38),Z5508,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2883,Z6260,Z2883,Z2883⟩⟩,⟨⟨(R Z401 u104 104),(R Z4062 u76 76),(R (R Z7250 u82 82) u104 104),(R Z401 u104 104)⟩,⟨Z1351,(R Z5030 u76 76),Z1351,Z1351⟩,⟨(R u44 Z2248 44),Z5748,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u122 Z3112 122),Z6512,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4500,(R Z7502 u88 88),(R u79 Z656 79)⟩,⟨(R u90 Z1527 90),Z5168,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2399 u102 102),Z5939,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3273 63),(R Z6693 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3586,Z6972,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4783 u20 20),(R Z7714 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5311 u20 20),Z1871,Z1871⟩,⟨(R u100 Z2685 100),(R Z6144 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z244,Z3827,Z7134,Z244⟩,⟨Z1154,(R Z4920 u76 76),Z1154,Z1154⟩,⟨Z2110,Z5637,Z2110,Z2110⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6350 u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4108 u76 76),(R (R Z7281 u82 82) u118 118),(R u65 Z446 65)⟩,⟨Z1392,(R Z5047 u76 76),Z1392,Z1392⟩,⟨Z2321,Z5829,Z2321,Z2321⟩,⟨Z3175,Z6555,Z3175,Z3175⟩⟩,⟨⟨Z695,Z4628,(R Z7523 u88 88),Z695⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5186,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5986,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3320,(R Z6734 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R Z7002 u104 104),(R u1 Z89 1)⟩,⟨Z960,Z4836,Z7756,Z960⟩,⟨(R u38 Z1930 38),Z5453,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2744 113),(R Z6186 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3875,(R (R Z7174 u82 82) u88 88),(R u15 Z315 15)⟩,⟨Z1235,(R Z4958 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2140 44),Z5686,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6412,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u90 Z502 90),Z4188,Z7356,(R u90 Z502 90)⟩,⟨Z1429,(R Z5069 u20 20),Z1429,Z1429⟩,⟨Z2352,Z5846,Z2352,Z2352⟩,⟨(R u63 Z3234 63),Z6590,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z722,Z4684,(R Z7553 u88 88),Z722⟩,⟨Z1627,(R Z5235 u20 20),Z1627,Z1627⟩,⟨(R u113 Z2531 113),Z6031,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z6810,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3699,(R (R Z7046 u82 82) u104 104),Z141⟩,⟨Z1023,Z4879,(R Z7819 u104 104),Z1023⟩,⟨Z1977,Z5490,Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z6219 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z359,Z3992,(R (R Z7212 u82 82) u88 88),Z359⟩,⟨(R u90 Z1317 90),(R Z4991 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u122 Z2182 122),Z5728,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3057 127),Z6464,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z573,Z4354,Z7424,Z573⟩,⟨Z1478,Z5124,Z1478,Z1478⟩,⟨(R u38 Z2368 38),Z5862,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3256 127),(R Z6632 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4738 u76 76),Z7640,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5262 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6074 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R Z6856 u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R Z6914 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4767,Z7682,(R u79 Z786 79)⟩,⟨Z1808,(R Z5299 u20 20),Z1808,Z1808⟩,⟨Z2647,Z6124,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z211 1),Z3764,(R Z7111 u104 104),(R u1 Z211 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z4903,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u38 Z2044 38),Z5596,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6270,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4078 u76 76),(R (R Z7255 u82 82) u118 118),(R (R Z405 u88 88) u104 104)⟩,⟨Z1366,(R Z5034 u76 76),Z1366,Z1366⟩,⟨(R u44 Z2255 44),Z5752,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3128 63),Z6536,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4528,(R Z7506 u88 88),(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),Z5172,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5956,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6703 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,Z6976,(R u1 Z42 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4805,Z7727,(R (R Z887 u20 20) u22 22)⟩,⟨Z1913,Z5436,Z1913,Z1913⟩,⟨(R u100 Z2690 100),Z6156,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z275,Z3832,(R Z7143 u118 118),Z275⟩,⟨(R Z1176 u88 88),(R (R Z4926 u20 20) u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,Z5650,Z2116,Z2116⟩,⟨(R u113 Z2958 113),(R Z6364 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4114 u76 76),(R Z7310 u88 88),(R u65 Z452 65)⟩,⟨Z1401,(R Z5053 u76 76),Z1401,Z1401⟩,⟨Z2330,Z5833,Z2330,Z2330⟩,⟨Z3197,(R Z6563 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z706,Z4638,(R (R Z7529 u88 88) u118 118),Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5190,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z5996,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3341,(R Z6741 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R Z7014 u118 118),(R u1 Z102 1)⟩,⟨Z966,Z4848,(R Z7769 u104 104),Z966⟩,⟨(R u38 Z1934 38),Z5459,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2765 38),(R Z6194 u82 82),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R (R Z7186 u82 82) u118 118),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),(R Z4962 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2147 44),Z5694,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 (R u90 Z3011 90) 122),(R Z6422 u104 104),(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4232 u20 20),Z7362,(R Z507 u76 76)⟩,⟨Z1438,Z5090,Z1438,Z1438⟩,⟨(R u38 Z2356 38),Z5850,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3239 63),(R Z6604 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4696,(R (R Z7564 u88 88) u118 118),(R u15 Z728 15)⟩,⟨Z1631,(R Z5243 u20 20),Z1631,Z1631⟩,⟨(R u113 Z2535 113),Z6040,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z6822 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3725,(R (R Z7051 u82 82) u118 118),(R Z163 u36 36)⟩,⟨(R Z1046 u22 22),Z4885,(R (R Z7828 u104 104) u118 118),(R Z1046 u22 22)⟩,⟨Z2002,Z5495,Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R (R Z6228 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z370,Z4008,(R Z7227 u82 82),Z370⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z4998 u76 76),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u44 Z2193 44),Z5732,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3068,Z6471,Z3068,Z3068⟩⟩,⟨⟨(R u44 Z584 44),Z4364,(R Z7446 u104 104),(R u44 Z584 44)⟩,⟨Z1496,Z5134,Z1496,Z1496⟩,⟨Z2378,Z5870,Z2378,Z2378⟩,⟨(R u127 Z3260 127),(R Z6642 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4744 u76 76),Z7646,(R u79 Z752 79)⟩,⟨Z1712,(R Z5266 u20 20),Z1712,Z1712⟩,⟨Z2594,Z6087,Z2594,Z2594⟩,⟨Z3493,(R Z6866 u104 104),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R Z6887 u88 88),(R u1 Z7 1)⟩,⟨Z758,(R Z4749 u76 76),(R Z7653 u104 104),Z758⟩,⟨Z1765,(R Z5288 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R Z6095 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z173,Z3735,Z7074,Z173⟩,⟨(R u86 Z1057 86),Z4890,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2024 u104 104),Z5500,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2870,Z6244,Z2870,Z2870⟩⟩,⟨⟨Z376,Z4040,(R (R Z7236 u82 82) u118 118),Z376⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5005 u76 76),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2237 u108 108),Z5738,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3090 44),Z6483,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4458,(R Z7466 u118 118),(R u15 Z622 15)⟩,⟨Z1504,Z5144,Z1504,Z1504⟩,⟨Z2387,(R Z5887 u82 82),Z2387,Z2387⟩,⟨(R u63 Z3266 63),Z6659,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z6949 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),(R Z4776 u20 20),Z7691,(R u79 Z794 79)⟩,⟨(R u100 Z1860 100),(R Z5304 u20 20),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6132,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R Z7121 u104 104),(R u65 Z226 65)⟩,⟨Z1132,(R Z4910 u76 76),Z1132,Z1132⟩,⟨Z2084,Z5607,Z2084,Z2084⟩,⟨Z2912,Z6283,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),(R Z4096 u76 76),(R (R Z7270 u82 82) u118 118),(R u1 Z415 1)⟩,⟨Z1376,(R Z5040 u76 76),Z1376,Z1376⟩,⟨Z2295,Z5822,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6542 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,Z4540,(R Z7513 u88 88),Z688⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5177,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5966,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),Z6720,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z6988,(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z4810,Z7744,(R Z940 u20 20)⟩,⟨(R Z1922 u102 102),Z5443,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,(R Z6164 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z287 86),Z3861,(R Z7154 u104 104),(R u86 Z287 86)⟩,⟨Z1190,(R (R Z4933 u20 20) u76 76),Z1190,Z1190⟩,⟨Z2131,Z5657,Z2131,Z2131⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R Z6374 u88 88) u104 104),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R Z482 u26 26),Z4140,Z7333,(R Z482 u26 26)⟩,⟨(R Z1419 u20 20),(R Z5060 u20 20),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2344,Z5838,Z2344,Z2344⟩,⟨(R Z3202 u58 58),(R Z6575 u104 104),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z715,Z4660,(R (R Z7539 u88 88) u104 104),Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5214 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),Z6006,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R (R Z6757 u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,Z7024,(R u65 Z118 65)⟩,⟨Z1006,Z4855,(R Z7797 u104 104),Z1006⟩,⟨(R u38 Z1939 38),Z5481,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2814 63),(R Z6204 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,(R (R Z7203 u82 82) u88 88),(R u79 Z341 79)⟩,⟨(R u90 Z1271 90),(R Z4980 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2169,Z5704,Z2169,Z2169⟩,⟨(R u63 Z3031 63),(R Z6442 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4250 u20 20),(R Z7377 u104 104),(R u15 Z531 15)⟩,⟨Z1454,Z5097,Z1454,Z1454⟩,⟨Z2361,Z5855,Z2361,Z2361⟩,⟨(R u127 Z3249 127),Z6618,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4716,Z7593,(R u15 Z741 15)⟩,⟨Z1655,(R Z5251 u20 20),Z1655,Z1655⟩,⟨(R u113 Z2540 113),Z6062,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z6833,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,Z6898,(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z4756,Z7663,(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R Z5292 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),Z6106,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3756,(R Z7085 u88 88),(R u100 Z180 100)⟩,⟨Z1064,Z4895,Z1064,Z1064⟩,⟨Z2029,Z5505,Z2029,Z2029⟩,⟨Z2878,Z6254,Z2878,Z2878⟩⟩,⟨⟨Z380,(R Z4052 u76 76),(R Z7245 u82 82),Z380⟩,⟨Z1345,(R Z5010 u76 76),Z1345,Z1345⟩,⟨(R u44 Z2243 44),Z5742,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u122 Z3101 122),Z6494,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4482,(R (R Z7494 u88 88) u104 104),(R u79 Z646 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5165,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2396 u102 102),Z5911,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3270 63),(R Z6666 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R Z6955 u88 88),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4780 u20 20),(R Z7698 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5308 u20 20),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2682,Z6140,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R Z7130 u104 104),(R u65 Z237 65)⟩,⟨Z1150,(R Z4917 u76 76),Z1150,Z1150⟩,⟨Z2107,Z5634,Z2107,Z2107⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6310,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4105 u76 76),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u65 Z437 65)⟩,⟨Z1388,(R Z5044 u76 76),Z1388,Z1388⟩,⟨Z2317,Z5826,Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z6547,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,Z4548,(R Z7518 u88 88),Z692⟩,⟨(R u86 Z1541 86),Z5181,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2478,Z5978,Z2478,Z2478⟩,⟨Z3317,Z6728,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z6997,(R u65 Z70 65)⟩,⟨Z950,Z4831,(R Z7750 u104 104),Z950⟩,⟨(R u38 Z1927 38),Z5450,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2738 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R Z7161 u118 118),(R u15 Z308 15)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z4953 u76 76),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z6395 u88 88) u118 118),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u90 Z491 90),Z4172,(R Z7346 u104 104),(R u90 Z491 90)⟩,⟨(R u90 Z1424 90),(R Z5066 u20 20),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2349,Z5842,Z2349,Z2349⟩,⟨(R u122 Z3222 122),Z6586,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z719,Z4678,(R (R Z7548 u88 88) u104 104),Z719⟩,⟨Z1617,(R Z5219 u20 20),Z1617,Z1617⟩,⟨(R u113 Z2528 113),(R Z6023 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R (R Z6799 u88 88) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R (R Z7039 u82 82) u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4876,Z7812,(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z1943 38),Z5487,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2837 127),(R Z6210 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z3978,(R (R (R Z7208 u82 82) u88 88) u104 104),Z349⟩,⟨Z1280,(R Z4988 u76 76),Z1280,Z1280⟩,⟨(R u122 Z2179 122),Z5725,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3050 127),Z6456,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4328,(R Z7393 u118 118),(R u79 Z556 79)⟩,⟨Z1465,Z5101,Z1465,Z1465⟩,⟨(R u38 Z2365 38),Z5859,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3253 127),(R Z6624 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4733 u76 76),Z7635,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5257 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),Z6068,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,(R Z6841 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,(R Z6907 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4764,(R Z7670 u104 104),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),(R Z5296 u20 20),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2635 113),Z6118,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3761,(R Z7092 u88 88),Z194⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4900,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2038,Z5587,Z2038,Z2038⟩,⟨Z2884,Z6262,Z2884,Z2884⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4064 u76 76),(R Z7251 u82 82),(R (R Z402 u88 88) u104 104)⟩,⟨Z1355,(R Z5031 u76 76),Z1355,Z1355⟩,⟨(R u44 Z2249 44),Z5749,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3122 u108 108),Z6519,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R Z7503 u88 88),(R u79 Z657 79)⟩,⟨(R u86 Z1528 86),Z5169,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2400 u102 102),(R Z5947 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3274 63),(R Z6695 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z6973,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4800,(R Z7715 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),(R Z5312 u20 20),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2687 100),Z6146,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z247,Z3829,(R Z7135 u118 118),Z247⟩,⟨Z1155,(R (R Z4922 u20 20) u76 76),Z1155,Z1155⟩,⟨Z2112,Z5639,Z2112,Z2112⟩,⟨(R u113 Z2952 113),(R Z6354 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4110 u76 76),(R (R Z7288 u82 82) u118 118),(R u65 Z447 65)⟩,⟨Z1393,(R Z5049 u76 76),Z1393,Z1393⟩,⟨Z2326,Z5830,Z2326,Z2326⟩,⟨Z3177,Z6558,Z3177,Z3177⟩⟩,⟨⟨Z696,Z4630,(R (R Z7524 u88 88) u104 104),Z696⟩,⟨(R u90 Z1545 90),Z5187,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2503 u108 108),Z5990,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3324,Z6737,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R Z7009 u104 104),(R u1 Z90 1)⟩,⟨Z961,Z4838,(R Z7757 u118 118),Z961⟩,⟨(R u38 Z1931 38),Z5456,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2745 113),(R Z6188 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3876,(R Z7178 u82 82),(R u15 Z317 15)⟩,⟨(R Z1256 u26 26),(R Z4959 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2141,Z5689,Z2141,Z2141⟩,⟨(R u122 Z3008 122),Z6414,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z503,(R Z4194 u20 20),Z7358,Z503⟩,⟨(R u90 Z1431 90),(R Z5070 u20 20),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u38 Z2353 38),Z5847,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3235 63),(R Z6594 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z723,Z4686,(R (R Z7555 u88 88) u118 118),Z723⟩,⟨Z1628,(R Z5236 u20 20),Z1628,Z1628⟩,⟨(R u113 Z2532 113),Z6032,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,Z6814,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z146,Z3703,(R Z7047 u82 82),Z146⟩,⟨Z1037,Z4880,(R Z7820 u104 104),Z1037⟩,⟨Z1978,Z5491,Z1978,Z1978⟩,⟨(R u127 Z2847 127),(R Z6222 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z365,Z3998,(R (R (R Z7213 u82 82) u88 88) u118 118),Z365⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z4995 u76 76),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R Z2184 u108 108),Z5729,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6466 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,Z4358,Z7426,Z579⟩,⟨Z1490,Z5125,Z1490,Z1490⟩,⟨Z2371,Z5864,Z2371,Z2371⟩,⟨(R u127 Z3257 127),(R Z6638 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4739 u76 76),(R Z7641 u118 118),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5263 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6075 u104 104),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3488,(R Z6861 u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R (R Z6915 u82 82) u118 118),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R Z4769 u20 20),(R Z7683 u118 118),(R u79 Z787 79)⟩,⟨Z1817,(R Z5300 u20 20),Z1817,Z1817⟩,⟨(R Z2669 u20 20),Z6126,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,Z7112,(R u1 Z213 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z4904 u20 20) u76 76),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u38 Z2045 38),Z5600,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6272,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z406,(R Z4080 u76 76),(R (R Z7258 u82 82) u104 104),Z406⟩,⟨Z1367,(R Z5035 u76 76),Z1367,Z1367⟩,⟨(R u44 Z2258 44),Z5817,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3137 63),Z6538,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z669,Z4530,(R Z7508 u88 88),Z669⟩,⟨(R u90 Z1533 90),Z5173,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5958,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z6704 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z6978,(R u1 Z43 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4806,(R Z7728 u118 118),(R (R Z889 u22 22) u26 26)⟩,⟨Z1917,Z5437,Z1917,Z1917⟩,⟨Z2691,Z6158,Z2691,Z2691⟩⟩,⟨⟨(R u86 Z276 86),Z3854,(R Z7145 u104 104),(R u86 Z276 86)⟩,⟨(R Z1177 u88 88),(R (R Z4929 u20 20) u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2119,Z5651,Z2119,Z2119⟩,⟨(R u122 Z2992 122),(R Z6366 u88 88),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z455,(R Z4116 u76 76),(R Z7311 u88 88),Z455⟩,⟨Z1404,(R Z5054 u76 76),Z1404,Z1404⟩,⟨Z2338,Z5834,Z2338,Z2338⟩,⟨(R Z3198 u58 58),(R Z6564 u118 118),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z708,Z4644,(R Z7531 u88 88),Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5191,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z5998,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z6744,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z7016 u104 104),(R u1 Z104 1)⟩,⟨Z967,Z4851,(R Z7774 u118 118),Z967⟩,⟨(R u38 Z1935 38),Z5460,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u38 Z2767 38),(R Z6196 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R Z7192 u82 82),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),(R Z4963 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2149 44),Z5696,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u122 Z3012 122),Z6426,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z512,(R Z4238 u20 20),(R Z7363 u104 104),Z512⟩,⟨(R Z1445 u76 76),Z5091,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u38 Z2357 38),Z5851,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3241 63),Z6606,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4698,Z7568,(R u15 Z730 15)⟩,⟨Z1644,(R Z5244 u20 20),Z1644,Z1644⟩,⟨(R u113 Z2536 113),Z6042,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z6825,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3726,Z7058,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1048 u22 22),Z4886,(R (R Z7830 u104 104) u118 118),(R Z1048 u22 22)⟩,⟨Z2015,Z5496,Z2015,Z2015⟩,⟨Z2855,Z6234,Z2855,Z2855⟩⟩,⟨⟨Z372,Z4018,(R Z7228 u82 82),Z372⟩,⟨(R u90 Z1326 90),(R Z4999 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2229,Z5734,Z2229,Z2229⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨(R u44 Z585 44),Z4366,Z7450,(R u44 Z585 44)⟩,⟨Z1497,Z5135,Z1497,Z1497⟩,⟨Z2380,Z5871,Z2380,Z2380⟩,⟨(R u127 Z3261 127),(R Z6643 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4745 u76 76),Z7648,(R u79 Z753 79)⟩,⟨(R Z1736 u36 36),(R Z5267 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2595 49),Z6088,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R (R Z6867 u104 104) u118 118),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38461 ok38461)
